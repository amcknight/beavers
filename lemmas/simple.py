"""The simple checker of NONHALT_LEMMAS lines. KIND.md beside this file is the definition; section numbers are its.

    python simple.py < lines > answers

One answer line for each input line: ACCEPT, REFUSE and why, or LIMIT and why (../README.md section 3). Nothing is
searched: the line says which moves to make, and this program makes them. Standard library only, and it imports
nothing from this repository.

How things are kept:
- a count is a tuple of eleven whole numbers: the constant, then the coefficients of x0 to x9;
- a context is a list of ten lower bounds, None for a variable that is not in it;
- a half is a list of blocks (word, count) FROM ITS FAR END TO THE HEAD, so that blocks come and go at the end of the
  list; but each word is spelled FROM THE HEAD OUTWARD. So the two halves are handled alike;
- side 0 is left and side 1 is right, for halves, ends, directions and moves of the head.
"""
import re
import sys
from dataclasses import dataclass, replace

# Limits of the kind (6): a line beyond them is refused.
VARIABLES = 10
RANK_PARTS = 4
WORD_STEPS = 10_000  # machine steps in which a sweep must leave its word

# Limits of this program only (LIMIT, never REFUSE).
MAX_DIGITS = 10_000  # digits of a number
MAX_OPENING = 50_000_000  # plain steps of the opening
MAX_WORK = 1_000_000  # for each proof: machine steps, moves and written out cells; for the opening: cells
sys.set_int_max_str_digits(0)


class Refuse(Exception):
    """The line is not a certificate."""
    word = "REFUSE"


class Limit(Exception):
    """This program will not decide the line."""
    word = "LIMIT"


def require(condition, why):
    if not condition:
        raise Refuse(why)


class Meter:
    """Counts the work of one proof."""

    def __init__(self):
        self.left = MAX_WORK

    def spend(self, amount):
        self.left -= amount
        if self.left < 0:
            raise Limit("too much work in one part")


# ---- counts and what is entailed (3.1) ------------------------------------------------------------------------------


def number(n):
    return (n, *[0] * VARIABLES)


def variable(v):
    return (0, *[int(i == v) for i in range(VARIABLES)])


def plus(a, b, times=1):
    """a + times * b"""
    return tuple([x + times * y for x, y in zip(a, b)])


def fill(count, values):
    """The count with values[v] put for each x_v, all at once."""
    out = number(count[0])
    for factor, value in zip(count[1:], values):
        if factor:
            out = plus(out, value, factor)
    return out


def fill_half(half, values):
    return [(word, fill(count, values)) for word, count in half]


def is_constant(count):
    return not any(count[1:])


def at_least(count, bound, lows):
    """Whether count >= bound is entailed."""
    least = count[0]
    for factor, low in zip(count[1:], lows):
        if factor < 0:
            return False
        if factor:
            least += factor * low
    return least >= bound


def require_inside(counts, lows):
    for count in counts:
        require(all(low is not None or not factor for factor, low in zip(count[1:], lows)),
                "a variable that is not in the context")


def require_tape(half, lows):
    """A half written in the line: its counts use the context's variables and are entailed >= 0."""
    require_inside([count for _, count in half], lows)
    require(all(at_least(count, 0, lows) for _, count in half), "a count not known to be at least 0")


# ---- equal halves (3.3) -----------------------------------------------------------------------------------------------
# An item is a letter (one character) or a power: a pair (primitive word, count that is not constant).


def root(word):
    """(u, k) with word = u repeated k times and u as short as possible."""
    size = (word + word).index(word, 1)
    return word[:size], len(word) // size


def items_of(half, meter):
    """The items from the head outward."""
    out = []
    for word, count in reversed(half):
        if is_constant(count):
            meter.spend(len(word) * count[0])
            out.extend(word * count[0])
        else:
            u, k = root(word)
            out.append((u, tuple([k * n for n in count])))
    return out


def settle(items, blank):
    """Bring every power as near to the head as it goes, joining equal neighbours; drop blanks at a blank end."""
    out = []
    for item in items:
        passed = []
        if isinstance(item, tuple):
            word, count = item
            while out and out[-1] == word[-1]:  # c (u c)^e = (c u)^e c
                passed.append(out.pop())
                word = word[-1] + word[:-1]
            if out and out[-1][0] == word and isinstance(out[-1], tuple):  # u^d u^e = u^(d+e)
                count = plus(out.pop()[1], count)
            item = word, count
        out.append(item)
        out.extend(reversed(passed))
    while blank and out and out[-1][0] == "0":  # the letter 0, or a power of the word 0
        out.pop()
    return out


def without_common_start(a, b):
    same = 0
    while same < min(len(a), len(b)) and a[same] == b[same]:
        same += 1
    return a[same:], b[same:]


def equal(half, other, blank, meter):
    """Whether two halves with this kind of end are the same cells at every point."""
    a, b = (settle(items_of(h, meter), blank) for h in (half, other))
    while True:
        a, b = without_common_start(a, b)
        if not a or not b:
            return not a and not b
        if isinstance(a[0], str) or isinstance(b[0], str):
            return False
        (u, d), (v, e) = a[0], b[0]
        if u != v or d[1:] != e[1:]:
            return False
        if d[0] < e[0]:
            a, b, d, e = b, a, e, d
        meter.spend(len(u) * (d[0] - e[0]))
        a, b = settle([*u * (d[0] - e[0]), *a[1:]], blank), b[1:]  # u^(e+c) A = u^e B exactly when u^c A = B


# ---- configurations (3.2) ---------------------------------------------------------------------------------------------


@dataclass
class Conf:
    state: int
    facing: int  # the side whose half holds the head's cell
    halves: list
    blank: tuple  # for each side, whether its end is blank; otherwise it is a frame edge

    def filled(self, values):
        return replace(self, halves=[fill_half(half, values) for half in self.halves])

    def copy(self):
        return replace(self, halves=[list(half) for half in self.halves])

    def matches(self, other, meter):
        return ((self.state, self.facing, self.blank) == (other.state, other.facing, other.blank)
                and all(equal(self.halves[i], other.halves[i], self.blank[i], meter) for i in (0, 1)))

    def front(self):
        """The half the head faces, with the blocks at the head whose count is the constant 0 taken off."""
        half = self.halves[self.facing]
        while half and half[-1][1] == number(0):
            half.pop()
        return half

    def take_cell(self, lows):
        half = self.front()
        if not half:
            require(self.blank[self.facing], "the head reads a cell beyond a frame edge")
            return "0"
        word, count = half.pop()
        require(at_least(count, 1, lows), "a cell taken from a block that may be empty")
        half.append((word, plus(count, number(-1))))
        if len(word) > 1:
            half.append((word[1:], number(1)))
        return word[0]


# ---- reading the line (2) ---------------------------------------------------------------------------------------------

NUM = "(?:0|[1-9][0-9]*)"
COUNT = re.compile(r"(0|-?[1-9][0-9]*)((?:[+-][1-9][0-9]*x[0-9])*)")
TERM = re.compile(r"([+-][0-9]+)x([0-9])")
CONF = re.compile(r"([\[(])([^|]*)\|(?:([A-Z])>|<([A-Z]))\|([^|]*)([\])])")


def whole(digits):
    if len(digits) > MAX_DIGITS:
        raise Limit("a number with too many digits")
    return int(digits)


def read_plain(text):
    require(re.fullmatch(NUM, text), "not a plain number")
    return whole(text)


def read_list(text, sign, read):
    return [] if text == "-" else [read(part) for part in text.split(sign)]


def read_count(text):
    m = COUNT.fullmatch(text)
    require(m, "not a count")
    terms = [(int(v), whole(factor)) for factor, v in TERM.findall(m[2])]
    require(all(a[0] < b[0] for a, b in zip(terms, terms[1:])), "the variables of a count are out of order")
    return tuple(whole(m[1]) if i < 0 else dict(terms).get(i, 0) for i in range(-1, VARIABLES))


def read_half(text, side, symbols):
    def read_block(block):
        word, colon, count = block.partition(":")
        require(colon and re.fullmatch("[0-9]+", word), "not a block")
        require(all(int(x) < symbols for x in word), "a word has a symbol the machine does not have")
        return (word if side else word[::-1]), read_count(count)

    blocks = read_list(text, ",", read_block)
    return blocks[::-1] if side else blocks


def read_conf(text, symbols, lows):
    m = CONF.fullmatch(text)
    require(m, "not a configuration")
    halves = [read_half(m[2], 0, symbols), read_half(m[5], 1, symbols)]
    for half in halves:
        require_tape(half, lows)
    return Conf(ord(m[3] or m[4]) - ord("A"), int(m[4] is None), halves, (m[1] == "(", m[6] == ")"))


def read_lows(text):
    lows = read_list(text, ",", read_plain)
    require(len(lows) <= VARIABLES, "more than ten variables")
    return lows + [None] * (VARIABLES - len(lows))


def read_halves(m, symbols):
    return [read_half(m["left"], 0, symbols), read_half(m["right"], 1, symbols)]


HALVES = r"(?P<left>[^|;]*)\|(?P<right>[^|;]*);"
MOVES = {  # by first character: the form of the move, and what is kept of it
    "s": (re.compile(r"s([1-9][0-9]*);"), lambda m, symbols: whole(m[1])),
    "w": (re.compile(r"w;"), lambda m, symbols: None),
    "f": (re.compile(r"f;"), lambda m, symbols: None),
    "=": (re.compile("=" + HALVES), read_halves),
    "u": (re.compile(rf"u({NUM}):([^@;]*)@" + HALVES),
          lambda m, symbols: (whole(m[1]), read_list(m[2], ",", read_count), read_halves(m, symbols))),
    "?": (re.compile(r"\?x([0-9])\{"), lambda m, symbols: int(m[1])),
}
DONE = {"lemma": (re.compile(r"\."), lambda m, symbols: None),
        "node": (re.compile(r"\.([^.;]*)\."), lambda m, symbols: read_list(m[1], ",", read_count))}


def read_proof(text, symbols, owner):
    """The moves of a proof as (first character, what is kept) in the order written. A split is followed by its first
    proof and then by its second; since every proof ends with `.` or a split, the braces need not be kept."""
    forms = {**MOVES, ".": DONE[owner]}
    moves, place, awaited = [], 0, []  # awaited: what must stand after the end of each open proof, innermost last
    while True:
        letter = text[place:place + 1]
        form, keep = forms.get(letter, (None, None))
        m = form and form.match(text, place)
        require(m, "not a move")
        moves.append((letter, keep(m, symbols)))
        place = m.end()
        if letter == "?":
            awaited += ["}", "}{"]
        while letter == "." and awaited:
            sign = awaited.pop()
            require(text.startswith(sign, place), "a split is not closed where its proof ends")
            place += len(sign)
            if sign == "}{":
                break
        if letter == "." and not awaited:
            require(place == len(text), "text after the end of a proof")
            return moves


@dataclass
class Claim:
    """A lemma, or the node: then rank and goal are None."""
    lows: list
    rank: list
    start: Conf
    goal: Conf
    moves: list


def read_lemma(text, symbols):
    parts = text.split("/")
    require(len(parts) == 5, "a lemma has five parts")
    lows = read_lows(parts[0])
    rank = [read_count(part) for part in parts[1].split(",")]
    require(len(rank) <= RANK_PARTS, "more than four rank parts")
    require_inside(rank, lows)
    require(all(at_least(part, 0, lows) for part in rank), "a rank not known to be at least 0")
    start, goal = (read_conf(part, symbols, lows) for part in parts[2:4])
    require(start.blank == goal.blank, "the two configurations of a lemma have different ends")
    return Claim(lows, rank, start, goal, read_proof(parts[4], symbols, "lemma"))


def read_node(text, symbols):
    parts = text.split("/")
    require(len(parts) == 3, "the node has three parts")
    lows = read_lows(parts[0])
    start = read_conf(parts[1], symbols, lows)
    require(start.blank == (True, True), "the node has a frame edge")
    return Claim(lows, None, start, None, read_proof(parts[2], symbols, "node"))


def read_machine(text):
    """({(state, symbol): (write, side to move to, next state)}, the number of symbols)"""
    rows = text.split("_")
    symbols = len(rows[0]) // 3
    require(symbols and {len(row) for row in rows} == {3 * symbols}, "the machine text is not well formed")
    table = {}
    for state, row in enumerate(rows):
        for x, cell in enumerate(re.findall("...", row)):
            if cell != "---":
                require(re.fullmatch("[0-9][LR][A-Z]", cell), "not an instruction")
                require(int(cell[0]) < symbols, "an instruction writes a symbol the machine does not have")
                table[state, str(x)] = cell[0], int(cell[1] == "R"), ord(cell[2]) - ord("A")
    return table, symbols


# ---- proofs (4) -------------------------------------------------------------------------------------------------------


@dataclass
class Branch:
    """What a proof keeps: the context, the current configuration, the goal, the rank and the mark `moved`."""
    lows: list
    conf: Conf
    goal: Conf
    rank: list
    moved: bool = False


class Proof:
    """The proof of one claim; index is the lemma's number, None for the node."""

    def __init__(self, table, lemmas, claim, index):
        self.table, self.lemmas, self.claim, self.index = table, lemmas, claim, index
        self.meter = Meter()

    def check(self):
        make = {"s": self.steps, "w": self.sweep, "f": self.turn, "=": self.rewrite, "u": self.use}
        waiting = [Branch(self.claim.lows, self.claim.start.copy(), self.claim.goal, self.claim.rank)]
        for letter, what in self.claim.moves:
            self.meter.spend(1)
            if letter == "?":
                waiting += self.split(waiting.pop(), what)
            elif letter == ".":
                self.done(waiting.pop(), what)
            else:
                make[letter](waiting[-1], what)

    def steps(self, branch, how_many):
        """4.1"""
        conf = branch.conf
        for _ in range(how_many):
            self.meter.spend(1)
            pair = conf.state, conf.take_cell(branch.lows)
            require(pair in self.table, "a step from an undefined pair")
            write, conf.facing, conf.state = self.table[pair]
            conf.halves[1 - conf.facing].append((write, number(1)))
        branch.moved = True

    def sweep(self, branch, _):
        """4.2"""
        conf = branch.conf
        half = conf.front()
        require(half, "a sweep with no block ahead")
        word, count = half.pop()
        conf.halves[1 - conf.facing].append((self.cross(conf, word)[::-1], count))

    def cross(self, conf, word):
        """The word after the machine has crossed it alone. Place 0 is where it enters; it must leave at the end."""
        cells, place, state = list(word), 0, conf.state
        for _ in range(WORD_STEPS):
            self.meter.spend(1)
            require((state, cells[place]) in self.table, "a sweep meets an undefined pair")
            cells[place], side, state = self.table[state, cells[place]]
            place += 1 if side == conf.facing else -1
            if not 0 <= place < len(cells):
                require(place > 0, "a sweep leaves its word on the near side")
                require(state == conf.state, "a sweep leaves its word in another state")
                return "".join(cells)
        raise Refuse("a sweep does not leave its word in 10,000 steps")

    def turn(self, branch, _):
        """4.3"""
        conf = branch.conf
        cell = conf.take_cell(branch.lows)
        conf.facing = 1 - conf.facing
        conf.halves[conf.facing].append((cell, number(1)))

    def rewrite(self, branch, halves):
        """4.4"""
        conf = branch.conf
        for i in (0, 1):
            require_tape(halves[i], branch.lows)
            require(equal(halves[i], conf.halves[i], conf.blank[i], self.meter), "a rewrite changes the tape")
        conf.halves = [list(half) for half in halves]

    def use(self, branch, what):
        """4.5"""
        index, arguments, remainder = what
        conf = branch.conf
        require(index < len(self.lemmas), "a lemma that is not in the line")
        lemma = self.lemmas[index]
        require_arguments(arguments, lemma.lows, branch.lows)
        if self.index is not None:
            used = [fill(part, arguments) for part in lemma.rank]
            require(descends(branch.rank, used, index < self.index, branch.lows), "a lemma used at a rank not known to be smaller")
        start, goal = lemma.start.filled(arguments), lemma.goal.filled(arguments)
        require((conf.state, conf.facing) == (start.state, start.facing), "a lemma used in another state or direction")
        for i in (0, 1):
            require_tape(remainder[i], branch.lows)
            require(not start.blank[i] or conf.blank[i], "a blank end of a lemma used at a frame edge")
            require(not start.blank[i] or not remainder[i], "a remainder at a blank end of a lemma")
            require(equal(remainder[i] + start.halves[i], conf.halves[i], conf.blank[i], self.meter),
                    "a lemma does not fit the tape")
        branch.conf = replace(goal, halves=[remainder[i] + goal.halves[i] for i in (0, 1)], blank=conf.blank)
        branch.moved = True

    def done(self, branch, arguments):
        """4.6"""
        require(branch.moved, "a proof ends with no certain step")
        goal = branch.goal
        if self.index is None:
            require_arguments(arguments, self.claim.lows, branch.lows)
            goal = self.claim.start.filled(arguments)
        require(branch.conf.matches(goal, self.meter), "a proof ends at another configuration")

    def split(self, branch, v):
        """4.7. The branch to do last comes first."""
        low = branch.lows[v]
        require(low is not None, "a split on a variable that is not in the context")
        values = [number(low) if i == v else variable(i) for i in range(VARIABLES)]
        first = Branch([None if i == v else b for i, b in enumerate(branch.lows)], branch.conf.filled(values),
                       branch.goal and branch.goal.filled(values),
                       branch.rank and [fill(part, values) for part in branch.rank], branch.moved)
        branch.lows = [low + 1 if i == v else b for i, b in enumerate(branch.lows)]
        return [branch, first]


def require_arguments(arguments, wanted, lows):
    """A value for each variable of `wanted`, entailed to be at least its bound there in the context `lows`."""
    bounds = [bound for bound in wanted if bound is not None]
    require(len(arguments) == len(bounds), "another number of arguments than of variables")
    require_inside(arguments, lows)
    require(all(at_least(a, bound, lows) for a, bound in zip(arguments, bounds)), "an argument not known to meet its bound")


def descends(rank, used, earlier, lows):
    """4.5, Descent. earlier: the lemma used stands before the one being proved."""
    for k in range(max(len(rank), len(used))):
        mine, other = (parts[k] if k < len(parts) else number(0) for parts in (rank, used))
        drop = plus(mine, other, -1)
        if at_least(drop, 1, lows):
            return True
        if not at_least(drop, 0, lows):
            return False
    return earlier


# ---- the opening (5) --------------------------------------------------------------------------------------------------


def check_opening(table, steps, node, values):
    if steps > MAX_OPENING:
        raise Limit("an opening of too many steps")
    tape, place, state = {}, 0, 0
    for _ in range(steps):
        instruction = table.get((state, tape.get(place, "0")))
        require(instruction, "the opening meets an undefined pair")
        tape[place], side, state = instruction
        place += 1 if side else -1
    require(state == node.start.state, "the opening ends in another state")
    cut = place if node.start.facing else place + 1  # the first cell of the right half
    low, high = min(tape, default=0), max(tape, default=0)
    meter = Meter()
    for half, cells in zip(node.start.filled(values).halves, (range(cut - 1, low - 1, -1), range(cut, high + 1))):
        meter.spend(sum(len(word) * count[0] for word, count in half))
        written = "".join(word * count[0] for word, count in reversed(half))
        ran = "".join(tape.get(x, "0") for x in cells)
        require(ran.rstrip("0") == written.rstrip("0"), "the opening ends at another tape")


# ---- the whole line (5) -----------------------------------------------------------------------------------------------


def check(line):
    """Return when the line, as bytes without its newline, is a certificate; raise Refuse or Limit when not. All text is
    read, and all statements are checked, before any proof."""
    require(all(b == 9 or 32 <= b <= 126 for b in line), "a byte is not a tab or printable ASCII")
    fields = line.decode("ascii").split("\t")
    require(len(fields) == 6 and fields[1] == "NONHALT_LEMMAS", "not a NONHALT_LEMMAS line of 6 fields")
    table, symbols = read_machine(fields[0])
    steps = read_plain(fields[2])
    values = read_list(fields[3], ",", read_plain)
    lemmas = read_list(fields[4], "&", lambda text: read_lemma(text, symbols))
    node = read_node(fields[5], symbols)
    values = [number(value) for value in values]
    require_arguments(values, node.lows, [None] * VARIABLES)

    parts = [(f"lemma {i}", Proof(table, lemmas, lemma, i).check) for i, lemma in enumerate(lemmas)]
    parts.append(("node", Proof(table, lemmas, node, None).check))
    parts.append(("opening", lambda: check_opening(table, steps, node, values)))
    beyond = None
    for name, part in parts:  # a fault in a later part wins over a limit in an earlier one
        try:
            part()
        except Refuse as why:
            raise Refuse(f"{name}: {why}") from None
        except Limit as why:
            beyond = beyond or Limit(f"{name}: {why}")
    if beyond:
        raise beyond


def answer(line):
    try:
        check(line)
    except (Refuse, Limit) as why:
        return f"{why.word}\t{why}"
    return "ACCEPT"


def main():
    for line in sys.stdin.buffer:  # cut at \n only
        print(answer(line.removesuffix(b"\n")), flush=True)


if __name__ == "__main__":
    main()
