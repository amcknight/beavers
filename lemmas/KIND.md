# NONHALT_LEMMAS

    machine <TAB> NONHALT_LEMMAS <TAB> S <TAB> start <TAB> lemmas <TAB> node

**An accepted line means:** the machine never halts, started in state `A` on a tape of 0s.

The line has a list of **lemmas** and one **node**. A lemma says: from this stretch of tape, whatever lies beyond its
edges, the machine reaches that stretch of tape, for every value of the lemma's variables. Its proof is a list of moves
and may use lemmas, itself too, at a smaller rank: that is induction. The node is a family X(x0, x1, ...) of whole
tapes with a proof that each member reaches another member. After S steps from the blank tape the machine stands on a
member. So it passes through members for ever.

The checker searches nothing. Every move, argument and case split is written in the line.

The kind was named `NONHALT_FRAMED` until 2027-01-01; nothing else of a line changed.

**No person has read this page.** Sections 1 to 6 are the definition and are meant to be enough to write a checker from.
Section 7 has complete lines, section 9 says why accepting a line is sound.

## 1. The line

- A line is bytes, each a tab (9) or a printable ASCII character (32 to 126); any other byte refuses the line. It is cut
  at every tab into exactly 6 **fields**. Nothing is trimmed: a space is a character of its field, and no field may hold
  one. The caller has taken off the `\n` that ends the line.
- **Whatever is not allowed here is refused**, wherever it stands, also in a lemma that nothing uses.

| token | form |
|---|---|
| NUM | `0`, or a digit `1` to `9` followed by digits `0` to `9` |
| POS | a NUM other than `0` |
| VAR | `x0` to `x9` |
| COUNT | `0` or POS or `-`POS (so never `-0`), then zero or more terms, each `+` or `-`, a POS, a VAR. The VARs strictly increase. A coefficient is always written: `5`, `-1+1x0`, `-2+2x0-1x3`, `0+1x1` |
| WORD | one or more digits `0` to `9`, each a symbol the machine has (its value is below k, below). Always in tape order, left to right |
| HALF | `-` (no blocks), or **blocks** `WORD:COUNT` joined by `,`, in tape order |
| CONF | LEFT-END HALF `\|` HEAD `\|` HALF RIGHT-END, nothing between them. LEFT-END is `[` or `(`; RIGHT-END is `]` or `)`. HEAD is `Q>` or `<Q`, Q a letter `A` to `Z` |
| LOWERS | `-` (no variables), or at most ten NUMs joined by `,`: the lower bounds of x0, x1, ... in order |
| ARGS | `-` (no values), or COUNTs joined by `,`: values for x0, x1, ... in order. `-` alone is always the empty list; `-1` is a COUNT |
| RANK | one to four COUNTs joined by `,` |
| LEMMA | LOWERS `/` RANK `/` CONF `/` CONF `/` PROOF (the PROOF ends with `.`, 4.6) |
| lemmas | `-`, or LEMMAs joined by `&`, numbered from 0 |
| node | LOWERS `/` CONF `/` PROOF (the PROOF ends with `.`ARGS`.`) |
| S | NUM |
| start | `-`, or NUMs joined by `,`: a value for each variable of the node, in order |

Numbers have no upper limit.

A PROOF is a string of moves followed by one ending. Nothing stands between or after them.

| | form | section |
|---|---|---|
| step | `s` POS `;` | 4.1 |
| sweep | `w;` | 4.2 |
| turn | `f;` | 4.3 |
| rewrite | `=` HALF `\|` HALF `;` | 4.4 |
| lemma use | `u` NUM `:` ARGS `@` HALF `\|` HALF `;` | 4.5 |
| ending: done | `.` in a lemma; `.` ARGS `.` in the node (`.-.` when the node has no variables) | 4.6 |
| ending: split | `?` VAR `{` PROOF `}{` PROOF `}` | 4.7 |

**Machine text.** As for every kind here (`../README.md` section 2). Rows joined by `_`; row q is state q, state 0 is `A`,
state 1 `B`. The first row has 3k characters for a whole number k of at least 1, and every row has exactly 3k.
Characters 3x + 1 to 3x + 3 of a row are the cell of symbol x. A cell is `---`, and then the pair (state, symbol) is
**undefined**, or a digit `0` to `9` below k to write, `L` or `R`, and a letter `A` to `Z`, the next state. A letter, here and
in a HEAD, may name a state that has no row; every pair of such a state is undefined. There may be more than 26 rows, and k may be
1 or above 10. The machine halts when it reads an undefined pair.

## 2. Contexts, and "is entailed"

A **context** is a set of variables, each with a lower bound, a natural number. Its **points** give each variable a whole
number at or above its bound. LOWERS with n numbers is the context of x0 to x(n-1).

A COUNT in a context may use only the context's variables; any other refuses the line. Counts are added, subtracted and
multiplied by whole numbers in the usual way; a variable whose coefficient becomes 0 is gone. A count is **constant** when it
has no variable; "is the constant c" means that and the value c. **Putting** counts for variables replaces all of
them at once.

**"e >= c is entailed"** means: no coefficient of e is negative, and e with every variable at its lower bound is at
least c. This is the same as "e >= c at every point".

## 3. Configurations

### 3.1 What a CONF stands for

At a point where all its counts are at least 0, a CONF stands for these machine configurations. Its left string is
the left half's words, each written as often as its count says, in tape order; its right string likewise. The tape is

    (cells beyond the left end)  left string  right string  (cells beyond the right end)

For `Q>` the state is Q and the head is on the first cell after the left string. For `<Q` the state is Q and the head is
on the last cell before the right string. So the head may stand on a cell beyond an end, when the string it faces is
empty. The end `(` or `)` is **blank**: every cell beyond it is `0`. The end `[` or `]` is a **frame edge**: the cells beyond
it are any cells at all. Moving a whole tape by some cells changes nothing.

For `Q>` the direction is right, the **front** half is the right one and the half **behind** is the left one. For `<Q` the
direction is left, the front half is the left one, the half behind the right one. The **first** block of a half is the
one nearest the head: the left half's last written, the right half's first written. Likewise the first letter of a word
is the one nearest the head.

### 3.2 Counts that must be at least 0

Every count of every CONF, of both halves of a rewrite and of both remainders of a lemma use must be entailed >= 0 in the
context where it stands. For the CONFs of a lemma or node that is the context of its LOWERS. (Then every count that
ever arises in a proof is entailed >= 0, so none has a negative coefficient.)

### 3.3 Equal halves

Two halves with the same kind of end are **equal** in a context when at every point they stand for the same cells: at a frame
edge the same string; at a blank end the same string when each is followed by endless `0`s.

This is decided exactly, whatever the values of the variables, by the following. A checker may do it in another way, as
long as the answer is the same; the answer does not depend on the lower bounds.

**Items.** Write a half from the head outward (for the left half: blocks in reverse order, each word reversed) as a list of
items. A block with the constant count n becomes n copies of its word, each cell a **letter** item. A block (w, e) with e
not constant becomes one **power** item (u, k*e), where u is the shortest word with w = u repeated k times.

**Settle** a list: while one of these can be done, do it (the answer does not depend on the order).

- **rotate**: a letter c stands just before a power (u, e) and c is the last letter of u, u = u'c: the two become the power
  (cu', e) and then the letter c.
- **merge**: two powers (u, d) and (u, e) of the same word stand next to each other: they become (u, d + e).

Then, if the end is blank: while the last item is the letter `0` or a power of the word `0`, remove it.

**Compare** two halves: settle both lists, and repeat:

1. Both lists are empty: **equal**. Only one is empty: not equal.
2. Both begin with a letter: if they are the same letter take it off both, else not equal.
3. Both begin with a power, (u, d) and (v, e), with u = v and d - e a constant c: take both off. If c > 0 put c copies of u,
   as letters, at the front of the list that had d; if c < 0 put -c copies at the front of the other. Settle that list
   again (with the blank rule).
4. Anything else: not equal.

Examples, all right halves, so written from the head outward:

| one half | the other | end | |
|---|---|---|---|
| `1:0+1x0,1:1` | `1:1+1x0` | any | equal |
| `11:0+1x0` | `1:0+2x0` | any | equal |
| `10:0+1x0,1:1` | `1:1,01:0+1x0` | any | equal |
| `1:74+1x0,1:1,2:1,12:72+1x0` | `1:74+1x0,12:73+1x0` | any | equal, see below |
| `10:1+1x0` | `10:0+1x0,1:1` | `)` | equal: the last `0` is one of the blanks |
| `10:1+1x0` | `10:0+1x0,1:1` | `]` | not equal |
| `1:0+1x0` | `1:0+1x1` | any | not equal |
| `1:0+1x0,2:1` | `1:5,2:1` | any | not equal, though the same at x0 = 5 |

The fourth, with x for x0: the first half is the items `(1, 74+x) 1 2 (12, 72+x)`. Rotating at `2` gives `(1, 74+x) 1 (21, 72+x) 2`, rotating at `1` gives `(1, 74+x) (12, 72+x) 1 2`.
The second is `(1, 74+x) (12, 73+x)`. The first items are the same and go. Then (12, 72+x) stands against (12, 73+x): both go, and
one copy of `12` is put on the second list. Now both are `1 2`.

## 4. Proofs

Checking a proof keeps a context, a current configuration C (a state, a direction, two halves as lists of blocks, two
ends), the goal, the rank, and a mark **moved**. At the start:

| | a lemma's proof | the node's proof |
|---|---|---|
| context | the lemma's LOWERS | the node's LOWERS |
| C | the lemma's first CONF | the node's CONF |
| goal | the lemma's second CONF | none: 4.6 makes it from the ending's ARGS |
| rank | the lemma's RANK | none |
| moved | no | no |

Blocks stay as written or as the moves below make them. Nothing is regrouped, merged or reordered by itself; that matters
only for which word a sweep crosses.

**Taking a cell from a half.** Remove first blocks while their count is the constant 0. If no block is left: at a blank end
the cell is `0` and the half stays empty; at a frame edge the line is refused. Otherwise let (u, e) be the first block.
e >= 1 must be entailed. The cell is the first letter of u. The block is replaced by the rest of u with count 1 (nothing if u has one
letter) and behind that, further from the head, (u, e - 1).

### 4.1 `sK`: K single steps

Each: take a cell c from the front half. The pair of the state and c must be defined, (w, move, Q'). Put the block (w, 1)
first in the half on the side **opposite** to the move, so that the head has moved past it. The state becomes Q', the
direction becomes the direction of the move. Moved becomes yes.

### 4.2 `w`: a sweep

Remove first blocks of the front half while their count is the constant 0. A block (u, e) must be left. Run the machine
on the cells of u alone, starting on its first letter in the current state, until a step takes the head off them. Every step must
meet a defined pair; that last step must be step 10,000 or before (the first is step 1), must leave on the far side, that
is, in the current direction, and must lead to the state the run began in. Let v be the cells as they are then. Remove
(u, e) and put (v, e) first in the half behind, v and u both in tape order. State, direction and **moved** are kept: e may
be 0 at some points. Moved is kept also when e >= 1 is entailed; write that crossing with single steps where it must
count. The run on u must succeed whatever e is.

### 4.3 `f`: a turn

Take a cell c from the front half, turn the direction round, and put (c, 1) first in the half that is now in front. It is
the same configuration written the other way. Moved is kept.

### 4.4 `=L|R`: a rewrite

L must be equal to C's left half and R to its right half (3.3, with C's ends, in the current context). They become C's halves, as
written. State, direction, ends and moved are kept.

### 4.5 `uJ:ARGS@L|R`: a lemma use

J must be the number of a lemma of the line: any one, also a later one or the lemma being proved. Let it have LOWERS b,
RANK r, and CONFs P and Q.

- **Arguments.** ARGS has exactly one COUNT a_i for each variable x_i of J, and each a_i >= b_i is entailed in the current
  context. Write P(a), Q(a), r(a) for P, Q, r with every x_i replaced by a_i, all at once. (The a_i are in the
  variables of the current context, which have nothing to do with J's variables of the same names.)
- **Place.** C has P's state and direction.
- **Ends.** On each side where P's end is blank, C's end is blank and the **remainder** (L on the left, R on the right) is
  `-`. Where P's end is a frame edge, C's end may be either.
- **Fit.** C's left half equals L followed by P(a)'s left half, in tape order; C's right half equals P(a)'s right half
  followed by R (3.3, with C's ends).
- **Descent**, only in a lemma's proof. Let m be the current rank and I the number of the lemma being proved. Fill the shorter of m
  and r(a) with zeros at its end. Go through the parts in order: if m_k - r_k(a) >= 1 is entailed, the descent holds; else
  if m_k - r_k(a) >= 0 is entailed, go on to the next part; else the line is refused. After the last part it
  holds only if J < I. In the node's proof there is no such condition.

Then C gets Q's state and direction, the left half L followed by Q(a)'s, the right half Q(a)'s followed by R, and keeps
its own ends. Moved becomes yes.

### 4.6 Done

Moved must be yes. C must be **the goal**: the same state, direction and ends, and equal halves (3.3).

In the node, ARGS must have exactly one COUNT a_i for each of the node's variables, each entailed in the current context to be
at least the bound **written in the node's LOWERS** (not a bound that a split has raised). The goal is then the node's CONF, as written, with every
x_i replaced by a_i, all at once.

### 4.7 `?xI{first}{second}`: a split

xI must be in the context; let b be its current bound.

- `first` is checked with xI replaced by the constant b in C, in the goal and in the rank, and with xI taken out of the
  context, so that nothing in `first` may name xI. In the node's proof there is no goal and no rank to replace anything in:
  only C changes, and the CONF that 4.6 fills in stays as written.
- `second` is checked with the bound of xI raised to b + 1 and all else unchanged.

Moved is passed on to both.

## 5. The whole certificate

1. **Statements.** Every part of a lemma's RANK is entailed >= 0 in its LOWERS (and uses only its variables). A lemma's two CONFs
   have the same left end and the same right end. The node's CONF has both ends blank. 3.2 holds for every CONF.
2. **Proofs.** The proof of every lemma, used or not, and the proof of the node check.
3. **Opening.** start has exactly one value for each variable of the node, each at least its bound. The machine is run S plain
   steps from state `A` on a tape of 0s, and each must meet a defined pair (the next one need not). The configuration
   reached is the node's CONF at start: the same state; and with the tape cut where the CONF has its head (before the
   head's cell for `Q>`, after it for `<Q`), the cells on each side, read from the cut outward without the `0`s at their far
   end, are those of the CONF's half, read the same way. The head may stand on a cell that the run never visited: such
   a cell is `0`.

The verdict does not depend on the order. But a lemma use relies on the statement of a lemma that may stand later in the
line, so a checker reads all text and checks all statements before any proof.

## 6. The verdict and the limits

ACCEPT when everything in sections 1 to 5 holds, REFUSE when something does not.

**The kind's limits**, beyond which a line is refused: ten variables, four rank parts, 10,000 steps for a sweep's word.
Nothing else is limited: not S, the size of a number, the number of lemmas, moves or cells, nor how deep splits stand in splits.

**A checker's limits.** A checker may answer LIMIT when a number or the amount of work is beyond what it is built for
(`../README.md` section 3), and says where its limits are. **A fault wins over a limit**: a checker that has found something that does not hold
answers REFUSE, also when it met a part beyond its limits before, and after such a part it goes on to the other parts
it can still check (the other proofs, the opening). It answers LIMIT only when it found no fault in what it could check. So on
a line with both, two checkers may answer REFUSE and LIMIT, but never REFUSE and ACCEPT.

## 7. Worked examples

Each of these lines is in `lines.tsv` and accepted. Fields are shown on lines of their own; in a line they are joined by tabs. A trace
gives C after each move.

**7.1 No lemma, no block ahead.** `1RA---` walks right for ever.

    1RA---   NONHALT_LEMMAS   0   0   -   0/(1:0+1x0|A>|-)/s1;.1+1x0.

The node is X(x) = 1^x with the head on the blank after it, x >= 0. One step takes `0` from the empty right half, whose
end is blank, and gives `(1:0+1x0,1:1|A>|-)`. That equals X(1 + x). S = 0: the blank tape is X(0).

**7.2 Sweeps.** `1RB1LA_1LA1RB` runs to and fro on a growing block of 1s.

    1RB1LA_1LA1RB   NONHALT_LEMMAS   0   0   -   0/(-|<A|1:0+1x0)/s1;w;s1;w;w;.2+1x0.

             (-|<A|1:0+1x0)             the head is on the blank left of the 1s
    s1       (1:1|B>|1:0+1x0)
    w        (1:1,1:0+1x0|B>|-)         B crosses a 1 to the right in one step and stays B; no step if x0 = 0
    s1       (1:1,1:0+1x0|<A|1:1)
    w        (1:1|<A|1:0+1x0,1:1)       one block a sweep: nothing is merged
    w        (-|<A|1:1,1:0+1x0,1:1)
    done     X(2 + x0): the right half equals 1:2+1x0

**7.3 A counter: two lemmas that use each other.** In full, tabs shown as spaces and one field a line:

    1RB0RB---0LA_2LA---1RC---_3RB3RC1LC1LC
    NONHALT_LEMMAS
    5
    0
    0,0/2+2x0+2x1,1+2x1/[1:1,3:0+2x0|C>|0:0+2x1,2:1]/[3:2+2x0+2x1|C>|-]/?x1{s1;=1:1,3:0+2x0|1:1;w;s1;=3:1|1:1+2x0;w;.}{u1:0+1x0,0+1x1@-|2:1;u0:0+1x0+1x1,0@-|-;.}&0,1/1+2x0+2x1,0+2x1/[1:1,3:0+2x0|C>|0:0+2x1]/[1:1,3:0+2x0+2x1|C>|-]/s2;=1:1,3:1+2x0|2:1,0:-2+2x1;w;s4;u0:0,0+1x0@1:1|0:-2+2x1;?x1{.}{u1:1+1x0,-1+1x1@-|-;.}
    0/(1:1,3:1+2x0|B>|-)/s1;=1:1,3:1+2x0|2:1;w;s4;u0:0,0+1x0@1:1|-;s1;.1+1x0.

Write a for x0 and b for x1. The lemmas say, whatever lies to the left and to the right:

    lemma 0, H(a, b), a, b >= 0:   1 3^2a C> 0^2b 2   reaches   3^(2a+2b+2) C>      rank (2+2a+2b, 1+2b)
    lemma 1, G(a, b), b >= 1:      1 3^2a C> 0^2b     reaches   1 3^(2a+2b) C>      rank (1+2a+2b, 2b)

The proof of G. The rank to stay below is (1+2a+2b, 2b).

                                  [1:1,3:0+2x0|C>|0:0+2x1]
    s2                            [1:1,3:0+2x0,3:1|<A|2:1,0:-2+2x1]     2b >= 1 and 2b - 1 >= 1 are entailed: b >= 1
    =1:1,3:1+2x0|2:1,0:-2+2x1     [1:1,3:1+2x0|<A|2:1,0:-2+2x1]         two blocks of 3s written as one, for the sweep
    w                             [1:1|<A|0:1+2x0,2:1,0:-2+2x1]         A turns a 3 into 0 and goes on left
    s4                            [1:0,0:0,1:1,1:1|C>|2:0,0:0+2x0,2:1,0:-2+2x1]
    u0:0,0+1x0@1:1|0:-2+2x1       [1:1,3:2+2x0|C>|0:-2+2x1]             H(0, a) on part of the tape, with 1 left over on the
                                                                        left and 0^(2b-2) on the right
    ?x1{ b = 1:   .               [1:1,3:2+2x0|C>|0:0]                  the goal at b = 1: its right half is empty too
    }{   b >= 2:  u1:1+1x0,-1+1x1 [1:1,3:0+2x0+2x1|C>|-]                G(a+1, b-1), then done

(The lists with a block of the constant count 0 are as 4 makes them: such blocks stay until a move takes from them.)
In the use of H, 1 3^0 C> 0^2a 2 is fitted to the tape: C's left half `1:0,0:0,1:1,1:1` equals the remainder `1:1`
followed by `1:1,3:0`. **Descent**: r(0, a) = (2+2a, 1+2a), and (1+2a+2b) - (2+2a) = 2b - 1 >= 1 since b >= 1. For the use of G at
(a+1, b-1) the first parts are both 1+2a+2b, difference 0, and the second parts differ by 2. In the proof of H, for b >= 1, G(a, b) has
the first part 1 less; then H(a+b, 0) has the same first part, and 1 in place of 1+2b.

The node is 1 3^(2x+1) B>, on a blank tape, and reaches itself at x + 1. The use of H there needs no descent. Its right end is a frame edge
and the tape's end is blank, which is allowed.

**7.4 A rule used k times**, as a lemma about whole tapes that uses itself once:

    1RB------1LB_2LC1RB---0LC_1LA3RC3RC1LC
    NONHALT_LEMMAS
    405519
    0
    1,0,1,1/1,0+1x0/(1:0+1x0+1x1,3:0+1x0+1x2|<A|1:0+1x3)/(1:0+1x1,3:0+1x2|<A|1:0+2x0+1x3)/s2;w;s1;w;s1;?x0{.}{u0:-1+1x0,0+1x1,0+1x2,2+1x3@-|-;.}
    0/(1:73+1x0,3:148+2x0|C>|-)/s3;w;s1;w;s1;u0:72+1x0,0,75+1x0,3@-|-;s2;w;s2;=1:1|1:74+1x0,0:1,1:148+2x0;w;s3;w;.1+1x0.

One round `s2;w;s1;w;s1` takes a 1 and a 3 on the left and gives two 1s on the right. x0 is the number of rounds left: at x0 = 1 the proof is
done, else it uses itself at x0 - 1, where the rank (1, x0) is smaller in its second part.

**7.5 The same lines, refused.** 7.1 with `f;f;.0+1x0.` in place of its proof: no step was made. 7.2 with node bound 1 and start 0: a start below the
bound. 7.3 with rank `2+2x0+2x1` alone for lemma 0: H(a+b, 0) has the same rank and 0 < 0 is false. 7.3 without the split in lemma 0:
its first step may take a cell from an empty block. `lines.tsv` has at least one line for every reason.

## 8. How to say it (not part of the definition)

- **A rule used k times**: 7.4. Blocks that fall by D a round are written D k + z.
- **A chain of rounds** from a first to a last: the same, with the rounds left as a variable. Rounds inside rounds: a
  lemma that uses a lemma of a smaller first rank part.
- **Residue classes**: a lemma for even and one for odd, each using the other.
- **Several nodes** that lead to each other in a cycle: one node, whose proof makes the moves of the whole cycle. Members before the
  cycle go into the opening, as a larger S.
- **A target seen from the other side of the boundary**: a turn before `done`.
- **A step that must certainly happen**, where the first thing is a block (u, e) to cross and e >= 1: `sK` with K the steps of one crossing, then `w`.
- **Two counts compared**, such as n0 >= 0, t0 >= 0 and 61 + n0 - t0 >= 0 at once, cannot be said by lower bounds. State the lemma
  for more values, or in pieces.

`../../experiments/bbi/bbi9/runs/2026-12-22_one_language/` has a translator from `NONHALT_REPLAY` that does all of these.

## 9. Why an accepted line is true

**The claim of a lemma** at a point p of its LOWERS: for all contents beyond its frame edges, the machine started in P(p)
reaches, after at least one step and with no halt, Q(p) with the same contents beyond the same edges, which are at the same places.

- **Entailed (2).** e is linear. With no negative coefficient it is least at the lower bounds. With a negative one it falls below
  every number as that variable grows. So "entailed" is the same as "true at every point".
- **Counts stay at least 0 (3.2).** Written ones are checked. Taking a cell leaves e - 1 where e >= 1 is entailed. A split puts a
  constant that is a point's value, or takes points away. P(a), Q(a), and the node at its ARGS: each a_i is entailed to be at least J's bound, so
  a is a point of J's LOWERS at every point of the context, and there J's counts are at least 0. So C always stands for real tapes.
- **Equal halves: what is called equal is equal (3.3).** Rotate: (u'c)^e with c before it is c(u'c)^e = (cu')^e c. Merge: u^d u^e = u^(d+e).
  k copies: (u^k)^e = u^(ke). All hold for d, e >= 0, 0 included. The blank rule removes blanks that stand next to endless blanks. Taking the
  same letter off both changes nothing in whether they are equal. For powers with d = e + c, c >= 0: u^d A = u^e u^c A, and this is u^e B exactly when u^c A = B, also when A and B run on into endless
  blanks. So every round replaces the question by one with the same answer at every point.
- **It ends.** Rotate moves a power one place nearer the head, merge makes one power fewer. A comparison round takes an item off
  each list and puts back letters only, so the powers run out, and then the letters.
- **Equal halves: what is not called equal is not equal.** (Not needed for soundness. It is why two checkers may decide 3.3 in
  different ways.) No coefficient is negative, so at points where all variables are large every power is long, longer than any bound we need.
  Take such points. (a) One list empty, the other settled and not: the other is not empty (at a blank end, not blank: its
  last item has a letter other than `0`). (b) A letter list front against a power front: say Y = c_1..c_m (v, e) ... with m >= 1 letters and X = (u, d) ... . If Y has no
  power, its length (without blanks at the far end) is bounded and X's is not. Otherwise the long stretch v^e lies under
  u^d where both are long, so it has both periods; u and v are primitive (not a shorter word repeated), so by the theorem of Fine and Wilf they have the same length and v is u rotated. Then the
  period of X says that c_m is the last letter of v, and rotate could have been done. (c) Two powers: in the same way u = v as both begin at
  the head. How far does the period of u reach in X? The items after (u, d) are letters z and then a power (w, f) or the end. If the period ran through all of z and
  |u| + |w| cells into w^f, then w would be u rotated by |z|, and either z is empty and merge could be done, or its last
  letter is the last letter of w and rotate could. So the period ends a bounded and, for large values, constant number of cells after u^d. (If u is `0` at a blank end, some later
  item is not blank, or the blank rule would have removed them all.) The same in Y. If X and Y are the same cells the period ends at the same cell, so
  d - e is constant. So a refusal in 1 to 4 means different cells at some points with values as large as you like (not at all of them: `1:0+1x0` against `1:0+1x1` is refused and is equal wherever x0 = x1; the writer of `second` found the first wording false, 2026-12-23).
  One thing more follows: equal at all points with large values gives "equal", which was shown to hold at every point; so the lower
  bounds do not matter.
- **Steps and sweeps (4.1, 4.2).** A step is one step of the machine on every tape C stands for: the cell taken is the head's cell, or a
  blank beyond a blank end. A frame edge is never read past, so the step is the same whatever lies beyond. In a sweep the head crosses one copy of u, leaves it as v and
  enters the next in the same state, e times over, and none if e = 0: then the head was already on what follows the block and nothing happens. The run on u reads only u.
- **A turn (4.3)** names the same configuration in another way; the cell taken is the head's cell, which is there.
- **Framing (4.5).** A lemma's claim is about all contents beyond its frame edges. In a larger tape those contents are the
  remainder and what lies beyond C's own end: one choice of them. So the claim applies as it stands and gives back the same remainder
  and the same cells beyond, at the same places. This is why a remainder is copied and never examined, and why C's end may be blank where P's is a frame edge. A
  blank end is a claim about blank tape only, so there C's end must be blank and the remainder empty. The other way round is refused: a frame
  edge of C promises nothing about blanks.
- **No capture.** The arguments replace the lemma's variables all at once, and the lemma's own names never enter the proof.
- **Induction.** Order the pairs (lemma I, point p of its LOWERS) by the rank of I at p, part by part, filled with zeros to four
  parts, and then by I. The ranks are natural numbers there (5.1), and this order on five natural numbers has no infinite
  descent. Read at p, a proof follows one branch of each split: xI at its bound, or above it. So it is a finite list of moves.
  By 4.5 every lemma use in it is the claim at a strictly smaller pair, true by induction: each difference that is entailed holds at every point of
  the branch p is in, and the rank with b put for xI is the rank at p. Lemmas that use each other, or later ones, are nothing special. No base case is asked for: a branch that uses no lemma
  is one, and a lemma whose every branch uses a lemma at a smaller rank cannot exist with true ranks, as the descent would not end.
- **At least one step.** Moved is set only by a step or by a lemma, whose claim has at least one step.
- **Splits.** Each point of the context has xI at the bound or above it, so it is in one of the two proofs.
- **Never halts.** By the node's proof, for every point p of its LOWERS, X(p) reaches X(a(p)), a(p) again a point of its LOWERS, after at least one step
  and with no halt. That is why 4.6 asks for the written bound: the node is proved from there on. The opening reaches
  X(start). So the run has infinitely many steps.

Two remarks. The head may **stand** beyond a frame edge, facing an empty string, as the last configuration of a proof: that is how a
lemma says "the machine leaves to the right in state C". No move from there is possible without a remainder. And a lemma between two frame edges whose CONFs have different lengths makes a
false claim; nothing asks for equal lengths, because no move changes the length and so no proof of one can end.

What is refused though true: a lemma use whose rank is smaller at every point but not by the part-by-part test of 4.5 (a split may help), a proof whose only certain
step is a sweep, and of course a claim whose moves do not lead to it. Not one of them comes from 3.3.

What this argument is not: it is on paper, by Claude sessions.

## 10. Checkers

| name | how | limit |
|---|---|---|
| `simple` | `simple.py` (Python): this page in the order of its sections. Written 2026-12-22 with the page, by a session that had read the draft's three checkers | numbers of 10,000 digits (met while reading, so it ends the check: the one place where a fault further on is not seen); 50,000,000 opening steps; 1,000,000 steps, moves and written out cells in each proof (the most a real line has needed is 39,248), and as many cells of the node at start |

**The second checker** is `second/second.rs` (Rust), written on 2026-12-23 from sections 1 to 9 alone by a session that had seen nothing else. What was measured is in
`README.md` and `../../experiments/bbi/bbi9/runs/2026-12-23_framed_kind/`.

## 11. Test lines

`lines.tsv`; `README.md` says what is in it. `test_simple.py` holds it to at least one refused line for each reason that `simple.py` can give.

## 12. Open

- No person has read this page or the checkers.
- Step 4 (ground truth) was run on 2026-12-31 (`../../experiments/framed_step4_2026-12-31/`): the finder offers no line on the 145,632 halters of 2x3 and 3x2 nor on 3,307 late halters. It is
  weak about the checkers, since the finder tried a proof on 2 of the late ones only. A space with late halters where every fate is known (5x2) has not been run.
- **A line has many true writings**: another grouping of blocks, a larger rank, a higher bound. Only its text has one form.
- Lemmas that nothing uses are allowed. They are checked in full, so nothing in an accepted line is unchecked (in `NONHALT_REPLAY` a lemma is checked only
  where it is used, and there an unused one is refused).

## History

- 2026-12-22: `SPEC.md` and three checkers in `../../experiments/bbi/bbi9/runs/2026-12-22_counters/`: the draft. It had the same line. One of its
  checkers was written from the page alone and came with 13 questions (`independent/QUESTIONS.md` there).
- 2026-12-22, `../../experiments/bbi/bbi9/runs/2026-12-22_one_language/`: 4,366 of the 4,367 real lines of `NONHALT_REPLAY` were restated in this language and accepted.
- 2026-12-22, this page. The line format is that of the draft: no certificate had to be converted. What changed:
  - **Equal halves (3.3) is now exact.** The draft compared normal forms made by four rules, and missed some equalities: the halves of the
    fourth example in 3.3, and `10:1+1x0` against `10:0+1x0,1:1` at a blank end. One real line failed on it (number 4,231 of the nested ones, on
    `1RB1RA0LC2RC_2LC------1RA_1RA3LA2LC---`). `PROPOSAL.md` of the experiment kept the normal form and then cancelled equal beginnings, without
    claiming that this finds everything. It does: with cancelling, the argument of section 9 needs only two of the four rules (rotate and merge), so the two
    that take in whole copies are gone and the test is shorter than either. Because it is exact the page can say what "equal" *means*, and a second checker is free in how it decides it.
    Evidence: `equality.py` in the run folder, against the strings themselves.
  - "Entailed" was described as sufficient only, with x0 - x1 >= 0 as the example. It is exact.
  - **Settled as all three checkers of the draft read it**: a split changes neither the node's CONF nor its ARGS (4.7); the bound asked for at the
    node's end is the written one (4.6); a sweep never sets moved and must succeed on its word also when the count may be 0 (4.2);
    no variables is `-` and the node then ends `.-.` (1); the head stands beyond an end when the string it faces is empty, not only when there are no blocks (3.1).
  - **Chosen**: statements before proofs (5), a fault wins over a limit (6; the draft was silent, and `NONHALT_REPLAY` lets a checker answer either); no
    condition on the lengths of a lemma's two CONFs, with a remark why (9).
  - **Machine text** is that of every other kind here. The draft refused a letter that names a state with no row, more than 26 rows and more than 10 symbols.
  - Not taken from the proposal: a sweep over a block known to be not empty as a certain step (it saves a few characters and adds a rule), and
    bounds that tie variables together (it would make "entailed" a proof of its own).
  - The draft said that several nodes cannot be said here. They can: section 8.
