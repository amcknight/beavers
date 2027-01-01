# NONHALT_LEMMAS: a certificate that a machine never halts, with a checker proved in Rocq

A line of this kind is a proof, written out move by move, that a Turing machine never halts from the blank tape:

    machine <TAB> NONHALT_LEMMAS <TAB> S <TAB> start <TAB> lemmas <TAB> node

- A **lemma** says: from this stretch of tape, whatever lies beyond its edges, the machine reaches that stretch of
  tape, for every value of the lemma's variables. Its proof may use other lemmas, and itself at a smaller rank:
  that is induction.
- The **node** is a family of whole tapes with a proof that each member reaches another member.
- After S steps from the blank tape the machine stands on a member, so it passes through members for ever.

A checker searches nothing: every move, argument and case split is in the line. The smallest line:

    1RA---   NONHALT_LEMMAS   0   0   -   0/(1:0+1x0|A>|-)/s1;.1+1x0.

Counters, bouncers with nested or tied sweeps and similar "inductive" proofs can be written in it. Unofficial: the
kind is ours, and **nobody outside has read the page or the proof**. The kind was named `NONHALT_FRAMED` until
2027-01-01.

| file | what |
|---|---|
| [`KIND.md`](KIND.md) | the page. Sections 1 to 6 are the definition and are meant to be enough to write a checker from; 7 has worked lines; 9 says why an accepted line is true |
| [`HOUSE_RULES.md`](HOUSE_RULES.md) | what the page calls `../README.md` sections 2 to 4: the machine text, how a checker is spoken to, limits |
| `simple.py` | the simple checker, in the page's order. Python, standard library only |
| `second/` | a second checker in Rust, standard library only, written from the page alone by a session that saw no other checker (`TASK.md`, `QUESTIONS.md`) |
| `rocq/` | a third checker, written in Rocq (Coq) and proved: what it accepts never halts |
| `lines.tsv` | 233 test lines, the expected answer first: 62 accepted, 171 refused, most of those wrong in one rule only |

The page and a few comments name folders of the private repository this was written in (`../../experiments/...`,
`deciders/...`); those are not here.

## Running a checker

Each reads lines on standard input and prints one answer a line: `ACCEPT`, `REFUSE` and why, or `LIMIT` and why
(this program will not decide the line; it says nothing about the certificate).

    cut -f2- lines.tsv | python3 simple.py
    cd second && cargo build --release && cut -f2- ../lines.tsv | ./target/release/second
    rocq/build.sh && cut -f2- lines.tsv | rocq/checked

`rocq/build.sh` needs `coqc` (8.18 or later; checked with 8.18.0 and 8.20.1) and `ocamlfind`; on Ubuntu,
`apt install coq ocaml-findlib`. It checks every proof with every warning an error; the files that end in a theorem
each print "Closed under the global context".

## What is proved

`rocq/Lemmas.v` ends in

    Theorem accepted line : check line = Accept -> exists m rest, line = show m ++ tab :: rest /\ never_halts m.

When the checker accepts a line, the line begins with the text of a machine, and that machine never halts. Rocq
reports that the theorem is "Closed under the global context": it rests on no axiom. `Machine.v` has
what the statement means: the machine, a step, the run from the blank tape, `never_halts`, and the machine text.
Reading an undefined pair is the halt.

| file | proves |
|---|---|
| `Machine.v` | nothing: the definitions the theorem is stated in |
| `Frame.v` | one step, a turn, the same cells written another way, and the frame rule: a claim about a stretch of tape holds inside any longer tape |
| `Blocks.v`, `Halves.v` | counts with variables, tapes of counted blocks, and that two halves the test calls equal are the same cells at every value of the variables (page 3) |
| `Moves.v` | each move the page allows is a true claim at every value of the variables (4.1 to 4.4) |
| `Rank.v` | ranks have no endless descent (4.5, 9) |
| `Proofs.v` | a checked proof is a true claim; every lemma is true; a node that checks is passed through for ever (4.5 to 5.2, 9) |
| `Blank.v`, `Opening.v` | the opening: after S steps the machine stands on the node's member at `start`; and the kind's theorem for a certificate already read |
| `LemmasText.v` | nothing: it reads the text into a certificate |
| `Lemmas.v` | `accepted`, above |
| `Counter.v` | the page's example 7.3 written out by hand: that machine never halts |

## What is not proved

- **That the Rocq checker accepts every line the page accepts.** The theorem is about what it accepts. That it
  refuses nothing it should accept is tested, not proved (below).
- **That `Machine.v` says what you mean by a Turing machine.** It is short so that it can be read. In the private
  repository two more files prove it equal to busycoq's definition and to Coq-BB5's; they are not copied here.
- **The way to a program.** Rocq's translation to OCaml, `main.ml` and the OCaml compiler are trusted.
- **The other two checkers.** `simple.py` and `second.rs` are held to the proved one by tests only.
- **No person has read** the page, the statement or the proof.

## How the three checkers were compared

- `simple.py` and the Rocq program: 165,797 lines (3,286 real ones, 151,476 damaged copies of them, 11,035 on
  machines one instruction away that halt), the same answer on every one, no halter accepted. This was run before
  the Rocq program learned to say `LIMIT`; since then the 3,286 real lines and a fixed sample of the rest.
- `simple.py` and `second.rs`: 62,714 lines (233 test lines, 6,295 real, 43,977 damaged, 12,442 on late
  halters), no line with different answers.
- Ground truth: the finder offered no line on the 145,632 halters of 2x3 and 3x2 nor on 3,307 late halters.

## Limits of the proved checker

Where it writes cells out it counts in ones, so: a move of at most 100,000 single steps; a lower bound or a start
value at most 100,000; an opening of at most 1,000,000,000 steps; at most 100,000 cells written out for one count
or for the node at the opening. Numbers that stay inside their counts have no limit (a line with 10^24 in a count
is accepted). Beyond a limit it answers `LIMIT`, never `ACCEPT`, and a line that is wrong anyway is still
`REFUSE`. The other two checkers go further; their limits are in their sources. On `lines.tsv` the proved checker gives the expected answer on 232 lines and `LIMIT` on one that the others refuse.
