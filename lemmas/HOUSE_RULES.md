# The house rules the page refers to

`KIND.md` calls this `../README.md`, sections 2 to 4: the line, the protocol, limits. Copied from the project's page for all its certificate kinds.

## 2. The line

These rules are the same for every kind, so that a line means the same to every program.

- A line is bytes. Every byte is a tab (9) or a printable ASCII character (32 to 126). A line with any other
  byte is refused, whatever its kind.
- Cutting the line at every tab gives its **fields**. The first is the machine, the second the kind's name, the
  rest are the kind's own. The number of fields is fixed by the kind. Nothing is trimmed: a space is a character
  of its field.
- **Machine text** is bbchallenge's: rows joined by `_`, one row a state, three characters a symbol, `---` for
  an undefined pair, otherwise a digit to write, `L` or `R`, and a capital letter for the next state. A letter
  may name a state with no row; every pair of such a state is undefined. The full rules are M1 to M3 of
  `deciders/window/rwlww/SPEC.md`, section 1.1. A machine starts in state `A` on a tape of 0s.
- A **plain number** is `0`, or a digit `1` to `9` followed by digits `0` to `9`. No sign, no space, no leading
  0. Every whole number in a line is written this way unless the kind's page says the field has a sign.
- **Everything a checker needs is in the line.** A kind has no settings file and no table kept beside it. Where a
  method has a number that can be chosen (a block length, a depth, a count), the number is a field. Then a
  checker searches nothing: it replays what the line says. A kind whose checker has to search again is a
  **search kind**; its checker's own limits become part of what is accepted, which is why it is marked in the
  registry and should be given a certificate that lists what was found (see `nested/KIND.md`).
- A line has one way to be written. Two different lines are two different certificates.

`malformed.py` breaks these rules in some 200 ways, and `test_checkers.py` holds every registered checker of every kind
to refusing each.

## 3. The protocol

A checker is a program that reads lines on standard input and writes one answer line for each on standard
output, in the same order.

    ACCEPT
    REFUSE<TAB>reason
    LIMIT<TAB>reason

- `ACCEPT`: the line is a certificate of its kind. The kind's theorem holds for this machine.
- `REFUSE`: it is not. Either the line is not well formed or what it says does not check.
- `LIMIT`: this program will not decide this line, because a number in it or the work it needs is beyond what
  the program is built for. It says nothing about the certificate. Another checker of the kind may answer.

More rules:

- The answer depends on the line alone: not on the other lines, their order, the time, the machine it runs on
  or any file.
- A checker never stops on a bad line. Exit status 0 means every line was answered. Any other status, or a
  number of answer lines other than the number of lines, means none of the output may be used.
- Lines end at `\n` only. The caller sends no empty line (`check.py` answers those itself).
- A program may serve more than one kind. It refuses every line of a kind it does not serve.
- Running many lines at once is the caller's work: `check.py --jobs J` starts J copies. So a checker can be one
  plain loop.

`front.py` puts this protocol in front of a Python checker that has a `check_line(fields)` function, and
`halt/replay.py` in front of the Rust simulators. A new checker should speak it itself, as `halt/simple.py` does.

## 4. Limits

Two different things are called a limit.

- **A limit of the kind** is part of the line format, on the kind's page: `NONHALT_RWLWW` has b from 1 to 12. A
  line outside it is not a line of the kind, and every checker answers `REFUSE`.
- **A limit of a checker** is how far one program goes: `halt/simple.py` replays up to 10,000,000 steps. Beyond
  it the answer is `LIMIT`, and the registry says where the limit is.

So two checkers of a kind never contradict each other because one is smaller. They contradict only when one says
`ACCEPT` and the other `REFUSE`, and that is always a fault, in a program or in the page. `check.py` sends a
line that got `LIMIT` to the kind's next checker.

Trying checkers in turn costs time, and that is a sign that the line lacks something. The first run of the 260
halts of the BBi(9) file as plain `HALT` lines showed it: a halt after 10^18 steps can be replayed in seconds
with the right block size and in no reasonable time without it, and a checker that has to try sizes is
searching. So the block size became a field and the lines a kind of their own, `HALT_BLOCK` (section 2:
everything a checker needs is in the line). `HALT_BACK` (2026-12-27) is the same step again: its B is for a
simulator of another make, and a checker should not have to find out which.

A kind's own limits should be only those its proof or its format needs. Where a kind has limits that only bound
the work (b up to 12), they are kept as they were when its lines were written; a later kind may drop them.

