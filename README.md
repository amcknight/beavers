# beavers

Busy Beaver results by Andrew McKnight.

| folder | result | status |
|---|---|---|
| [bb13](bb13/) | The Baker's Dozen, a 13-state, 2-symbol machine that halts after four f<sub>ω+2</sub>-sized rounds | proved in Coq, superseded a day later by [M13b](https://github.com/jeff87654/busy-beaver/tree/main/BB13) |
| [bbi8](bbi8/) | Two of Nick Drozd's BBi(8) holdouts never halt, a counter that makes trailing zeros too slowly to reach a power of 2 | proved in Coq |
| [bbi](bbi/) | Nick Drozd's BBi(9) project, extended to BBi(1) to BBi(9) and sorted cell by cell, with every open cell's holdouts posted | work in progress, updated as cells are checked |
| [bb2x6](bb2x6/) | 1,829 machines of Andrew Ducharme's BB(2,6) holdout list of 389,503 never halt, by finite automata reduction, with the search and its settings | certificates pass the BBi(9) checker, not reviewed by anyone else |
| [lemmas](lemmas/) | `NONHALT_LEMMAS`, a certificate kind for proofs by induction that a machine never halts, with three checkers | one checker proved in Rocq with no axiom: what it accepts never halts. Not read by anyone else |

Background on the Busy Beaver problem and the current [Champions](https://wiki.bbchallenge.org/wiki/Champions).
