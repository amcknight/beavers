# BB(2,6): 1,829 holdouts that never halt, by FAR

On 2026-11-17 Andrew Ducharme's BB(2,6) holdout list of 389,503 machines was run through the deciders of the
[BBi(9) project](../bbi9/). 1,829 machines were decided, every one by finite automata reduction (FAR). This folder
holds those certificates, the search that found them, and the settings.

Unofficial: nothing here has been reviewed by anyone else.

## Files

| file | what |
|---|---|
| `2x6_decided_1829_NONHALT_FAR_unofficial_2026-11-17.tsv` | one certificate a line: `text NONHALT_FAR side n table e` |
| `2x6_decided_1829_machines_only_unofficial_2026-11-17.txt` | the same machines in the list's own text |
| `check.py` | checks a certificate file with the checker of `../bbi9/checker` |
| `far/` | the search, a Rust crate |

One machine has a different text in the two files. The list writes `1RB3RB---1RB1LB---_2LA4RB1LA---0LA---` and the
certificate file `1RB3RB---1RB1LB_2LA4RB1LA---0LA`, the same machine without the symbol it never reaches.

## What FAR is here

FAR in its direct form, as section 6 of the bbchallenge deciders paper (arXiv 2504.20563) and Justin Blanchard's
decider (UncombedCoconut/bbchallenge-deciders) state it, for any number of symbols. A certificate is a side and a
deterministic automaton of n states that reads the tape on that side of the head. The machine and the table fix
everything else, so checking one is not a search. The format and the rules are section 6 of
[`../bbi9/CHECKING.md`](../bbi9/CHECKING.md), under NONHALT_FAR.

## Settings of the run

| setting | value |
|---|---|
| program | `bbi9` producer 0.8.0, command `decide` on the list, 8.0 hours on one desktop |
| FAR | automata of 1 to 10 states, at most 1,000,000 search nodes a machine |
| FAR's order | n from 1 up, side L and then side R at each n, the first table found is the certificate |
| tried before FAR, on every machine | runs to 10^4, 10^5, 10^6 and 10^7 steps with cycler and translated-cycler checks |
| | n-gram CPS, n from 1 to 5, at most 20,000 members |
| | history n-gram CPS, (n, H) of (3, 6), (3, 12), (5, 12), at most 20,000 members |
| | RWL, block length 1 to 6, T 2 to 3, at most 300 and then 3,000 members, 100,000 runs |

The deciders before FAR decided none of the 389,503. The limit is counted nodes, never time, so a machine gets the
same answer on any computer with any number of threads.

What the run found:

| n | machines |
|---:|---:|
| 3 | 572 |
| 4 | 1,143 |
| 5 | 114 |

1,578 certificates are on side L and 251 on side R.

## Check the certificates

    python check.py 2x6_decided_1829_NONHALT_FAR_unofficial_2026-11-17.tsv

It prints `1829 accepted, 0 refused` in about a second. The checker shares no code with the search.

## Run the search again

    cd far
    cargo build --release
    ./target/release/far < ../2x6_decided_1829_machines_only_unofficial_2026-11-17.txt > again.tsv

`again.tsv` is then the certificate file, byte for byte (checked 2026-12-30, about 5 minutes on 2 cores).
`far --max-n N --budget NODES --threads J` changes the settings. A machine with no table in the budget gets
`text UNKNOWN`, and such a machine costs far more time than one with a table: the whole list is days of CPU.

## What is in `far/` and what is not

- `src/far.rs`, `machine.rs`, `shape.rs`, `limits.rs` and `settings.rs` are the producer's files as they were at
  version 0.8.0, unchanged. `far.rs` is the search (`search`) and its own verifier (`verify`).
- `src/main.rs`, `src/lib.rs` and `tests/known.rs` were written for this release, on 2026-12-30. `main.rs` runs
  FAR alone on a list.
- The rest of the producer is not here: its tree walk and the deciders tried before FAR. So this folder
  reproduces the FAR search, not the whole run. The 387,674 machines left open were not run again with this
  program.
- `far.rs` keeps its unit tests, which need producer modules that are not here, so `cargo test` runs only
  `tests/known.rs`.
