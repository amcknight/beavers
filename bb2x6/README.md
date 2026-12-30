# BB(2,6): 1,829 holdouts that never halt, by FAR

On 2026-11-17 Andrew Ducharme's BB(2,6) holdout list of 389,503 machines was run through the deciders of the
[BBi(9) project](../bbi9/). They decided 1,829 machines, all by finite automata reduction (FAR). Unofficial:
nobody else has reviewed this.

| file | what |
|---|---|
| `2x6_decided_1829_NONHALT_FAR_unofficial_2026-11-17.tsv` | one certificate a line: `text NONHALT_FAR side n table e` |
| `2x6_decided_1829_machines_only_unofficial_2026-11-17.txt` | the same machines in the list's text |
| `check.py` | checks a certificate file with `../bbi9/checker/bbi9check.py` |
| `far/` | the search, a Rust crate |

The two files differ in one text. The list has `1RB3RB---1RB1LB---_2LA4RB1LA---0LA---` and the certificate file
`1RB3RB---1RB1LB_2LA4RB1LA---0LA`, the same machine without the symbol it never writes.

## The method

Direct FAR, as in section 6 of the bbchallenge deciders paper (arXiv 2504.20563) and Justin Blanchard's decider
(UncombedCoconut/bbchallenge-deciders), for any number of symbols. A certificate is a side and a deterministic
automaton of n states that reads the tape on that side of the head. Checking one is not a search. The format and
the rules are under NONHALT_FAR in section 6 of [`../bbi9/CHECKING.md`](../bbi9/CHECKING.md).

## Settings

The program was the `bbi9` producer 0.8.0, command `decide`. It tried these on each machine, in this order:

| decider | settings | decided |
|---|---|---:|
| runs with cycler and translated-cycler checks | to 10^4, 10^5, 10^6 and 10^7 steps | 0 |
| n-gram CPS | n 1 to 5, at most 20,000 members | 0 |
| history n-gram CPS | (n, H) of (3, 6), (3, 12), (5, 12), at most 20,000 members | 0 |
| RWL | block length 1 to 6, T 2 to 3, at most 300 then 3,000 members, 100,000 runs | 0 |
| FAR | n 1 to 10, at most 1,000,000 search nodes a machine | 1,829 |

FAR tries n from 1 up, side L and then side R at each n, and the first table it finds is the certificate. The
limit is counted nodes, so a machine gets the same answer on any computer with any number of threads.

| n | machines |
|---:|---:|
| 3 | 572 |
| 4 | 1,143 |
| 5 | 114 |

1,578 certificates are on side L and 251 on side R.

## Check

    python check.py 2x6_decided_1829_NONHALT_FAR_unofficial_2026-11-17.tsv

prints `1829 accepted, 0 refused`. The checker shares no code with the search.

## Search again

    cd far
    cargo build --release
    ./target/release/far < ../2x6_decided_1829_machines_only_unofficial_2026-11-17.txt > again.tsv

`again.tsv` equals the certificate file byte for byte (2026-12-30, 5 minutes on 2 cores).
`far --max-n N --budget NODES --threads J` sets the search. A machine with no table gets `text UNKNOWN` after
about 2 seconds of one core (measured on 40 such machines), so the whole list is about 240 core-hours.

## What `far/` holds

About 1,070 lines of Rust.

- `src/far.rs` (`search`, `verify`), `machine.rs`, `shape.rs`, `limits.rs`: the producer's files at 0.8.0, with
  nothing rewritten. Removed, by deletion alone: what FAR does not use (the other deciders' limits and settings,
  the tree's corridor rule, a three-line wrapper around `search`) and the unit tests of `far.rs`, which need the
  producer's tree walk. Comments that pointed outside this folder were edited.
- `src/main.rs`, `src/lib.rs`, `tests/known.rs`: written on 2026-12-30 to run FAR alone on a list.
- Not here: the rest of the producer, with the four deciders tried before FAR. The 387,674 machines left open
  were not run again with this program.
