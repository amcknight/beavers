# Task: write a checker in Rust from the page alone

`PAGE.md` defines a certificate kind, `NONHALT_LEMMAS`, for proofs that a Turing machine never halts. Sections 1 to 6
are the whole definition; 7 has examples; 9 argues soundness. `HOUSE_RULES.md` is the part of the project's general
page that PAGE.md refers to as `../README.md` sections 2 to 4 (the line, the protocol, limits).

- Write `second.rs`: one Rust source file, standard library only (no crates), built with a minimal `Cargo.toml`.
  It follows the protocol of HOUSE_RULES.md. If that leaves how lines arrive unclear, read certificate lines on
  standard input and print one answer per line: `ACCEPT`, `REFUSE<TAB>reason`, `LIMIT<TAB>reason`; write down what
  you assumed.
- Read nothing outside this folder. No file of any repository, no other scratch folder. Other checkers for this kind
  exist; the value of yours is that you have not seen them.
- The checker searches nothing. Where the page leaves a choice, do not guess silently: put each question in
  `QUESTIONS.md`, most serious first, with the reading you chose.
- Soundness first. Read section 9 critically, and the equality procedure of section 3 especially: it is claimed to
  be exact (never calls different tapes equal, never misses equal ones). If you think any rule as written could
  accept a line for a machine that halts, say so at the top of `QUESTIONS.md` and try to build such a line.
  Finding one is the most valuable thing you can deliver.
- Tests in a separate file: the page's examples; lines of your own; damaged versions; a plain step-by-step Turing
  machine simulator of your own (test code only) to confirm lemmas of accepted lines at small values; random tests
  of equality against writing the cells out.
- No git, no network (cargo must not need to download anything). Compute under 90 minutes, at most 2 processes.

Report: what you built, how you tested it, questions and assumptions most serious first.
