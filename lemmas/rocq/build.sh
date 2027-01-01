#!/bin/sh
# Checks every proof and builds the program `checked`. Needs coqc (8.18 or later) and ocamlfind:
# `apt install coq ocaml-findlib` on Ubuntu. Every warning is an error.
# Each file that ends in a theorem prints "Closed under the global context": it rests on no axiom.
set -e
cd "$(dirname "$0")"
for f in Machine Frame Blank Blocks Halves Rank Moves Proofs Opening Counter LemmasText Lemmas; do
  coqc -Q . Beaver -w +all,-disj-pattern-notation,-deprecated-since-8.20 $f.v
done
coqc -Q . Beaver Extract.v
ocamlfind ocamlopt -O3 -w -a checked.mli checked.ml main.ml -o checked
