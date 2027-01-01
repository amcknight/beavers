(** The checker as an OCaml program, for main.ml. Characters become OCaml's; numbers stay Rocq's own, of any size. *)
From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlChar.
From Beaver Require Import Machine Lemmas.
Print Assumptions Lemmas.accepted.
Definition lemmas := Lemmas.check.
Extraction "checked.ml" lemmas.
