(** NONHALT_LEMMAS: a proof by lemmas about stretches of tape that the machine never halts (`../KIND.md`).

    [check] reads a whole line, and [accepted] says what an accepted line proves. The proof of that is
    [Opening.lemmas_never_halts]; [tidy] is what the page asks besides, which no proof here needs.

    A line that fails only where this checker stops counting is answered [Limit]: it fails as it is and holds when
    what is beyond a limit is taken as right. *)
From Coq Require Import Ascii String List Arith ZArith NArith Bool.
From Beaver Require Import Machine Frame Blocks Halves Moves Proofs Opening LemmasText.
Import ListNotations.
Open Scope nat_scope.

(** * What the page asks that the proofs do not need *)

(** A count names only variables that are in the context: [mask] says which. *)
Fixpoint named (mask : list bool) (ks : list Z) : bool :=
  match ks, mask with
  | [], _ => true
  | k :: ks, b :: mask => (b || (k =? 0)%Z) && named mask ks
  | _ :: _, [] => false
  end.

Definition count_in (mask : list bool) (e : count) : bool := named mask (coefficients e).
Definition blocks_in (mask : list bool) (h : blocks) : bool := forallb (fun b : block => count_in mask (snd b)) h.
Definition conf_in (mask : list bool) (c : conf) : bool := blocks_in mask (lblocks c) && blocks_in mask (rblocks c).

Fixpoint without (mask : list bool) (i : nat) : list bool :=
  match mask, i with
  | [], _ => []
  | _ :: rest, O => false :: rest
  | b :: rest, S i => b :: without rest i
  end.

(** Every count of a proof is in the context where it stands; a split is on a variable that is still there, and
    its first proof does not name it (section 4.7). *)
Fixpoint proof_in (mask : list bool) (pf : proof) : bool :=
  match pf with
  | Done None => true
  | Done (Some args) => forallb (count_in mask) args
  | Split i first second => nth i mask false && proof_in (without mask i) first && proof_in mask second
  | Then (Rewrite l r) rest => blocks_in mask l && blocks_in mask r && proof_in mask rest
  | Then _ rest => proof_in mask rest
  | Use _ args l r rest => forallb (count_in mask) args && blocks_in mask l && blocks_in mask r && proof_in mask rest
  end.

(** Section 3.2 of a written CONF: every count entailed to be at least 0. *)
Definition conf_counted (lowers : list nat) (c : conf) : bool := nonneg lowers (lblocks c) && nonneg lowers (rblocks c).

Definition all_in (n : nat) : list bool := repeat true n.

Definition lemma_tidy (lem : lemma) : bool :=
  let mask := all_in (length (llowers lem)) in
  forallb (count_in mask) (lrank lem) && conf_in mask (lfrom lem) && conf_in mask (lto lem)
  && conf_counted (llowers lem) (lfrom lem) && conf_counted (llowers lem) (lto lem) && proof_in mask (lproof lem).

Definition tidy (c : certificate) : bool :=
  let mask := all_in (length (cbounds c)) in
  forallb lemma_tidy (clemmas c)
  && conf_in mask (cnode c) && conf_counted (cbounds c) (cnode c) && proof_in mask (cproof c).

(** * The line *)

Definition kind : text := list_ascii_of_string "NONHALT_LEMMAS".

Definition check (line : text) : answer :=
  match split tab line with
  | [machine; name; steps; start; lemmas; node] =>
      if list_eq_dec ascii_dec name kind then
        match read_machine machine with
        | None => Refuse
        | Some m =>
            match read_certificate (length (hd [] m)) steps start lemmas node with
            | Got c =>
                if tidy c then if holds false m c then Accept else if holds true m c then Limit else Refuse
                else Refuse
            | Bad => Refuse
            | Big => Limit
            end
        end
      else Refuse
  | _ => Refuse
  end.

(** The first field of an accepted line is the text of a machine that never halts. *)
Theorem accepted line : check line = Accept ->
  exists m rest, line = show m ++ tab :: rest /\ never_halts m.
Proof.
  unfold check.
  destruct (split tab line) as [| machine [| name [| steps [| start [| lemmas [| node [| extra more]]]]]]] eqn:F;
    try discriminate.
  destruct (list_eq_dec ascii_dec name kind); [| discriminate].
  destruct (read_machine machine) as [m |] eqn:M; [| discriminate].
  destruct (read_certificate _ steps start lemmas node) as [c | |]; try discriminate.
  destruct (tidy c); [| discriminate]. destruct (holds false m c) eqn:H; [| destruct (holds true m c); discriminate]. intros _.
  exists m, (joined tab [name; steps; start; lemmas; node]). split; [| exact (lemmas_never_halts m c H)].
  now apply (line_of_fields line machine).
Qed.

Print Assumptions accepted.
