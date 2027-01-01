(** The rank of a lemma of NONHALT_LEMMAS and why a proof by lemmas that use each other ends.

    A rank is a list of counts; at a point, with the lemma's number after it, it is a list of natural numbers, its
    [height]. Lists of one length, compared from the first part on ([lexlt]), have no endless descent
    ([lex_induction]), and what the page's test of a lemma use allows is a step down ([descent_lexlt]).
    `../KIND.md` section 4.5, "Descent", and section 9, "Induction". *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine Frame Blocks.
Import ListNotations.
Open Scope nat_scope.

(** * Lists of numbers, the first part first *)

Inductive lexlt : list nat -> list nat -> Prop :=
| lex_first x y v w : x < y -> length v = length w -> lexlt (x :: v) (y :: w)
| lex_rest x v w : lexlt v w -> lexlt (x :: v) (x :: w).

Lemma lexlt_length v w : lexlt v w -> length v = length w.
Proof. induction 1; simpl; congruence. Qed.

Theorem lex_induction n : forall P : list nat -> Prop,
  (forall v, length v = n -> (forall w, lexlt w v -> P w) -> P v) -> forall v, length v = n -> P v.
Proof.
  induction n as [| n IH]; intros P H v L.
  - apply H; [exact L |]. intros w W. destruct v; [inversion W | discriminate].
  - destruct v as [| x v]; [discriminate |]. injection L as L. revert v L.
    induction x as [x IHx] using (well_founded_induction lt_wf). intros v L.
    apply (IH (fun v => P (x :: v))); [| exact L]. clear v L. intros v L Below. apply H; [simpl; congruence |].
    intros w W. inversion W as [y ? w' ? Lt Len | ? w' ? Rest]; subst; [apply IHx; [exact Lt | congruence] | now apply Below].
Qed.

(** * Heights *)

(** The rank at a point and then the lemma's number. *)
Definition height (rank : list count) (point : nat -> nat) (number : nat) : list nat :=
  map (fun e => Z.to_nat (value e point)) rank ++ [number].

(** The page's test: part by part, a part entailed to be smaller settles it, one entailed to be no larger goes on to
    the next, and after the last the lemma used must stand before the one being proved. *)
Fixpoint descends (lowers : list nat) (mine theirs : list count) (j i : nat) : bool :=
  match mine, theirs with
  | [], [] => j <? i
  | a :: mine, b :: theirs =>
      entailed lowers (minus a b) 1 || (entailed lowers (minus a b) 0 && descends lowers mine theirs j i)
  | _, _ => false
  end.

Definition descent (lowers : list nat) (mine theirs : list count) (j i : nat) : bool :=
  (length mine =? length theirs) && descends lowers mine theirs j i.

Theorem descent_lexlt lowers mine theirs j i point : descent lowers mine theirs j i = true ->
  inside lowers point -> natural point theirs -> lexlt (height theirs point j) (height mine point i).
Proof.
  unfold descent. intros D I N. apply andb_prop in D as [L D]. apply Nat.eqb_eq in L. revert theirs L D N.
  induction mine as [| a mine IH]; intros [| b theirs] L D N; try discriminate; cbn [descends] in D.
  - apply Nat.ltb_lt in D. now constructor.
  - injection L as L. inversion N as [| ? ? B N']; subst. unfold height. cbn [map app].
    assert (length (map (fun e => Z.to_nat (value e point)) theirs ++ [j]) =
            length (map (fun e => Z.to_nat (value e point)) mine ++ [i])) as Len
      by (rewrite !app_length, !map_length; simpl; lia).
    apply orb_prop in D as [D | D].
    + pose proof (entailed_holds _ _ _ _ D I) as V. rewrite value_minus in V. apply lex_first; [lia | exact Len].
    + apply andb_prop in D as [D D']. pose proof (entailed_holds _ _ _ _ D I) as V. rewrite value_minus in V.
      destruct (Z.eq_dec (value a point) (value b point)) as [-> | Ne]; [apply lex_rest; now apply IH |].
      apply lex_first; [lia | exact Len].
Qed.

Lemma height_put rank args point j : natural point args ->
  height (map (fun r => put r args) rank) point j = height rank (values args point) j.
Proof. intro N. unfold height. f_equal. rewrite map_map. apply map_ext. intro r. now rewrite value_put. Qed.

Lemma height_fixed rank x b point j : point x = b -> height (map (fixed x b) rank) point j = height rank point j.
Proof. intro P. unfold height. f_equal. rewrite map_map. apply map_ext. intro r. now rewrite value_fixed. Qed.

Print Assumptions descent_lexlt.
