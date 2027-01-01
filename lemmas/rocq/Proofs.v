(** The proofs of NONHALT_LEMMAS: lemmas that use each other, splits, and the node.

    Proved here: when every lemma's proof checks, every lemma's claim is true at every point of its context
    ([lemmas_true]); when the node's proof checks too, the node at any point reaches the node at another
    ([node_goes_on]); and a machine that comes to the node never halts ([node_never_halts]).
    `../KIND.md` sections 4.5 to 4.7, 5 and 9. The opening and the text of a line are not here. *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine Frame Blocks Halves Rank Moves.
Import ListNotations.
Open Scope nat_scope.

(** * What is checked *)

Inductive proof :=
| Done (args : option (list count))
| Split (i : nat) (first second : proof)
| Then (mv : move) (rest : proof)
| Use (j : nat) (args : list count) (l r : blocks) (rest : proof).

(** The halves of [lfrom] and [lto] and the remainders [l], [r] of a use have the block nearest the head first. *)
Record lemma := Lemma { llowers : list nat; lrank : list count; lends : ends; lfrom : conf; lto : conf; lproof : proof }.

(** Where a proof must end: at a configuration, or at the node with the values the ending names. *)
Inductive goal := Fixed (g : conf) | Node (x : conf) (bounds : list nat).

(** A blank end of the lemma asks for a blank end and no remainder. *)
Definition fits_side (inner outer : side) (more : blocks) : bool :=
  match inner, outer, more with
  | Edge, _, _ => true
  | Blank, Blank, [] => true
  | _, _, _ => false
  end.

Lemma fits_side_allows inner outer more point : fits_side inner outer more = true -> allows inner outer (cells more point).
Proof. destruct inner, outer, more; try discriminate; intros _ B; try discriminate B; now split. Qed.

Definition after_use (c : conf) (args : list count) (l r : blocks) : conf :=
  Conf (cstate c) (cright c) (put_blocks (lblocks c) args ++ l) (put_blocks (rblocks c) args ++ r).

(** The rank of the lemma being proved and its number; [None] in the node's proof. *)
Definition prover := option (list count * nat).

Fixpoint check (lax : bool) (m : table) (lemmas : list lemma) (e : ends) (who : prover) (pf : proof)
    (lowers : list nat) (c : conf) (g : goal) (moved : bool) : bool :=
  match pf with
  | Done args =>
      moved &&
      match g, args with
      | Fixed g, None => written_as lax lowers e c g
      | Node x bounds, Some a => bounded lowers a bounds && written_as lax lowers e c (put_conf x a)
      | _, _ => false
      end
  | Split i first second =>
      let b := lowest lowers i in
      (i <? length lowers)
      && check lax m lemmas e (option_map (fun w => (map (fixed i b) (fst w), snd w)) who) first lowers (fixed_conf i b c)
           (match g with Fixed g => Fixed (fixed_conf i b g) | Node _ _ => g end) moved
      && check lax m lemmas e who second (raise lowers i) c g moved
  | Then mv rest =>
      match apply_move lax m lowers e mv c with
      | None => false
      | Some d => check lax m lemmas e who rest lowers d g (moved || (0 <? sure mv))
      end
  | Use j args l r rest =>
      match nth_error lemmas j with
      | None => false
      | Some lem =>
          bounded lowers args (llowers lem)
          && fits_side (lend (lends lem)) (lend e) l && fits_side (rend (lends lem)) (rend e) r
          && written_as lax lowers e c (after_use (lfrom lem) args l r)
          && match who with None => true | Some (mine, i) => descent lowers mine (map (fun x => put x args) (lrank lem)) j i end
          && check lax m lemmas e who rest lowers (after_use (lto lem) args l r) g true
      end
  end.

(** * What it means *)

Section Sound.
Variable m : table.
Variable lemmas : list lemma.

(** The claim of a lemma at a point: at least one step, no halt, the same cells beyond its edges. *)
Definition claim (lem : lemma) (p : nat -> nat) : Prop :=
  reaches m (lends lem) 1 (at_ (lfrom lem) p) (at_ (lto lem) p).

(** Every part of every rank is a natural number at every point of its lemma (section 5.1). *)
Definition ranked : Prop := forall j lem p, nth_error lemmas j = Some lem -> inside (llowers lem) p -> natural p (lrank lem).

(** The uses a proof may make at a point: in a lemma's proof those of a smaller height. *)
Definition usable (who : prover) (point : nat -> nat) : Prop :=
  forall j lem p, nth_error lemmas j = Some lem -> inside (llowers lem) p ->
    match who with None => True | Some (mine, i) => lexlt (height (lrank lem) p j) (height mine point i) end -> claim lem p.

Definition landing (g : goal) (point : nat -> nat) (v : view) : Prop :=
  match g with
  | Fixed g => v = at_ g point
  | Node x bounds => exists q, inside bounds q /\ v = at_ x q
  end.

Lemma at_after_use c args l r point : natural point args ->
  at_ (after_use c args l r) point =
  View (cstate c) (cright c) (cells (lblocks c) (values args point) ++ cells l point)
       (cells (rblocks c) (values args point) ++ cells r point).
Proof.
  intro N. unfold at_, after_use. cbn [cstate cright lblocks rblocks].
  enough (forall a b, cells (a ++ b) point = cells a point ++ cells b point) as A by now rewrite !A, !cells_put.
  induction a as [| [w x] a IH]; intro b; [reflexivity |]. cbn [app cells]. now rewrite IH, app_assoc.
Qed.

Theorem check_sound (R : ranked) : forall pf e who lowers c g moved point,
  check false m lemmas e who pf lowers c g moved = true -> inside lowers point -> usable who point ->
  exists k v, landing g point v /\ reaches m e k (at_ c point) v /\ (moved = true \/ 1 <= k).
Proof.
  induction pf as [args | i first IH1 second IH2 | mv rest IH | j args l r rest IH];
    intros e who lowers c g moved point C I U; cbn [check] in C.
  - apply andb_prop in C as [M C]. exists 0. destruct g as [g | x bounds], args as [a |]; try discriminate.
    + exists (at_ g point). split; [reflexivity | split; [now apply (written_as_reaches m lowers) | now left]].
    + apply andb_prop in C as [B C]. destruct (bounded_inside _ _ I _ _ B) as [N In].
      exists (at_ (put_conf x a) point). split; [exists (values a point); split; [exact In | now apply at_put] |].
      split; [now apply (written_as_reaches m lowers) | now left].
  - apply andb_prop in C as [C C2]. apply andb_prop in C as [_ C1].
    destruct (Nat.eq_dec (point i) (lowest lowers i)) as [E | N].
    + destruct (IH1 _ _ _ _ _ _ point C1 I) as (k & v & L & Re & M).
      * destruct who as [[mine n] |]; cbn [option_map fst snd]; [| exact U]. intros j lem p Nth In Lt.
        apply (U j lem p Nth In). now rewrite (height_fixed mine i _ point n E) in Lt.
      * exists k, v. rewrite (at_fixed i _ c point E) in Re. split; [| now split].
        destruct g as [g | x bounds]; [| exact L]. cbn [landing] in *. now rewrite (at_fixed i _ g point E) in L.
    + apply (IH2 _ _ _ _ _ _ point C2); [| exact U]. apply raise_inside; [exact I |]. specialize (I i). lia.
  - destruct (apply_move false m lowers e mv c) as [d |] eqn:A; [| discriminate].
    destruct (IH _ _ _ _ _ _ point C I U) as (k & v & L & Re & M). exists (sure mv + k), v. split; [exact L |].
    split; [exact (reaches_then m e _ k _ _ _ (apply_move_reaches _ _ _ _ _ _ _ I A) Re) |].
    destruct M as [M | M]; [| right; lia]. apply orb_prop in M as [M | M]; [now left | right].
    apply Nat.ltb_lt in M. lia.
  - destruct (nth_error lemmas j) as [lem |] eqn:Nth; [| discriminate].
    rewrite !andb_true_iff in C. destruct C as [[[[[B FL] FR] W] D] C].
    destruct (bounded_inside _ _ I _ _ B) as [N In].
    destruct (IH _ _ _ _ _ _ point C I U) as (k & v & L & Re & _). exists (0 + 1 + k), v. split; [exact L |].
    split; [| right; lia]. apply (reaches_then m e (0 + 1) k _ (at_ (after_use (lto lem) args l r) point)); [| exact Re].
    apply (reaches_then m e 0 1 _ _ _ (written_as_reaches m _ _ _ _ _ I W)). rewrite !at_after_use by exact N.
    apply (frame m (lends lem) e); [| now apply fits_side_allows | now apply fits_side_allows].
    assert (claim lem (values args point)) as Cl; [| exact Cl].
    apply (U j lem _ Nth In). destruct who as [[mine n] |]; [| constructor].
    rewrite <- (height_put (lrank lem) args point j N). apply (descent_lexlt lowers _ _ _ _ _ D I).
    unfold natural. rewrite Forall_map. pose proof (R j lem _ Nth In) as Rk. unfold natural in Rk.
    rewrite Forall_forall in *. intros x X. rewrite value_put by exact N. now apply Rk.
Qed.

(** * Every lemma *)

(** A lemma's statement and proof check: four rank parts, each entailed to be at least 0; the proof from the first
    configuration to the second, with at least one step. *)
Definition lemma_ok (lax : bool) (i : nat) (lem : lemma) : bool :=
  (length (lrank lem) =? 4) && forallb (fun r => entailed (llowers lem) r 0) (lrank lem)
  && check lax m lemmas (lends lem) (Some (lrank lem, i)) (lproof lem) (llowers lem) (lfrom lem) (Fixed (lto lem)) false.

Definition lemmas_ok : Prop := forall i lem, nth_error lemmas i = Some lem -> lemma_ok false i lem = true.

Lemma ok_ranked : lemmas_ok -> ranked.
Proof.
  intros Ok j lem p Nth In. specialize (Ok j lem Nth). unfold lemma_ok in Ok. rewrite !andb_true_iff in Ok.
  destruct Ok as [[_ F] _]. rewrite forallb_forall in F. apply Forall_forall. intros r Rin.
  exact (entailed_holds _ _ _ _ (F r Rin) In).
Qed.

Theorem lemmas_true : lemmas_ok -> forall i lem p, nth_error lemmas i = Some lem -> inside (llowers lem) p -> claim lem p.
Proof.
  intros Ok i lem p Nth In.
  assert (length (height (lrank lem) p i) = 5) as Len.
  { specialize (Ok i lem Nth). unfold lemma_ok in Ok. rewrite !andb_true_iff, Nat.eqb_eq in Ok.
    unfold height. rewrite app_length, map_length. simpl. lia. }
  enough (forall v, length v = 5 -> forall j l q, nth_error lemmas j = Some l -> inside (llowers l) q ->
          v = height (lrank l) q j -> claim l q) as G by exact (G _ Len i lem p Nth In eq_refl).
  clear i lem p Nth In Len. apply (lex_induction 5 (fun v => forall j l q, nth_error lemmas j = Some l ->
    inside (llowers l) q -> v = height (lrank l) q j -> claim l q)).
  intros v _ IH i lem p Nth In ->.
  pose proof (Ok i lem Nth) as O. unfold lemma_ok in O. rewrite !andb_true_iff in O. destruct O as [_ C].
  destruct (check_sound (ok_ranked Ok) _ _ _ _ _ _ _ p C In) as (k & w & L & Re & M).
  - intros j lem' p' Nth' In' Lt. exact (IH _ Lt j lem' p' Nth' In' eq_refl).
  - cbn [landing] in L. subst w. apply (reaches_fewer m _ 1 k); [| exact Re]. destruct M; [discriminate | assumption].
Qed.

(** * The node *)

Definition node_ok (lax : bool) (bounds : list nat) (x : conf) (pf : proof) : bool :=
  check lax m lemmas blank_ends None pf bounds x (Node x bounds) false.

Theorem node_goes_on bounds x pf : lemmas_ok -> node_ok false bounds x pf = true ->
  forall p, inside bounds p -> exists q, inside bounds q /\ reaches m blank_ends 1 (at_ x p) (at_ x q).
Proof.
  intros Ok C p In. destruct (check_sound (ok_ranked Ok) _ _ _ _ _ _ _ p C In) as (k & v & (q & Q & ->) & Re & M).
  - intros j lem p' Nth In' _. now apply (lemmas_true Ok j).
  - exists q. split; [exact Q |]. apply (reaches_fewer m _ 1 k); [| exact Re]. destruct M; [discriminate | assumption].
Qed.

(** A machine that comes to the node at some point, after any number of steps, never halts. *)
Theorem node_never_halts bounds x pf steps cut p c : lemmas_ok -> node_ok false bounds x pf = true -> inside bounds p ->
  after m steps start = Some c -> same c (meaning cut (at_ x p) blanks blanks) -> never_halts m.
Proof.
  intros Ok C In Run Same.
  assert (forall n c cut p, inside bounds p -> same c (meaning cut (at_ x p) blanks blanks) ->
          exists k, n <= k /\ after m k c <> None) as Far.
  { induction n as [| n IH]; intros c0 cut0 p0 In0 S0; [exists 0; split; [lia | discriminate] |].
    destruct (node_goes_on bounds x pf Ok C p0 In0) as (q & Q & Re).
    destruct (Re blanks blanks (blanks_fit _) cut0) as (k & cut1 & K & A).
    pose proof (after_same m k _ _ S0) as S1.
    destruct (after m k (meaning cut0 (at_ x p0) blanks blanks)) as [d |] eqn:Ad; [| contradiction].
    destruct (after m k c0) as [d0 |] eqn:Ad0; [| contradiction]. cbn [same_end] in S1, A.
    destruct (IH d0 cut1 q Q (same_trans _ _ _ S1 A)) as (j & J & N). exists (k + j). split; [lia |].
    now rewrite after_plus, Ad0. }
  intro n. destruct (Far (steps + n) c cut p In Same) as (k & K & N). intro Halt. apply N.
  replace k with (0 + k) by lia. clear N.
  assert (after m (steps + k) start = None) as H.
  { replace (steps + k) with (n + (steps + k - n)) by lia. now rewrite after_plus, Halt. }
  rewrite after_plus, Run in H. exact H.
Qed.

End Sound.

Print Assumptions node_never_halts.
