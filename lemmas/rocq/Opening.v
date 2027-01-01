(** The opening of a NONHALT_LEMMAS line (`../KIND.md` 5.3) and the kind's theorem without the text.

    The machine is run S steps from the blank tape and what it has come to is compared with the node at the start
    values. Proved here: when the lemmas, the node and the opening check, the machine never halts
    ([lemmas_never_halts]). *)
From Coq Require Import List Arith ZArith NArith Lia Bool.
From Beaver Require Import Machine Frame Blank Blocks Halves Rank Moves Proofs.
Import ListNotations.
Open Scope nat_scope.

(** * The start values *)

Definition point_of (start : list nat) : nat -> nat := fun i => nth i start 0.

(** One value for each variable of the node, each at least its bound. *)
Fixpoint starts (bounds start : list nat) : bool :=
  match bounds, start with
  | [], [] => true
  | b :: bounds, s :: start => (b <=? s) && starts bounds start
  | _, _ => false
  end.

Lemma starts_inside : forall bounds start, starts bounds start = true -> inside bounds (point_of start).
Proof.
  induction bounds as [| b bounds IH]; intros [| s start]; cbn [starts]; try discriminate.
  - intros _ [| i]; cbn; lia.
  - intro H. apply andb_prop in H as [B H]. apply Nat.leb_le in B. intros [| i]; [exact B | exact (IH _ H i)].
Qed.

(** * The run and the comparison *)

(** The view written from the side that [d] names; the configuration is the same. *)
Definition facing_as (d : bool) (v : view) : option view :=
  if Bool.eqb (toright v) d then Some v else vturn blank_ends v.

(** The cells of a configuration at a point, counted without writing them out. *)
Definition size (h : blocks) (point : nat -> nat) : Z :=
  fold_right (fun b : block => Z.add (Z.of_nat (length (fst b)) * Z.max 0 (value (snd b) point))) 0%Z h.

(** The most cells of a node that the opening writes out; beyond it the answer is [lax], as in [Halves.compare]. *)
Definition most_cells : Z := 100000.

(** After [steps] steps from the blank tape the machine is in the node's state, and with the tape cut where the node
    has its head, the cells on each side are the node's but for 0s at the far end. *)
Definition opens (lax : bool) (m : table) (steps : N) (x : conf) (start : list nat) : bool :=
  if (most_cells <? size (lblocks x) (point_of start) + size (rblocks x) (point_of start))%Z then lax else
  match vrun m blank_ends steps (Some (first_view, 0%Z)) with
  | None => false
  | Some (v, _) =>
      match facing_as (cright x) v with
      | None => false
      | Some w =>
          let goal := at_ x (point_of start) in
          (vstate w =? cstate x) && Bool.eqb (toright w) (cright x)
          && alikeb (lcells w) (lcells goal) && alikeb (rcells w) (rcells goal)
      end
  end.

(** The machine comes to the node at the start values. *)
Lemma opens_comes m steps x start : opens false m steps x start = true ->
  exists n cut c, after m n Machine.start = Some c /\ same c (meaning cut (at_ x (point_of start)) blanks blanks).
Proof.
  unfold opens. destruct (most_cells <? _)%Z; [discriminate |]. destruct (vrun m blank_ends steps _) as [[v pv] |] eqn:V; [| discriminate].
  destruct (facing_as (cright x) v) as [w |] eqn:F; [| discriminate]. rewrite !andb_true_iff.
  intros [[[Q D] L] R]. apply Nat.eqb_eq in Q. apply eqb_prop in D.
  apply (vrun_after m blank_ends blanks blanks _ _ _ _ _ (blanks_fit _)) in V.
  pose proof (after_same m (N.to_nat steps) _ _ start_first_view) as S0.
  destruct (after m (N.to_nat steps) (meaning 0 first_view blanks blanks)) as [c0 |]; [| contradiction].
  destruct (after m (N.to_nat steps) Machine.start) as [c |] eqn:Run; [| contradiction]. cbn [same_end] in V, S0.
  assert (reaches m blank_ends 0 v (at_ x (point_of start))) as Re.
  { apply (reaches_then m blank_ends 0 0 _ w).
    - unfold facing_as in F. destruct (Bool.eqb (toright v) (cright x)); [injection F as <-; apply reaches_stay |].
      now apply vturn_reaches.
    - destruct w as [q d l r]. cbn [vstate toright lcells rcells] in *. subst q d.
      exact (alike_reaches m blank_ends _ _ _ _ _ _ (alikeb_alike _ _ L) (alikeb_alike _ _ R)). }
  destruct (Re blanks blanks (blanks_fit _) pv) as (n & cut & _ & A).
  pose proof (after_same m n _ _ (same_trans _ _ _ S0 (same_sym _ _ V))) as B.
  destruct (after m n (meaning pv v blanks blanks)) as [d |]; [| contradiction].
  destruct (after m n c) as [d0 |] eqn:More; [| contradiction]. cbn [same_end] in A, B.
  exists (N.to_nat steps + n), cut, d0. split; [now rewrite after_plus, Run | exact (same_trans _ _ _ B A)].
Qed.

(** * The lemmas, as a test *)

Definition numbered (lemmas : list lemma) : list (nat * lemma) := combine (seq 0 (length lemmas)) lemmas.

Definition lemmas_check (lax : bool) (m : table) (lemmas : list lemma) : bool :=
  forallb (fun il : nat * lemma => lemma_ok m lemmas lax (fst il) (snd il)) (numbered lemmas).

Lemma lemmas_check_ok m lemmas : lemmas_check false m lemmas = true -> lemmas_ok m lemmas.
Proof.
  unfold lemmas_check, numbered. rewrite forallb_forall. intros H i lem Nth. apply (H (i, lem)).
  enough (forall (l : list lemma) from i, nth_error l i = Some lem -> In (from + i, lem) (combine (seq from (length l)) l)) as G
    by exact (G lemmas 0 i Nth).
  induction l as [| x l IH]; intros from [| j]; cbn; try discriminate.
  - intros [= ->]. left. f_equal. lia.
  - intro N. right. replace (from + S j) with (S from + j) by lia. now apply IH.
Qed.

(** * The kind *)

(** What a line says, read: the lemmas, the node with its bounds and its proof, the steps and the start values. *)
Record certificate := Certificate
  { clemmas : list lemma; cbounds : list nat; cnode : conf; cproof : proof; csteps : N; cstart : list nat }.

(** [lax]: what is beyond a limit of this checker counts as right (`KIND.md` 6: a fault wins over a limit). *)
Definition holds (lax : bool) (m : table) (c : certificate) : bool :=
  lemmas_check lax m (clemmas c) && node_ok m (clemmas c) lax (cbounds c) (cnode c) (cproof c)
  && starts (cbounds c) (cstart c) && opens lax m (csteps c) (cnode c) (cstart c).

Theorem lemmas_never_halts m c : holds false m c = true -> never_halts m.
Proof.
  unfold holds. rewrite !andb_true_iff. intros [[[L N] S] O].
  destruct (opens_comes m _ _ _ O) as (n & cut & d & Run & Same).
  exact (node_never_halts m (clemmas c) (cbounds c) (cnode c) (cproof c) n cut _ d (lemmas_check_ok _ _ L) N
           (starts_inside _ _ S) Run Same).
Qed.

Print Assumptions lemmas_never_halts.
