(** The moves of NONHALT_LEMMAS without lemmas: steps, sweeps, turns and rewrites on tapes of counted blocks.

    Proved here: a list of such moves that the checker's rules allow ([run]) is a true claim at every point of the
    context, whatever lies beyond the edges ([run_reaches]). `../KIND.md` sections 4.1 to 4.4. *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine Frame Blocks Halves.
Import ListNotations.
Open Scope nat_scope.

Definition front_side (e : ends) (c : conf) : side := if cright c then rend e else lend e.
Definition front_blocks (c : conf) : blocks := if cright c then rblocks c else lblocks c.

(** The configuration with the state [q], going [d], and these blocks in front and behind. *)
Definition facing_blocks (q : nat) (d : bool) (front behind : blocks) : conf :=
  if d then Conf q true behind front else Conf q false front behind.

Lemma at_facing q d f b point : at_ (facing_blocks q d f b) point = facing q d (cells f point) (cells b point).
Proof. now destruct d. Qed.

Definition behind_blocks (c : conf) : blocks := if cright c then lblocks c else rblocks c.

Lemma facing_conf c : facing_blocks (cstate c) (cright c) (front_blocks c) (behind_blocks c) = c.
Proof. now destruct c as [q [|] l r]. Qed.

(** 4.1: one step. The cell written goes behind the head as the head leaves it. *)
Definition step_conf (m : table) (lowers : list nat) (e : ends) (c : conf) : option conf :=
  match take_block lowers (front_side e c) (front_blocks c) with
  | None => None
  | Some (x, rest) =>
      match lookup m (cstate c) x with
      | None => None
      | Some (w, rightward, q) =>
          Some (if Bool.eqb rightward (cright c)
                then facing_blocks q rightward rest (([w], one) :: behind_blocks c)
                else facing_blocks q rightward (behind_blocks c) (([w], one) :: rest))
      end
  end.

Lemma cells_one w h point : cells (([w], one) :: h) point = w :: cells h point.
Proof. reflexivity. Qed.

Lemma step_conf_vstep m lowers e c d point : inside lowers point ->
  step_conf m lowers e c = Some d -> vstep m e (at_ c point) = Some (at_ d point).
Proof.
  intros I. unfold step_conf, vstep, front_side, front_blocks, behind_blocks. destruct c as [q [|] l r];
    cbn [cright cstate lblocks rblocks at_ toright vstate lcells rcells];
    [destruct (take_block lowers (rend e) r) as [[x rest] |] eqn:T | destruct (take_block lowers (lend e) l) as [[x rest] |] eqn:T];
    try discriminate; rewrite (take_block_take _ _ _ I _ _ _ T);
    destruct (lookup m q x) as [[[w [|]] q'] |]; try discriminate; intros [= <-]; reflexivity.
Qed.

(** 4.3: a turn. *)
Definition turn_conf (lowers : list nat) (e : ends) (c : conf) : option conf :=
  match take_block lowers (front_side e c) (front_blocks c) with
  | None => None
  | Some (x, rest) => Some (facing_blocks (cstate c) (negb (cright c)) (([x], one) :: behind_blocks c) rest)
  end.

Lemma turn_conf_vturn lowers e c d point : inside lowers point ->
  turn_conf lowers e c = Some d -> vturn e (at_ c point) = Some (at_ d point).
Proof.
  intros I. unfold turn_conf, vturn, front_side, front_blocks, behind_blocks. destruct c as [q [|] l r];
    cbn [cright cstate lblocks rblocks at_ toright vstate lcells rcells];
    [destruct (take_block lowers (rend e) r) as [[x rest] |] eqn:T | destruct (take_block lowers (lend e) l) as [[x rest] |] eqn:T];
    try discriminate; rewrite (take_block_take _ _ _ I _ _ _ T); intros [= <-]; reflexivity.
Qed.

(** 4.2: a sweep. Blocks with the count 0 go; the next word is crossed alone, in at most [most] steps. *)
Definition most : nat := 100 * 100.

Definition sweep_conf (m : table) (c : conf) : option conf :=
  match first_block (front_blocks c) with
  | None => None
  | Some ((u, e), rest) =>
      match sweep_run m (cstate c) (cright c) most (facing (cstate c) (cright c) u []) with
      | None => None
      | Some v => Some (facing_blocks (cstate c) (cright c) rest ((v, e) :: behind_blocks c))
      end
  end.

Lemma sweep_conf_reaches m e c d point : sweep_conf m c = Some d -> reaches m e 0 (at_ c point) (at_ d point).
Proof.
  unfold sweep_conf. destruct (first_block (front_blocks c)) as [[[u n] rest] |] eqn:F; [| discriminate].
  destruct (sweep_run m (cstate c) (cright c) most _) as [v |] eqn:R; [| discriminate]. intros [= <-].
  rewrite <- (facing_conf c) at 1. rewrite !at_facing, (first_block_cells point _ _ _ _ F). cbn [cells].
  exact (sweep m e 0 _ _ u v (sweep_run_reaches _ _ _ _ _ _ R) _ _ _).
Qed.

(** 4.4, 4.6: the same configuration written another way: the state and direction of [d], and halves equal to it. *)
Definition written_as (lax : bool) (lowers : list nat) (e : ends) (c d : conf) : bool :=
  (cstate c =? cstate d) && Bool.eqb (cright c) (cright d)
  && equal_halves lax lowers (lend e) (lblocks c) (lblocks d) && equal_halves lax lowers (rend e) (rblocks c) (rblocks d).

Lemma written_as_reaches m lowers e c d point : inside lowers point ->
  written_as false lowers e c d = true -> reaches m e 0 (at_ c point) (at_ d point).
Proof.
  intro I. unfold written_as. rewrite !andb_true_iff. intros [[[Q D] L] R].
  apply Nat.eqb_eq in Q. apply eqb_prop in D. unfold at_. rewrite Q, D.
  exact (alike_reaches m e _ _ _ _ _ _ (equal_halves_alike _ _ _ _ _ L I) (equal_halves_alike _ _ _ _ _ R I)).
Qed.

(** * One move *)

(** The halves of a rewrite are written as halves are kept: the block nearest the head first. *)
Inductive move := Steps (k : nat) | Sweep | Turn | Rewrite (l r : blocks).

Fixpoint steps (m : table) (lowers : list nat) (e : ends) (k : nat) (c : conf) : option conf :=
  match k with
  | O => Some c
  | S k => match step_conf m lowers e c with None => None | Some d => steps m lowers e k d end
  end.

Lemma steps_reaches m lowers e point : inside lowers point -> forall k c d,
  steps m lowers e k c = Some d -> reaches m e k (at_ c point) (at_ d point).
Proof.
  intro I. induction k as [| k IH]; intros c d; cbn [steps]; [intros [= <-]; apply reaches_stay |].
  destruct (step_conf m lowers e c) as [c' |] eqn:S1; [| discriminate]. intro R.
  exact (reaches_then m e 1 k _ _ _ (vstep_reaches _ _ _ _ (step_conf_vstep _ _ _ _ _ _ I S1)) (IH _ _ R)).
Qed.

Definition apply_move (lax : bool) (m : table) (lowers : list nat) (e : ends) (mv : move) (c : conf) : option conf :=
  match mv with
  | Steps k => steps m lowers e k c
  | Sweep => sweep_conf m c
  | Turn => turn_conf lowers e c
  | Rewrite l r => let d := Conf (cstate c) (cright c) l r in if written_as lax lowers e c d then Some d else None
  end.

(** The steps a move is sure to take: the page's "moved" is that there was one. *)
Definition sure (mv : move) : nat := match mv with Steps k => k | _ => 0 end.

Theorem apply_move_reaches m lowers e mv c d point : inside lowers point ->
  apply_move false m lowers e mv c = Some d -> reaches m e (sure mv) (at_ c point) (at_ d point).
Proof.
  intro I. destruct mv as [k | | | l r]; cbn [apply_move sure].
  - now apply steps_reaches.
  - apply sweep_conf_reaches.
  - intro T. exact (vturn_reaches _ _ _ _ (turn_conf_vturn _ _ _ _ _ I T)).
  - destruct (written_as false lowers e c _) eqn:W; [| discriminate]. intros [= <-]. exact (written_as_reaches m _ _ _ _ _ I W).
Qed.

(** * A list of moves *)

(** The configuration after the moves, and whether a step was among them. *)
Fixpoint run (lax : bool) (m : table) (lowers : list nat) (e : ends) (moves : list move) (c : conf) (moved : bool) : option (conf * bool) :=
  match moves with
  | [] => Some (c, moved)
  | mv :: more =>
      match apply_move lax m lowers e mv c with
      | None => None
      | Some d => run lax m lowers e more d (moved || (0 <? sure mv))
      end
  end.

Definition at_least (moved : bool) : nat := if moved then 1 else 0.

(** What the moves say is true of the machine at every point of the context, whatever lies beyond the edges. *)
Theorem run_reaches m lowers e point : inside lowers point -> forall moves c d moved,
  run false m lowers e moves c false = Some (d, moved) -> reaches m e (at_least moved) (at_ c point) (at_ d point).
Proof.
  intro I.
  assert (forall moves c d before moved, run false m lowers e moves c before = Some (d, moved) ->
          exists k, reaches m e k (at_ c point) (at_ d point) /\ (moved = true -> before = true \/ 1 <= k)) as G.
  { induction moves as [| mv more IH]; intros c d before moved; cbn [run].
    - intros [= <- <-]. exists 0. split; [apply reaches_stay | now left].
    - destruct (apply_move false m lowers e mv c) as [c' |] eqn:S1; [| discriminate]. intro R.
      destruct (IH _ _ _ _ R) as (j & J & M). exists (sure mv + j). split.
      + exact (reaches_then m e _ j _ _ _ (apply_move_reaches _ _ _ _ _ _ _ I S1) J).
      + intro T. destruct (M T) as [B | B]; [| right; lia]. apply orb_prop in B as [B | B]; [now left | right].
        apply Nat.ltb_lt in B. lia. }
  intros moves c d moved R. destruct (G _ _ _ _ _ R) as (k & K & M).
  apply (reaches_fewer m e _ k); [| exact K]. destruct moved; cbn; [| lia].
  destruct (M eq_refl); [discriminate | assumption].
Qed.

(** * The page's example 7.2 *)

(** [1RB1LA_1LA1RB] on [(-|<A|1:0+1x0)]: the moves [s1;w;s1;w;w] leave [(-|<A|1:1,1:0+1x0,1:1)], for every x0, and
    that is [(-|<A|1:2+1x0)], the node at 2 + x0. *)
Example to_and_fro :
  let m := [[Some (1, true, 1); Some (1, false, 0)]; [Some (1, false, 0); Some (1, true, 1)]] in
  let x := Count 0 [1%Z] in
  run false m [0] (Ends Blank Blank) [Steps 1; Sweep; Steps 1; Sweep; Sweep; Rewrite [] [([1], Count 2 [1%Z])]]
    (Conf 0 false [] [([1], x)]) false
  = Some (Conf 0 false [] [([1], Count 2 [1%Z])], true).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions run_reaches.
