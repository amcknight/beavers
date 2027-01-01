(** Tapes with blank ends, as a program compares and runs them: cells equal but for 0s at the far end, and many steps
    counted in binary. `Cycler.v` and the opening of a lemmas line ([Opening.v]) both run and compare here. *)
From Coq Require Import List Arith ZArith NArith Lia Bool.
From Beaver Require Import Machine Frame.
Import ListNotations.
Open Scope nat_scope.

(** * Equal but for 0s at the far end *)

Fixpoint all_zero (l : list nat) : bool := match l with [] => true | x :: l => (x =? 0) && all_zero l end.

Fixpoint alikeb (a b : list nat) : bool :=
  match a, b with
  | [], _ => all_zero b
  | _, [] => all_zero a
  | x :: a, y :: b => (x =? y) && alikeb a b
  end.

Lemma all_zero_nth l : all_zero l = true -> forall n, nth n l 0 = 0.
Proof.
  induction l as [| x l IH]; simpl; intros H [| n]; auto; apply andb_prop in H as [X L]; auto.
  now apply Nat.eqb_eq.
Qed.

Lemma alikeb_nth a : forall b, alikeb a b = true -> forall n, nth n a 0 = nth n b 0.
Proof.
  induction a as [| x a IH]; intros b H n.
  - rewrite (all_zero_nth b H). now destruct n.
  - destruct b as [| y b]; [rewrite (all_zero_nth (x :: a) H); now destruct n |].
    simpl in H. apply andb_prop in H as [X L]. destruct n; simpl; [now apply Nat.eqb_eq | auto].
Qed.

Lemma nth_zeros l a n : nth n (l ++ zeros a) 0 = nth n l 0.
Proof.
  destruct (Nat.lt_ge_cases n (length l)); [now apply app_nth1 |].
  rewrite app_nth2, (nth_overflow l) by assumption. apply nth_repeat.
Qed.

(** What the test says is [alike] at a blank end. *)
Lemma alikeb_alike a b : alikeb a b = true -> alike Blank a b.
Proof.
  intro H. exists (length b), (length a). apply (nth_ext _ _ 0 0).
  - unfold zeros. rewrite !app_length, !repeat_length. lia.
  - intros n _. rewrite !nth_zeros. now apply alikeb_nth.
Qed.

(** * Many steps *)

(** [n] steps of a view and where its cut is, counted in binary; a run that has stopped stays so. *)
Definition vrun (m : table) (e : ends) (n : N) (s : option (view * Z)) : option (view * Z) :=
  N.iter n (fun s => match s with
                     | None => None
                     | Some (v, p) => match vstep m e v with None => None | Some w => Some (w, cut_after v w p) end
                     end) s.

Lemma vrun_after m e bl br n v p w q : fitting e bl br -> vrun m e n (Some (v, p)) = Some (w, q) ->
  same_end (Some (meaning q w bl br)) (after m (N.to_nat n) (meaning p v bl br)).
Proof.
  intro F. unfold vrun. rewrite N2Nat.inj_iter. revert w q.
  induction (N.to_nat n) as [| k IH]; intros w q R; simpl in R; [injection R as <- <-; apply same_refl |].
  destruct (Nat.iter k _ (Some (v, p))) as [[u pu] |]; [| discriminate]. specialize (IH u pu eq_refl).
  destruct (vstep m e u) as [w' |] eqn:V; [| discriminate]. injection R as <- <-.
  rewrite after_one_more. destruct (after m k (meaning p v bl br)) as [c |]; [| contradiction].
  pose proof (vstep_step m e u w' bl br pu V F) as M. pose proof (step_same m _ _ IH) as T.
  destruct (step m (meaning pu u bl br)); [| contradiction]. destruct (step m c); [| contradiction].
  exact (same_trans _ _ _ (same_sym _ _ M) T).
Qed.

(** The blank tape with the machine in state A is a view of no cells. *)
Definition first_view : view := View 0 true [] [].

Lemma start_first_view : same start (meaning 0 first_view blanks blanks).
Proof. split; [reflexivity | split; [reflexivity |]]. intro z. cbn. now destruct (0 <=? z)%Z. Qed.

(** A view and its cut, written with the head on the first cell of the right half; the same configuration. *)
Definition righted (s : view * Z) : view * Z :=
  if toright (fst s) then s
  else match vturn blank_ends (fst s) with Some w => (w, cut_turned (fst s) (snd s)) | None => s end.

Lemma righted_same s : same (meaning (snd s) (fst s) blanks blanks) (meaning (snd (righted s)) (fst (righted s)) blanks blanks).
Proof.
  unfold righted. destruct (toright (fst s)); [apply same_refl |].
  destruct (vturn blank_ends (fst s)) as [w |] eqn:T; [| apply same_refl].
  exact (vturn_same _ _ _ _ _ _ T (blanks_fit _)).
Qed.

(** * A run from the start, for the checker of a kind *)

(** One step of a view and its cut: what [vrun] does [n] times. *)
Definition vgo (m : table) (s : option (view * Z)) : option (view * Z) := vrun m blank_ends 1 s.

Lemma vrun_iter m k s : vrun m blank_ends (N.of_nat k) s = Nat.iter k (vgo m) s.
Proof. unfold vrun. now rewrite N2Nat.inj_iter, Nat2N.id. Qed.

(** The steps of a view are the steps of any configuration it stands for. *)
Lemma vrun_run m n s d c : vrun m blank_ends n (Some s) = Some d -> same (meaning (snd s) (fst s) blanks blanks) c ->
  exists e, after m (N.to_nat n) c = Some e /\ same (meaning (snd d) (fst d) blanks blanks) e.
Proof.
  destruct s as [v p], d as [w q]. intros R S.
  apply (vrun_after m blank_ends blanks blanks _ _ _ _ _ (blanks_fit _)) in R.
  pose proof (after_same m (N.to_nat n) _ _ S) as T. cbn [fst snd] in *.
  destruct (after m (N.to_nat n) (meaning p v blanks blanks)) as [x |]; [| contradiction].
  destruct (after m (N.to_nat n) c) as [e |]; [| contradiction]. exists e. split; [reflexivity |].
  exact (same_trans _ _ _ R T).
Qed.

(** With blank ends a view stops only where the machine halts. *)
Lemma vstep_halt m v p : vstep m blank_ends v = None -> step m (meaning p v blanks blanks) = None.
Proof.
  destruct v as [q d l r]. unfold vstep, step. cbn [toright rcells lcells vstate meaning state head tape rend lend blank_ends].
  destruct d.
  - rewrite Z.leb_refl, Z.sub_diag. destruct r as [| c rest]; cbn [take half length Nat.ltb Nat.leb nth Z.to_nat];
      [change (blanks (0 - 0)) with 0 |]; destruct (lookup m q _) as [[[w []] q'] |]; now try discriminate.
  - replace (p <=? p - 1)%Z with false by lia. replace (Z.to_nat (p - 1 - (p - 1))) with 0 by lia.
    destruct l as [| c rest]; cbn [take half length Nat.ltb Nat.leb nth];
      [change (blanks (0 - 0)) with 0 |]; destruct (lookup m q _) as [[[w []] q'] |]; now try discriminate.
Qed.

(** Past its cells a half with a blank end is 0, as [nth] says. *)
Lemma half_blanks l i : half l blanks i = nth i l 0.
Proof. unfold half. destruct (Nat.ltb_spec i (length l)); [reflexivity | now rewrite nth_overflow]. Qed.

Print Assumptions alikeb_alike.
