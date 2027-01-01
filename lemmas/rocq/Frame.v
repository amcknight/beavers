(** A stretch of tape with the head in it, and what lies beyond its two ends: the ground NONHALT_LEMMAS stands on.

    A [view] is a state, a direction and the cells on each side of a cut, the nearest first. An end is [Blank] (all 0
    beyond) or an [Edge] (any cells beyond). [reaches] is the claim of a lemma of the kind at one point: whatever lies
    beyond the edges, the machine comes from one view to the other with the same cells beyond. Proved here: one step
    ([vstep_reaches]), a turn ([vturn_reaches]), the same cells written another way ([alike_reaches]), a claim used
    inside a longer tape ([frame]) and a word crossed any number of times ([sweep], [sweep_run_reaches]).
    `../KIND.md` sections 3.1, 4.1 to 4.3 and 9. *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine.
Import ListNotations.
Open Scope nat_scope.

(** * Views and what they stand for *)

Inductive side := Blank | Edge.
Record ends := Ends { lend : side; rend : side }.

(** For [toright] the head is on the first cell of [rcells] (the page's [Q>]), else on the first of [lcells] ([<Q]). *)
Record view := View { vstate : nat; toright : bool; lcells : list nat; rcells : list nat }.

(** Cell [i] of a half, counted from the cut: the cells written, then those beyond. *)
Definition half (l : list nat) (beyond : nat -> nat) (i : nat) : nat :=
  if i <? length l then nth i l 0 else beyond (i - length l).

(** The configuration a view is, with the cut before position [p] and [bl], [br] beyond its ends. *)
Definition meaning (p : Z) (v : view) (bl br : nat -> nat) : config :=
  Config (vstate v) (if toright v then p else p - 1)%Z
    (fun z => if (p <=? z)%Z then half (rcells v) br (Z.to_nat (z - p)) else half (lcells v) bl (Z.to_nat (p - 1 - z))).

(** Beyond a blank end every cell is 0. *)
Definition fitting (e : ends) (bl br : nat -> nat) : Prop :=
  (lend e = Blank -> forall i, bl i = 0) /\ (rend e = Blank -> forall i, br i = 0).

(** From [v] the machine comes to [w] after at least [k] steps, with no halt, whatever lies beyond the edges. *)
Definition reaches (m : table) (e : ends) (k : nat) (v w : view) : Prop :=
  forall bl br, fitting e bl br -> forall p, exists n q,
    k <= n /\ same_end (after m n (meaning p v bl br)) (Some (meaning q w bl br)).

Lemma half_first x l b : half (x :: l) b 0 = x.
Proof. reflexivity. Qed.

Lemma half_next x l b i : half (x :: l) b (S i) = half l b i.
Proof. reflexivity. Qed.

Lemma half_app l more b i : half (l ++ more) b i = half l (half more b) i.
Proof.
  unfold half. rewrite app_length.
  destruct (Nat.ltb_spec i (length l)) as [A | A].
  - destruct (Nat.ltb_spec i (length l + length more)); [| lia]. now apply app_nth1.
  - rewrite app_nth2 by lia.
    destruct (Nat.ltb_spec i (length l + length more)), (Nat.ltb_spec (i - length l) (length more)); try lia;
      try reflexivity; f_equal; lia.
Qed.

(** * Taking the cell the head faces *)

Definition take (s : side) (l : list nat) : option (nat * list nat) :=
  match l, s with
  | c :: rest, _ => Some (c, rest)
  | [], Blank => Some (0, [])
  | [], Edge => None
  end.

Lemma take_half s l c rest b : take s l = Some (c, rest) -> (s = Blank -> forall i, b i = 0) ->
  half l b 0 = c /\ forall i, half l b (S i) = half rest b i.
Proof.
  destruct l as [| x l]; simpl.
  - destruct s; [| discriminate]. intros [= <- <-] Z0. unfold half; simpl. split; [now apply Z0 | intro i].
    now rewrite !Z0.
  - intros [= <- <-] _. split; [reflexivity | intro i; reflexivity].
Qed.

(** * One step *)

Definition vstep (m : table) (e : ends) (v : view) : option view :=
  if toright v then
    match take (rend e) (rcells v) with
    | None => None
    | Some (c, rest) =>
        match lookup m (vstate v) c with
        | None => None
        | Some (w, true, q) => Some (View q true (w :: lcells v) rest)
        | Some (w, false, q) => Some (View q false (lcells v) (w :: rest))
        end
    end
  else
    match take (lend e) (lcells v) with
    | None => None
    | Some (c, rest) =>
        match lookup m (vstate v) c with
        | None => None
        | Some (w, true, q) => Some (View q true (w :: rest) (rcells v))
        | Some (w, false, q) => Some (View q false rest (w :: rcells v))
        end
    end.

(** Where the cut is after a step: it follows the head when the head goes on in its direction. *)
Definition cut_after (v w : view) (p : Z) : Z :=
  match toright v, toright w with
  | true, true => p + 1
  | false, false => p - 1
  | _, _ => p
  end%Z.

Lemma vstep_step m e v w bl br p : vstep m e v = Some w -> fitting e bl br ->
  same_end (step m (meaning p v bl br)) (Some (meaning (cut_after v w p) w bl br)).
Proof.
  intros V [FL FR]. destruct v as [q d l r]. unfold vstep in V. cbn [toright rcells lcells vstate] in V.
  destruct d.
  - destruct (take (rend e) r) as [[c rest] |] eqn:T; [| discriminate].
    destruct (take_half _ _ _ _ br T FR) as [H0 HS].
    unfold step. cbn [meaning state head tape vstate toright rcells lcells].
    rewrite Z.leb_refl, Z.sub_diag. cbn [Z.to_nat]. rewrite H0.
    destruct (lookup m q c) as [[[x [|]] q'] |]; [| | discriminate]; injection V as <-;
      cbn [cut_after toright meaning vstate lcells rcells]; (split; [reflexivity | split; [reflexivity |]]);
      intro z; unfold write; cbn [cut_after toright meaning vstate lcells rcells tape state head];
      destruct (Z.eqb_spec z p) as [-> | N].
    + destruct (Z.leb_spec (p + 1) p); [lia |]. replace (Z.to_nat (p + 1 - 1 - p)) with 0 by lia. reflexivity.
    + destruct (Z.leb_spec p z), (Z.leb_spec (p + 1) z); try lia.
      * replace (Z.to_nat (z - p)) with (S (Z.to_nat (z - (p + 1)))) by lia. apply HS.
      * replace (Z.to_nat (p + 1 - 1 - z)) with (S (Z.to_nat (p - 1 - z))) by lia. reflexivity.
    + rewrite Z.leb_refl, Z.sub_diag. reflexivity.
    + destruct (Z.leb_spec p z); [| reflexivity].
      replace (Z.to_nat (z - p)) with (S (Z.to_nat (z - p) - 1)) by lia. rewrite half_next. apply HS.
  - destruct (take (lend e) l) as [[c rest] |] eqn:T; [| discriminate].
    destruct (take_half _ _ _ _ bl T FL) as [H0 HS].
    unfold step. cbn [meaning state head tape vstate toright rcells lcells].
    destruct (Z.leb_spec p (p - 1)); [lia |]. replace (Z.to_nat (p - 1 - (p - 1))) with 0 by lia. rewrite H0.
    destruct (lookup m q c) as [[[x [|]] q'] |]; [| | discriminate]; injection V as <-;
      cbn [cut_after toright meaning vstate lcells rcells]; (split; [reflexivity | split; [cbn; lia |]]);
      intro z; unfold write; cbn [cut_after toright meaning vstate lcells rcells tape state head];
      destruct (Z.eqb_spec z (p - 1)) as [-> | N].
    + destruct (Z.leb_spec p (p - 1)); [lia |]. replace (Z.to_nat (p - 1 - (p - 1))) with 0 by lia. reflexivity.
    + destruct (Z.leb_spec p z); [reflexivity |].
      replace (Z.to_nat (p - 1 - z)) with (S (Z.to_nat (p - 1 - z) - 1)) by lia. rewrite half_next. apply HS.
    + destruct (Z.leb_spec (p - 1) (p - 1)); [| lia]. rewrite Z.sub_diag. reflexivity.
    + destruct (Z.leb_spec p z), (Z.leb_spec (p - 1) z); try lia.
      * replace (Z.to_nat (z - (p - 1))) with (S (Z.to_nat (z - p))) by lia. reflexivity.
      * replace (Z.to_nat (p - 1 - z)) with (S (Z.to_nat (p - 1 - 1 - z))) by lia. apply HS.
Qed.

(** * Claims, one after another *)

Lemma reaches_stay m e v : reaches m e 0 v v.
Proof. intros bl br _ p. exists 0, p. split; [lia | apply same_refl]. Qed.

Lemma reaches_fewer m e j k v w : j <= k -> reaches m e k v w -> reaches m e j v w.
Proof. intros L R bl br F p. destruct (R bl br F p) as (n & q & A & B). exists n, q. split; [lia | exact B]. Qed.

Lemma reaches_then m e j k u v w : reaches m e j u v -> reaches m e k v w -> reaches m e (j + k) u w.
Proof.
  intros R1 R2 bl br F p. destruct (R1 bl br F p) as (n1 & q1 & A1 & B1).
  destruct (R2 bl br F q1) as (n2 & q2 & A2 & B2). exists (n1 + n2), q2. split; [lia |].
  rewrite after_plus. destruct (after m n1 (meaning p u bl br)) as [c |]; [| contradiction].
  exact (same_end_trans _ _ _ (after_same m n2 _ _ B1) B2).
Qed.

Lemma vstep_reaches m e v w : vstep m e v = Some w -> reaches m e 1 v w.
Proof.
  intros V bl br F p. exists 1, (cut_after v w p). split; [lia |]. simpl.
  pose proof (vstep_step m e v w bl br p V F) as S1. now destruct (step m (meaning p v bl br)).
Qed.

(** * A turn: the same configuration, written from the other side of the head's cell *)

Definition vturn (e : ends) (v : view) : option view :=
  if toright v then
    match take (rend e) (rcells v) with
    | Some (c, rest) => Some (View (vstate v) false (c :: lcells v) rest)
    | None => None
    end
  else
    match take (lend e) (lcells v) with
    | Some (c, rest) => Some (View (vstate v) true rest (c :: rcells v))
    | None => None
    end.

(** Where the cut is after a turn: on the other side of the head's cell. *)
Definition cut_turned (v : view) (p : Z) : Z := if toright v then (p + 1)%Z else (p - 1)%Z.

Lemma vturn_same e v w bl br p : vturn e v = Some w -> fitting e bl br ->
  same (meaning p v bl br) (meaning (cut_turned v p) w bl br).
Proof.
  intros V [FL FR]. destruct v as [q d l r]. unfold vturn in V. unfold cut_turned.
  cbn [toright rcells lcells vstate] in *. destruct d.
  - destruct (take (rend e) r) as [[c rest] |] eqn:T; [| discriminate]. injection V as <-.
    destruct (take_half _ _ _ _ br T FR) as [H0 HS].
    split; [reflexivity | split; [simpl; lia |]]. intro z. cbn [meaning tape lcells rcells].
    destruct (Z.leb_spec p z), (Z.leb_spec (p + 1) z); try lia.
    + replace (Z.to_nat (z - p)) with (S (Z.to_nat (z - (p + 1)))) by lia. apply HS.
    + replace (Z.to_nat (z - p)) with 0 by lia. replace (Z.to_nat (p + 1 - 1 - z)) with 0 by lia. exact H0.
    + replace (Z.to_nat (p + 1 - 1 - z)) with (S (Z.to_nat (p - 1 - z))) by lia. reflexivity.
  - destruct (take (lend e) l) as [[c rest] |] eqn:T; [| discriminate]. injection V as <-.
    destruct (take_half _ _ _ _ bl T FL) as [H0 HS].
    split; [reflexivity | split; [reflexivity |]]. intro z. cbn [meaning tape lcells rcells].
    destruct (Z.leb_spec p z), (Z.leb_spec (p - 1) z); try lia.
    + replace (Z.to_nat (z - (p - 1))) with (S (Z.to_nat (z - p))) by lia. reflexivity.
    + replace (Z.to_nat (z - (p - 1))) with 0 by lia. replace (Z.to_nat (p - 1 - z)) with 0 by lia. now rewrite H0.
    + replace (Z.to_nat (p - 1 - z)) with (S (Z.to_nat (p - 1 - 1 - z))) by lia. apply HS.
Qed.

Lemma vturn_reaches m e v w : vturn e v = Some w -> reaches m e 0 v w.
Proof. intros V bl br F p. exists 0, (cut_turned v p). split; [lia | exact (vturn_same e v w bl br p V F)]. Qed.

(** * The same cells, written another way *)

Definition zeros (n : nat) : list nat := repeat 0 n.

(** At an edge the same cells; at a blank end the same but for 0s at the far end (section 3.3). *)
Definition alike (s : side) (l l' : list nat) : Prop :=
  match s with Edge => l = l' | Blank => exists a b, l ++ zeros a = l' ++ zeros b end.

Lemma alike_refl s l : alike s l l.
Proof. destruct s; [now exists 0, 0 | reflexivity]. Qed.

Lemma alike_sym s l l' : alike s l l' -> alike s l' l.
Proof. destruct s; [intros (a & b & E); now exists b, a | easy]. Qed.

Lemma alike_trans s l1 l2 l3 : alike s l1 l2 -> alike s l2 l3 -> alike s l1 l3.
Proof.
  destruct s; [| congruence]. intros (a & b & E) (c & d & F). exists (a + c), (d + b). unfold zeros in *.
  rewrite !repeat_app, !app_assoc, E, <- F, <- !app_assoc, <- !repeat_app. f_equal. f_equal. lia.
Qed.

Lemma alike_more s p l l' : alike s l l' -> alike s (p ++ l) (p ++ l').
Proof. destruct s; [intros (a & b & E); exists a, b; now rewrite <- !app_assoc, E | congruence]. Qed.

Lemma half_zeros l a b i : (forall j, b j = 0) -> half (l ++ zeros a) b i = half l b i.
Proof.
  intro Z0. unfold half, zeros. rewrite app_length, repeat_length.
  destruct (Nat.ltb_spec i (length l)) as [A | A].
  - destruct (Nat.ltb_spec i (length l + a)); [| lia]. now apply app_nth1.
  - rewrite !Z0. destruct (Nat.ltb_spec i (length l + a)); [| reflexivity]. rewrite app_nth2 by lia. apply nth_repeat.
Qed.

Lemma alike_half s l l' b : alike s l l' -> (s = Blank -> forall j, b j = 0) -> forall i, half l b i = half l' b i.
Proof.
  destruct s; [| now intros ->]. intros (x & y & E) Z0 i. specialize (Z0 eq_refl).
  now rewrite <- (half_zeros l x b i Z0), E, half_zeros.
Qed.

Lemma alike_same e q d l r l' r' bl br p : alike (lend e) l l' -> alike (rend e) r r' -> fitting e bl br ->
  same (meaning p (View q d l r) bl br) (meaning p (View q d l' r') bl br).
Proof.
  intros L R [FL FR]. split; [reflexivity | split; [reflexivity |]]. intro z. cbn [meaning tape lcells rcells].
  destruct (p <=? z)%Z; [now apply (alike_half _ _ _ _ R) | now apply (alike_half _ _ _ _ L)].
Qed.

Theorem alike_reaches m e q d l r l' r' : alike (lend e) l l' -> alike (rend e) r r' ->
  reaches m e 0 (View q d l r) (View q d l' r').
Proof. intros L R bl br F p. exists 0, p. split; [lia | exact (alike_same e q d l r l' r' bl br p L R F)]. Qed.

(** * Framing: a claim holds inside a longer tape *)

(** What a claim's end allows of the tape it is used in: a blank end only a blank end and nothing more. *)
Definition allows (inner outer : side) (more : list nat) : Prop := inner = Blank -> outer = Blank /\ more = [].

Lemma meaning_app p q d l r L R bl br :
  same (meaning p (View q d l r) (half L bl) (half R br)) (meaning p (View q d (l ++ L) (r ++ R)) bl br).
Proof.
  split; [reflexivity | split; [reflexivity |]]. intro z. cbn [meaning tape lcells rcells].
  destruct (p <=? z)%Z; now rewrite half_app.
Qed.

Theorem frame m e e' k q d l r q' d' l' r' L R :
  reaches m e k (View q d l r) (View q' d' l' r') -> allows (lend e) (lend e') L -> allows (rend e) (rend e') R ->
  reaches m e' k (View q d (l ++ L) (r ++ R)) (View q' d' (l' ++ L) (r' ++ R)).
Proof.
  intros H AL AR bl br [FL FR] p.
  assert (fitting e (half L bl) (half R br)) as F.
  { split; intros B i.
    - destruct (AL B) as [B' ->]. unfold half; simpl. rewrite Nat.sub_0_r. now apply FL.
    - destruct (AR B) as [B' ->]. unfold half; simpl. rewrite Nat.sub_0_r. now apply FR. }
  destruct (H _ _ F p) as (n & p' & A & B). exists n, p'. split; [exact A |].
  pose proof (after_same m n _ _ (same_sym _ _ (meaning_app p q d l r L R bl br))) as S1.
  apply (same_end_trans _ _ _ S1).
  destruct (after m n (meaning p (View q d l r) (half L bl) (half R br))) as [c |]; [| contradiction].
  exact (same_trans _ _ _ B (meaning_app p' q' d' l' r' L R bl br)).
Qed.

(** * A sweep: a word crossed as often as it stands there *)

(** A view by the half in front of the head and the half behind it. *)
Definition facing (q : nat) (d : bool) (front behind : list nat) : view :=
  if d then View q true behind front else View q false front behind.

Definition front (v : view) : list nat := if toright v then rcells v else lcells v.
Definition behind (v : view) : list nat := if toright v then lcells v else rcells v.

Lemma facing_view v : facing (vstate v) (toright v) (front v) (behind v) = v.
Proof. now destruct v as [q [|] l r]. Qed.

Definition open : ends := Ends Edge Edge.
Definition blank_ends : ends := Ends Blank Blank.

(** Nothing but 0s beyond an end. *)
Definition blanks : nat -> nat := fun _ => 0.

Lemma blanks_fit e : fitting e blanks blanks.
Proof. now split. Qed.

Lemma frame_facing m e k q d f b q' f' b' F B :
  reaches m open k (facing q d f b) (facing q' d f' b') ->
  reaches m e k (facing q d (f ++ F) (b ++ B)) (facing q' d (f' ++ F) (b' ++ B)).
Proof. destruct d; intro H; apply (frame m open e); try exact H; intros [=]. Qed.

(** [n] copies of a word. *)
Fixpoint copies (w : list nat) (n : nat) : list nat :=
  match n with O => [] | S n => w ++ copies w n end.

Lemma copies_end w n : copies w n ++ w = w ++ copies w n.
Proof. induction n as [| n IH]; simpl; [now rewrite app_nil_r | rewrite <- app_assoc, IH; reflexivity]. Qed.

(** When the machine crosses [u] alone and leaves [v] behind in the state it came in, it crosses any number. *)
Theorem sweep m e k q d u v : reaches m open k (facing q d u []) (facing q d [] v) ->
  forall n f b, reaches m e 0 (facing q d (copies u n ++ f) b) (facing q d f (copies v n ++ b)).
Proof.
  intros W n. induction n as [| n IH]; intros f b; [apply reaches_stay |].
  cbn [copies]. rewrite <- app_assoc.
  pose proof (frame_facing m e k q d u [] q [] v (copies u n ++ f) b W) as One. cbn [app] in One.
  apply (reaches_fewer m e 0 (k + 0)); [lia |]. apply (reaches_then m e k 0 _ _ _ One).
  replace ((v ++ copies v n) ++ b) with (copies v n ++ v ++ b); [exact (IH f (v ++ b)) |].
  rewrite app_assoc. f_equal. apply copies_end.
Qed.

(** The head has left the word in front of it, going the way [d]. *)
Definition gone (d : bool) (v : view) : bool :=
  match front v with [] => Bool.eqb (toright v) d | _ :: _ => false end.

(** The run on one word: steps until the head has left it, at most [fuel] of them. What is behind the head then. *)
Fixpoint sweep_run (m : table) (q : nat) (d : bool) (fuel : nat) (v : view) : option (list nat) :=
  if gone d v then (if vstate v =? q then Some (behind v) else None)
  else match fuel with
       | O => None
       | S fuel => match vstep m open v with None => None | Some w => sweep_run m q d fuel w end
       end.

Lemma sweep_run_reaches m q d fuel : forall v left,
  sweep_run m q d fuel v = Some left -> reaches m open 0 v (facing q d [] left).
Proof.
  assert (forall v left, gone d v = true -> (if vstate v =? q then Some (behind v) else None) = Some left ->
          reaches m open 0 v (facing q d [] left)) as Done.
  { intros v left G. unfold gone in G. destruct (front v) eqn:Fr; [| discriminate]. apply eqb_prop in G.
    destruct (Nat.eqb_spec (vstate v) q) as [Q |]; [| discriminate]. intros [= <-].
    rewrite <- (facing_view v) at 1. rewrite Fr, G, Q. apply reaches_stay. }
  induction fuel as [| fuel IH]; intros v left; cbn [sweep_run]; destruct (gone d v) eqn:G; try discriminate;
    try now apply Done.
  destruct (vstep m open v) as [w |] eqn:V; [| discriminate]. intro R.
  apply (reaches_fewer m open 0 (1 + 0)); [lia |].
  exact (reaches_then m open 1 0 v w _ (vstep_reaches _ _ _ _ V) (IH w left R)).
Qed.

Print Assumptions sweep_run_reaches.
