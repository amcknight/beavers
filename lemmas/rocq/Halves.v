(** Equal halves (`../KIND.md` 3.3): two halves of counted blocks that stand for the same cells at every point.

    A half becomes a list of [item]s, letters and powers, which is settled by the page's two rules and compared from
    the head outward. Proved here: what [equal_halves] calls equal is [alike] at every point of the context where
    no count is below 0 ([equal_halves_alike]). That it calls every such pair equal is the page's claim and is not
    proved; the page's eight examples get the page's answers ([the_page_examples]). *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine Frame Blocks.
Import ListNotations.
Open Scope nat_scope.

(** * Items *)

Inductive item := Letter (c : nat) | Power (u : list nat) (e : count).

Definition spelled (point : nat -> nat) (x : item) : list nat :=
  match x with Letter c => [c] | Power u e => copies u (Z.to_nat (value e point)) end.

Definition spell (point : nat -> nat) (l : list item) : list nat := flat_map (spelled point) l.

(** No power has a count below 0 at the point. *)
Definition whole (point : nat -> nat) (x : item) : Prop :=
  match x with Letter _ => True | Power _ e => (0 <= value e point)%Z end.
Definition good (point : nat -> nat) (l : list item) : Prop := Forall (whole point) l.

Lemma copies_plus u a b : copies u (a + b) = copies u a ++ copies u b.
Proof. induction a as [| a IH]; simpl; [reflexivity | now rewrite IH, app_assoc]. Qed.

Lemma copies_copies u k n : copies (copies u k) n = copies u (k * n).
Proof.
  induction n as [| n IH]; simpl; [now rewrite Nat.mul_0_r |].
  rewrite IH, <- copies_plus. f_equal. lia.
Qed.

Lemma copies_turned c u n : c :: copies (u ++ [c]) n = copies (c :: u) n ++ [c].
Proof. induction n as [| n IH]; simpl; [reflexivity |]. now rewrite <- !app_assoc, <- IH. Qed.

Lemma copies_zeros n : copies [0] n = zeros n.
Proof. induction n as [| n IH]; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma spell_letters point l : spell point (map Letter l) = l /\ good point (map Letter l).
Proof.
  induction l as [| x l [IH G]]; [split; [reflexivity | constructor] |].
  split; [simpl; f_equal; exact IH | constructor; [exact I | exact G]].
Qed.

Lemma spell_app point a b : spell point (a ++ b) = spell point a ++ spell point b.
Proof. apply flat_map_app. Qed.

(** * Settling (rotate and merge) *)

Definition same_word (u v : list nat) : bool := if list_eq_dec Nat.eq_dec u v then true else false.

(** A power put before a settled list: it merges with a power of the same word. *)
Definition cons_power (u : list nat) (e : count) (l : list item) : list item :=
  match l with
  | Power v f :: rest => if same_word u v then Power u (plus e f) :: rest else Power u e :: l
  | _ => Power u e :: l
  end.

Lemma cons_power_spell point u e l : (0 <= value e point)%Z -> good point l ->
  spell point (cons_power u e l) = spell point (Power u e :: l) /\ good point (cons_power u e l).
Proof.
  intros E G. unfold cons_power. destruct l as [| [c | v f] rest]; try (split; [reflexivity | now constructor]).
  unfold same_word. destruct (list_eq_dec Nat.eq_dec u v) as [<- |]; [| split; [reflexivity | now constructor]].
  inversion G as [| ? ? F G']; subst. cbn [whole] in F. split.
  - cbn [spell flat_map spelled]. rewrite value_plus, app_assoc, <- copies_plus. f_equal. f_equal. lia.
  - constructor; [cbn [whole]; rewrite value_plus; lia | exact G'].
Qed.

(** A letter put before a settled list: it goes through every power whose word ends with it, turning the word. *)
Fixpoint push_letter (c : nat) (l : list item) : list item :=
  match l with
  | Power u e :: rest =>
      match rev u with
      | x :: before => if x =? c then cons_power (c :: rev before) e (push_letter c rest) else Letter c :: l
      | [] => Letter c :: l
      end
  | _ => Letter c :: l
  end.

Lemma push_letter_spell point c : forall l, good point l ->
  spell point (push_letter c l) = c :: spell point l /\ good point (push_letter c l).
Proof.
  induction l as [| [d | u e] rest IH]; intro G; cbn [push_letter]; try (split; [reflexivity | now constructor]).
  destruct (rev u) as [| x before] eqn:R; [split; [reflexivity | now constructor] |].
  destruct (Nat.eqb_spec x c) as [-> |]; [| split; [reflexivity | now constructor]].
  inversion G as [| ? ? E G']; subst. cbn [whole] in E. destruct (IH G') as [S1 G1].
  destruct (cons_power_spell point (c :: rev before) e _ E G1) as [S2 G2]. split; [| exact G2].
  rewrite S2. unfold spell in *. cbn [flat_map spelled]. rewrite S1.
  assert (u = rev before ++ [c]) as -> by (rewrite <- (rev_involutive u), R; reflexivity).
  change (c :: flat_map (spelled point) rest) with ([c] ++ flat_map (spelled point) rest).
  rewrite app_assoc, <- copies_turned. reflexivity.
Qed.

Definition push (x : item) (l : list item) : list item :=
  match x with Letter c => push_letter c l | Power u e => cons_power u e l end.

Definition settle (l : list item) : list item := fold_right push [] l.

Lemma settle_spell point : forall l, good point l -> spell point (settle l) = spell point l /\ good point (settle l).
Proof.
  induction l as [| x l IH]; intro G; [now split |]. inversion G as [| ? ? W G']; subst.
  destruct (IH G') as [S1 G1]. cbn [settle fold_right]. fold (settle l). destruct x as [c | u e]; cbn [push].
  - destruct (push_letter_spell point c _ G1) as [S2 G2]. split; [| exact G2]. rewrite S2. simpl. now rewrite S1.
  - destruct (cons_power_spell point u e _ W G1) as [S2 G2]. split; [| exact G2]. rewrite S2. simpl. now rewrite S1.
Qed.

(** * The blank rule *)

Definition blank (x : item) : bool :=
  match x with Letter c => c =? 0 | Power u _ => same_word u [0] end.

(** Without the items at the far end that are only 0s. *)
Fixpoint strip (l : list item) : list item :=
  match l with
  | [] => []
  | x :: rest => match strip rest with [] => if blank x then [] else [x] | more => x :: more end
  end.

Lemma strip_spell point : forall l, good point l ->
  (exists n, spell point l = spell point (strip l) ++ zeros n) /\ good point (strip l).
Proof.
  induction l as [| x l IH]; intro G; [split; [now exists 0 | constructor] |].
  inversion G as [| ? ? W G']; subst. destruct (IH G') as [[n S1] G1]. cbn [strip].
  destruct (strip l) as [| y more] eqn:St.
  - destruct (blank x) eqn:B.
    + split; [| constructor]. simpl in S1. simpl. rewrite S1. destruct x as [c | u e]; cbn [blank spelled] in *.
      * apply Nat.eqb_eq in B as ->. now exists (S n).
      * unfold same_word in B. destruct (list_eq_dec Nat.eq_dec u [0]) as [-> |]; [| discriminate].
        exists (Z.to_nat (value e point) + n). unfold zeros. now rewrite copies_zeros, repeat_app.
    + split; [| now constructor]. exists n. simpl in *. now rewrite S1, app_nil_r.
  - split; [| now constructor]. exists n. change (spell point (x :: l)) with (spelled point x ++ spell point l).
    rewrite S1. change (spell point (x :: y :: more)) with (spelled point x ++ spell point (y :: more)).
    now rewrite app_assoc.
Qed.

Definition normal (s : side) (l : list item) : list item :=
  match s with Blank => strip (settle l) | Edge => settle l end.

Lemma normal_alike point s l : good point l -> alike s (spell point l) (spell point (normal s l)) /\ good point (normal s l).
Proof.
  intro G. destruct (settle_spell point l G) as [S1 G1]. unfold normal. destruct s.
  - destruct (strip_spell point _ G1) as [[n S2] G2]. split; [| exact G2]. exists 0, n.
    unfold zeros at 1. simpl. now rewrite app_nil_r, <- S1.
  - split; [now rewrite S1 | exact G1].
Qed.

(** * From blocks to items *)

(** The shortest word that [w] is copies of, and how many: tried from one letter up. *)
Fixpoint root_from (w : list nat) (k tries : nat) : list nat * nat :=
  match tries with
  | O => (w, 1)
  | S tries =>
      let u := firstn k w in
      let n := Nat.div (length w) k in
      if same_word (copies u n) w then (u, n) else root_from w (S k) tries
  end.

Definition root (w : list nat) : list nat * nat := root_from w 1 (length w).

Lemma root_copies w u n : root w = (u, n) -> copies u n = w.
Proof.
  unfold root. generalize 1, (length w). intros k tries. revert k.
  induction tries as [| tries IH]; intro k; cbn [root_from].
  - intros [= <- <-]. simpl. apply app_nil_r.
  - unfold same_word. destruct (list_eq_dec Nat.eq_dec _ w) as [E |]; [now intros [= <- <-] | apply IH].
Qed.

Definition items_of (b : block) : list item :=
  let (w, e) := b in
  match constant_of e with
  | Some c => map Letter (copies w (Z.to_nat c))
  | None => let (u, k) := root w in [Power u (times (Z.of_nat k) e)]
  end.

Definition items (h : blocks) : list item := flat_map items_of h.

(** No block of the half has a count below 0 at the point. *)
Definition counted (point : nat -> nat) (h : blocks) : Prop := Forall (fun b : block => (0 <= value (snd b) point)%Z) h.

Lemma items_spell point : forall h, counted point h -> spell point (items h) = cells h point /\ good point (items h).
Proof.
  induction h as [| [w e] h IH]; intro C; [split; [reflexivity | constructor] |]. inversion C as [| ? ? E C']; subst. cbn [snd] in E.
  destruct (IH C') as [S1 G1]. cbn [items flat_map cells]. fold (items h). rewrite spell_app, S1.
  assert (spell point (items_of (w, e)) = copies w (Z.to_nat (value e point)) /\ good point (items_of (w, e))) as [S2 G2].
  { cbn [items_of]. destruct (constant_of e) as [c |] eqn:K.
    - rewrite (constant_of_value e c point K). apply spell_letters.
    - destruct (root w) as [u k] eqn:R. apply root_copies in R. split.
      + cbn [spell flat_map spelled]. rewrite app_nil_r, value_times, <- R, copies_copies. f_equal. nia.
      + constructor; [cbn [whole]; rewrite value_times; nia | constructor]. }
  split; [now rewrite S2 | now apply Forall_app].
Qed.

(** * Comparing *)

(** Rounds of the comparison, and the cells one count may be written out as. Beyond either the answer is [lax]:
    [false] in every theorem, so that such a pair is not called equal, and [true] when a checker asks whether a
    line that failed would have passed with the limits lifted. *)
Definition patience : nat := 100 * 100 * 100.
Definition most_letters : Z := 100000.

Definition letters (u : list nat) (c : Z) : list item := map Letter (copies u (Z.to_nat c)).

Fixpoint compare (lax : bool) (s : side) (fuel : nat) (a b : list item) : bool :=
  match fuel with
  | O => lax
  | S fuel =>
      match a, b with
      | [], [] => true
      | Letter x :: a', Letter y :: b' => (x =? y) && compare lax s fuel a' b'
      | Power u d :: a', Power v e :: b' =>
          same_word u v &&
          match constant_of (minus d e) with
          | None => false
          | Some c =>
              if (c =? 0)%Z then compare lax s fuel a' b'
              else if (most_letters <? Z.abs c * Z.of_nat (length u))%Z then lax
              else if (0 <? c)%Z then compare lax s fuel (normal s (letters u c ++ a')) b'
              else compare lax s fuel a' (normal s (letters u (- c) ++ b'))
          end
      | _, _ => false
      end
  end.

(** Letters put back before a list and the list settled again: the same cells. *)
Lemma put_back point s u c l : good point l ->
  alike s (copies u (Z.to_nat c) ++ spell point l) (spell point (normal s (letters u c ++ l))) /\
  good point (normal s (letters u c ++ l)).
Proof.
  intro G. destruct (spell_letters point (copies u (Z.to_nat c))) as [S1 G1].
  destruct (normal_alike point s (letters u c ++ l) (proj2 (Forall_app _ _ _) (conj G1 G))) as [A G2].
  split; [| exact G2]. unfold letters in A. now rewrite spell_app, S1 in A.
Qed.

Lemma compare_alike point s fuel : forall a b, good point a -> good point b ->
  compare false s fuel a b = true -> alike s (spell point a) (spell point b).
Proof.
  induction fuel as [| fuel IH]; intros a b Ga Gb; [discriminate |]. cbn [compare].
  destruct a as [| [x | u d] a'], b as [| [y | v e] b']; try discriminate; [intros _; apply alike_refl | |];
    inversion Ga as [| ? ? Wa Ga']; inversion Gb as [| ? ? Wb Gb']; subst; intro C; apply andb_prop in C as [H C].
  - apply Nat.eqb_eq in H as ->. exact (alike_more s [y] _ _ (IH _ _ Ga' Gb' C)).
  - unfold same_word in H. destruct (list_eq_dec Nat.eq_dec u v) as [<- |]; [| discriminate]. clear H.
    destruct (constant_of (minus d e)) as [c |] eqn:K; [| discriminate].
    apply (constant_of_value _ _ point) in K. rewrite value_minus in K. cbn [whole] in Wa, Wb.
    change (spell point (Power u d :: a')) with (copies u (Z.to_nat (value d point)) ++ spell point a').
    change (spell point (Power u e :: b')) with (copies u (Z.to_nat (value e point)) ++ spell point b').
    destruct (Z.eqb_spec c 0) as [-> | N]; [| destruct (_ <? _ * _)%Z; [discriminate |]; destruct (Z.ltb_spec 0 c) as [P | P]].
    + replace (value d point) with (value e point) by lia. exact (alike_more s _ _ _ (IH _ _ Ga' Gb' C)).
    + destruct (put_back point s u c a' Ga') as [A G]. specialize (IH _ _ G Gb' C).
      replace (Z.to_nat (value d point)) with (Z.to_nat (value e point) + Z.to_nat c) by lia.
      rewrite copies_plus, <- app_assoc. exact (alike_more s _ _ _ (alike_trans s _ _ _ A IH)).
    + destruct (put_back point s u (- c) b' Gb') as [A G]. specialize (IH _ _ Ga' G C).
      replace (Z.to_nat (value e point)) with (Z.to_nat (value d point) + Z.to_nat (- c)) by lia.
      rewrite copies_plus, <- app_assoc.
      exact (alike_more s _ _ _ (alike_trans s _ _ _ IH (alike_sym s _ _ A))).
Qed.

(** * Equal halves *)

(** Every count of the half is entailed to be at least 0 (section 3.2). *)
Definition nonneg (lowers : list nat) (h : blocks) : bool := forallb (fun b : block => entailed lowers (snd b) 0) h.

Lemma nonneg_counted lowers h point : nonneg lowers h = true -> inside lowers point -> counted point h.
Proof.
  intros N I. apply Forall_forall. intros b B. unfold nonneg in N. rewrite forallb_forall in N.
  exact (entailed_holds _ _ _ _ (N b B) I).
Qed.

Definition equal_halves (lax : bool) (lowers : list nat) (s : side) (h h' : blocks) : bool :=
  nonneg lowers h && nonneg lowers h' && compare lax s patience (normal s (items h)) (normal s (items h')).

Theorem equal_halves_alike lowers s h h' point : equal_halves false lowers s h h' = true -> inside lowers point ->
  alike s (cells h point) (cells h' point).
Proof.
  unfold equal_halves. intros E I. apply andb_prop in E as [E C]. apply andb_prop in E as [N N'].
  destruct (items_spell point h (nonneg_counted _ _ _ N I)) as [S1 G1].
  destruct (items_spell point h' (nonneg_counted _ _ _ N' I)) as [S2 G2].
  destruct (normal_alike point s _ G1) as [A1 H1]. destruct (normal_alike point s _ G2) as [A2 H2].
  rewrite <- S1, <- S2.
  exact (alike_trans s _ _ _ A1 (alike_trans s _ _ _ (compare_alike point s _ _ _ H1 H2 C) (alike_sym s _ _ A2))).
Qed.

(** The table of section 3.3, with x for x0 and y for x1. *)
Example the_page_examples :
  let x := Count 0 [1%Z] in let y := Count 0 [0%Z; 1%Z] in let n c := Count c [] in let xn c := Count c [1%Z] in
  map (fun '(s, h, h') => equal_halves false [0; 0] s h h')
    [(Edge, [([1], x); ([1], one)], [([1], xn 1%Z)]);
     (Edge, [([1; 1], x)], [([1], Count 0 [2%Z])]);
     (Edge, [([1; 0], x); ([1], one)], [([1], one); ([0; 1], x)]);
     (Edge, [([1], xn 74%Z); ([1], one); ([2], one); ([1; 2], xn 72%Z)], [([1], xn 74%Z); ([1; 2], xn 73%Z)]);
     (Blank, [([1; 0], xn 1%Z)], [([1; 0], x); ([1], one)]);
     (Edge, [([1; 0], xn 1%Z)], [([1; 0], x); ([1], one)]);
     (Edge, [([1], x)], [([1], y)]);
     (Edge, [([1], x); ([2], one)], [([1], n 5%Z); ([2], one)])]
  = [true; true; true; true; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions equal_halves_alike.
