(** Tapes of counted blocks: what NONHALT_LEMMAS writes.

    A [conf] is a view whose halves are blocks, a word and how often it stands there, the count a whole number that
    may grow with variables. At a point of its context it is a view of [Frame.v] ([at_]). Proved here: what
    "entailed" gives ([entailed_holds]) and taking a cell from a half ([take_block_take]). The moves are in
    [Moves.v]. `../KIND.md` sections 2, 3.1, 3.2 and 4. *)
From Coq Require Import List Arith ZArith Lia Bool.
From Beaver Require Import Machine Frame.
Import ListNotations.
Open Scope nat_scope.

(** * Counts *)

(** A constant and a coefficient for each of x0, x1, ... as far as they are written. *)
Record count := Count { constant : Z; coefficients : list Z }.

(** A point gives every variable a value; [sum ks i] is the part of x_i onward. *)
Fixpoint sum (ks : list Z) (i : nat) (point : nat -> nat) : Z :=
  match ks with [] => 0 | k :: ks => k * Z.of_nat (point i) + sum ks (S i) point end%Z.

Definition value (e : count) (point : nat -> nat) : Z := (constant e + sum (coefficients e) 0 point)%Z.

(** A context is the lower bounds of x0, x1, ...; a variable past them has the bound 0. *)
Definition lowest (lowers : list nat) : nat -> nat := fun i => nth i lowers 0.
Definition inside (lowers : list nat) (point : nat -> nat) : Prop := forall i, lowest lowers i <= point i.

(** "e >= c is entailed" (section 2): no coefficient is negative, and e at the lower bounds is at least c. *)
Definition entailed (lowers : list nat) (e : count) (c : Z) : bool :=
  forallb (fun k => 0 <=? k)%Z (coefficients e) && (c <=? value e (lowest lowers))%Z.

Lemma sum_grows ks : forall i low point, (forall j, low j <= point j) ->
  forallb (fun k => 0 <=? k)%Z ks = true -> (sum ks i low <= sum ks i point)%Z.
Proof.
  induction ks as [| k ks IH]; intros i low point L N; [reflexivity |]. simpl in N. apply andb_prop in N as [K N].
  apply Z.leb_le in K. cbn [sum]. specialize (IH (S i) low point L N). specialize (L i). nia.
Qed.

Lemma entailed_holds lowers e c point : entailed lowers e c = true -> inside lowers point -> (c <= value e point)%Z.
Proof.
  unfold entailed, value. intros E I. apply andb_prop in E as [N C]. apply Z.leb_le in C.
  pose proof (sum_grows (coefficients e) 0 _ _ I N). unfold value in C. lia.
Qed.

Definition is_zero (e : count) : bool := (constant e =? 0)%Z && forallb (fun k => k =? 0)%Z (coefficients e).

Lemma sum_of_zeros ks : forall i point, forallb (fun k => k =? 0)%Z ks = true -> sum ks i point = 0%Z.
Proof.
  induction ks as [| k ks IH]; intros i point Z0; [reflexivity |]. simpl in Z0. apply andb_prop in Z0 as [K Z0].
  apply Z.eqb_eq in K. cbn [sum]. rewrite (IH _ _ Z0). lia.
Qed.

Lemma is_zero_value e point : is_zero e = true -> value e point = 0%Z.
Proof.
  unfold is_zero, value. intro Z0. apply andb_prop in Z0 as [C K]. apply Z.eqb_eq in C.
  rewrite (sum_of_zeros _ _ _ K). lia.
Qed.

(** Sums, multiples and differences of counts. *)
Fixpoint plus_ks (a b : list Z) : list Z :=
  match a with
  | [] => b
  | x :: a' => match b with [] => a | y :: b' => (x + y)%Z :: plus_ks a' b' end
  end.

Definition plus (d e : count) : count := Count (constant d + constant e) (plus_ks (coefficients d) (coefficients e)).
Definition times (k : Z) (e : count) : count := Count (k * constant e) (map (Z.mul k) (coefficients e)).
Definition minus (d e : count) : count := plus d (times (-1) e).

Lemma sum_plus a : forall b i point, sum (plus_ks a b) i point = (sum a i point + sum b i point)%Z.
Proof.
  induction a as [| x a IH]; intros b i point; [reflexivity |]. destruct b as [| y b]; cbn [plus_ks sum]; [lia |].
  rewrite IH. lia.
Qed.

Lemma sum_times k ks : forall i point, sum (map (Z.mul k) ks) i point = (k * sum ks i point)%Z.
Proof. induction ks as [| x ks IH]; intros i point; cbn [map sum]; [lia | rewrite IH; lia]. Qed.

Lemma value_plus d e point : value (plus d e) point = (value d point + value e point)%Z.
Proof. unfold value, plus. cbn [constant coefficients]. rewrite sum_plus. lia. Qed.

Lemma value_times k e point : value (times k e) point = (k * value e point)%Z.
Proof. unfold value, times. cbn [constant coefficients]. rewrite sum_times. lia. Qed.

Lemma value_minus d e point : value (minus d e) point = (value d point - value e point)%Z.
Proof. unfold minus. rewrite value_plus, value_times. lia. Qed.

(** The value of a count with no variable. *)
Definition constant_of (e : count) : option Z :=
  if forallb (fun k => k =? 0)%Z (coefficients e) then Some (constant e) else None.

Lemma constant_of_value e c point : constant_of e = Some c -> value e point = c.
Proof.
  unfold constant_of, value. destruct (forallb _ (coefficients e)) eqn:K; [| discriminate]. intros [= <-].
  rewrite (sum_of_zeros _ _ _ K). lia.
Qed.

Definition one : count := Count 1 [].
Definition less_one (e : count) : count := Count (constant e - 1) (coefficients e).

(** * Blocks, halves and configurations *)

(** A word, its cells the nearest to the head first, and its count. *)
Definition block := (list nat * count)%type.

(** The blocks of a half, the nearest to the head first. *)
Definition blocks := list block.

(** The cells of a half at a point. A count below 0 stands for no copy: 3.2 keeps counts from being so. *)
Fixpoint cells (h : blocks) (point : nat -> nat) : list nat :=
  match h with
  | [] => []
  | (w, e) :: h => copies w (Z.to_nat (value e point)) ++ cells h point
  end.

Record conf := Conf { cstate : nat; cright : bool; lblocks : blocks; rblocks : blocks }.

Definition at_ (c : conf) (point : nat -> nat) : view :=
  View (cstate c) (cright c) (cells (lblocks c) point) (cells (rblocks c) point).

(** * Taking a cell from a half (section 4) *)

Fixpoint take_block (lowers : list nat) (s : side) (h : blocks) : option (nat * blocks) :=
  match h with
  | [] => match s with Blank => Some (0, []) | Edge => None end
  | (w, e) :: rest =>
      if is_zero e then take_block lowers s rest
      else match w with
           | [] => None
           | c :: more =>
               if entailed lowers e 1
               then Some (c, (if more then [] else [(more, one)]) ++ (w, less_one e) :: rest)
               else None
           end
  end.

Lemma take_block_take lowers s point : inside lowers point -> forall h c rest,
  take_block lowers s h = Some (c, rest) -> take s (cells h point) = Some (c, cells rest point).
Proof.
  intro I. induction h as [| [w e] h IH]; intros c rest; cbn [take_block].
  - destruct s; [| discriminate]. now intros [= <- <-].
  - destruct (is_zero e) eqn:Z0.
    + intro T. cbn [cells]. rewrite (is_zero_value e point Z0). now apply IH.
    + destruct w as [| x more]; [discriminate |]. destruct (entailed lowers e 1) eqn:E; [| discriminate].
      intros [= <- <-]. pose proof (entailed_holds _ _ _ _ E I) as V. cbn [cells].
      replace (Z.to_nat (value e point)) with (S (Z.to_nat (value (less_one e) point)))
        by (unfold value, less_one in *; cbn [constant coefficients]; lia).
      cbn [copies app take]. f_equal. f_equal. rewrite <- app_assoc.
      destruct more; [reflexivity |]. cbn [app cells]. change (Z.to_nat (value one point)) with 1.
      cbn [copies]. now rewrite app_nil_r.
Qed.

(** The first block of a half that does not have the count 0, and the blocks after it. *)
Fixpoint first_block (h : blocks) : option (block * blocks) :=
  match h with
  | [] => None
  | (w, e) :: rest => if is_zero e then first_block rest else Some ((w, e), rest)
  end.

Lemma first_block_cells point : forall h w e rest,
  first_block h = Some ((w, e), rest) -> cells h point = copies w (Z.to_nat (value e point)) ++ cells rest point.
Proof.
  induction h as [| [w' e'] h IH]; intros w e rest; cbn [first_block]; [discriminate |].
  destruct (is_zero e') eqn:Z0.
  - intro F. cbn [cells]. rewrite (is_zero_value _ point Z0). now apply IH.
  - now intros [= <- <- <-].
Qed.

(** * Putting counts for variables (section 2) *)

Definition zero : count := Count 0 [].

Fixpoint put_ks (ks : list Z) (i : nat) (args : list count) : count :=
  match ks with [] => zero | k :: ks => plus (times k (nth i args zero)) (put_ks ks (S i) args) end.

(** [e] with every x_i replaced by [args]'s count number i, all at once; a variable past them by 0. *)
Definition put (e : count) (args : list count) : count := plus (Count (constant e) []) (put_ks (coefficients e) 0 args).

(** The point the arguments make of a point. *)
Definition values (args : list count) (point : nat -> nat) : nat -> nat :=
  fun i => Z.to_nat (value (nth i args zero) point).

Definition natural (point : nat -> nat) (args : list count) : Prop := Forall (fun a => (0 <= value a point)%Z) args.

Lemma natural_nth point args i : natural point args -> (0 <= value (nth i args zero) point)%Z.
Proof.
  intro N. destruct (nth_in_or_default i args zero) as [I | ->]; [| now cbv].
  unfold natural in N. rewrite Forall_forall in N. now apply N.
Qed.

Lemma value_put e args point : natural point args -> value (put e args) point = value e (values args point).
Proof.
  intro N. unfold put. rewrite value_plus. unfold value at 1 3. cbn [constant coefficients sum].
  enough (forall i, value (put_ks (coefficients e) i args) point = sum (coefficients e) i (values args point)) as G
    by (rewrite G; lia).
  induction (coefficients e) as [| k ks IH]; intro i; cbn [put_ks sum]; [reflexivity |].
  rewrite value_plus, value_times, IH. pose proof (natural_nth point args i N).
  replace (Z.of_nat (values args point i)) with (value (nth i args zero) point) by (unfold values; lia). lia.
Qed.

Definition put_blocks (h : blocks) (args : list count) : blocks := map (fun b : block => (fst b, put (snd b) args)) h.

Lemma cells_put h args point : natural point args -> cells (put_blocks h args) point = cells h (values args point).
Proof. intro N. induction h as [| [w e] h IH]; [reflexivity |]. cbn [put_blocks map cells fst snd]. now rewrite value_put, <- IH. Qed.

Definition put_conf (c : conf) (args : list count) : conf :=
  Conf (cstate c) (cright c) (put_blocks (lblocks c) args) (put_blocks (rblocks c) args).

Lemma at_put c args point : natural point args -> at_ (put_conf c args) point = at_ c (values args point).
Proof. intro N. unfold at_, put_conf. cbn [cstate cright lblocks rblocks]. now rewrite !cells_put. Qed.

(** Each argument is entailed to be at least the bound of its variable, and there is one for each. *)
Fixpoint bounded (lowers : list nat) (args : list count) (bounds : list nat) : bool :=
  match args, bounds with
  | [], [] => true
  | a :: args, b :: bounds => entailed lowers a (Z.of_nat b) && bounded lowers args bounds
  | _, _ => false
  end.

Lemma bounded_inside lowers point : inside lowers point -> forall args bounds,
  bounded lowers args bounds = true -> natural point args /\ inside bounds (values args point).
Proof.
  intro I. induction args as [| a args IH]; intros [| b bounds]; cbn [bounded]; try discriminate.
  - intros _. split; [constructor | intros [| i]; cbn; lia].
  - intro B. apply andb_prop in B as [A B]. destruct (IH _ B) as [N In]. pose proof (entailed_holds _ _ _ _ A I).
    split; [constructor; [lia | exact N] |]. intros [| i]; [unfold lowest, values; cbn [nth]; lia | apply In].
Qed.

(** * One variable at its bound, or above it (section 4.7) *)

Fixpoint fix_ks (ks : list Z) (i : nat) (b : Z) : Z * list Z :=
  match ks, i with
  | [], _ => (0%Z, [])
  | k :: ks, O => ((k * b)%Z, 0%Z :: ks)
  | k :: ks, S i => let (c, rest) := fix_ks ks i b in (c, k :: rest)
  end.

(** [e] with x_i replaced by the constant [b]. *)
Definition fixed (i b : nat) (e : count) : count :=
  let (c, ks) := fix_ks (coefficients e) i (Z.of_nat b) in Count (constant e + c) ks.

Lemma value_fixed i b e point : point i = b -> value (fixed i b e) point = value e point.
Proof.
  intro P. unfold fixed, value. destruct (fix_ks (coefficients e) i (Z.of_nat b)) as [c ks] eqn:F. cbn [constant coefficients].
  enough (forall ks0 i0 j c0 ks1, point (j + i0) = b -> fix_ks ks0 i0 (Z.of_nat b) = (c0, ks1) ->
          sum ks0 j point = (c0 + sum ks1 j point)%Z) as G by (rewrite (G _ i 0 _ _ P F); lia).
  induction ks0 as [| k ks0 IH]; intros i0 j c0 ks1 Pj; cbn [fix_ks]; [now intros [= <- <-] |]. destruct i0 as [| i0].
  - intros [= <- <-]. cbn [sum]. rewrite Nat.add_0_r in Pj. rewrite Pj. lia.
  - destruct (fix_ks ks0 i0 (Z.of_nat b)) as [c' rest] eqn:F'. intros [= <- <-]. cbn [sum].
    rewrite (IH i0 (S j) c' rest); [lia | now rewrite <- Pj, Nat.add_succ_r | exact F'].
Qed.

Definition fixed_blocks (i b : nat) (h : blocks) : blocks := map (fun x : block => (fst x, fixed i b (snd x))) h.

Lemma cells_fixed i b h point : point i = b -> cells (fixed_blocks i b h) point = cells h point.
Proof. intro P. induction h as [| [w e] h IH]; [reflexivity |]. cbn [fixed_blocks map cells fst snd]. now rewrite value_fixed, <- IH. Qed.

Definition fixed_conf (i b : nat) (c : conf) : conf :=
  Conf (cstate c) (cright c) (fixed_blocks i b (lblocks c)) (fixed_blocks i b (rblocks c)).

Lemma at_fixed i b c point : point i = b -> at_ (fixed_conf i b c) point = at_ c point.
Proof. intro P. unfold at_, fixed_conf. cbn [cstate cright lblocks rblocks]. now rewrite !cells_fixed. Qed.

(** The bound of x_i one higher. *)
Fixpoint raise (lowers : list nat) (i : nat) : list nat :=
  match lowers, i with
  | [], _ => []
  | b :: rest, O => S b :: rest
  | b :: rest, S i => b :: raise rest i
  end.

Lemma raise_inside lowers i point : inside lowers point -> lowest lowers i < point i -> inside (raise lowers i) point.
Proof.
  unfold inside, lowest. revert i point. induction lowers as [| b rest IH]; intros i point I L j; [destruct j; cbn; lia |].
  destruct i as [| i]; cbn [raise].
  - destruct j as [| j]; [exact L | apply (I (S j))].
  - destruct j as [| j]; [apply (I 0) |]. cbn [nth].
    exact (IH i (fun k => point (S k)) (fun k => I (S k)) L j).
Qed.

Print Assumptions take_block_take.
