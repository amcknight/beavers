(** Turing machines as this library reads them: what a machine is, what a run is, and the machine text.

    The part to read before trusting a theorem about [never_halts] is short: [table], [lookup], [config], [step],
    [after] and [never_halts], and [show], which writes a machine as its text. Everything after them is proved. *)
From Coq Require Import Ascii String List Arith ZArith NArith Lia Bool.
Import ListNotations.
Open Scope nat_scope.

(** * What a machine is *)

(** An instruction: the symbol to write, whether the head moves right, the next state. State 0 is A. *)
Definition instruction := (nat * bool * nat)%type.

(** One row a state, one cell a symbol, [None] where the pair is undefined. *)
Definition table := list (list (option instruction)).

(** A pair past the rows or past the symbols of a row is undefined. *)
Definition lookup (m : table) (state symbol : nat) : option instruction :=
  nth symbol (nth state m []) None.

(** * What a run is *)

(** The state, the head's position and the symbol at every position. *)
Record config := Config { state : nat; head : Z; tape : Z -> nat }.

Definition write (t : Z -> nat) (at_ : Z) (symbol : nat) : Z -> nat :=
  fun z => if Z.eqb z at_ then symbol else t z.

(** One step; [None] when the machine halts, that is, when the pair it reads is undefined. *)
Definition step (m : table) (c : config) : option config :=
  match lookup m (state c) (tape c (head c)) with
  | None => None
  | Some (w, rightward, next) =>
      Some (Config next (if rightward then head c + 1 else head c - 1)%Z (write (tape c) (head c) w))
  end.

(** State A, the head at 0, a tape of 0s. *)
Definition start : config := Config 0 0%Z (fun _ => 0).

(** The configuration after [n] steps from [c]; [None] when the machine halts before. *)
Fixpoint after (m : table) (n : nat) (c : config) : option config :=
  match n with
  | O => Some c
  | S n => match step m c with None => None | Some d => after m n d end
  end.

(** The machine takes any number of steps. *)
Definition never_halts (m : table) : Prop := forall n, after m n start <> None.

(** * The machine text *)

Definition text := list ascii.

Definition letter (first : ascii) (n : nat) : ascii := ascii_of_nat (nat_of_ascii first + n).

Definition show_cell (c : option instruction) : text :=
  match c with
  | None => ["-"; "-"; "-"]
  | Some (w, rightward, next) => [letter "0" w; if rightward then "R" else "L"; letter "A" next]
  end%char.

Fixpoint joined (by_ : ascii) (parts : list text) : text :=
  match parts with
  | [] => []
  | [p] => p
  | p :: more => p ++ by_ :: joined by_ more
  end.

(** Rows joined by [_], three characters a symbol. *)
Definition show (m : table) : text := joined "_" (map (fun row => concat (map show_cell row)) m).

(** * Equal configurations *)

(** Without an axiom two tapes are compared position by position. *)
Definition same (c d : config) : Prop :=
  state c = state d /\ head c = head d /\ forall z, tape c z = tape d z.

Definition same_end (a b : option config) : Prop :=
  match a, b with
  | Some c, Some d => same c d
  | None, None => True
  | _, _ => False
  end.

Lemma same_refl c : same c c.
Proof. now repeat split. Qed.

Lemma same_sym c d : same c d -> same d c.
Proof. intros (A & B & C). now repeat split. Qed.

Lemma same_trans a b c : same a b -> same b c -> same a c.
Proof.
  intros (A & B & C) (D & E & F). split; [congruence | split; [congruence |]]. intro z. now rewrite C.
Qed.

Lemma same_end_trans a b c : same_end a b -> same_end b c -> same_end a c.
Proof. destruct a, b, c; simpl; try tauto. apply same_trans. Qed.

Lemma step_same m c d : same c d -> same_end (step m c) (step m d).
Proof.
  intros (Q & H & T). unfold step. rewrite Q, H, T.
  destruct (lookup m (state d) (tape d (head d))) as [[[w r] q] |]; [| exact I].
  split; [reflexivity | split; [reflexivity |]]. intro z. unfold write; simpl. now rewrite T.
Qed.

Lemma after_same m n : forall c d, same c d -> same_end (after m n c) (after m n d).
Proof.
  induction n as [| n IH]; intros c d E; [exact E |]. simpl.
  pose proof (step_same m c d E) as S1.
  destruct (step m c), (step m d); simpl in S1; try contradiction; [now apply IH | exact I].
Qed.

(** * Runs in two parts *)

Lemma after_plus m a : forall b c,
  after m (a + b) c = match after m a c with None => None | Some d => after m b d end.
Proof. induction a; intros b c; simpl; auto. destruct (step m c); auto. Qed.

Lemma after_one_more m n c : after m (S n) c = match after m n c with None => None | Some d => step m d end.
Proof.
  replace (S n) with (n + 1) by lia. rewrite after_plus. destruct (after m n c) as [d |]; [| reflexivity].
  simpl. now destruct (step m d).
Qed.

(** Never halting, said as halting is said: no number of steps ends at an undefined pair. *)
Lemma never_halts_no_halt m :
  never_halts m <-> forall n, ~ exists c, after m n start = Some c /\ step m c = None.
Proof.
  split.
  - intros N n (c & A & H). apply (N (S n)). rewrite after_one_more, A. exact H.
  - intros H n. induction n as [| n IH]; [discriminate |]. rewrite after_one_more.
    destruct (after m n start) as [c |] eqn:A; [| contradiction]. intro E. apply (H n). now exists c.
Qed.

(** * A table of given sizes *)

(** Every instruction of the table writes a symbol below [symbols] and goes to a state below [states]. A text with a
    target that has no row, such as [1RZ], fits only a number of states that takes the target in. *)
Definition fits (m : table) (states symbols : nat) : bool :=
  forallb (forallb (fun cell =>
    match cell with
    | Some (w, _, next) => (w <? symbols) && (next <? states)
    | None => true
    end)) m.

Lemma fits_lookup m states symbols q x w rightward next :
  fits m states symbols = true -> lookup m q x = Some (w, rightward, next) -> w < symbols /\ next < states.
Proof.
  intros F K. unfold lookup in K. unfold fits in F. rewrite forallb_forall in F.
  destruct (nth_in_or_default q m []) as [I | E]; [| rewrite E in K; now destruct x].
  specialize (F _ I). rewrite forallb_forall in F.
  destruct (nth_in_or_default x (nth q m []) None) as [J | E]; [| rewrite E in K; discriminate].
  specialize (F _ J). rewrite K in F. apply andb_prop in F as [A B]. now rewrite Nat.ltb_lt in A, B.
Qed.

(** A run that comes back to a configuration never ends. *)
Theorem repeat_never_halts m i j c d :
  i < j -> after m i start = Some c -> after m j start = Some d -> same c d -> never_halts m.
Proof.
  intros L I J E n. induction n as [n IH] using (well_founded_induction lt_wf). intro N.
  destruct (le_lt_dec n j) as [Le | Gt].
  - replace j with (n + (j - n)) in J by lia. rewrite after_plus, N in J. discriminate.
  - apply (IH (i + (n - j))); [lia |]. rewrite after_plus, I.
    replace n with (j + (n - j)) in N by lia. rewrite after_plus, J in N.
    pose proof (after_same m (n - j) c d E) as S1. rewrite N in S1.
    destruct (after m (n - j) c); simpl in S1; [contradiction | reflexivity].
Qed.

(** * Reading a machine text *)

Fixpoint split (at_ : ascii) (s : text) : list text :=
  match s with
  | [] => [[]]
  | x :: more =>
      if Ascii.eqb x at_ then [] :: split at_ more
      else match split at_ more with [] => [[x]] | p :: ps => (x :: p) :: ps end
  end.

Lemma split_some at_ s : split at_ s <> [].
Proof. destruct s; simpl; [discriminate |]. destruct (Ascii.eqb a at_); [discriminate |]. now destruct (split at_ s). Qed.

Lemma joined_cons by_ p more : more <> [] -> joined by_ (p :: more) = p ++ by_ :: joined by_ more.
Proof. destruct more; [congruence | reflexivity]. Qed.

Lemma split_joined at_ s : joined at_ (split at_ s) = s.
Proof.
  induction s as [| x s IH]; [reflexivity |]. simpl split.
  destruct (Ascii.eqb_spec x at_) as [-> | _].
  - rewrite joined_cons by apply split_some. now rewrite IH.
  - pose proof (split_some at_ s). destruct (split at_ s) as [| p ps]; [congruence |].
    rewrite <- IH. now destruct ps.
Qed.

Definition within (first : ascii) (size : nat) (c : ascii) : option nat :=
  let n := nat_of_ascii c - nat_of_ascii first in
  if (nat_of_ascii first <=? nat_of_ascii c) && (n <? size) then Some n else None.

Lemma within_letter first size c n : within first size c = Some n -> letter first n = c /\ n < size.
Proof.
  unfold within, letter. destruct (Nat.leb_spec (nat_of_ascii first) (nat_of_ascii c)); [| discriminate].
  destruct (Nat.ltb_spec (nat_of_ascii c - nat_of_ascii first) size); [| discriminate]. simpl. intros [= <-].
  split; [| assumption].
  replace (nat_of_ascii first + (nat_of_ascii c - nat_of_ascii first)) with (nat_of_ascii c) by lia.
  apply ascii_nat_embedding.
Qed.

(** A cell of a machine with [k] symbols, or [None] for text that is no cell. *)
Definition read_cell (k : nat) (a b c : ascii) : option (option instruction) :=
  if Ascii.eqb a "-" && Ascii.eqb b "-" && Ascii.eqb c "-" then Some None
  else match within "0" (min k 10) a, within "A" 26 c with
       | Some w, Some next =>
           if Ascii.eqb b "R" then Some (Some (w, true, next))
           else if Ascii.eqb b "L" then Some (Some (w, false, next)) else None
       | _, _ => None
       end.

Lemma read_cell_show k a b c x : read_cell k a b c = Some x -> show_cell x = [a; b; c].
Proof.
  unfold read_cell. destruct (_ && _ && _) eqn:D.
  - rewrite !andb_true_iff, !Ascii.eqb_eq in D. destruct D as [[-> ->] ->]. now intros [= <-].
  - destruct (within "0" _ a) as [w |] eqn:W; [| discriminate].
    destruct (within "A" 26 c) as [q |] eqn:Q; [| discriminate].
    apply within_letter in W as [W _]. apply within_letter in Q as [Q _].
    destruct (Ascii.eqb_spec b "R") as [-> |]; [| destruct (Ascii.eqb_spec b "L") as [-> |]; [| discriminate]];
      intros [= <-]; cbn [show_cell]; now rewrite W, Q.
Qed.

(** A row of exactly [n] cells. *)
Fixpoint read_row (k n : nat) (s : text) : option (list (option instruction)) :=
  match n, s with
  | O, [] => Some []
  | S n, a :: b :: c :: more =>
      match read_cell k a b c, read_row k n more with Some x, Some xs => Some (x :: xs) | _, _ => None end
  | _, _ => None
  end.

Lemma read_row_show k n : forall s row, read_row k n s = Some row -> concat (map show_cell row) = s.
Proof.
  induction n; intros s row; destruct s as [| a [| b [| c s]]]; simpl; try discriminate; [now intros [= <-] |].
  destruct (read_cell k a b c) as [x |] eqn:X; [| discriminate].
  destruct (read_row k n s) as [xs |] eqn:Y; [| discriminate]. intros [= <-]. simpl.
  now rewrite (read_cell_show _ _ _ _ _ X), (IHn _ _ Y).
Qed.

Fixpoint read_rows (k : nat) (pieces : list text) : option table :=
  match pieces with
  | [] => Some []
  | p :: ps => match read_row k k p, read_rows k ps with Some r, Some rs => Some (r :: rs) | _, _ => None end
  end.

Lemma read_rows_show k ps : forall m, read_rows k ps = Some m -> map (fun row => concat (map show_cell row)) m = ps.
Proof.
  induction ps as [| p ps IH]; simpl; intros m; [now intros [= <-] |].
  destruct (read_row k k p) as [r |] eqn:R; [| discriminate].
  destruct (read_rows k ps) as [rs |] eqn:T; [| discriminate]. intros [= <-]. simpl.
  now rewrite (read_row_show _ _ _ _ R), (IH _ eq_refl).
Qed.

(** The number of symbols is a third of the first row; a first row of no cells is no machine. *)
Definition read_machine (s : text) : option table :=
  let pieces := split "_" s in
  let k := Nat.div (List.length (hd [] pieces)) 3 in
  if k =? 0 then None else read_rows k pieces.

(** What was read is what the text says. *)
Theorem read_machine_show s m : read_machine s = Some m -> show m = s.
Proof.
  unfold read_machine. destruct (Nat.eqb _ 0); [discriminate |]. intro R. apply read_rows_show in R.
  unfold show. rewrite R. apply split_joined.
Qed.

(** * The line of a certificate *)

Fixpoint digits (s : text) (sofar : N) : option N :=
  match s with
  | [] => Some sofar
  | c :: s => match within "0" 10 c with Some d => digits s (sofar * 10 + N.of_nat d) | None => None end
  end.

(** A plain number: [0], or digits of which the first is not 0. *)
Definition plain_number (s : text) : option N :=
  match s with
  | [] => None
  | ["0"%char] => Some 0%N
  | c :: _ => if Ascii.eqb c "0" then None else digits s 0
  end.

(** Every one of a list read, or none. *)
Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | x :: l => match x, all_some l with Some x, Some l => Some (x :: l) | _, _ => None end
  end.

Definition tab : ascii := "009".

Inductive answer := Accept | Refuse | Limit.

(** A line whose first field reads as a machine begins with that machine's text. *)
Lemma line_of_fields line machine others m : split tab line = machine :: others -> others <> [] ->
  read_machine machine = Some m -> line = show m ++ tab :: joined tab others.
Proof.
  intros F O M. rewrite (read_machine_show _ _ M), <- (split_joined tab line), F. now apply joined_cons.
Qed.

(** The start of every line: the text of a machine, a tab, the kind's name. [Some] of the machine and of the fields
    after the name, when the line starts so. *)
Definition header (kind line : text) : option (table * list text) :=
  match split tab line with
  | machine :: name :: fields =>
      if list_eq_dec ascii_dec name kind
      then match read_machine machine with Some m => Some (m, fields) | None => None end
      else None
  | _ => None
  end.

Lemma header_line kind line m fields : header kind line = Some (m, fields) ->
  line = show m ++ tab :: joined tab (kind :: fields).
Proof.
  unfold header. destruct (split tab line) as [| machine [| name rest]] eqn:F; try discriminate.
  destruct (list_eq_dec ascii_dec name kind) as [-> |]; [| discriminate].
  destruct (read_machine machine) as [x |] eqn:M; [| discriminate]. intro E. injection E as -> ->.
  now apply (line_of_fields line machine).
Qed.

(** * The mirror image *)

(** Left and right swapped in every instruction. *)
Definition turned (i : instruction) : instruction := let '(w, rightward, next) := i in (w, negb rightward, next).
Definition mirror (m : table) : table := map (map (option_map turned)) m.

Lemma lookup_mirror m q r : lookup (mirror m) q r = option_map turned (lookup m q r).
Proof.
  unfold lookup, mirror. change (@nil (option instruction)) with (map (option_map turned) []) at 1.
  rewrite map_nth. change (@None instruction) with (option_map turned None) at 1. now rewrite map_nth.
Qed.

Definition flip (c : config) : config := Config (state c) (- head c) (fun z => tape c (- z)%Z).

Lemma step_mirror m c : same_end (step (mirror m) (flip c)) (option_map flip (step m c)).
Proof.
  unfold step. rewrite lookup_mirror. cbn [flip state head tape]. rewrite Z.opp_involutive.
  destruct (lookup m (state c) (tape c (head c))) as [[[w r] q] |]; [| exact I].
  cbn [option_map turned flip state head tape]. split; [reflexivity | split; [destruct r; cbn; lia |]].
  intro z. unfold write; cbn. destruct (Z.eqb_spec z (- head c)), (Z.eqb_spec (- z) (head c)); try lia; reflexivity.
Qed.

Lemma after_mirror m n : forall c, same_end (after (mirror m) n (flip c)) (option_map flip (after m n c)).
Proof.
  induction n as [| n IH]; intro c; [apply same_refl |]. simpl. pose proof (step_mirror m c) as S1.
  destruct (step m c) as [c' |], (step (mirror m) (flip c)) as [d |]; simpl in S1; try contradiction; [| exact I].
  exact (same_end_trans _ _ _ (after_same (mirror m) n d (flip c') S1) (IH c')).
Qed.

(** A machine halts when its mirror image does. *)
Lemma mirror_never_halts m : never_halts (mirror m) -> never_halts m.
Proof.
  intros H n E. apply (H n).
  assert (same start (flip start)) as S0 by (repeat split).
  pose proof (same_end_trans _ _ _ (after_same (mirror m) n _ _ S0) (after_mirror m n start)) as T.
  rewrite E in T. now destruct (after (mirror m) n start).
Qed.
