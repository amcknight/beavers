(** Reading the text of a NONHALT_LEMMAS line (`../KIND.md` section 1) into what [Opening.holds] checks.

    Nothing here is proved and nothing needs to be: the theorem of the kind is about the certificate that was read,
    whatever the text was. That the reading is the page's is a matter of the same answers as the other checkers. *)
From Coq Require Import Ascii String List Arith ZArith NArith Bool.
From Beaver Require Import Machine Frame Blocks Moves Proofs Opening.
Import ListNotations.
Open Scope char_scope.
Open Scope nat_scope.

(** Read, not of the form, or of the form and beyond what this checker counts. *)
#[universes(template)] Inductive got (A : Type) := Got (a : A) | Bad | Big.
Arguments Got {A} a.
Arguments Bad {A}.
Arguments Big {A}.

Definition of_option {A} (x : option A) : got A := match x with Some a => Got a | None => Bad end.

(** * Numbers and counts *)

Definition is (s : string) (t : text) : bool := if list_eq_dec ascii_dec t (list_ascii_of_string s) then true else false.

Definition pos (s : text) : option N := match plain_number s with Some 0%N => None | other => other end.

(** The text up to the first [c], and the text after it. *)
Fixpoint cut_at (c : ascii) (s : text) : option (text * text) :=
  match s with
  | [] => None
  | x :: more =>
      if Ascii.eqb x c then Some ([], more)
      else match cut_at c more with Some (a, b) => Some (x :: a, b) | None => None end
  end.

(** Cut before every sign: the first piece is what stands before the first sign. *)
Fixpoint pieces (s : text) : list text :=
  match s with
  | [] => [[]]
  | c :: more =>
      let ps := pieces more in
      if Ascii.eqb c "+" || Ascii.eqb c "-" then [] :: (c :: hd [] ps) :: tl ps else (c :: hd [] ps) :: tl ps
  end.

(** A term: a sign, a POS, a VAR. *)
Definition read_term (s : text) : option (nat * Z) :=
  match s with
  | sign :: body =>
      match split "x" body with
      | [coefficient; [digit]] =>
          match pos coefficient, within "0" 10 digit with
          | Some c, Some i => Some (i, if Ascii.eqb sign "-" then (- Z.of_N c)%Z else Z.of_N c)
          | _, _ => None
          end
      | _ => None
      end
  | [] => None
  end.

Fixpoint rising (from : nat) (terms : list (nat * Z)) : bool :=
  match terms with [] => true | (i, _) :: more => (from <=? i) && rising (S i) more end.

Definition coefficient_of (terms : list (nat * Z)) (i : nat) : Z :=
  match find (fun t => fst t =? i) terms with Some t => snd t | None => 0%Z end.

Definition with_terms (c : Z) (terms : list text) : option count :=
  match all_some (map read_term terms) with
  | Some ts =>
      if rising 0 ts then Some (Count c (map (coefficient_of ts) (seq 0 (S (list_max (map fst ts)) * (if ts then 0 else 1)))))
      else None
  | None => None
  end.

Definition read_count (s : text) : option count :=
  match pieces s with
  | [] :: ("-" :: number) :: terms => match pos number with Some c => with_terms (- Z.of_N c) terms | None => None end
  | first :: terms => match plain_number first with Some c => with_terms (Z.of_N c) terms | None => None end
  | [] => None
  end.

(** [-] for none, or things joined by commas. *)
Definition listed {A} (read : text -> option A) (s : text) : option (list A) :=
  if is "-" s then Some [] else all_some (map read (split "," s)).

(** * Halves and configurations *)

Definition read_word (k : nat) (s : text) : option (list nat) :=
  match s with [] => None | _ => all_some (map (within "0" (min k 10)) s) end.

Definition read_block (k : nat) (s : text) : option block :=
  match cut_at ":" s with
  | Some (w, e) => match read_word k w, read_count e with Some w, Some e => Some (w, e) | _, _ => None end
  | None => None
  end.

(** A half as it is kept: the block nearest the head first. The text is in tape order. *)
Definition read_half (k : nat) (leftward : bool) (s : text) : option blocks :=
  match listed (read_block k) s with
  | Some h => Some (if leftward then rev (map (fun b : block => (rev (fst b), snd b)) h) else h)
  | None => None
  end.

Definition read_head (s : text) : option (nat * bool) :=
  match s with
  | [q; ">"] => match within "A" 26 q with Some q => Some (q, true) | None => None end
  | ["<"; q] => match within "A" 26 q with Some q => Some (q, false) | None => None end
  | _ => None
  end.

Definition read_conf (k : nat) (s : text) : option (ends * conf) :=
  match split "|" s with
  | [(first :: l); h; r] =>
      match rev r with
      | last :: r' =>
          let side c blank edge := if Ascii.eqb c blank then Some Blank else if Ascii.eqb c edge then Some Edge else None in
          match side first "(" "[", side last ")" "]", read_half k true l, read_head h, read_half k false (rev r') with
          | Some le, Some re, Some l, Some (q, d), Some r => Some (Ends le re, Conf q d l r)
          | _, _, _, _, _ => None
          end
      | [] => None
      end
  | _ => None
  end.

(** * Proofs *)

(** The most single steps one move may name, the most a bound or a start value may be (they are counted in ones),
    and the most steps of the opening. *)
Definition most_steps : N := 100000.
Definition most_start : N := 100000.
Definition most_opening : N := 1000000000.

Definition small (l : list N) : bool := forallb (fun n => (n <=? most_start)%N) l.

Definition read_move (k : nat) (s : text) : got (proof -> proof) :=
  match s with
  | ["w"] => Got (Then Sweep)
  | ["f"] => Got (Then Turn)
  | "s" :: number =>
      match pos number with
      | Some n => if (most_steps <? n)%N then Big else Got (Then (Steps (N.to_nat n)))
      | None => Bad
      end
  | "=" :: halves =>
      match split "|" halves with
      | [l; r] => match read_half k true l, read_half k false r with Some l, Some r => Got (Then (Rewrite l r)) | _, _ => Bad end
      | _ => Bad
      end
  | "u" :: use =>
      match cut_at ":" use with
      | Some (j, rest) =>
          match cut_at "@" rest with
          | Some (args, halves) =>
              match plain_number j, listed read_count args, split "|" halves with
              | Some j, Some args, [l; r] =>
                  if (most_steps <? j)%N then Bad else
                  match read_half k true l, read_half k false r with
                  | Some l, Some r => Got (Use (N.to_nat j) args l r)
                  | _, _ => Bad
                  end
              | _, _, _ => Bad
              end
          | None => Bad
          end
      | None => Bad
      end
  | _ => Bad
  end.

(** A proof and the text after it. [in_node]: the ending [.] has the node's ARGS and a second [.]. *)
Fixpoint read_proof (k : nat) (in_node : bool) (fuel : nat) (s : text) : got (proof * text) :=
  match fuel with
  | O => Bad
  | S fuel =>
      match s with
      | "." :: rest =>
          if in_node then
            match cut_at "." rest with
            | Some (args, rest) => match listed read_count args with Some a => Got (Done (Some a), rest) | None => Bad end
            | None => Bad
            end
          else Got (Done None, rest)
      | "?" :: "x" :: digit :: "{" :: rest =>
          match within "0" 10 digit, read_proof k in_node fuel rest with
          | Some i, Got (first, "}" :: "{" :: rest) =>
              match read_proof k in_node fuel rest with
              | Got (second, "}" :: rest) => Got (Split i first second, rest)
              | Big => Big
              | _ => Bad
              end
          | _, Big => Big
          | _, _ => Bad
          end
      | _ =>
          match cut_at ";" s with
          | Some (mv, rest) =>
              match read_move k mv, read_proof k in_node fuel rest with
              | Got f, Got (p, rest) => Got (f p, rest)
              | Bad, _ | _, Bad => Bad
              | _, _ => Big
              end
          | None => Bad
          end
      end
  end.

Definition whole_proof (k : nat) (in_node : bool) (s : text) : got proof :=
  match read_proof k in_node (S (length s)) s with
  | Got (p, []) => Got p
  | Got _ | Bad => Bad
  | Big => Big
  end.

(** * Lemmas, the node, the line *)

Definition read_lowers (s : text) : got (list nat) :=
  match listed plain_number s with
  | Some l => if length l <=? 10 then if small l then Got (map N.to_nat l) else Big else Bad
  | None => Bad
  end.

(** One to four parts, filled to four with 0s. *)
Definition read_rank (s : text) : option (list count) :=
  match all_some (map read_count (split "," s)) with
  | Some r => if length r <=? 4 then Some (firstn 4 (r ++ [zero; zero; zero; zero])) else None
  | None => None
  end.

Definition same_ends (a b : ends) : bool :=
  match lend a, lend b, rend a, rend b with
  | Blank, Blank, Blank, Blank | Blank, Blank, Edge, Edge | Edge, Edge, Blank, Blank | Edge, Edge, Edge, Edge => true
  | _, _, _, _ => false
  end.

(** Two things read: a fault in either wins over a limit in the other. *)
Definition two {A B} (x : got A) (y : got B) : got (A * B) :=
  match x, y with
  | Got a, Got b => Got (a, b)
  | Bad, _ | _, Bad => Bad
  | _, _ => Big
  end.

Definition then_ {A B} (x : got A) (f : A -> got B) : got B := match x with Got a => f a | Bad => Bad | Big => Big end.

Definition read_lemma (k : nat) (s : text) : got lemma :=
  match split "/" s with
  | [lowers; rank; from; to; pf] =>
      match read_rank rank, read_conf k from, read_conf k to with
      | Some rank, Some (e, from), Some (e', to) =>
          if same_ends e e' then
            then_ (two (read_lowers lowers) (whole_proof k false pf)) (fun '(lowers, pf) => Got (Lemma lowers rank e from to pf))
          else Bad
      | _, _, _ => Bad
      end
  | _ => Bad
  end.

Fixpoint all_got {A} (l : list (got A)) : got (list A) :=
  match l with
  | [] => Got []
  | x :: l => then_ (two x (all_got l)) (fun '(x, l) => Got (x :: l))
  end.

(** The fields after the kind's name: S, start, lemmas, node. [k] is the number of symbols of the machine. *)
Definition read_certificate (k : nat) (steps start lemmas node : text) : got certificate :=
  match plain_number steps, listed plain_number start, split "/" node with
  | Some steps, Some start, [bounds; x; pf] =>
      match read_conf k x with
      | Some (e, x) =>
          if same_ends e blank_ends then
            then_ (two (two (read_lowers bounds) (if small start && (steps <=? most_opening)%N then Got start else Big))
                       (two (if is "-" lemmas then Got [] else all_got (map (read_lemma k) (split "&" lemmas)))
                            (whole_proof k true pf)))
              (fun '(bounds, start, (lemmas, pf)) => Got (Certificate lemmas bounds x pf steps (map N.to_nat start)))
          else Bad
      | None => Bad
      end
  | _, _, _ => Bad
  end.
