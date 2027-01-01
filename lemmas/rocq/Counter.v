(** The page's example 7.3 (`../KIND.md`): a counter proved by two lemmas that use each other, written out by
    hand as [Proofs.v] reads it and checked by computing. A left half is written with the block nearest the head
    first, so the page's [1:1,3:0+2x0] is [[([3], 2x0); ([1], 1)]] here, and a rank has its four parts. *)
From Coq Require Import List Arith ZArith NArith Bool.
From Beaver Require Import Machine Frame Blocks Halves Rank Moves Proofs Opening.
Import ListNotations.
Open Scope nat_scope.

(** [1RB0RB---0LA_2LA---1RC---_3RB3RC1LC1LC] *)
Definition counter : table :=
  [[Some (1, true, 1); Some (0, true, 1); None; Some (0, false, 0)];
   [Some (2, false, 0); None; Some (1, true, 2); None];
   [Some (3, true, 1); Some (3, true, 2); Some (1, false, 2); Some (1, false, 2)]].

(** [c + a x0 + b x1] *)
Definition k (c a b : Z) : count := Count c [a; b].

(** [0,0/2+2x0+2x1,1+2x1/[1:1,3:0+2x0|C>|0:0+2x1,2:1]/[3:2+2x0+2x1|C>|-]/
     ?x1{s1;=1:1,3:0+2x0|1:1;w;s1;=3:1|1:1+2x0;w;.}{u1:0+1x0,0+1x1@-|2:1;u0:0+1x0+1x1,0@-|-;.}] *)
Definition lemma0 : lemma :=
  Lemma [0; 0] [k 2 2 2; k 1 0 2; zero; zero] open
    (Conf 2 true [([3], k 0 2 0); ([1], one)] [([0], k 0 0 2); ([2], one)]) (Conf 2 true [([3], k 2 2 2)] [])
    (Split 1
       (Then (Steps 1) (Then (Rewrite [([3], k 0 2 0); ([1], one)] [([1], one)]) (Then Sweep (Then (Steps 1)
          (Then (Rewrite [([3], one)] [([1], k 1 2 0)]) (Then Sweep (Done None)))))))
       (Use 1 [k 0 1 0; k 0 0 1] [] [([2], one)] (Use 0 [k 0 1 1; zero] [] [] (Done None)))).

(** [0,1/1+2x0+2x1,0+2x1/[1:1,3:0+2x0|C>|0:0+2x1]/[1:1,3:0+2x0+2x1|C>|-]/
     s2;=1:1,3:1+2x0|2:1,0:-2+2x1;w;s4;u0:0,0+1x0@1:1|0:-2+2x1;?x1{.}{u1:1+1x0,-1+1x1@-|-;.}] *)
Definition lemma1 : lemma :=
  Lemma [0; 1] [k 1 2 2; k 0 0 2; zero; zero] open
    (Conf 2 true [([3], k 0 2 0); ([1], one)] [([0], k 0 0 2)]) (Conf 2 true [([3], k 0 2 2); ([1], one)] [])
    (Then (Steps 2) (Then (Rewrite [([3], k 1 2 0); ([1], one)] [([2], one); ([0], k (-2) 0 2)]) (Then Sweep (Then (Steps 4)
       (Use 0 [zero; k 0 1 0] [([1], one)] [([0], k (-2) 0 2)]
          (Split 1 (Done None) (Use 1 [k 1 1 0; k (-1) 0 1] [] [] (Done None)))))))).

Definition lemmas : list lemma := [lemma0; lemma1].

(** [0/(1:1,3:1+2x0|B>|-)/s1;=1:1,3:1+2x0|2:1;w;s4;u0:0,0+1x0@1:1|-;s1;.1+1x0.] *)
Definition node : conf := Conf 1 true [([3], Count 1 [2%Z]); ([1], one)] [].
Definition node_proof : proof :=
  Then (Steps 1) (Then (Rewrite [([3], Count 1 [2%Z]); ([1], one)] [([2], one)]) (Then Sweep (Then (Steps 4)
    (Use 0 [zero; Count 0 [1%Z]] [([1], one)] [] (Then (Steps 1) (Done (Some [Count 1 [1%Z]]))))))).

Example both_lemmas_check : lemma_ok counter lemmas false 0 lemma0 && lemma_ok counter lemmas false 1 lemma1 = true.
Proof. vm_compute. reflexivity. Qed.

Example the_node_checks : node_ok counter lemmas false [0] node node_proof = true.
Proof. vm_compute. reflexivity. Qed.

(** So the node at any x0 comes to the node at another, with no halt. *)
Example the_counter_goes_on : forall p, inside [0] p ->
  exists q, inside [0] q /\ reaches counter blank_ends 1 (at_ node p) (at_ node q).
Proof.
  apply (node_goes_on counter lemmas [0] node node_proof); [| exact the_node_checks].
  intros [| [| [| i]]] lem; cbn; intros [= <-]; pose proof both_lemmas_check as B; apply andb_prop in B; tauto.
Qed.

(** And it can refuse: the node's ending at 2 + x0, and lemma 1 using itself at its own arguments. *)
Example a_wrong_ending_is_refused :
  node_ok counter lemmas false [0] node
    (Then (Steps 1) (Then (Rewrite [([3], Count 1 [2%Z]); ([1], one)] [([2], one)]) (Then Sweep (Then (Steps 4)
       (Use 0 [zero; Count 0 [1%Z]] [([1], one)] [] (Then (Steps 1) (Done (Some [Count 2 [1%Z]])))))))) = false.
Proof. vm_compute. reflexivity. Qed.

Example no_descent_is_refused :
  lemma_ok counter lemmas false 1
    (Lemma [0; 1] [k 1 2 2; k 0 0 2; zero; zero] open (lfrom lemma1) (lto lemma1)
       (Use 1 [k 0 1 0; k 0 0 1] [] [] (Done None))) = false.
Proof. vm_compute. reflexivity. Qed.

(** The whole line: after 5 steps from the blank tape the machine is the node at x0 = 0. So it never halts. *)
Definition whole_line : certificate := Certificate lemmas [0] node node_proof 5 [0].

Example the_line_holds : holds false counter whole_line = true.
Proof. vm_compute. reflexivity. Qed.

Theorem the_counter_never_halts : never_halts counter.
Proof. exact (lemmas_never_halts counter whole_line the_line_holds). Qed.

(** One step fewer, and the opening is refused. *)
Example a_wrong_opening_is_refused : holds false counter (Certificate lemmas [0] node node_proof 4 [0]) = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions the_counter_never_halts.
