From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Sorted Sorting.Permutation.
Import ListNotations.

(* The specification: what it means for a list to be ordered. *)
(* Equivalently, the standard library definition specialized to Nat.le:
   Inductive Sorted : list nat -> Prop :=
   | sorted_nil : Sorted []
   | sorted_one : forall a, Sorted [a]
   | sorted_cons : forall a b l,
       Sorted (b :: l) -> a <= b -> Sorted (a :: b :: l).
*)
Definition Sorted : list nat -> Prop := LocallySorted Nat.le.

Definition sort_correct (algorithm : list nat -> list nat) : Prop :=
    forall l : list nat,
    Sorted (algorithm l) /\ Permutation (algorithm l) l.
