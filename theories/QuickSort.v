From Stdlib Require Import Lists.List Arith.PeanoNat.
Import ListNotations.

(* The head is the pivot; equal elements go into the lower partition. *)
Fixpoint quick_sort_fuel (fuel : nat) (l : list nat) : list nat :=
  match fuel, l with
  | 0, _ => l
  | S fuel', [] => []
  | S fuel', pivot :: t =>
      quick_sort_fuel fuel' (filter (fun x => x <=? pivot) t) ++
      pivot :: quick_sort_fuel fuel' (filter (fun x => negb (x <=? pivot)) t)
  end.

(* Length bounds the recursion depth even for unbalanced partitions. *)
Definition quick_sort (l : list nat) : list nat :=
  quick_sort_fuel (length l) l.
