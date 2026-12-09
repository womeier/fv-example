# Rocq Sorting Example

A minimal Rocq project containing merge sort and quicksort with correctness proofs.


## Specification

The output must be nondecreasing and contain exactly the input elements, including duplicates:

```coq
Inductive Permutation : list A -> list A -> Prop :=
| perm_nil : Permutation [] []
| perm_skip : forall x l l',
    Permutation l l' -> Permutation (x :: l) (x :: l')
| perm_swap : forall x y l,
    Permutation (y :: x :: l) (x :: y :: l)
| perm_trans : forall l l' l'',
    Permutation l l' -> Permutation l' l'' -> Permutation l l''.

Inductive Sorted : list nat -> Prop :=
| sorted_nil : Sorted []
| sorted_one : forall a, Sorted [a]
| sorted_cons : forall a b l,
    Sorted (b :: l) -> a <= b -> Sorted (a :: b :: l).


Definition sort_correct (algorithm : list nat -> list nat) : Prop :=
    forall l : list nat,
    Sorted (algorithm l) /\ Permutation (algorithm l) l.
```

## Files

- [`theories/SortSpec.v`](theories/SortSpec.v): specification of sorting.
- [`theories/Utils.v`](theories/Utils.v): shared helpers used by both correctness proofs.
- [`theories/MergeSort.v`](theories/MergeSort.v): merge-sort implementation.
- [`theories/MergeSortCorrect.v`](theories/MergeSortCorrect.v): the complete correctness proof of merge-sort.
- [`theories/QuickSort.v`](theories/QuickSort.v): quicksort implementation.
- [`theories/QuickSortCorrect.v`](theories/QuickSortCorrect.v): the correctness proof of quicksort.

The files compile and don't require additional axioms: the proof is complete and correct.


## Setup

With Nix installed and flakes enabled, build the project:

```sh
nix develop
make
```
