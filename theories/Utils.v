From Stdlib Require Import Lists.List Arith.PeanoNat.
From SortingExample Require Import SortSpec.
Import ListNotations.

Lemma sorted_prepend : forall a l,
    Forall (fun b => a <= b) l -> Sorted l -> Sorted (a :: l).
Proof.
  intros a [|b l] Hb Hs; [constructor |].
  inversion Hb; subst; constructor; assumption.
Qed.
