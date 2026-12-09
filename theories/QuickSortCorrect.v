From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From SortingExample Require Import SortSpec Utils QuickSort.
Import ListNotations.

Example quick_sort_example :
    quick_sort [3; 1; 4; 1; 5; 2] = [1; 1; 2; 3; 4; 5].
Proof. reflexivity. Qed.

Example quick_sort_empty : quick_sort [] = [].
Proof. reflexivity. Qed.

Example quick_sort_duplicates : quick_sort [2; 2; 2] = [2; 2; 2].
Proof. reflexivity. Qed.

Lemma filter_partition_permutation : forall (p : nat -> bool) l,
    Permutation (filter p l ++ filter (fun x => negb (p x)) l) l.
Proof.
  intros p l; induction l as [|a t IH]; simpl; [constructor |].
  destruct (p a); simpl.
  - apply perm_skip; exact IH.
  - eapply perm_trans; [apply Permutation_sym, Permutation_middle |].
    apply perm_skip; exact IH.
Qed.

Lemma sorted_pivot_app : forall l r pivot,
    Sorted l -> Sorted r ->
    Forall (fun x => x <= pivot) l ->
    Forall (fun x => pivot <= x) r ->
    Sorted (l ++ pivot :: r).
Proof.
  induction l as [|a t IH]; intros r pivot Hl Hr Hlo Hhi; simpl.
  - apply sorted_prepend; assumption.
  - inversion Hlo; subst.
    destruct t as [|b t].
    + simpl; constructor; [apply sorted_prepend; assumption | assumption].
    + simpl; inversion Hl; subst; constructor; [apply IH; assumption | assumption].
Qed.

Lemma quick_sort_fuel_correct : forall fuel l,
    length l <= fuel ->
    Sorted (quick_sort_fuel fuel l) /\ Permutation (quick_sort_fuel fuel l) l.
Proof.
  induction fuel as [|fuel IH]; intros l Hlen.
  - destruct l; [split; constructor | simpl in Hlen; lia].
  - destruct l as [|pivot t]; [split; constructor |].
    simpl in Hlen; simpl.
    pose proof (filter_length (fun x => x <=? pivot) t) as Hlo.
    cbn beta in Hlo.
    assert (Llo : length (filter (fun x => x <=? pivot) t) <= fuel).
    { lia. }
    destruct (IH (filter (fun x => x <=? pivot) t) Llo) as [Sl Pl].
    destruct (IH (filter (fun x => negb (x <=? pivot)) t) ltac:(lia)) as [Sr Pr].
    split.
    + apply sorted_pivot_app; try assumption.
      * eapply Permutation_Forall; [apply Permutation_sym; exact Pl |].
        apply Forall_forall; intros x Hx.
        apply filter_In in Hx; destruct Hx as [_ Hx].
        now apply Nat.leb_le.
      * eapply Permutation_Forall; [apply Permutation_sym; exact Pr |].
        apply Forall_forall; intros x Hx.
        apply filter_In in Hx; destruct Hx as [_ Hx].
        apply Bool.negb_true_iff in Hx; apply Nat.leb_gt in Hx; lia.
    + eapply perm_trans.
      * apply Permutation_app; [exact Pl | apply perm_skip; exact Pr].
      * eapply perm_trans; [apply Permutation_sym, Permutation_middle |].
        apply perm_skip, filter_partition_permutation.
Qed.

Theorem quick_sort_correct_proof : sort_correct quick_sort.
Proof.
  intros l; unfold quick_sort; apply quick_sort_fuel_correct; lia.
Qed.

Print Assumptions quick_sort_correct_proof.
