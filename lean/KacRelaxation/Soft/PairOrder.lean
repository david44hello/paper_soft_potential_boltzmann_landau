-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma sum_upper {n : ℕ} (f : Idx n → Idx n → ℝ≥0∞) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f i j) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  have h : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  rw [h, Finset.sum_filter]

private lemma sum_directed {n : ℕ} (f : Idx n → Idx n → ℝ≥0∞)
    (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) =
      ∑ i, ∑ j, f i j := by
  have hrev : (∑ i, ∑ j ∈ Finset.Ioi i, f j i) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [sum_upper (fun i j => f j i), Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  rw [hrev, sum_upper f, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, not_lt_of_ge hij.le]
  · subst j
    simp [hf]
  · simp [hij, not_lt_of_ge hij.le]

theorem pair_reorder {n : ℕ} (q : Idx n → Idx n → ℝ≥0∞)
    (hs : ∀ i j, i ≠ j → q i j = q j i) (e : Equiv.Perm (Idx n)) :
    (∑ i, ∑ j ∈ Finset.Ioi i, q (e i) (e j)) = ∑ i, ∑ j ∈ Finset.Ioi i, q i j := by
  let f : Idx n → Idx n → ℝ≥0∞ :=
    fun i j => if i < j then q i j else 0
  have hf : ∀ i, f i i = 0 := by
    intro i
    simp [f]
  calc
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (f (e i) (e j) + f (e j) (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      have hne : e i ≠ e j :=
        fun h => (Finset.mem_Ioi.mp hj).ne (e.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · simp [f, h, not_lt_of_ge h.le]
      · simp only [f, if_pos h, if_neg (not_lt_of_ge h.le), zero_add]
        exact hs (e i) (e j) hne
    _ = ∑ i, ∑ j, f (e i) (e j) :=
      sum_directed (fun i j => f (e i) (e j)) (fun i => hf (e i))
    _ = ∑ i, ∑ j, f (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (f (e i))
    _ = ∑ i, ∑ j, f i j :=
      Equiv.sum_comp e (fun i => ∑ j, f i j)
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, q i j :=
      (sum_upper q).symm

end KacRelaxation.Soft
