-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussianPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem ordered_comparison {n : ℕ} (q : Idx n → Idx n → ℝ) (a : Idx n → Idx n → ℝ)
    (hdiag : ∀ i, 0 ≤ a i i) (h : ∀ i j, i < j → q i j ≤ a i j + a j i) :
    (∑ i, ∑ j ∈ Finset.Ioi i, q i j) ≤ ∑ i, ∑ j, a i j := by
  have hIoi (i : Idx n) :
      Finset.Ioi i = Finset.univ.filter (fun j : Idx n => i < j) := by
    ext j
    simp [Finset.mem_Ioi]
  have hswap :
      (∑ i : Idx n, ∑ j : Idx n, if i < j then a j i else 0) =
      ∑ i : Idx n, ∑ j : Idx n, if j < i then a i j else 0 := by
    rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j ∈ Finset.Ioi i, q i j) ≤
        ∑ i, ∑ j ∈ Finset.Ioi i, (a i j + a j i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.sum_le_sum fun j hj => ?_
      exact h i j (Finset.mem_Ioi.mp hj)
    _ = (∑ i : Idx n, ∑ j : Idx n, if i < j then a i j else 0) +
        (∑ i : Idx n, ∑ j : Idx n, if i < j then a j i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hIoi i, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ∑ i, ∑ j, a i j := by
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hji
      · simp [hij, not_lt_of_ge hij.le]
      · subst j
        simpa using hdiag i
      · simp [hji, not_lt_of_ge hji.le]

end KacRelaxation.Soft
