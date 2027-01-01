-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem single_cost_le (e : Edge) (u : X → ℝ) :
    cost e u ≤ angularForm 0 1 1 u := by
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hlt : min (e 0) (e 1) < max (e 0) (e 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  let i := min (e 0) (e 1)
  let j := max (e 0) (e 1)
  let F : Idx 1 → Idx 1 → ℝ≥0∞ :=
    fun k l => ∫⁻ x, ENNReal.ofReal (gradSq u k l x) ∂μ
  unfold angularForm
  simp only [zero_div, Real.rpow_zero, one_mul]
  change F i j ≤ ∑ k, ∑ l ∈ Finset.Ioi k, F k l
  calc
    F i j ≤ ∑ l ∈ Finset.Ioi i, F i l :=
      Finset.single_le_sum (f := F i) (fun _ _ => bot_le)
        (Finset.mem_Ioi.mpr hlt)
    _ ≤ ∑ k, ∑ l ∈ Finset.Ioi k, F k l :=
      Finset.single_le_sum (f := fun k => ∑ l ∈ Finset.Ioi k, F k l)
        (fun _ _ => bot_le) (Finset.mem_univ i)

end KacRelaxation.Soft
