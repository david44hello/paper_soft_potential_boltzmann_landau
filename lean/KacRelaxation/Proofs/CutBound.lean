-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.GasBalance
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry
variable {n : ℕ} {b : Kernel} {γ B : ℝ}

theorem Cutoff.bound (hb : Cutoff b) :
    ∃ A : ℝ, 0 < A ∧ ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A := by
  obtain ⟨C,hC⟩ := hb.2.2
  refine ⟨max 1 (max C (b 0)), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro θ hθ
  apply le_trans _ (le_max_right ..)
  rcases hθ.1.eq_or_lt with h|h
  · rw [← h]
    exact le_max_right ..
  · exact (hC θ ⟨h,hθ.2⟩).trans (le_max_left ..)

end KacRelaxation
