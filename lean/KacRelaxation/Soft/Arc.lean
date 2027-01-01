-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cap

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def cost (e : Edge) (u : X → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (gradSq u (min (e 0) (e 1)) (max (e 0) (e 1)) x) ∂μ

def SmoothCap : Prop :=
  ∀ e r, 0 < r → r ≤ 1 → ∀ u : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
    jumpSq e u r ≤ ENNReal.ofReal (r^(4:ℕ)) * angularForm 0 1 1 u

end KacRelaxation.Soft
