-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Integrated

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- A single rate comparison works for the nonlinear and particle cases.
Use Z=1+H(0) in the former and Z=the initial size in the latter. -/
structure ProfileBound (H m W : ℝ → ℝ) (Z B p : ℝ) : Prop where
  pos : 0 < Z
  base : H 0 ≤ Z
  unit : 1 ≤ B
  nonneg : ∀ t, 0 ≤ t → 0 ≤ H t
  low : ∀ t, 0 ≤ t → H t / Z ≤ m t
  high : ∀ t, 0 ≤ t → m t ≤ W t
  mass : ∀ t, 0 ≤ t → 0 < W t
  upper : ∀ t, 0 ≤ t → W t ≤ B * (1+t)^p

def PowerD (H m W : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (c d : ℝ) :=
  ∀ t, 0 ≤ t → D t ≠ ∞ → 0 < H t → c * H t * (m t)^d / (W t)^d ≤ (D t).toReal

def ExpD (H m W : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (c d a K : ℝ) :=
  ∀ t, 0 ≤ t → D t ≠ ∞ → 0 < H t →
    c * H t / (1 + 2/a * log (K * W t / m t))^d ≤ (D t).toReal

end KacRelaxation.Soft
