-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Focus

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def jumpSq (e : Edge) (u : X → ℝ) (r : ℝ) :=
  ∫⁻ x, ∫⁻ ω in cap e x r, ENNReal.ofReal ((u x - u (turn3 e x ω))^2) ∂angular ∂μ

/-- Fixed three-particle Maxwell gap with a bounded angular cutoff,
in an equivalent normalization. No soft potential or diffusion here. -/
def MaxwellGap : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ P : ℝ, 0 < P ∧ ∀ u : X → ℝ, Measurable u →
    Integrable (fun x => u x ^ 2) μ → ∀ B : ℝ, 0 ≤ B →
    (∀ e, jumpSq e u r ≤ ENNReal.ofReal B) →
    (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤ P * B

def Small (d : Data) (ν θ K : ℝ) :=
  ∀ m, Matches d m → ∀ G : X → ℝ, Density μ G →
    ∀ e z r, 0 < r → r ≤ θ → jumpSq e (root G z) r ≤
      ENNReal.ofReal (K * r^(2+ν)) * raw m 0 1 G

end KacRelaxation.Soft
