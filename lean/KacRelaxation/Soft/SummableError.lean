-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.FiberError

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}
theorem slice_convergence (T : Gas n → Gas 1 → Gas n)
    (law : MeasurePreserving (Function.uncurry T) ((πN n).prod (πN 1)) (πN n))
    (u : Gas n → ℝ) (hu : Measurable u)
    (v : ℕ → Gas n → ℝ) (hv : ∀ k, Measurable (v k))
    (he : ∀ k, squareError u (v k) ≤ (1/2 : ℝ≥0∞)^k) :
    ∀ᵐ x ∂πN n, Tendsto (fun k => squareError (u ∘ T x) (v k ∘ T x)) atTop (𝓝 0) := by
  let _ := gas_probability 1
  exact section_convergence (πN 1) T law u hu v hv he

end KacRelaxation.Soft
