-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TangentSlice
public import KacRelaxation.Proofs.WordMeasure

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The chosen minor as a scalar function of the initial state and parameters. -/
def sliceJac (g : F × E → F) (Q : F →L[ℝ] H) (L : H →L[ℝ] E) (p : F × E) :=
  squareJac Q L (fderiv ℝ (fun A => g (p.1,A)) p.2)

theorem sliceJac_analytic {g : F × E → F} (hg : ∀ p, AnalyticAt ℝ g p)
    (Q : F →L[ℝ] H) (L : H →L[ℝ] E) (p : F × E) :
    AnalyticAt ℝ (sliceJac g Q L) p := by
  let v := Module.finBasis ℝ H
  let D := fun s : F × E => fderiv ℝ (fun A => g (s.1,A)) s.2
  have hD (s : F × E) (z : E) : D s z = fderiv ℝ g s (0,z) := by
    have h := ((hg s).differentiableAt.hasFDerivAt.comp s.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s.1 s.2)).fderiv
    exact DFunLike.congr_fun h z
  have hA (z : H) : AnalyticAt ℝ (fun s => Q (D s (L z))) p := by
    simp_rw [hD]
    exact (Q.analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ F ((0 : F),L z)).analyticAt _).comp (hg p).fderiv)
  change AnalyticAt ℝ (fun s => LinearMap.det (Q.comp ((D s).comp L)).toLinearMap) p
  simp_rw [← LinearMap.det_toMatrix v, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact ((v.coord (σ i)).toContinuousLinearMap.analyticAt _).comp (hA (v i))

end Shell

end KacRelaxation
