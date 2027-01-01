-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem smooth_poly {k : ℝ} (hk : 2 < k) :
    ContDiff ℝ 2 (power k) := by
  have he : power k = fun v : V => (‖v‖^2)^k := by
    ext v
    rw [power,Real.rpow_mul (norm_nonneg _),Real.rpow_two]
  rw [he]
  have hf : ContDiff ℝ ((2:ℕ) : WithTop ℕ∞) (fun x : ℝ => x^k) :=
    Real.contDiff_rpow_const_of_le (by norm_num; exact hk.le)
  exact hf.comp (contDiff_id.norm_sq ℝ)

theorem smooth_exp (a : ℝ) : ContDiff ℝ 2 (expo 2 a) := by
  rw [show expo 2 a = fun x : V => exp (a * ‖x‖^2) by
    ext x
    rw [expo,Real.rpow_two]]
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp

theorem smooth_average {n : ℕ} {w : V → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 2 (psi (n:=n) w) := by
  unfold psi
  apply ContDiff.div_const
  exact ContDiff.sum fun i _ => hw.comp (by fun_prop : ContDiff ℝ 2 (fun x : Gas n => x i))

end KacRelaxation.Soft
