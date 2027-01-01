-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma relative_lower_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simpa using hy.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy h)
    rw [Real.log_div hy.ne' h.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_right hlog h.le
    rw [sub_mul (y / x), div_mul_cancel₀ _ h.ne', one_mul] at hm
    rw [Real.log_div h.ne' hy.ne']
    linarith only [hm]

private lemma gaussian_pos (v : V) : 0 < gaussian v := by
  unfold gaussian
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem relative_nonneg (mass : (∫ v, gaussian v) = 1) (f : V → ℝ)
    (hf : normed f) (hfin : finiteRelative f) : 0 ≤ relative f := by
  have hfi : Integrable f volume := density_integrable hf.1
  have hgi : Integrable gaussian volume := by
    by_contra h
    rw [integral_undef h] at mass
    exact zero_ne_one mass
  unfold finiteRelative at hfin
  unfold relative
  calc
    0 = (∫ v, f v - gaussian v) := by
      rw [integral_sub hfi hgi, hf.1.mass, mass, sub_self]
    _ ≤ ∫ v, f v * log (f v / gaussian v) := by
      apply integral_mono_ae (hfi.sub hgi) hfin
      filter_upwards [hf.1.nonneg] with v hv
      exact relative_lower_bound hv (gaussian_pos v)

end KacRelaxation.Soft
