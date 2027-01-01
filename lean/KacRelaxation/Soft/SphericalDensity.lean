-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.BallPower
public import KacRelaxation.Soft.AffineScale
public import KacRelaxation.Soft.ThermalEnvelope

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def normalConstant := (2 * π)^(-3/2 : ℝ)
def normalCap := 2 * normalConstant * exp 3

theorem project_limit {a s c : ℕ → ℝ} {m : ℕ → V}
    (ha : Tendsto a atTop atTop) (hs : Tendsto s atTop (𝓝 (1/2)))
    (hc : Tendsto c atTop (𝓝 normalConstant)) (hm : Tendsto m atTop (𝓝 0)) :
    (∀ v, Tendsto (fun n => project (a n) (s n) (c n) (m n) v) atTop (𝓝 (gaussian v))) ∧
    ∀ᶠ n in atTop, ∀ v, 0 ≤ project (a n) (s n) (c n) (m n) v ∧
      project (a n) (s n) (c n) (m n) v ≤ normalCap * exp (-‖v‖^2/3) := by
  have h0 : 0 < normalConstant := by unfold normalConstant; positivity
  constructor
  · intro v
    have h := hs.mul (((tendsto_const_nhds (x:=v)).sub hm).norm.pow 2)
    rw [sub_zero,show 1/2 * ‖v‖^2 = ‖v‖^2/2 by ring] at h
    have he := ballpower_limit ha (h.div_atTop ha) (h.congr' (by
      filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
      exact (mul_div_cancel₀ _ hn.ne').symm.trans (by ring)))
    simpa only [gaussian,project,normalConstant,neg_div] using hc.mul he
  filter_upwards [ha.eventually (eventually_gt_atTop 0),
    hs.eventually (le_mem_nhds (by norm_num : (2:ℝ)/5 < 1/2)),
    hc.eventually (le_mem_nhds h0),hc.eventually (ge_mem_nhds
      (show normalConstant < 2 * normalConstant by linarith)),
    hm.norm.eventually (ge_mem_nhds (by simp : ‖(0:V)‖ < 1))] with n hn hn' hp hu hv
  intro v
  change 0 < a n at hn
  change 0 ≤ c n at hp
  have h := center_bound (v:=v) hv hn'
  refine ⟨mul_nonneg hp (Real.rpow_nonneg (le_max_left ..) _),?_⟩
  unfold project normalCap
  rw [mul_assoc (2 * normalConstant),← Real.exp_add]
  apply mul_le_mul hu _ (Real.rpow_nonneg (le_max_left ..) _) (by positivity)
  refine (ballpower_upper hn).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_div_cancel₀ _ hn.ne']
  linarith

end KacRelaxation.Soft
