-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma ballpower_log_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < 1 - b) :
    log (1 - b) * a ≤ -(a * b) := by
  calc
    log (1 - b) * a ≤ (1 - b - 1) * a :=
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hb) ha
    _ = -(a * b) := by ring

private lemma ballpower_log_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < 1 - b) :
    -(a * b) / (1 - b) ≤ log (1 - b) * a := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at h
  calc
    -(a * b) / (1 - b) = (1 - (1 - b)⁻¹) * a := by
      field_simp [hb.ne'] <;> ring
    _ ≤ log (1 - b) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha

theorem ballpower_limit {a b : ℕ → ℝ} {z : ℝ}
    (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hab : Tendsto (fun n => a n * b n) atTop (𝓝 z)) :
    Tendsto (fun n => ballPower (a n) (b n)) atTop (𝓝 (exp (-z))) := by
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hbase : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by
    simpa only [sub_zero] using h1.sub hb
  have hpos : ∀ᶠ n in atTop, 0 < 1 - b n :=
    hbase.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have han : ∀ᶠ n in atTop, 0 ≤ a n :=
    ha.eventually (eventually_ge_atTop (0 : ℝ))
  have hlower : Tendsto (fun n => -(a n * b n) / (1 - b n)) atTop (𝓝 (-z)) := by
    have hd := hab.neg.div hbase (show (1 : ℝ) ≠ 0 by norm_num)
    rw [div_one] at hd
    exact hd
  have hlog : Tendsto (fun n => log (1 - b n) * a n) atTop (𝓝 (-z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hab.neg ?_ ?_
    · filter_upwards [han, hpos] with n hn hp
      exact ballpower_log_lower hn hp
    · filter_upwards [han, hpos] with n hn hp
      exact ballpower_log_upper hn hp
  have hexp : Tendsto (fun n => exp (log (1 - b n) * a n)) atTop
      (𝓝 (exp (-z))) :=
    (Real.continuous_exp.tendsto (-z)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hpos] with n hn
  simp only [ballPower, max_eq_right hn.le, Real.rpow_def_of_pos hn]

theorem ballpower_upper {a b : ℝ} (ha : 0 < a) :
    ballPower a b ≤ exp (-(a*b)) := by
  unfold ballPower
  rcases le_or_gt (1 - b) 0 with h | h
  · rw [max_eq_left h, Real.zero_rpow ha.ne']
    exact (Real.exp_pos _).le
  · rw [max_eq_right h.le, Real.rpow_def_of_pos h]
    exact Real.exp_le_exp.mpr (ballpower_log_upper ha.le h)

end KacRelaxation.Soft
