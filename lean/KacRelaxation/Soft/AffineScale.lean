-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem shift_limit (w : ℕ → V) {M : ℝ} (hw : ∀ᶠ n in atTop, ‖w n‖ ≤ M) :
    Tendsto (fun n => remainingMean n (w n)) atTop (𝓝 0) ∧
    Tendsto (fun n => temperature n (w n)) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => Count n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold Count
    push_cast
    linarith
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Count n - 1 :=
    hd.eventually (eventually_gt_atTop (0 : ℝ))
  have hi : Tendsto (fun n : ℕ => (Count n - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hd
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hub : Tendsto (fun n : ℕ => (Count n - 1)⁻¹ * M) atTop (𝓝 0) := by
      simpa using hi.mul_const M
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hub
    filter_upwards [hw, hpos] with n hn hp
    rw [remainingMean, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hp).le
  · have hsq : Tendsto (fun n => ‖w n‖^2 * (Count n - 1)⁻¹) atTop (𝓝 0) := by
      have hub : Tendsto (fun n : ℕ => M^2 * (Count n - 1)⁻¹) atTop (𝓝 0) := by
        simpa using hi.const_mul (M^2)
      refine squeeze_zero' ?_ ?_ hub
      · filter_upwards [hpos] with n hp
        exact mul_nonneg (sq_nonneg _) (inv_pos.mpr hp).le
      · filter_upwards [hw, hpos] with n hn hp
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg (w n)) hn 2) (inv_pos.mpr hp).le
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have ht : Tendsto (fun n => (1 + (Count n - 1)⁻¹) *
        (1 - ‖w n‖^2 * (Count n - 1)⁻¹ / 3)) atTop (𝓝 1) := by
      simpa only [zero_div, sub_zero, add_zero, mul_one] using
        (hone.add hi).mul (hone.sub (hsq.div_const 3))
    apply ht.congr'
    filter_upwards [hpos] with n hp
    unfold temperature
    field_simp [hp.ne'] <;> ring

theorem center_bound {v m : V} {s : ℝ} (hm : ‖m‖ ≤ 1) (hs : 2/5 ≤ s) :
    ‖v‖^2/3 - 3 ≤ s * ‖v-m‖^2 := by
  have hv : ‖v‖ ≤ ‖v - m‖ + 1 := by
    calc
      ‖v‖ = ‖v - m + m‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - m‖ + ‖m‖ := norm_add_le _ _
      _ ≤ ‖v - m‖ + 1 := add_le_add_right hm _
  have hv2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hs2 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v - m‖)
  nlinarith only [hv2, hs2, sq_nonneg (‖v - m‖ - 5)]

end KacRelaxation.Soft
