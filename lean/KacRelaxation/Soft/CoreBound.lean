-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Monotone
public import KacRelaxation.Soft.ShellGradient
public import KacRelaxation.Soft.ShellChord

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ K : ℝ} {f : Gas n → ℝ} {b : Profile}

def LipschitzShell (f : Gas n → ℝ) (K : ℝ) :=
  ∀ x y : Gas n, energy x = 3*Count n → energy y = 3*Count n →
    |f x - f y| ≤ K * ‖x-y‖

lemma chord_bound (hf : LipschitzShell f K) (h : i ≠ j) (x : Gas n)
    (hx : energy x = 3*Count n) (u : V) (hu : ‖u‖ = 1) :
    (f x - f (changePair i j x u))^2 ≤ K^2 * (‖x i-x j‖^2 * (1-cosine (x i-x j) u)) := by
  have hy := (collision_energy h x u hu).trans hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hf x _ hx hy) 2
  rw [sq_abs,mul_pow] at hh
  rw [← collision_chord h x u hu]
  exact hh.trans (mul_le_mul_of_nonneg_left (shell_difference ..) (sq_nonneg _))

theorem smooth_jump (hf : LipschitzShell f K)
    (h : ∀ i j : Idx n, i ≠ j → jumpMoment b γ i j ≠ ∞) :
    form (.jump b) γ f ≠ ∞ := by
  simp only [form]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j hj => ?_
  have hij := (Finset.mem_Ioi.mp hj).ne
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=K^2)) (h i j hij)) ?_
  rw [jumpMoment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gas_shell n] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [angular_unit] with u hu
  rw [mul_left_comm (ENNReal.ofReal (K^2)),← ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (chord_bound hf hij x hx.1 u hu)) bot_le

def angularBudget (γ K : ℝ) (n : ℕ) :=
  3 * K^2 * (4 * (6*Count n)^(1+γ/2))

lemma diff_pair_budget (hf : ContDiff ℝ 2 f) (hg : γ ∈ Icc (-2:ℝ) 0)
    (hk : 0 ≤ K) (h : i ≠ j) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (x : Gas n) (hx : energy x = 3*Count n) (hb : ‖fderiv ℝ f x‖ ≤ K) :
    (‖x i-x j‖^2+ε)^(γ/2) * gradSq f i j x ≤ angularBudget γ K n := by
  have hr := pair_radius x hx h
  have hN : 0 < Count n := by unfold Count; positivity
  have hw := shift_upper hg he (x:=6*Count n) (r:=‖x i-x j‖) (by positivity) (by linarith)
  have hp := he.1
  refine (mul_le_mul_of_nonneg_left (directional_bound f hf x i j h hk hb)
    (Real.rpow_nonneg (by positivity) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma smooth_budget (hf : ContDiff ℝ 2 f) (hg : γ ∈ Icc (-2:ℝ) 0)
    (hk : 0 ≤ K) (hb : ∀ x, energy x = 3*Count n → ‖fderiv ℝ f x‖ ≤ K)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    angularForm γ 1 ε f ≤
      ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ENNReal.ofReal (angularBudget γ K n) := by
  let _ := gas_probability n
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  have hij := (Finset.mem_Ioi.mp hj).ne
  refine le_trans (b:=∫⁻ _ : Gas n, ENNReal.ofReal (angularBudget γ K n) ∂πN n) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [gas_shell n] with x hx
  simp only [one_mul]
  exact ENNReal.ofReal_le_ofReal (diff_pair_budget hf hg hk hij he x hx.1 (hb x hx.1))

theorem smooth_diffusion (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : γ ∈ Icc (-2:ℝ) 0)
    (hk : 0 ≤ K) (hb : ∀ x, energy x = 3*Count n → ‖fderiv ℝ f x‖ ≤ K) :
    form .landau γ f ≠ ∞ := by
  simp only [form]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have hh : (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ENNReal.ofReal (angularBudget γ K n)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hh (iSup_le fun ε => iSup_le fun he => ?_)
  refine le_trans ?_ (smooth_budget (hf.of_le (by simp)) hg hk hb he)
  refine iSup_le fun δ => iSup_le fun hd =>
    iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le ?_ le_rfl))
  simpa [squareError] using ENNReal.ofReal_pos.mpr hd

end KacRelaxation.Soft
