-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.AngularDerivative
public import KacRelaxation.Soft.SlicePoint
public import KacRelaxation.Soft.Approximate

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ r s ε : ℝ}

theorem dilation_weight (hg : γ ≤ 0) (hr : 0 ≤ r) (hs : 0 < s) (hu : s ≤ 2) :
    weight γ r ≤ ENNReal.ofReal ((2:ℝ)^|γ|) * weight γ (s*r) := by
  unfold weight
  rw [ENNReal.ofReal_mul hs.le,ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top,← mul_assoc,ENNReal.ofReal_rpow_of_pos hs]
  have h : 1 ≤ ENNReal.ofReal ((2:ℝ)^|γ|) * ENNReal.ofReal (s^γ) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hid : (2:ℝ)^|γ| * 2^γ = 1 := by
      rw [← Real.rpow_add (by norm_num),abs_of_nonpos hg,neg_add_cancel,Real.rpow_zero]
    conv_lhs => rw [← hid]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hu hg) (by positivity)
  exact le_mul_of_one_le_left' h

theorem diffusion_weight (hg : γ ≤ 0) (hr : 0 ≤ r) (hs : 0 < s) (hu : s ≤ 2)
    (he : 0 < ε) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (8 * ((r^2 + ε)^(γ/2) * (r/2)^2 * (s^2*c))) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * (2 * (weight (γ+2) (s*r) * ENNReal.ofReal c)) := by
  rcases hr.eq_or_lt with h0 | hp
  · simp [← h0]
  have h : (r^2+ε)^(γ/2) ≤ r^γ := by
    have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp)
      (show r^2 ≤ r^2 + ε by linarith) (show γ/2 ≤ 0 by linarith)
    rwa [← Real.rpow_two, ← Real.rpow_mul hp.le,show 2*(γ/2) = γ by ring,Real.rpow_two] at h1
  have hx : r^γ ≤ (2:ℝ)^|γ| * (s*r)^γ := by
    have hy := dilation_weight hg hr hs hu
    unfold weight at hy
    rw [ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_rpow_of_pos (mul_pos hs hp),
      ← ENNReal.ofReal_mul (by positivity)] at hy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hy
  rw [weight,ENNReal.ofReal_rpow_of_pos (mul_pos hs hp),
    show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add (mul_pos hs hp),Real.rpow_two]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.trans hx) (sq_nonneg (r/2))) (show 0 ≤ s^2*c by positivity))
    (show (0:ℝ) ≤ 8 by norm_num)) ?_
  exact le_of_eq (by ring)

theorem physical_difference (y : Frame) (x : Gas n) (i j : Idx n) :
    physical y x i - physical y x j = y.2 • (x i - x j) := by
  simp only [physical,add_sub_add_left_eq_sub,smul_sub]

theorem frame_energy_limit {u : ℕ → Gas n → ℝ} {G : ℕ → Gas n → Gas n}
    (hu : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) ∧ represents (u k) (G k))
    (Z : Gas n → Gas n)
    (h : ∀ T, boundedLinear (n:=n) T → ∀ a, Continuous a → (∀ x, 0 ≤ a x) →
      Tendsto (fun k => observation T a (G k)) atTop (𝓝 (observation T a Z)))
    (γ : ℝ) (he : 0 < ε) :
    Tendsto (fun k => angularForm γ 1 ε (u k)) atTop
      (𝓝 (∑ i, ∑ j ∈ Finset.Ioi i, observation (projDiff i j) (radialCoeff γ ε i j) Z)) := by
  simp only [fun k => smooth_observation (hu k).1 (hu k).2]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  refine h _ (proj_bounded i j) _ ?_ (fun x => by unfold radialCoeff; positivity)
  unfold radialCoeff
  refine Continuous.mul (Continuous.rpow_const (by fun_prop) ?_) (by fun_prop)
  intro x
  exact Or.inl (by positivity)

end KacRelaxation.Soft
