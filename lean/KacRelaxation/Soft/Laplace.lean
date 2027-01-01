-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private def laplacePoint (t x : ℝ) : ℂ :=
  (t : ℂ) + Complex.I * ↑(Real.sqrt (1 - t ^ 2) * cos x)

private lemma laplace_point_bound (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    (laplacePoint t x ^ (k + 1)).re ≤
      (1 + t ^ 2) / 2 + ((1 - t ^ 2) / 2) * cos x ^ 2 := by
  let z := laplacePoint t x
  have ht2 : 0 ≤ 1 - t ^ 2 := by
    nlinarith [ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hc : 0 ≤ 1 - cos x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (sin x)]
  have hre : z.re = t := by
    simp [z, laplacePoint, Complex.mul_re]
  have him : z.im = Real.sqrt (1 - t ^ 2) * cos x := by
    have h : ∀ y : ℝ, ((t : ℂ) + Complex.I * (y : ℂ)).im = y := by
      intro y
      simp [Complex.mul_im]
    exact h (Real.sqrt (1 - t ^ 2) * cos x)
  have hz : ‖z‖ ^ 2 = t ^ 2 + (1 - t ^ 2) * cos x ^ 2 := by
    calc
      ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      _ = t ^ 2 + (1 - t ^ 2) * cos x ^ 2 := by
        rw [hre, him, mul_pow, Real.sq_sqrt ht2]
  have hz1 : ‖z‖ ≤ 1 := by
    nlinarith only [hz, mul_nonneg ht2 hc, sq_nonneg (‖z‖ - 1)]
  have hpow : ‖z‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg z) hz1
  calc
    (z ^ (k + 1)).re ≤ ‖z ^ (k + 1)‖ := Complex.re_le_norm _
    _ = ‖z‖ ^ k * ‖z‖ := by rw [norm_pow, pow_succ]
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
    _ ≤ (1 + t ^ 2) / 2 + ((1 - t ^ 2) / 2) * cos x ^ 2 := by
      nlinarith only [hz, sq_nonneg (1 - ‖z‖)]

private lemma laplace_cos_integral (a b : ℝ) :
    (∫ x in (0 : ℝ)..π, a + b * cos x ^ 2) = (a + b / 2) * π := by
  let F : ℝ → ℝ := fun x =>
    (a + b / 2) * x + (b / 2) * (sin x * cos x)
  have hF : ∀ x : ℝ, HasDerivAt F (a + b * cos x ^ 2) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul (a + b / 2)).add
      (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).const_mul (b / 2))
    have he : a + b * cos x ^ 2 =
        (a + b / 2) * 1 + (b / 2) * (cos x * cos x + sin x * (-sin x)) := by
      linear_combination (b / 2) * Real.sin_sq_add_cos_sq x
    rw [he]
    exact h
  have hi : IntervalIntegrable (fun x => a + b * cos x ^ 2) volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    (∫ x in (0 : ℝ)..π, a + b * cos x ^ 2) = F π - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi
    _ = (a + b / 2) * π := by simp [F]

theorem leg_upper {k : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    leg (k+1) t ≤ 1 - (1 - t)/4 := by
  change (∫ x in (0 : ℝ)..π, (laplacePoint t x ^ (k + 1)).re) / π ≤ _
  apply (div_le_iff₀ Real.pi_pos).2
  calc
    _ ≤ (∫ x in (0 : ℝ)..π,
        (1 + t ^ 2) / 2 + ((1 - t ^ 2) / 2) * cos x ^ 2) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le
      · apply Continuous.intervalIntegrable
        unfold laplacePoint
        fun_prop
      · apply Continuous.intervalIntegrable
        fun_prop
      · intro x _
        exact laplace_point_bound k ht x
    _ = ((1 + t ^ 2) / 2 + ((1 - t ^ 2) / 2) / 2) * π :=
      laplace_cos_integral _ _
    _ ≤ (1 - (1 - t) / 4) * π := by
      apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

private def laplaceWeighted (n : ℕ) (w : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, (laplacePoint t x ^ n * w x).re

private lemma laplace_point_rec (n : ℕ) (t x : ℝ) (w : ℂ) :
    (laplacePoint t x ^ (n + 1) * w).re =
      t * (laplacePoint t x ^ n * w).re +
      Real.sqrt (1 - t ^ 2) *
        (laplacePoint t x ^ n * (Complex.I * (cos x : ℂ) * w)).re := by
  have he : laplacePoint t x ^ (n + 1) * w =
      (t : ℂ) * (laplacePoint t x ^ n * w) +
      (Real.sqrt (1 - t ^ 2) : ℂ) *
        (laplacePoint t x ^ n * (Complex.I * (cos x : ℂ) * w)) := by
    rw [pow_succ]
    unfold laplacePoint
    rw [Complex.ofReal_mul]
    ring
  rw [he, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma laplace_weighted_continuous (n : ℕ) (w : ℝ → ℂ)
    (hw : Continuous w) : Continuous (laplaceWeighted n w) := by
  induction n generalizing w with
  | zero =>
    unfold laplaceWeighted
    simp only [pow_zero, one_mul]
    exact continuous_const
  | succ n ih =>
    let v : ℝ → ℂ := fun x => Complex.I * (cos x : ℂ) * w x
    have hv : Continuous v := by
      unfold v
      fun_prop
    have hs : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by
      fun_prop
    have he : laplaceWeighted (n + 1) w = fun t : ℝ =>
        t * laplaceWeighted n w t +
          Real.sqrt (1 - t ^ 2) * laplaceWeighted n v t := by
      funext t
      unfold laplaceWeighted
      have h₁ : IntervalIntegrable
          (fun x => t * (laplacePoint t x ^ n * w x).re) volume 0 π := by
        apply Continuous.intervalIntegrable
        unfold laplacePoint
        fun_prop
      have h₂ : IntervalIntegrable
          (fun x => Real.sqrt (1 - t ^ 2) * (laplacePoint t x ^ n * v x).re)
          volume 0 π := by
        apply Continuous.intervalIntegrable
        unfold laplacePoint
        fun_prop
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h₁ h₂]
      apply intervalIntegral.integral_congr
      intro x _
      exact laplace_point_rec n t x (w x)
    rw [he]
    exact (continuous_id.mul (ih w hw)).add (hs.mul (ih v hv))

theorem leg_continuous (k : ℕ) : Continuous (leg k) := by
  have h := laplace_weighted_continuous k (fun _ => (1 : ℂ)) continuous_const
  have he : leg k = fun t => laplaceWeighted k (fun _ => 1) t / π := by
    funext t
    simp only [leg, laplaceWeighted, laplacePoint, mul_one]
  rw [he]
  exact h.div_const π

end KacRelaxation.Soft
