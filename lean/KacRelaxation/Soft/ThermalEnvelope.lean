-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma thermal_nat_bound (j : ℕ) (r : ℝ) :
    (r ^ 2) ^ j ≤ ((4 : ℝ) ^ j * (j.factorial : ℝ)) * exp (r ^ 2 / 4) := by
  have hj : 0 < (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  have h : (r ^ 2 / 4) ^ j / (j.factorial : ℝ) ≤ exp (r ^ 2 / 4) := by
    apply Real.pow_div_factorial_le_exp <;> positivity
  calc
    (r ^ 2) ^ j = (4 : ℝ) ^ j * (r ^ 2 / 4) ^ j := by
      rw [← mul_pow, show (4 : ℝ) * (r ^ 2 / 4) = r ^ 2 by ring]
    _ ≤ (4 : ℝ) ^ j * (exp (r ^ 2 / 4) * (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hj).mp h) (by positivity)
    _ = _ := by ring

theorem thermal_envelope (k₀ : ℕ) (hk : 1 ≤ k₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : V,
      (∀ k ∈ Icc (1:ℝ) k₀, 1 + power k v ≤ C * exp (‖v‖^2/4)) ∧
      ∀ a ∈ Ioc (0:ℝ) (1/4), expo 2 a v ≤ C * exp (‖v‖^2/4) := by
  let A : ℝ := (4 : ℝ) ^ k₀ * (k₀.factorial : ℝ)
  have hA : 0 ≤ A := by
    unfold A
    positivity
  refine ⟨2 + A, by linarith, ?_⟩
  intro v
  have he : 1 ≤ exp (‖v‖ ^ 2 / 4) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hAe : 0 ≤ A * exp (‖v‖ ^ 2 / 4) :=
    mul_nonneg hA (Real.exp_pos _).le
  constructor
  · intro k hk'
    unfold power
    rcases le_total ‖v‖ 1 with hv | hv
    · have hp : ‖v‖ ^ (2 * k) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg v) hv (by linarith [hk'.1])
      linarith only [hp, he, hAe]
    · have hp : ‖v‖ ^ (2 * k) ≤ A * exp (‖v‖ ^ 2 / 4) := by
        calc
          ‖v‖ ^ (2 * k) ≤ ‖v‖ ^ ((2 : ℝ) * (k₀ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hv
              (mul_le_mul_of_nonneg_left hk'.2 (by norm_num))
          _ = (‖v‖ ^ 2) ^ k₀ := by
            rw [Real.rpow_mul (norm_nonneg v), Real.rpow_natCast, Real.rpow_two]
          _ ≤ A * exp (‖v‖ ^ 2 / 4) := thermal_nat_bound k₀ ‖v‖
      linarith only [hp, he]
  · intro a ha
    unfold expo
    rw [Real.rpow_two]
    have hexp : exp (a * ‖v‖ ^ 2) ≤ exp (‖v‖ ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg ‖v‖)]
    linarith only [hexp, he, hAe]

theorem thermal_error {f g W : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hW : Measurable W) (hw : ∀ v, 0 ≤ W v) {C : ℝ} (hc : 0 < C)
    (hw' : ∀ v, W v ≤ C * exp (‖v‖^2/4))
    (hi : Integrable (fun v => exp (‖v‖^2/4) * g v))
    (hj : Integrable (fun v => exp (‖v‖^2/4) * |f v - g v|)) :
    hasMoment g W ∧ hasMoment f W ∧
    mean f W ≤ mean g W + C * ∫ v, exp (‖v‖^2/4) * |f v - g v| := by
  have hb (v : V) (x : ℝ) :
      ‖W v * x‖ ≤ C * (exp (‖v‖ ^ 2 / 4) * |x|) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw' v) (abs_nonneg x)
  have hgi : Integrable (fun v => W v * g v) := by
    refine (hi.norm.const_mul C).mono' (hW.mul hg).aestronglyMeasurable ?_
    filter_upwards with v
    change ‖W v * g v‖ ≤ C * ‖exp (‖v‖ ^ 2 / 4) * g v‖
    calc
      ‖W v * g v‖ ≤ C * (exp (‖v‖ ^ 2 / 4) * |g v|) := hb v (g v)
      _ = C * ‖exp (‖v‖ ^ 2 / 4) * g v‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd : Integrable (fun v => W v * (f v - g v)) := by
    refine (hj.const_mul C).mono'
      (hW.mul (hf.sub hg)).aestronglyMeasurable ?_
    filter_upwards with v
    exact hb v (f v - g v)
  have hsum : (fun v => W v * f v) =
      (fun v => W v * g v + W v * (f v - g v)) := by
    funext v
    ring
  have hle : (∫ v, W v * (f v - g v)) ≤
      C * ∫ v, exp (‖v‖ ^ 2 / 4) * |f v - g v| := by
    rw [← integral_const_mul]
    apply integral_mono hd (hj.const_mul C)
    intro v
    have hv := hb v (f v - g v)
    rw [Real.norm_eq_abs] at hv
    exact (le_abs_self _).trans hv
  refine ⟨hgi, ?_, ?_⟩
  · unfold hasMoment
    rw [hsum]
    exact hgi.add hd
  · unfold mean
    rw [hsum, integral_add hgi hd]
    exact add_le_add le_rfl hle

end KacRelaxation.Soft
