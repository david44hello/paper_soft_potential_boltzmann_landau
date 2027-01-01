-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussianPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma pair_power_upper {γ ε x d : ℝ} (hγ : γ ∈ Icc (-2:ℝ) 0)
    (he : 0 < ε) (hx : 0 ≤ x) (hd : 0 ≤ d) (hu : d ≤ 4*x) :
    (d+ε)^(γ/2) * d ≤ 4 * x^(1 + γ/2) := by
  have hg : γ / 2 ≤ 0 := by linarith only [hγ.2]
  have hp : 0 ≤ 1 + γ / 2 := by linarith only [hγ.1]
  have hp' : 1 + γ / 2 ≤ 1 := by linarith only [hg]
  have hfour : (4 : ℝ) ^ (1 + γ / 2) ≤ 4 := by
    calc
      (4 : ℝ) ^ (1 + γ / 2) ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
      _ = 4 := Real.rpow_one 4
  rcases hd.eq_or_lt with hzero | hdpos
  · rw [← hzero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx _)
  · calc
      (d+ε)^(γ/2) * d ≤ d^(γ/2) * d :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hdpos (le_add_of_nonneg_right he.le) hg) hd
      _ = d^(1 + γ/2) := by
        rw [Real.rpow_add hdpos, Real.rpow_one, mul_comm]
      _ ≤ (4*x)^(1 + γ/2) := Real.rpow_le_rpow hd hu hp
      _ = (4 : ℝ)^(1 + γ/2) * x^(1 + γ/2) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx]
      _ ≤ 4 * x^(1 + γ/2) :=
        mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hx _)

private lemma bracket_upper {x y z d : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hz : z ≤ d*y) (hd : 0 ≤ d) :
    bracket x y z ≤ 2 * exp (x/2000) * (d*y) / 2000^2 := by
  have hexp : exp (y/2000) ≤ exp (x/2000) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hxy (by norm_num))
  have hsum : exp (x/2000) + exp (y/2000) ≤ 2 * exp (x/2000) := by
    linarith only [hexp]
  have hsub : 0 ≤ (exp (x/2000) - exp (y/2000)) * (x-y) / 2000 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr hxy))
      (by norm_num)
  unfold bracket
  calc
    _ ≤ (exp (x/2000) + exp (y/2000)) * z / 2000^2 :=
      sub_le_self _ hsub
    _ ≤ (exp (x/2000) + exp (y/2000)) * (d*y) / 2000^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz
          (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        (by norm_num)
    _ ≤ 2 * exp (x/2000) * (d*y) / 2000^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum (mul_nonneg hd hy))
        (by norm_num)

theorem pair_upper {γ ε x y z d : ℝ} (hγ : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hz : z ≤ d*y)
    (hd : 0 ≤ d) (hu : d ≤ 4*x) :
    4 * (d+ε)^(γ/2) * bracket x y z ≤ 32/2000^2 * drift γ x * y := by
  have hx : 0 ≤ x := hy.trans hxy
  have hpow := pair_power_upper hγ he.1 hx hd hu
  have hbr := bracket_upper hy hxy hz hd
  have hcoef : 0 ≤ (d+ε)^(γ/2) :=
    Real.rpow_nonneg (add_nonneg hd he.1.le) _
  calc
    4 * (d+ε)^(γ/2) * bracket x y z
        ≤ 4 * (d+ε)^(γ/2) * (2 * exp (x/2000) * (d*y) / 2000^2) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num) hcoef)
    _ = ((d+ε)^(γ/2) * d) * (8 / 2000^2 * exp (x/2000) * y) := by
      ring
    _ ≤ (4 * x^(1 + γ/2)) * (8 / 2000^2 * exp (x/2000) * y) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 32/2000^2 * drift γ x * y := by
      unfold drift
      ring

end KacRelaxation.Soft
