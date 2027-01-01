-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussianPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma hot_exp_le {x y : ℝ} (hx : 1000 ≤ x) (hy' : y ≤ 12) :
    exp (y/2000) ≤ 7/10 * exp (x/2000) := by
  have hgap : (10 : ℝ) / 7 ≤ exp (x/2000 - y/2000) := by
    linarith only [hx, hy', Real.add_one_le_exp (x/2000 - y/2000)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hgap
  linarith only [hgap]

private lemma hot_bracket_le {x y z : ℝ} (hx : 1000 ≤ x)
    (hy : 0 ≤ y) (hy' : y ≤ 12) (hz : z ≤ x*y) :
    bracket x y z ≤ -(x * exp (x/2000) / 8000) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hE := Real.exp_pos (x/2000)
  have he := hot_exp_le hx hy'
  have hsum : exp (x/2000) + exp (y/2000) ≤ 2 * exp (x/2000) := by
    linarith only [he, hE]
  have hdiff : 3/10 * exp (x/2000) ≤ exp (x/2000) - exp (y/2000) := by
    linarith only [he]
  have hxy : 9/10 * x ≤ x-y := by
    linarith only [hx, hy']
  have hpos :
      (exp (x/2000) + exp (y/2000)) * z ≤
        (2 * exp (x/2000)) * (x * 12) := by
    calc
      _ ≤ (exp (x/2000) + exp (y/2000)) * (x*y) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ _ :=
        mul_le_mul hsum (mul_le_mul_of_nonneg_left hy' hx0.le)
          (mul_nonneg hx0.le hy) (by positivity)
  have hneg :
      (3/10 * exp (x/2000)) * (9/10 * x) ≤
        (exp (x/2000) - exp (y/2000)) * (x-y) := by
    exact mul_le_mul hdiff hxy (by positivity)
      (by linarith only [hdiff, hE])
  unfold bracket
  linarith only [hpos, hneg, mul_pos hx0 hE]

private lemma hot_weight_le {γ ε x d : ℝ} (hγ : γ ∈ Icc (-2:ℝ) 0)
    (he : ε ∈ Ioc (0:ℝ) 1) (hx : 1000 ≤ x)
    (hd : 0 ≤ d) (hu : d ≤ 4*x) :
    1/5 * x^(γ/2) ≤ (d+ε)^(γ/2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hde : 0 < d + ε := add_pos_of_nonneg_of_pos hd he.1
  have hupper : d + ε ≤ 5*x := by
    linarith only [hu, he.2, hx]
  have hγlo : (-1 : ℝ) ≤ γ/2 := by
    linarith only [hγ.1]
  have hγhi : γ/2 ≤ 0 := by
    linarith only [hγ.2]
  have hfive : (1 : ℝ) / 5 ≤ (5 : ℝ)^(γ/2) := by
    calc
      (1 : ℝ) / 5 = (5 : ℝ)^(-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_one, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγlo
  calc
    1/5 * x^(γ/2) ≤ (5 : ℝ)^(γ/2) * x^(γ/2) :=
      mul_le_mul_of_nonneg_right hfive (Real.rpow_nonneg hx0.le _)
    _ = (5*x)^(γ/2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hx0.le]
    _ ≤ (d+ε)^(γ/2) :=
      Real.rpow_le_rpow_of_nonpos hde hupper hγhi

theorem hot_pair {γ ε x y z d : ℝ} (hγ : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    (hx : 1000 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 12) (hz : z ≤ x*y)
    (hd : 0 ≤ d) (hu : d ≤ 4*x) :
    4 * (d+ε)^(γ/2) * bracket x y z ≤ -(drift γ x / 10000) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hde : 0 < d + ε := add_pos_of_nonneg_of_pos hd he.1
  have hb := hot_bracket_le hx hy hy' hz
  have hw := hot_weight_le hγ he hx hd hu
  have hw0 : 0 ≤ (d+ε)^(γ/2) := Real.rpow_nonneg hde.le _
  have hn : -(x * exp (x/2000) / 8000) ≤ 0 :=
    neg_nonpos.mpr (by positivity)
  calc
    4 * (d+ε)^(γ/2) * bracket x y z
        ≤ 4 * (d+ε)^(γ/2) * (-(x * exp (x/2000) / 8000)) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hw0)
    _ ≤ 4 * (1/5 * x^(γ/2)) * (-(x * exp (x/2000) / 8000)) :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hn
    _ = -(drift γ x / 10000) := by
      unfold drift
      rw [Real.rpow_add hx0, Real.rpow_one]
      ring

end KacRelaxation.Soft
