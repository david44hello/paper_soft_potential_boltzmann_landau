-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.WalkCross

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma rpow_sub_two_mul_self {k x : ℝ} (hk : 2 ≤ k) (hx : 0 ≤ x) :
    x ^ (k - 2) * x = x ^ (k - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [show k - 1 = (k - 2) + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one]

private lemma rpow_le_self_of_unit {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p) :
    t ^ p ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
  · have h1 : t ^ (p - 1) ≤ 1 := Real.rpow_le_one ht0 ht1 (by linarith)
    have hp_eq : p = 1 + (p - 1) := by ring
    calc t ^ p = t ^ (1 + (p - 1)) := congrArg (t ^ ·) hp_eq
      _ = t ^ (1 : ℝ) * t ^ (p - 1) := Real.rpow_add ht_pos 1 (p - 1)
      _ = t * t ^ (p - 1) := by rw [Real.rpow_one]
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht0
      _ = t := mul_one t

private lemma rpow_le_sq_of_unit {t k : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hk : 2 ≤ k) :
    t ^ k ≤ t ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
    norm_num
  · have h1 : t ^ (k - 2) ≤ 1 := Real.rpow_le_one ht0 ht1 (by linarith)
    have h2 : t ^ (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add ht_pos, Real.rpow_one]
      ring
    have hk_eq : k = (2 : ℝ) + (k - 2) := by ring
    calc t ^ k = t ^ ((2 : ℝ) + (k - 2)) := congrArg (t ^ ·) hk_eq
      _ = t ^ (2 : ℝ) * t ^ (k - 2) := Real.rpow_add ht_pos 2 (k - 2)
      _ = t ^ 2 * t ^ (k - 2) := by rw [h2]
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      _ = t ^ 2 := mul_one (t ^ 2)

private lemma prefactor_rpow_le {k d : ℝ} (hk : 2 ≤ k) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (1 - d) ^ k + d ^ k ≤ 1 - d := by
  have h1 : (1 - d) ^ k ≤ (1 - d) ^ 2 := rpow_le_sq_of_unit (by linarith) (by linarith) hk
  have h2 : d ^ k ≤ d ^ 2 := rpow_le_sq_of_unit hd0 (by linarith) hk
  have h3 : (1 - d) ^ 2 + d ^ 2 ≤ 1 - d := by
    have hd_quad : 0 ≤ d * (1 - 2 * d) := mul_nonneg hd0 (by linarith)
    have hid : (1 - d) - ((1 - d) ^ 2 + d ^ 2) = d * (1 - 2 * d) := by ring
    linarith
  linarith

private lemma rpow_mean_sub_le_of_nonneg {k a h M : ℝ} (hk : 2 ≤ k)
    (hh : 0 ≤ h) (hah : 0 ≤ a - h) (haM : a + h ≤ M) :
    ((a + h) ^ k + (a - h) ^ k) / 2 - a ^ k ≤ k * (k - 1) * M ^ (k - 2) * h ^ 2 := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [add_zero, sub_zero]
    have h0 : k * (k - 1) * M ^ (k - 2) * (0 : ℝ) ^ 2 = 0 := by ring
    linarith
  · have hk0 : (0 : ℝ) ≤ k := by linarith
    have hk1 : (1 : ℝ) ≤ k := by linarith
    have hk1' : (1 : ℝ) ≤ k - 1 := by linarith
    have hk1_nn : (0 : ℝ) ≤ k - 1 := by linarith
    have hk2_nn : (0 : ℝ) ≤ k - 2 := by linarith
    have hf_cont : Continuous (fun t : ℝ => t ^ k) :=
      (continuous_id : Continuous (fun t : ℝ => t)).rpow_const (fun _ => Or.inr hk0)
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => t ^ k) (fun t : ℝ => k * t ^ (k - 1))
      (by linarith : a < a + h)
      hf_cont.continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hk1))
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => t ^ k) (fun t : ℝ => k * t ^ (k - 1))
      (by linarith : a - h < a)
      hf_cont.continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hk1))
    have h1 : (a + h) ^ k - a ^ k = h * (k * c₁ ^ (k - 1)) := by
      have hsub : (a + h) - a = h := by ring
      rw [hsub, eq_div_iff (ne_of_gt hh_pos)] at hc₁_eq
      rw [← hc₁_eq]; ring
    have h2 : a ^ k - (a - h) ^ k = h * (k * c₂ ^ (k - 1)) := by
      have hsub : a - (a - h) = h := by ring
      rw [hsub, eq_div_iff (ne_of_gt hh_pos)] at hc₂_eq
      rw [← hc₂_eq]; ring
    have hc₂_lt_c₁ : c₂ < c₁ := lt_trans hc₂_mem.2 hc₁_mem.1
    have hc₂_pos : 0 < c₂ := lt_of_le_of_lt hah hc₂_mem.1
    have hg_cont : Continuous (fun t : ℝ => t ^ (k - 1)) :=
      (continuous_id : Continuous (fun t : ℝ => t)).rpow_const (fun _ => Or.inr hk1_nn)
    obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => t ^ (k - 1)) (fun t : ℝ => (k - 1) * t ^ ((k - 1) - 1))
      hc₂_lt_c₁
      hg_cont.continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hk1'))
    have h3 : c₁ ^ (k - 1) - c₂ ^ (k - 1) = (c₁ - c₂) * ((k - 1) * c₃ ^ (k - 2)) := by
      have hsub : (k - 1) - 1 = k - 2 := by ring
      rw [hsub, eq_div_iff (sub_ne_zero.mpr (ne_of_gt hc₂_lt_c₁))] at hc₃_eq
      rw [← hc₃_eq]; ring
    have hcomb : ((a + h) ^ k + (a - h) ^ k) / 2 - a ^ k =
        h * k * (k - 1) * ((c₁ - c₂) * c₃ ^ (k - 2)) / 2 := by
      have hdiff : ((a + h) ^ k + (a - h) ^ k) / 2 - a ^ k =
          (((a + h) ^ k - a ^ k) - (a ^ k - (a - h) ^ k)) / 2 := by ring
      rw [hdiff, h1, h2]
      have hfac : (h * (k * c₁ ^ (k - 1)) - h * (k * c₂ ^ (k - 1))) / 2 =
          h * k * (c₁ ^ (k - 1) - c₂ ^ (k - 1)) / 2 := by ring
      rw [hfac, h3]
      ring
    have hc₃_pos : 0 < c₃ := lt_trans hc₂_pos hc₃_mem.1
    have hc₃_le_M : c₃ ≤ M := by linarith [hc₃_mem.2, hc₁_mem.2]
    have hc₃_rpow : c₃ ^ (k - 2) ≤ M ^ (k - 2) :=
      Real.rpow_le_rpow (le_of_lt hc₃_pos) hc₃_le_M hk2_nn
    have hc₃_rpow_nn : 0 ≤ c₃ ^ (k - 2) := Real.rpow_nonneg (le_of_lt hc₃_pos) _
    have hc_diff_le : c₁ - c₂ ≤ 2 * h := by linarith [hc₁_mem.2, hc₂_mem.1]
    have hstep1 : (c₁ - c₂) * c₃ ^ (k - 2) ≤ (2 * h) * M ^ (k - 2) :=
      mul_le_mul hc_diff_le hc₃_rpow hc₃_rpow_nn (by linarith)
    have hhk : 0 ≤ h * k * (k - 1) :=
      mul_nonneg (mul_nonneg (le_of_lt hh_pos) hk0) hk1_nn
    have hstep2 : h * k * (k - 1) * ((c₁ - c₂) * c₃ ^ (k - 2)) ≤
        h * k * (k - 1) * ((2 * h) * M ^ (k - 2)) :=
      mul_le_mul_of_nonneg_left hstep1 hhk
    calc ((a + h) ^ k + (a - h) ^ k) / 2 - a ^ k
        = h * k * (k - 1) * ((c₁ - c₂) * c₃ ^ (k - 2)) / 2 := hcomb
      _ ≤ h * k * (k - 1) * ((2 * h) * M ^ (k - 2)) / 2 := by linarith [hstep2]
      _ = k * (k - 1) * M ^ (k - 2) * h ^ 2 := by ring

lemma rpow_mean_sub_le {k a z M : ℝ} (hk : 2 ≤ k)
    (hz1 : 0 ≤ a + z) (hz2 : 0 ≤ a - z) (hM1 : a + z ≤ M) (hM2 : a - z ≤ M) :
    ((a + z) ^ k + (a - z) ^ k) / 2 - a ^ k ≤ k * (k - 1) * M ^ (k - 2) * z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · exact rpow_mean_sub_le_of_nonneg hk hz hz2 hM1
  · have h := rpow_mean_sub_le_of_nonneg hk (neg_nonneg.mpr hz)
      (by linarith : 0 ≤ a - (-z)) (by linarith : a + (-z) ≤ M)
    have h1 : a + (-z) = a - z := by ring
    have h2 : a - (-z) = a + z := by ring
    have h3 : (-z) ^ 2 = z ^ 2 := by ring
    rw [h1, h2, h3] at h
    linarith

private lemma add_rpow_sub_two_mul_le {k x y : ℝ} (hk : 2 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (k - 2) * (x * y) ≤ 2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
  rcases le_total y x with hyx | hxy
  · have hpow : (x + y) ^ (k - 2) ≤ (2 * x) ^ (k - 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hmul : (2 * x) ^ (k - 2) = 2 ^ (k - 2) * x ^ (k - 2) :=
      Real.mul_rpow (by norm_num) hx
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx hy
    have hyx_term : 0 ≤ y ^ (k - 1) * x := mul_nonneg (Real.rpow_nonneg hy _) hx
    have h2_nn : (0 : ℝ) ≤ 2 ^ (k - 2) := Real.rpow_nonneg (by norm_num) _
    calc (x + y) ^ (k - 2) * (x * y)
        ≤ (2 * x) ^ (k - 2) * (x * y) := mul_le_mul_of_nonneg_right hpow hxy_nn
      _ = 2 ^ (k - 2) * ((x ^ (k - 2) * x) * y) := by rw [hmul]; ring
      _ = 2 ^ (k - 2) * (x ^ (k - 1) * y) := by rw [rpow_sub_two_mul_self hk hx]
      _ ≤ 2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) h2_nn
  · have hpow : (x + y) ^ (k - 2) ≤ (2 * y) ^ (k - 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hmul : (2 * y) ^ (k - 2) = 2 ^ (k - 2) * y ^ (k - 2) :=
      Real.mul_rpow (by norm_num) hy
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx hy
    have hxy_term : 0 ≤ x ^ (k - 1) * y := mul_nonneg (Real.rpow_nonneg hx _) hy
    have h2_nn : (0 : ℝ) ≤ 2 ^ (k - 2) := Real.rpow_nonneg (by norm_num) _
    calc (x + y) ^ (k - 2) * (x * y)
        ≤ (2 * y) ^ (k - 2) * (x * y) := mul_le_mul_of_nonneg_right hpow hxy_nn
      _ = 2 ^ (k - 2) * ((y ^ (k - 2) * y) * x) := by rw [hmul]; ring
      _ = 2 ^ (k - 2) * (y ^ (k - 1) * x) := by rw [rpow_sub_two_mul_self hk hy]
      _ ≤ 2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) h2_nn

private lemma convex_rpow_le {k C₀ x y d : ℝ} (hk : 2 ≤ k) (hC₀ : 0 < C₀)
    (hcross : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (u + v) ^ k ≤ u ^ k + v ^ k + C₀ * (u ^ (k - 1) * v + v ^ (k - 1) * u))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ((1 - d) * x + d * y) ^ k ≤
      (1 - d) ^ k * x ^ k + d ^ k * y ^ k + C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
  have h1d0 : 0 ≤ 1 - d := by linarith
  have h1d1 : 1 - d ≤ 1 := by linarith
  have hu : 0 ≤ (1 - d) * x := mul_nonneg h1d0 hx
  have hv : 0 ≤ d * y := mul_nonneg hd0 hy
  have hbase := hcross ((1 - d) * x) (d * y) hu hv
  have haxk : ((1 - d) * x) ^ k = (1 - d) ^ k * x ^ k := Real.mul_rpow h1d0 hx
  have hdyk : (d * y) ^ k = d ^ k * y ^ k := Real.mul_rpow hd0 hy
  have hax1 : ((1 - d) * x) ^ (k - 1) = (1 - d) ^ (k - 1) * x ^ (k - 1) := Real.mul_rpow h1d0 hx
  have hdy1 : (d * y) ^ (k - 1) = d ^ (k - 1) * y ^ (k - 1) := Real.mul_rpow hd0 hy
  rw [haxk, hdyk, hax1, hdy1] at hbase
  have hcoef1 : (1 - d) ^ (k - 1) * d ≤ d := by
    have hle : (1 - d) ^ (k - 1) ≤ 1 := Real.rpow_le_one h1d0 h1d1 (by linarith)
    calc (1 - d) ^ (k - 1) * d ≤ 1 * d := mul_le_mul_of_nonneg_right hle hd0
      _ = d := one_mul d
  have hcoef2 : d ^ (k - 1) * (1 - d) ≤ d := by
    have hle : d ^ (k - 1) ≤ d := rpow_le_self_of_unit hd0 hd1 (by linarith)
    calc d ^ (k - 1) * (1 - d) ≤ d * 1 := mul_le_mul hle h1d1 h1d0 hd0
      _ = d := mul_one d
  have ht1 : (1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y) ≤ d * (x ^ (k - 1) * y) := by
    have hxy_nn : 0 ≤ x ^ (k - 1) * y := mul_nonneg (Real.rpow_nonneg hx _) hy
    calc (1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y)
        = ((1 - d) ^ (k - 1) * d) * (x ^ (k - 1) * y) := by ring
      _ ≤ d * (x ^ (k - 1) * y) := mul_le_mul_of_nonneg_right hcoef1 hxy_nn
  have ht2 : d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x) ≤ d * (y ^ (k - 1) * x) := by
    have hyx_nn : 0 ≤ y ^ (k - 1) * x := mul_nonneg (Real.rpow_nonneg hy _) hx
    calc d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x)
        = (d ^ (k - 1) * (1 - d)) * (y ^ (k - 1) * x) := by ring
      _ ≤ d * (y ^ (k - 1) * x) := mul_le_mul_of_nonneg_right hcoef2 hyx_nn
  have hsum : (1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y) +
      d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x) ≤
      d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
    calc (1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y) +
          d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x)
        ≤ d * (x ^ (k - 1) * y) + d * (y ^ (k - 1) * x) := add_le_add ht1 ht2
      _ = d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by ring
  have hCmul : C₀ * ((1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y) +
      d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x)) ≤
      C₀ * (d * (x ^ (k - 1) * y + y ^ (k - 1) * x)) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hC₀)
  calc ((1 - d) * x + d * y) ^ k
      ≤ (1 - d) ^ k * x ^ k + d ^ k * y ^ k +
          C₀ * ((1 - d) ^ (k - 1) * x ^ (k - 1) * (d * y) +
                d ^ (k - 1) * y ^ (k - 1) * ((1 - d) * x)) := hbase
    _ ≤ (1 - d) ^ k * x ^ k + d ^ k * y ^ k +
          C₀ * (d * (x ^ (k - 1) * y + y ^ (k - 1) * x)) := by linarith [hCmul]
    _ = (1 - d) ^ k * x ^ k + d ^ k * y ^ k +
          C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by ring

theorem maxwell_taylor {k : ℝ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y d z : ℝ,
    0 ≤ x → 0 ≤ y → 0 ≤ d → d ≤ 1/2 →
    z^2 ≤ 4*d*x*y →
    (let a := (1-d)*x + d*y
     let b := d*x + (1-d)*y
     0 ≤ a+z → 0 ≤ a-z → 0 ≤ b+z → 0 ≤ b-z →
     ((a+z)^k+(a-z)^k+(b+z)^k+(b-z)^k)/2 - (x^k+y^k) ≤
       -d*(x^k+y^k) + C*d*(x^(k-1)*y+y^(k-1)*x)) := by
  obtain ⟨C₀, hC₀, hcross⟩ := pow_cross (by linarith : 1 < k)
  refine ⟨8 * k * (k - 1) * 2 ^ (k - 2) + 2 * C₀, ?_, ?_⟩
  · have h2pos : (0 : ℝ) < 2 ^ (k - 2) := Real.rpow_pos_of_pos (by norm_num) (k - 2)
    have hterm : 0 < 8 * k * (k - 1) * 2 ^ (k - 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) h2pos
    linarith
  · intro x y d z hx hy hd0 hd1 hz2 a b haz1 haz2 hbz1 hbz2
    have ha_def : a = (1 - d) * x + d * y := rfl
    have hb_def : b = d * x + (1 - d) * y := rfl
    have hab : a + b = x + y := by rw [ha_def, hb_def]; ring
    have ha_err : ((a + z) ^ k + (a - z) ^ k) / 2 - a ^ k ≤
        k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2 :=
      rpow_mean_sub_le hk haz1 haz2 (by linarith) (by linarith)
    have hb_err : ((b + z) ^ k + (b - z) ^ k) / 2 - b ^ k ≤
        k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2 :=
      rpow_mean_sub_le hk hbz1 hbz2 (by linarith) (by linarith)
    have hxy_rpow_nn : 0 ≤ (x + y) ^ (k - 2) := Real.rpow_nonneg (by linarith) _
    have hz_bound : 2 * (k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2) ≤
        8 * k * (k - 1) * 2 ^ (k - 2) * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
      have hk_nn : 0 ≤ k * (k - 1) * (x + y) ^ (k - 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hxy_rpow_nn
      have hstep1 : k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2 ≤
          k * (k - 1) * (x + y) ^ (k - 2) * (4 * d * x * y) :=
        mul_le_mul_of_nonneg_left hz2 hk_nn
      have hstep2 : (x + y) ^ (k - 2) * (x * y) ≤
          2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x) :=
        add_rpow_sub_two_mul_le hk hx hy
      have h8kd_nn : 0 ≤ 8 * k * (k - 1) * d :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hd0
      have hstep3 : 8 * k * (k - 1) * d * ((x + y) ^ (k - 2) * (x * y)) ≤
          8 * k * (k - 1) * d * (2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x)) :=
        mul_le_mul_of_nonneg_left hstep2 h8kd_nn
      calc 2 * (k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2)
          ≤ 2 * (k * (k - 1) * (x + y) ^ (k - 2) * (4 * d * x * y)) := by linarith [hstep1]
        _ = 8 * k * (k - 1) * d * ((x + y) ^ (k - 2) * (x * y)) := by ring
        _ ≤ 8 * k * (k - 1) * d * (2 ^ (k - 2) * (x ^ (k - 1) * y + y ^ (k - 1) * x)) := hstep3
        _ = 8 * k * (k - 1) * 2 ^ (k - 2) * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by ring
    have ha_pow : a ^ k ≤ (1 - d) ^ k * x ^ k + d ^ k * y ^ k +
        C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
      rw [ha_def]
      exact convex_rpow_le hk hC₀ hcross hx hy hd0 (by linarith)
    have hb_pow : b ^ k ≤ (1 - d) ^ k * y ^ k + d ^ k * x ^ k +
        C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
      have hb_eq : b = (1 - d) * y + d * x := by rw [hb_def]; ring
      rw [hb_eq]
      have h := convex_rpow_le hk hC₀ hcross hy hx hd0 (by linarith)
      rw [add_comm (y ^ (k - 1) * x) (x ^ (k - 1) * y)] at h
      exact h
    have hpref : (1 - d) ^ k + d ^ k ≤ 1 - d := prefactor_rpow_le hk hd0 hd1
    have hxkyk_nn : 0 ≤ x ^ k + y ^ k :=
      add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
    have hmain_pow : a ^ k + b ^ k ≤ (1 - d) * (x ^ k + y ^ k) +
        2 * C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
      have hpref_mul : ((1 - d) ^ k + d ^ k) * (x ^ k + y ^ k) ≤ (1 - d) * (x ^ k + y ^ k) :=
        mul_le_mul_of_nonneg_right hpref hxkyk_nn
      calc a ^ k + b ^ k
          ≤ ((1 - d) ^ k * x ^ k + d ^ k * y ^ k +
              C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x)) +
            ((1 - d) ^ k * y ^ k + d ^ k * x ^ k +
              C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x)) := add_le_add ha_pow hb_pow
        _ = ((1 - d) ^ k + d ^ k) * (x ^ k + y ^ k) +
              2 * C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by ring
        _ ≤ (1 - d) * (x ^ k + y ^ k) +
              2 * C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by linarith [hpref_mul]
    calc ((a + z) ^ k + (a - z) ^ k + (b + z) ^ k + (b - z) ^ k) / 2 - (x ^ k + y ^ k)
        = (((a + z) ^ k + (a - z) ^ k) / 2 - a ^ k) +
          (((b + z) ^ k + (b - z) ^ k) / 2 - b ^ k) +
          (a ^ k + b ^ k - (x ^ k + y ^ k)) := by ring
      _ ≤ 2 * (k * (k - 1) * (x + y) ^ (k - 2) * z ^ 2) +
          (a ^ k + b ^ k - (x ^ k + y ^ k)) := by linarith [ha_err, hb_err]
      _ ≤ 8 * k * (k - 1) * 2 ^ (k - 2) * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) +
          ((1 - d) * (x ^ k + y ^ k) +
           2 * C₀ * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) - (x ^ k + y ^ k)) := by
          linarith [hz_bound, hmain_pow]
      _ = -d * (x ^ k + y ^ k) +
          (8 * k * (k - 1) * 2 ^ (k - 2) + 2 * C₀) * d * (x ^ (k - 1) * y + y ^ (k - 1) * x) := by
          ring

end KacRelaxation
