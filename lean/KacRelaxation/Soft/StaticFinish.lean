-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.StaticPrep

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma finish_poly {γ C k H D W c : ℝ}
    (hopt : ∀ x y z w : ℝ, 0 ≤ y → PolyAt C γ k x y z w →
      c * x * z^(δ γ k) / w^(δ γ k) ≤ y)
    (hC : 0 ≤ C) (hk : 1 < k) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hW : H ≤ W)
    (ht : ∀ L : ℝ, 48 ≤ L →
      H ≤ C * L^(α γ) * D + C * 3^(k-1) * L^(-(k-1)) * W) :
    c * H^(1 + δ γ k) / W^(δ γ k) ≤ D := by
  rcases hH.eq_or_lt with hzero | hpos
  · have hne : 1 + δ γ k ≠ 0 :=
      (add_pos zero_lt_one (delta_pos γ hk)).ne'
    rw [← hzero, Real.zero_rpow hne, mul_zero, zero_div]
    exact hD
  rw [Real.rpow_add hpos, Real.rpow_one, ← mul_assoc]
  apply hopt H D H W hD
  refine ⟨hpos, le_rfl, hW, ?_⟩
  intro L hL _
  have hL0 : 0 < L := by linarith only [hL]
  have hpow : (3 : ℝ)^(k-1) * L^(-(k-1)) ≤ (18/L)^(k-1) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) hL0.le]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hL0.le)
      (sub_nonneg.mpr hk.le)
  refine (ht L hL).trans (add_le_add le_rfl ?_)
  have htail := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (hpos.le.trans hW)) hC
  simpa only [mul_assoc] using htail

private lemma finish_exp {γ C β a H D W c K : ℝ}
    (hopt : ∀ x y z w : ℝ, 0 ≤ y → ExpAt C γ β a x y z w →
      c * x / logLoss γ β a K w z ≤ y)
    (hC : 0 ≤ C) (hb : 0 < β) (ha : 0 < a) (hD : 0 ≤ D)
    (hW : H ≤ W)
    (ht : ∀ L : ℝ, 48 ≤ L →
      H ≤ C * L^(α γ) * D +
        C * expFactor β a * exp (-(a/2)*(L/3)^(β/2)) * W) :
    0 < H → c * H / logLoss γ β a K W H ≤ D := by
  intro hpos
  apply hopt H D H W hD
  refine ⟨hpos, le_rfl, hW, ?_⟩
  intro L hL _
  have hL0 : 0 < L := by linarith only [hL]
  have hpow : (L/18)^(β/2) ≤ (L/3)^(β/2) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hL]) (by positivity)
  have hexp : exp (-(a/2)*(L/3)^(β/2)) ≤
      exp (-(a/2)*(L/18)^(β/2)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hpow (by linarith only [ha])
  refine (ht L hL).trans (add_le_add le_rfl ?_)
  have htail := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (expFactor_pos hb ha).le)
      (hpos.le.trans hW)) hC
  simpa only [mul_assoc] using htail

private lemma capped_power_tail {n : ℕ} {F : Gas n → ℝ}
    (hf : Density (πN n) F) {k L : ℝ} (hk : 1 < k) (hL : 48 ≤ L) :
    avg F (high (L/3)) ≤
      (3 : ℝ)^(k-1) * L^(-(k-1)) * moment (πN n) F k := by
  have hL0 : 0 < L := by linarith only [hL]
  have htail : avg F (high (L/3)) ≤
      (L/3)^(-(k-1)) * moment (πN n) F k :=
    avg_high hf (power k) (power_cont hk)
      (high_power k (L/3) hk (by positivity))
  have hcoef : (L/3)^(-(k-1)) = (3 : ℝ)^(k-1) * L^(-(k-1)) := by
    rw [Real.div_rpow hL0.le (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_eq_mul_inv, inv_inv, mul_comm]
  rw [hcoef] at htail
  exact htail

private lemma capped_exp_tail {n : ℕ} {F : Gas n → ℝ}
    (hf : Density (πN n) F) {β a L : ℝ} (hb : 0 < β) (ha : 0 < a)
    (hL : 48 ≤ L) :
    avg F (high (L/3)) ≤
      expFactor β a * exp (-(a/2)*(L/3)^(β/2)) * avg F (expo β a) := by
  have hL0 : 0 < L := by linarith only [hL]
  exact avg_high hf (expo β a) (expo_cont hb a)
    (high_exp β a (L/3) hb ha (by positivity))

theorem static_of_basic {d : Data} {γ C : ℝ} (hc : 1 ≤ C)
    (h : Basic d γ C) :
    ∃ c ck B, Constants C c ck B ∧ Static d γ C c ck B := by
  obtain ⟨c, ck, B, hc', hp, he⟩ := optimize γ hc
  refine ⟨c, ck, B, hc', ?_⟩
  intro m hm n hn F hf hi hfin
  obtain ⟨hcap, hpoly, hexp⟩ := h m hm n hn F hf hi hfin
  have hC : 0 ≤ C := zero_le_one.trans hc
  have hH := h_nonneg hf.1
  have hD : 0 ≤ (production m γ F).toReal := ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hFK
    obtain ⟨hbase, hkp, hke⟩ := hcap K hK hFK
    have hCK : 0 ≤ C * (1 + K) :=
      mul_nonneg hC (add_nonneg zero_le_one hK)
    refine ⟨hbase, ?_, ?_⟩
    · intro k hk
      refine finish_poly (hp k hk) hC hk hH hD (hkp k hk) ?_
      intro L hL
      refine (hbase L hL).trans (add_le_add le_rfl ?_)
      have htail := capped_power_tail hf.1 hk hL
      apply le_trans (mul_le_mul_of_nonneg_left htail hCK)
      exact le_of_eq (by ring)
    · intro β a hb ha
      refine finish_exp (he β a hb ha) hC hb.1 ha hD (hke β a hb ha) ?_
      intro L hL
      refine (hbase L hL).trans (add_le_add le_rfl ?_)
      have htail := capped_exp_tail hf.1 hb.1 ha hL
      apply le_trans (mul_le_mul_of_nonneg_left htail hCK)
      exact le_of_eq (by ring)
  · intro k hk
    obtain ⟨hW, ht⟩ := hpoly k hk
    exact ⟨ht, finish_poly (hp k hk) hC hk hH hD hW ht⟩
  · intro β a hb ha
    obtain ⟨hW, ht⟩ := hexp β a hb ha
    exact ⟨ht, finish_exp (he β a hb ha) hC hb.1 ha hD hW ht⟩

end KacRelaxation.Soft
