-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Polynomial

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma window_scale {x y q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 ≤ q) (hxy : y ≤ 2 * x) :
    x ^ (-q) ≤ (2 : ℝ) ^ q * y ^ (-q) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv,
    ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hx q)
      (Real.rpow_pos_of_pos hy q), one_mul,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
  exact Real.rpow_le_rpow hy.le hxy hq

private lemma window_coefficient {c d x : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) :
    (c / x ^ d) ^ (-(1 / d)) = c ^ (-(1 / d)) * x := by
  have he : d * (-(1 / d)) = -(1 : ℝ) := by
    rw [mul_neg, one_div, mul_inv_cancel₀ hd.ne']
  rw [Real.div_rpow hc.le (Real.rpow_nonneg hx.le d),
    ← Real.rpow_mul hx.le, he, Real.rpow_neg hx.le, Real.rpow_one,
    div_inv_eq_mul]

private lemma window_extension {c d p B T : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hp : 0 ≤ p) (hB : 0 < B) (h : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      h t + (t-s) * (c / (B*(1+t)^p)^d) * h t ^ (1+d) ≤ h s) :
    ∃ g : ℝ → ℝ, g T = h T ∧
      (∀ t, 0 ≤ t → 0 ≤ g t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        g t + (t-s) * (c / (B*(1+T)^p)^d) * g t ^ (1+d) ≤ g s) := by
  let g : ℝ → ℝ := fun t => if t ≤ T then h t else 0
  have hg : ∀ t, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    dsimp [g]
    split
    · exact hn t ht
    · exact le_rfl
  refine ⟨g, by simp [g], hg, ?_⟩
  intro s t hs hst
  have ht : 0 ≤ t := hs.trans hst
  by_cases htT : t ≤ T
  · have hsT : s ≤ T := hst.trans htT
    have hpow : (1+t)^p ≤ (1+T)^p := by
      apply Real.rpow_le_rpow (by positivity) _ hp
      linarith
    have hcoef : c / (B*(1+T)^p)^d ≤ c / (B*(1+t)^p)^d := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hpow hB.le) hd.le
    simp only [g, if_pos htT, if_pos hsT]
    apply le_trans _ (hstep s t hs hst)
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hst))
        (Real.rpow_nonneg (hn t ht) _))
  · have hz : g t = 0 := by simp [g, htT]
    have he : (1 : ℝ) + d ≠ 0 := by linarith
    rw [hz, Real.zero_rpow he, mul_zero, zero_add]
    exact hg s hs

/-- Uniform polynomial comparison for entropy normalized by its initial size.
The exponent p measures allowed polynomial growth of the moment. -/
theorem power_window {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) (hp : 0 ≤ p) (hr : p < 1/d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 1 ≤ B → ∀ h : ℝ → ℝ, h 0 ≤ 1 →
      (∀ t, 0 ≤ t → 0 ≤ h t) →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        h t + (t-s) * (c / (B*(1+t)^p)^d) * h t ^ (1+d) ≤ h s) →
      ∀ T : ℝ, 0 ≤ T → h T ≤ C * B * (1+T)^(-(1/d-p)) := by
  obtain ⟨K, hK, hdecay⟩ := KacRelaxation.power_time_decay hd
  let M : ℝ := max 1 (K * c ^ (-(1/d)))
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hMK : K * c ^ (-(1/d)) ≤ M := le_max_right _ _
  have hq : 0 ≤ 1/d := hp.trans hr.le
  refine ⟨M * (2 : ℝ) ^ (1/d), by positivity, ?_⟩
  intro B hB h h0 hn hstep T hT
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h1T : 0 < 1 + T := by linarith
  have hbase : 1 ≤ M * B * (1+T)^p := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hM hB)
      (Real.one_le_rpow (by linarith) hp)
  calc
    h T ≤ M * B * (1+T)^p * ((2 : ℝ) ^ (1/d) * (1+T)^(-(1/d))) := by
      rcases le_total T 1 with hsmall | hlarge
      · have hmono : h T ≤ h 0 := by
          have hnT := hn T hT
          apply le_trans _ (hstep 0 T le_rfl hT)
          apply le_add_of_nonneg_right
          rw [sub_zero]
          positivity
        have htime := window_scale (x := 1) (y := 1+T)
          zero_lt_one h1T hq (by linarith)
        rw [Real.one_rpow] at htime
        exact hmono.trans (h0.trans
          (one_le_mul_of_one_le_of_one_le hbase htime))
      · have hTpos : 0 < T := by linarith
        obtain ⟨g, hgT, hg, hgstep⟩ :=
          window_extension (T := T) hc hd hp hBpos h hn hstep
        have hbound := hdecay g (c / (B*(1+T)^p)^d)
          (by positivity) hg hgstep T hTpos
        rw [hgT, window_coefficient hc hd
          (show 0 < B * (1+T)^p by positivity)] at hbound
        have htime := window_scale hTpos h1T hq (by linarith)
        calc
          h T ≤ K * (c ^ (-(1/d)) * (B * (1+T)^p)) * T ^ (-(1/d)) :=
            hbound
          _ = K * c ^ (-(1/d)) * B * (1+T)^p * T ^ (-(1/d)) := by
            ring
          _ ≤ M * B * (1+T)^p * ((2 : ℝ) ^ (1/d) * (1+T)^(-(1/d))) := by
            apply mul_le_mul _ htime (by positivity) (zero_le_one.trans hbase)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMK hBpos.le) (by positivity)
    _ = M * (2 : ℝ) ^ (1/d) * B * (1+T)^(-(1/d-p)) := by
      rw [show -(1/d-p) = p + -(1/d) by ring, Real.rpow_add h1T]
      ring

end KacRelaxation.Soft
