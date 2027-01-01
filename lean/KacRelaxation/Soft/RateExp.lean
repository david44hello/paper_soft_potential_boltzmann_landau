-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Evolve
public import KacRelaxation.Soft.ExpTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma exp_denominator_bound {c d a x y u v : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hyx : y ≤ exp x) (hu : 0 ≤ u) (huv : u ≤ v) :
    c / (1 + 2/a)^d / x^d * u ≤ c * v / (1 + 2/a * log y)^d := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlog : 0 ≤ log y := Real.log_nonneg hy
  have hlogx : log y ≤ x := by
    simpa only [Real.log_exp] using Real.log_le_log hy0 hyx
  have hA : 0 < 1 + 2/a := by positivity
  have hden : 0 < 1 + 2/a * log y := by positivity
  have hbound : 1 + 2/a * log y ≤ (1 + 2/a) * x := by
    calc
      1 + 2/a * log y ≤ x + 2/a * x :=
        add_le_add hx (mul_le_mul_of_nonneg_left hlogx (by positivity))
      _ = (1 + 2/a) * x := by ring
  have hpow : (1 + 2/a * log y)^d ≤ ((1 + 2/a) * x)^d :=
    Real.rpow_le_rpow hden.le hbound hd.le
  calc
    c / (1 + 2/a)^d / x^d * u = c * u / ((1 + 2/a) * x)^d := by
      rw [Real.mul_rpow hA.le hx0.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ c * u / (1 + 2/a * log y)^d :=
      div_le_div_of_nonneg_left (mul_nonneg hc.le hu)
        (Real.rpow_pos_of_pos hden d) hpow
    _ ≤ c * v / (1 + 2/a * log y)^d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv hc.le)
        (Real.rpow_pos_of_pos hden d).le

private lemma exp_profile_step {c d p a K Z B : ℝ}
    {H m W : ℝ → ℝ} {D : ℝ → ℝ≥0∞}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 ≤ p)
    (ha : 0 < a) (hk : 1 ≤ K)
    (hb : ProfileBound H m W Z B p) (hs : Dissipates H D)
    (hD : ExpD H m W D c d a K)
    (s t x : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (hx : 1 ≤ x)
    (hbar : K * B * (1+t)^p * exp (-x) < H t / Z) :
    H t / Z + (t-s) * (c / (1 + 2/a)^d / x^d) * (H t / Z) ≤ H s / Z := by
  have hZ : 0 < Z := hb.pos
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb.unit
  have ht0 : 0 ≤ t := hs0.trans hst
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hHtZ : 0 < H t / Z := lt_of_le_of_lt (by positivity) hbar
  have hHt : 0 < H t := by
    simpa only [zero_mul] using (lt_div_iff₀ hZ).mp hHtZ
  have hbound : ∀ r ∈ Icc s t,
      ENNReal.ofReal (c / (1 + 2/a)^d / x^d * H t) ≤ D r := by
    intro r hr
    by_cases hfin : D r = ∞
    · rw [hfin]
      exact le_top
    have hr0 : 0 ≤ r := hs0.trans hr.1
    have hmono : H t ≤ H r :=
      diss_monotone hs hb.nonneg r t hr0 hr.2
    have hHr : 0 < H r := hHt.trans_le hmono
    have htm : H t / Z ≤ m r :=
      (div_le_div_of_nonneg_right hmono hZ.le).trans (hb.low r hr0)
    have hmr : 0 < m r := hHtZ.trans_le htm
    have hw : W r ≤ B * (1+t)^p := by
      refine (hb.upper r hr0).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hr.2) hp
    have hratio1 : 1 ≤ K * W r / m r := by
      apply (le_div_iff₀ hmr).mpr
      exact mul_le_mul hk (hb.high r hr0) hmr.le hK.le
    have hratio2 : K * W r / m r ≤ exp x := by
      have hbar' : K * B * (1+t)^p ≤ m r * exp x := by
        apply (div_le_iff₀ (Real.exp_pos x)).mp
        rw [div_eq_mul_inv, ← Real.exp_neg]
        exact hbar.le.trans htm
      apply (div_le_iff₀ hmr).mpr
      calc
        K * W r ≤ K * (B * (1+t)^p) :=
          mul_le_mul_of_nonneg_left hw hK.le
        _ = K * B * (1+t)^p := by ring
        _ ≤ m r * exp x := hbar'
        _ = exp x * m r := mul_comm _ _
    have hreal : c / (1 + 2/a)^d / x^d * H t ≤ (D r).toReal :=
      (exp_denominator_bound hc hd ha hx hratio1 hratio2 hHt.le hmono).trans
        (hD r hr0 hfin hHr)
    calc
      ENNReal.ofReal (c / (1 + 2/a)^d / x^d * H t)
          ≤ ENNReal.ofReal (D r).toReal := ENNReal.ofReal_le_ofReal hreal
      _ = D r := ENNReal.ofReal_toReal hfin
  have hcoeff : 0 ≤ c / (1 + 2/a)^d / x^d * H t := by positivity
  have hstep := diss_step hs hb.nonneg s t hs0 hst hcoeff hbound
  calc
    H t / Z + (t-s) * (c / (1 + 2/a)^d / x^d) * (H t / Z)
        = (H t + (t-s) * (c / (1 + 2/a)^d / x^d * H t)) / Z := by ring
    _ ≤ H s / Z := div_le_div_of_nonneg_right hstep hZ.le

theorem normalized_exp {c d p a K : ℝ} (hc : 0 < c) (hd : 0 < d) (hp : 0 ≤ p)
    (ha : 0 < a) (hk : 1 ≤ K) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ H m W D Z B, ProfileBound H m W Z B p → Dissipates H D →
      ExpD H m W D c d a K →
      ∀ t, 0 ≤ t → H t ≤ C * Z * B * exp (-r*t^(1/(1+d))) := by
  have hcoeff : 0 < c / (1 + 2/a)^d := by positivity
  obtain ⟨C, r, hC, hr, hwin⟩ := exp_window hcoeff hd hp
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hk
  refine ⟨C * K, r, mul_pos hC hK, hr, ?_⟩
  intro H m W D Z B hb hs hD t ht
  have hKB : 1 ≤ K * B := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ K * B := mul_le_mul hk hb.unit zero_le_one hK.le
  have h0 : H 0 / Z ≤ 1 := by
    apply (div_le_iff₀ hb.pos).mpr
    rw [one_mul]
    exact hb.base
  have hn : ∀ u : ℝ, 0 ≤ u → 0 ≤ H u / Z := by
    intro u hu
    exact div_nonneg (hb.nonneg u hu) hb.pos.le
  have hm : ∀ s u : ℝ, 0 ≤ s → s ≤ u → H u / Z ≤ H s / Z := by
    intro s u hs0 hsu
    exact div_le_div_of_nonneg_right
      (diss_monotone hs hb.nonneg s u hs0 hsu) hb.pos.le
  have hres := hwin (K * B) hKB (fun u => H u / Z) h0 hn hm
    (exp_profile_step hc hd hp ha hk hb hs hD) t ht
  calc
    H t ≤ C * (K * B) * exp (-r*t^(1/(1+d))) * Z :=
      (div_le_iff₀ hb.pos).mp hres
    _ = C * K * Z * B * exp (-r*t^(1/(1+d))) := by ring

end KacRelaxation.Soft
