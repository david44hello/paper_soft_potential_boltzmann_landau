-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Evolve
public import KacRelaxation.Soft.PowerTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem normalized_poly {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) (hp : 0 ≤ p)
    (hr : p < 1/d) :
    ∃ C : ℝ, 0 < C ∧ ∀ H m W D Z B, ProfileBound H m W Z B p → Dissipates H D →
      PowerD H m W D c d →
      ∀ t, 0 ≤ t → H t ≤ C * Z * B * (1+t)^(-(1/d-p)) := by
  obtain ⟨C, hC, hwindow⟩ := power_window hc hd hp hr
  refine ⟨C, hC, ?_⟩
  intro H m W D Z B hP hD hpower
  have hZ : 0 < Z := hP.pos
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hP.unit
  have hbase : H 0 / Z ≤ 1 := by
    apply (div_le_iff₀ hZ).2
    rw [one_mul]
    exact hP.base
  have hn : ∀ t, 0 ≤ t → 0 ≤ H t / Z := by
    intro t ht
    exact div_nonneg (hP.nonneg t ht) hZ.le
  have hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      H t / Z + (t-s) * (c / (B*(1+t)^p)^d) * (H t / Z) ^ (1+d) ≤ H s / Z := by
    intro s t hs hst
    have ht : 0 ≤ t := hs.trans hst
    rcases (hP.nonneg t ht).eq_or_lt with hz | hpos
    · have hne : (1 : ℝ) + d ≠ 0 := (add_pos zero_lt_one hd).ne'
      rw [← hz, zero_div, Real.zero_rpow hne, mul_zero, zero_add]
      exact hn s hs
    have hq : 0 < H t / Z := div_pos hpos hZ
    let A : ℝ := B * (1+t)^p
    have hA : 0 < A := lt_of_lt_of_le (hP.mass t ht) (hP.upper t ht)
    let a : ℝ := c * H t * (H t / Z)^d / A^d
    have hnum0 : 0 ≤ c * H t * (H t / Z)^d :=
      mul_nonneg (mul_nonneg hc.le hpos.le) (Real.rpow_nonneg hq.le d)
    have ha : 0 ≤ a :=
      div_nonneg hnum0 (Real.rpow_nonneg hA.le d)
    have hbound : ∀ r ∈ Icc s t, ENNReal.ofReal a ≤ D r := by
      intro r hr'
      by_cases hinf : D r = ∞
      · rw [hinf]
        exact le_top
      have hr0 : 0 ≤ r := hs.trans hr'.1
      have hHt : H t ≤ H r :=
        diss_monotone hD hP.nonneg r t hr0 hr'.2
      have hHr : 0 < H r := lt_of_lt_of_le hpos hHt
      have hm : H t / Z ≤ m r :=
        (div_le_div_of_nonneg_right hHt hZ.le).trans (hP.low r hr0)
      have hW : W r ≤ A := by
        apply (hP.upper r hr0).trans
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (add_nonneg zero_le_one hr0)
            (add_le_add le_rfl hr'.2) hp) hB.le
      have hnum : c * H t * (H t / Z)^d ≤ c * H r * (m r)^d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHt hc.le)
          (Real.rpow_le_rpow hq.le hm hd.le)
          (Real.rpow_nonneg hq.le d) (mul_nonneg hc.le hHr.le)
      have hreal : a ≤ (D r).toReal := by
        calc
          a ≤ c * H r * (m r)^d / A^d :=
            div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hA.le d)
          _ ≤ c * H r * (m r)^d / (W r)^d :=
            div_le_div_of_nonneg_left (hnum0.trans hnum)
              (Real.rpow_pos_of_pos (hP.mass r hr0) d)
              (Real.rpow_le_rpow (hP.mass r hr0).le hW hd.le)
          _ ≤ (D r).toReal := hpower r hr0 hinf hHr
      calc
        ENNReal.ofReal a ≤ ENNReal.ofReal (D r).toReal :=
          ENNReal.ofReal_le_ofReal hreal
        _ = D r := ENNReal.ofReal_toReal hinf
    apply (le_div_iff₀ hZ).2
    calc
      _ = (H t / Z) * Z +
          (t-s) * (c * (H t / Z * Z) * (H t / Z)^d / A^d) := by
        rw [Real.rpow_add hq, Real.rpow_one]
        dsimp only [A]
        ring
      _ = H t + (t-s) * a := by
        simp only [a, div_mul_cancel₀ (H t) hZ.ne']
      _ ≤ H s := diss_step hD hP.nonneg s t hs hst ha hbound
  intro t ht
  have hdecay := hwindow B hP.unit (fun u => H u / Z) hbase hn hstep t ht
  calc
    H t ≤ C * B * (1+t)^(-(1/d-p)) * Z := (div_le_iff₀ hZ).1 hdecay
    _ = C * Z * B * (1+t)^(-(1/d-p)) := by ring

end KacRelaxation.Soft
