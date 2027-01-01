-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Soft.Optimize
public import KacRelaxation.Soft.ScalarTails
public import KacRelaxation.Soft.NLTail
public import KacRelaxation.Soft.RelativePos

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The threshold form of the nonlinear bound, Theorem 3.5(a). -/
def Threshold (d : Data) (γ C : ℝ) :=
  ∀ m, Matches d m → ∀ f, normed f → finiteRelative f → nl m γ f ≠ ∞ →
    ∀ L : ℝ, 48 ≤ L → mean f (high (L/6)) < 1/4 →
      relative f ≤ C * L^(α γ) * (nl m γ f).toReal + C * mean f (high (L/18))

lemma high_antitone {x y : ℝ} (h : x ≤ y) (v : V) : high y v ≤ high x v := by
  unfold high
  split_ifs <;> first | exact le_rfl | positivity | linarith

lemma small_enough {C m z : ℝ} (hc : 1 ≤ C) (hm : m ≤ 1)
    (hz : z ≤ m/(4*C)) (hC : 1 < C) : z < 1/4 := by
  apply hz.trans_lt
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem nonlinear_of_threshold (mass : (∫ v, gaussian v) = 1) {d : Data} {γ C : ℝ}
    (hc : 1 < C) (hs : Threshold d γ C) :
    ∃ c ck B, Constants C c ck B ∧ Nonlinear d γ C c ck B := by
  obtain ⟨c,ck,B,hc',hp,he⟩ := optimize γ hc.le
  refine ⟨c,ck,B,hc',?_⟩
  intro m hm f hf hfin hd
  have hh := relative_nonneg mass f hf hfin
  have h0 := hs m hm f hf hfin hd
  refine ⟨h0,?_,?_⟩
  · intro k hk hw
    rcases hh.eq_or_lt with hh|hh
    · simp only [← hh,mul_zero,zero_mul,zero_div]
      exact ENNReal.toReal_nonneg
    apply hp k hk _ _ _ _ ENNReal.toReal_nonneg
    refine ⟨lt_min one_pos hh,min_le_right _ _,(min_le_left _ _).trans
      (mean_power_one f hf hk hw),?_⟩
    intro L hl hsmall
    have hpow : (L/18)^(-(k-1)) = (18/L)^(k-1) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ L/18), ← Real.inv_rpow (by linarith),inv_div]
    have ht (v : V) : high (L/18) v ≤ (18/L)^(k-1) * power k v := by
      rw [← hpow]
      exact high_power k _ hk (by linarith) v
    have h6 := mean_high f _ hf hw (fun v => (high_antitone
      (show L/18 ≤ L/6 by linarith) v).trans (ht v))
    apply (h0 L hl (h6.trans_lt (small_enough hc.le (min_le_left _ _) hsmall hc))).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_high f _ hf hw ht) (by linarith))
  · intro β a hb ha hw hpos
    apply he β a hb ha _ _ _ _ ENNReal.toReal_nonneg
    refine ⟨lt_min one_pos hpos,min_le_right _ _,(min_le_left _ _).trans
      (mean_exp_one f hf ha hw),?_⟩
    intro L hl hsmall
    have ht := high_exp β a (L/18) hb.1 ha (by linarith)
    have h6 := mean_high f _ hf hw (fun v => (high_antitone
      (show L/18 ≤ L/6 by linarith) v).trans (ht v))
    apply (h0 L hl (h6.trans_lt (small_enough hc.le (min_le_left _ _) hsmall hc))).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_high f _ hf hw ht) (by linarith))

end KacRelaxation.Soft
