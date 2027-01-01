-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.FrameBudget
public import KacRelaxation.Soft.Sobolev
public import KacRelaxation.Soft.NLResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {d : Data} {γ C c L : ℝ} {f : V → ℝ} {m : Model}

lemma test_window {φ : V → ℝ} {t K : ℝ} (hK : 0 < K) (ht : t < mean f φ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ t + 10*K*ε < mean f φ := by
  have hp := sub_pos.mpr ht
  let z := (mean f φ - t)/(20*K)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨min z (1/4),lt_min hz (by norm_num),min_le_right ..,?_⟩
  have h := mul_le_mul_of_nonneg_left (min_le_left z (1/4)) (show 0 ≤ 10*K by positivity)
  have he : 10*K*z = (mean f φ - t)/2 := by unfold z; field_simp; norm_num
  linarith

lemma rhs_real {t D T : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ D) (hc : 1 ≤ C) (hL : 48 ≤ L)
    (hh : 0 ≤ T) {n : ℕ}
    (h : ENNReal.ofReal t * (1/2) ≤
      (ENNReal.ofReal (C * L^(α γ)) * ENNReal.ofReal ((2:ℝ)^|γ|)) *
        (4 * ENNReal.ofReal D) +
      (ENNReal.ofReal C * 4) * ENNReal.ofReal T + ENNReal.ofReal (3 / Count n)) :
    t ≤ (8*C*2^|γ|) * L^(α γ) * D + 8*C*T + 6 / Count n := by
  have hp : 0 < C := by linarith
  have hl : 0 < L := by linarith
  have hn : 0 < Count n := by unfold Count; positivity
  have h1 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (show 0 ≤ C * L^(α γ) by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^|γ| by positivity),ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (show 0 ≤ 3 / Count n by positivity)] at h1
  rw [ENNReal.toReal_ofReal ht] at h1
  rw [show 6/Count n = 2 * (3/Count n) by ring]
  linarith only [h1]

theorem physical_test (u : ProductInputs) (master : Master d γ C) (hc : 1 ≤ C)
    (lin : Unconditional d γ c) (hm : Matches d m) (hg : γ ≤ 0) (hf : normed f)
    (hi : finiteRelative f) (hL : 48 ≤ L) (hT : mean f (high (L/6)) < 1/4)
    {D t : ℝ} (hd : 0 < D) (hD : nl m γ f < ENNReal.ofReal D)
    (ht : 0 ≤ t) (hr : t < relative f) :
    t ≤ (8*C*2^|γ|) * L^(α γ) * D + 8*C*mean f (high (L/18)) := by
  let _ := u.sigma
  obtain ⟨φ,K,hφ,hk⟩ := u.dual f hf hi t hr
  obtain ⟨ε,he,he',havg⟩ := test_window hφ.1 hk
  obtain ⟨q,hq,hq',hw⟩ := flux (sobolev_slices u.polar u.mollify) hf.1 hm hg hD
  have hmass := typical_mass u.polar u.weak hf hφ hL hT he he' havg
  have hhalf : (1/2:ℝ≥0∞) < 1 := by norm_num
  have hδ := (u.normal.typical ε he).eventually (lt_mem_nhds hhalf)
  have hh : 0 ≤ mean f (high (L/18)) := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.1.nonneg] with x hx
    exact mul_nonneg (by unfold high; split <;> positivity) hx
  have hN : Tendsto Count atTop atTop := by
    unfold Count
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hl := (tendsto_const_nhds (x:=(8*C*2^|γ|) * L^(α γ) * D +
    8*C*mean f (high (L/18)))).add ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop hN)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop 2,hmass,hδ] with n hn hx hy
  have hsmall := gaussian_event u.normal hn hφ (le_of_lt hy) t L
  exact rhs_real ht hd.le hc hL hh (integrated_budget (u.polar _ hn) hm hf hc hn master lin
    hL ht he' hφ.2.2.2.1 hsmall hw hq hq'.le hx)

theorem threshold (u : ProductInputs) (master : Master d γ C) (hc : 1 ≤ C)
    (lin : Unconditional d γ c) (hg : γ ≤ 0) :
    Threshold d γ (8*C*2^|γ|) := by
  intro m hm f hf hi hd L hL hT
  let D := (nl m γ f).toReal
  let K := 8*C*2^|γ|
  have hu : 8*C ≤ K := le_mul_of_one_le_right (by linarith)
    (one_le_rpow (by norm_num) (abs_nonneg _))
  have hp : 0 < K := by linarith
  have hl : 0 < L := by linarith
  have hh : 0 ≤ mean f (high (L/18)) := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.1.nonneg] with x hx
    exact mul_nonneg (by unfold high; split <;> positivity) hx
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  by_cases hr : 0 ≤ t
  · have hcont : Continuous (fun x : ℝ => K * L^(α γ) * x + K * mean f (high (L/18))) :=
      by fun_prop
    refine ge_of_tendsto (hcont.continuousWithinAt (x:=D) (s:=Ioi D)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hy : D < x := hx
    have hx' : 0 < x := hD.trans_lt hy
    have hdx : nl m γ f < ENNReal.ofReal x := by
      rw [← ENNReal.ofReal_toReal hd]
      exact (ENNReal.ofReal_lt_ofReal_iff hx').mpr hy
    exact (physical_test u master hc lin hm hg hf hi hL hT hx' hdx hr ht).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hh))
  exact (le_of_not_ge hr).trans (by positivity)

theorem nonlinear (u : ProductInputs) (master : MasterGoal)
    (lin : UnconditionalGoal) : NonlinearGoal := by
  intro d γ hg
  obtain ⟨C,hC,h⟩ := master d γ hg
  obtain ⟨c,_,h'⟩ := lin d γ hg
  have hK : 1 < 8*C*2^|γ| := lt_of_lt_of_le (by linarith : 1 < 8*C)
    (le_mul_of_one_le_right (by linarith) (one_le_rpow (by norm_num) (abs_nonneg _)))
  exact ⟨_,nonlinear_of_threshold u.mass hK (threshold u h hC h' hg.2.1)⟩

end KacRelaxation.Soft
