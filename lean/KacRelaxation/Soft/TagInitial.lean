-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagWeight
public import KacRelaxation.Soft.SphericalDensity
public import KacRelaxation.Soft.WeightedLimit
public import KacRelaxation.Soft.RemoteSpeed

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n k₀ : ℕ} {B : Set V} {w : V → ℝ} {C a ε : ℝ}

lemma normal_pos (v : V) : 0 < gaussian v := by unfold gaussian; positivity

lemma GaussianIntegrals.base (h : GaussianIntegrals) : Integrable gaussian := by
  by_contra hn
  have := h.mass
  rw [integral_undef hn] at this
  norm_num at this

def thermal (v : V) := exp (‖v‖^2/4)

lemma thermal_finite (h : GaussianIntegrals) : hasMoment gaussian thermal := by
  have he : (fun v => thermal v * gaussian v) = fun v => normalConstant * exp (-‖v‖^2/4) := by
    ext v
    unfold thermal gaussian normalConstant
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  unfold hasMoment
  rw [he]
  exact (h.finite 4 (by norm_num)).const_mul _

lemma thermal_bound (h : GaussianIntegrals) (hw : Enveloped C w) :
    hasMoment gaussian w ∧ mean gaussian w ≤ C * mean gaussian thermal := by
  have h1 := (thermal_finite h).const_mul C
  have hl (v : V) : w v * gaussian v ≤ C * (thermal v * gaussian v) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw.2 v).2 (normal_pos v).le
  have hi : hasMoment gaussian w := by
    apply h1.mono' (hw.1.mul (show Measurable gaussian by unfold gaussian; fun_prop)).aestronglyMeasurable
    filter_upwards with v
    change ‖w v * gaussian v‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw.2 _).1 (normal_pos v).le)]
    exact hl v
  refine ⟨hi,?_⟩
  rw [mean,mean,← integral_const_mul]
  exact integral_mono hi h1 hl

lemma ind_enveloped (hc : 1 ≤ C) {s : Set V} (hs : MeasurableSet s) :
    Enveloped C (s.indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator hs,fun v => ⟨indicator_nonneg (fun _ _ => zero_le_one) _,?_⟩⟩
  have hv : 1 ≤ C * exp (‖v‖^2/4) := one_le_mul_of_one_le_of_one_le hc
    (Real.one_le_exp_iff.mpr (by positivity))
  by_cases hx : v ∈ s
  · rwa [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  exact zero_le_one.trans hv

def GoodEnvelope (C : ℝ) (k₀ : ℕ) :=
  1 ≤ C ∧ ∀ v : V, (∀ k ∈ Icc (1:ℝ) k₀, 1 + power k v ≤ C * exp (‖v‖^2/4)) ∧
    ∀ a ∈ Ioc (0:ℝ) (1/4), expo 2 a v ≤ C * exp (‖v‖^2/4)

theorem initial_tests (h : GaussianIntegrals) (hb : smallSet n B)
    (hac : (πN n).map (fun x => x 0) ≪ (volume : Measure V))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (he : ε ∈ Ioo (0:ℝ) 1)
    (hc : GoodEnvelope C k₀) (hr : RareTest n ε)
    (hsz : 2*(C * mean gaussian thermal + 1)/Count n ≤ ε/2)
    (hs : TestBounds n B C ε) : Initial (tilt n B) k₀ a ε := by
  have hf := tilt_good hb
  refine ⟨hf.1,hf.2,fun x _ _ => (tilt_bounds B x).2,tilt_entropy he hr hb,?_,?_,?_⟩
  · apply near_of_tests hf.1.1 hac h.base h.mass
    intro s hs'
    have hh := tilt_test hb (ind_enveloped hc.1 hs') hs
    have hid : mean gaussian (s.indicator (fun _ => 1)) = ∫ v in s, gaussian v := by
      rw [mean,← integral_indicator hs']
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ s <;> simp [hv]
    rw [hid] at hh
    linarith [he.1]
  · have hw : Enveloped C (expo 2 a) :=
      ⟨(expo_cont (by norm_num : (0:ℝ) < 2) a).measurable,
        fun v => ⟨(exp_pos _).le,(hc.2 v).2 a ha⟩⟩
    linarith [tilt_test hb hw hs,he.1]
  intro k hk
  have hp : Continuous (power k) :=
    continuous_norm.rpow_const (fun _ => Or.inr (by linarith [hk.1]))
  have hw : Enveloped C (power k) :=
    ⟨hp.measurable,fun v => ⟨Real.rpow_nonneg (norm_nonneg _) _,
      by linarith [(hc.2 v).1 k hk]⟩⟩
  have hc' : Continuous (fun v => 1 + power k v) := continuous_const.add hp
  have hw' : Enveloped C (fun v => 1 + power k v) := ⟨hc'.measurable,fun v =>
    ⟨add_nonneg zero_le_one (hw.2 v).1,(hc.2 v).1 k hk⟩⟩
  constructor
  · change avg (tilt n B) (power k) ≤ _
    linarith [tilt_test hb hw hs,he.1]
  have hx := tilt_weighted_test hb hw' hc' hs he.1
    (by linarith [(thermal_bound h hw').2,he.2]) hsz
  have h1 : mean gaussian (fun v => 1 + power k v) = 1 + mean gaussian (power k) := by
    simp only [mean,add_mul,one_mul]
    rw [integral_add h.base (thermal_bound h hw).1,h.mass]
  rw [h1] at hx
  exact hx

end KacRelaxation.Soft
