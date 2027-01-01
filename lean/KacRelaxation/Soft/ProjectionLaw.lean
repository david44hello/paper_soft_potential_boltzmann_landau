-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.ProjectionLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {D γ C ε : ℝ} {B : Set V} {c : ℕ → ℝ}

lemma first_probability (n : ℕ) : IsProbabilityMeasure (firstLaw n) := by
  let _ := gas_probability n
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Idx n)).aemeasurable).mpr (gas_probability n)

theorem first_ac (l : ProjectionLaw n c) : firstLaw n ≪ (volume : Measure V) := by
  let _ := first_probability n
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hz
  have hh := l.marginal s hs
  rw [setIntegral_measure_zero _ hz] at hh
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hh

lemma hit_first (n : ℕ) (hB : MeasurableSet B) (i : Idx n) :
    πN n (hit B i) = firstLaw n B := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have h := (gas_permute e).measure_preimage (hit_meas hB (0 : Idx n)).nullMeasurableSet
  rw [firstLaw,Measure.map_apply (measurable_pi_apply (0 : Idx n)) hB]
  have hf : hit B i = (fun x : Gas n => x ∘ e) ⁻¹' hit B 0 := by
    ext x
    simp only [Set.mem_preimage,hit,Set.mem_ofPred_eq,Function.comp_apply,he]
  rw [hf]
  exact h

lemma positive_ball (h : GaussianIntegrals) (y : V) :
    0 < ∫ v in Metric.ball y 1, gaussian v := by
  have hs : Function.support gaussian = Set.univ :=
    Set.eq_univ_of_forall fun v => (normal_pos v).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun v => (normal_pos v).le) h.base.integrableOn,hs,Set.univ_inter]
  exact Metric.measure_ball_pos _ _ one_pos

theorem mark_ball (h : GaussianIntegrals) (l : ∀ᶠ n in atTop, ProjectionLaw n c)
    (y : V) :
    ∀ᶠ n in atTop, ∃ B, B ⊆ Metric.ball y 1 ∧ smallSet n B := by
  have hc := normalizer_limit h (l.mono fun _ hl => hl.mass)
  have hA : MeasurableSet (Metric.ball y 1) := Metric.isOpen_ball.measurableSet
  have hm := (projection_integral h hc (Metric.ball y 1)).congr'
    (l.mono fun _ hl => (hl.marginal _ hA).symm)
  have hh := thin_set first_probability (l.mono fun _ hl => first_ac hl) hA
    (positive_ball h y) hm
  filter_upwards [hh] with n hn
  obtain ⟨B,hB,hsub,hp⟩ := hn
  refine ⟨B,hsub,hB,fun i => ?_⟩
  rw [Measure.real,hit_first n hB i]
  exact hp

lemma marked_size (hb : smallSet n B) : (firstLaw n).real B = rare n := by
  rw [Measure.real,← hit_first n hb.1 (0 : Idx n)]
  exact hb.2 0

lemma rate_control (hl : ProjectionLaw n c) (hb : smallSet n B)
    (hh : ∀ v ∈ B, ∀ w, spherConditional c n v w ≤ normalCap * exp (-‖w‖^2/3))
    (hv : ∀ v ∈ B, (∫⁻ w, weight γ ‖v-w‖ * ENNReal.ofReal (normalCap * exp (-‖w‖^2/3))) ≤
      ENNReal.ofReal D) : slowSet n B γ D := by
  let _ := first_probability n
  intro i j hij
  have hm : Measurable (Function.uncurry (fun v w : V => weight γ ‖v-w‖)) :=
    (measurable_fst.sub measurable_snd).norm.ennreal_ofReal.pow_const _
  unfold pairRate
  rw [hl.pair _ hb.1 i j hij _ hm,← marked_size hb,
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top _ _),mul_comm,
    ← setLIntegral_const]
  apply setLIntegral_mono' hb.1
  intro v hv'
  refine le_trans (lintegral_mono fun w => ?_) (hv v hv')
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hh v hv' w)) bot_le

lemma conditional_test (hl : ProjectionLaw n c) (hb : smallSet n B)
    (hv : ∀ v ∈ B, TestControl C ε (spherConditional c n v))
    {w : V → ℝ} (hw : Enveloped C w) (i : Idx n) (hi : i ≠ 0) :
    (∫ x in hit B i, w (x 0) ∂πN n) ≤ rare n * (mean gaussian w + ε) := by
  let _ := first_probability n
  obtain ⟨hj,he⟩ := hl.slice B hb.1 i hi w hw.1 (unweighted_test n hw)
  rw [he,← marked_size hb]
  have hh := setIntegral_mono_on hj.integrableOn
    (integrable_const (μ:=(firstLaw n).restrict B) (mean gaussian w + ε)) hb.1
    (fun v hv' => (hv v hv').2 w hw)
  rwa [setIntegral_const,smul_eq_mul] at hh

theorem test_bounds (hl : ProjectionLaw n c) (hb : smallSet n B) (hC : 0 < C)
    (he : 0 < ε) {M : ℝ} (hM : ∀ v ∈ B, ‖v‖ ≤ M)
    (hf : TestControl C (ε/8) (spherMarginal c n))
    (hv : ∀ v ∈ B, TestControl C (ε/8) (spherConditional c n v))
    (hsz : C * exp (M^2/4) / Count n ≤ ε/8) :
    TestBounds n B C ε := by
  intro w hw
  have h0 (v) := (hw.2 v).1
  have hm : 0 ≤ mean gaussian w := integral_nonneg fun v =>
    mul_nonneg (h0 v) (normal_pos v).le
  have hh (v) (hb' : v ∈ B) : w v ≤ C * exp (M^2/4) := by
    refine (hw.2 v).2.trans ?_
    have hu := hM v hb'
    gcongr
  constructor
  · rw [hl.test _ hw.1 (unweighted_test n hw)]
    linarith [hf.2 w hw]
  have hx := mark_test (T:=C * exp (M^2/4)) (d:=mean gaussian w + ε/8) hb hw.1 (unweighted_test n hw) (by positivity)
    (by positivity) h0 hh (conditional_test hl hb hv hw)
  linarith

lemma vanishing_cost (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, a / Count n ≤ b :=
  ((tendsto_const_nhds (x:=a)).div_atTop size_limit).eventually (ge_mem_nhds hb)

theorem cutoff_datum (h : GaussianIntegrals) (pf : ProjectionFormula)
    (hg : γ ∈ Ioo (-3:ℝ) 0) (hD : 0 < D)
    {k₀ : ℕ} (hk : 1 ≤ k₀) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∃ B, smallSet n B ∧ slowSet n B γ D ∧ Initial (tilt n B) k₀ a ε := by
  obtain ⟨c,hl⟩ := pf
  obtain ⟨L,hL,hs⟩ := remote_speed hg.2 (h.localPower γ hg.1) normalCap_pos
    (h.finite 3 (by norm_num)) hD
  let y : V := EuclideanSpace.single 0 (L+1)
  have hy : ‖y‖ = L+1 := by simp [y,abs_of_nonneg (show 0 ≤ L+1 by linarith)]
  obtain ⟨C,hC,hC'⟩ := thermal_envelope k₀ hk
  have hC0 : 0 < C := by linarith
  have he' : 0 < ε/8 := by linarith [he.1]
  have hc := normalizer_limit h (hl.mono fun _ hp => hp.mass)
  have hf := regular_limit h (p:=spherMarginal c) (fun _ => project_meas ..)
    (uncond_limit hc) hC0 he'
  have hv := regular_uniform h hc (R:=L+2) (by linarith) hC0 he'
  filter_upwards [hl,mark_ball h hl y,hf,hv,rare_test he.1,
    vanishing_cost (2*(C * mean gaussian thermal + 1)) (by linarith [he.1] : 0 < ε/2),
    vanishing_cost (C * exp ((L+2)^2/4)) he'] with n hln hB hfn hvn hr hz ht
  obtain ⟨B,hsub,hb⟩ := hB
  have hshell (v : V) (hv' : v ∈ B) : L ≤ ‖v‖ ∧ ‖v‖ ≤ L+2 := by
    have hh := Metric.mem_ball.mp (hsub hv')
    have hu := abs_le.mp ((abs_norm_sub_norm_le v y).trans (le_of_lt (by
      rwa [← dist_eq_norm])))
    constructor <;> linarith
  have hM (v : V) (h' : v ∈ B) := (hshell v h').2
  have hq (v : V) (h' : v ∈ B) := hvn v (hM v h')
  refine ⟨B,hb,rate_control hln hb (fun v h' w => ((hq v h').1 w).2)
    (fun v h' => hs v (hshell v h').1),?_⟩
  exact initial_tests h hb (first_ac hln) ha he ⟨hC,hC'⟩ hr hz
    (test_bounds hln hb hC0 he.1 hM hfn hq ht)

end KacRelaxation.Soft
