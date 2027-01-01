-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Empirical
public import KacRelaxation.Soft.ProductMeas
public import KacRelaxation.Soft.Signed
public import KacRelaxation.Soft.NLTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f φ : V → ℝ} {ρ ν : ℕ → Measure Frame} {δ r L K : ℝ}

def event (n : ℕ) (φ : V → ℝ) (L z : ℝ) :=
  {x : Gas n | x ∉ bad L n ∧ z < psi φ x}

def regionEvent (n : ℕ) (φ : V → ℝ) (L z δ : ℝ) :=
  near δ ×ˢ event n φ L z

lemma psi_meas (n : ℕ) (hm : Measurable φ) : Measurable (psi (n:=n) φ) := by
  unfold psi
  exact (Finset.measurable_fun_sum _ fun i _ => hm.comp (measurable_pi_apply i)).div_const _

lemma near_meas (δ : ℝ) : MeasurableSet (near δ) :=
  (measurableSet_le (show Measurable (fun y : Frame => ‖y.1‖) by fun_prop)
    (measurable_const (a:=δ))).inter
    (measurableSet_le (show Measurable (fun y : Frame => |y.2-1|) by fun_prop)
      (measurable_const (a:=δ)))

lemma event_meas (n : ℕ) (hm : Measurable φ) (L z : ℝ) : MeasurableSet (event n φ L z) :=
  (Peel.bad_meas L n).compl.inter (measurableSet_lt measurable_const (psi_meas n hm))

lemma high_measurable' (L : ℝ) : Measurable (high L) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma empirical_event (n : ℕ) {u : V → ℝ} (hu : Measurable u) (z : ℝ) :
    MeasurableSet (averageEvent n u z) :=
  measurableSet_lt measurable_const ((psi_meas n hu).comp physical_meas)

lemma frame_average {ρ : Measure Frame} [SigmaFinite ρ] (hp : PolarVolume n ρ)
    (g : Gas n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, ∫⁻ x, g (physical y x) ∂πN n ∂ρ) = ∫⁻ v, g v := by
  let _ := gas_probability n
  have he := lintegral_map (μ:=ρ.prod (πN n)) hg hp.coords.measurable
  rw [hp.coords.map_eq,lintegral_prod (fun p : Frame × Gas n => g (physical p.1 p.2))
    (hg.comp hp.coords.measurable).aemeasurable] at he
  exact he.symm

def mixed (ρ : Measure Frame) (n : ℕ) (f : V → ℝ) :=
  (ρ.prod (πN n)).withDensity fun p => ENNReal.ofReal (sectionF f p.1 p.2)

lemma mixed_prob {ρ : Measure Frame} [SigmaFinite ρ] (hp : PolarVolume n ρ)
    (hf : Density volume f) : IsProbabilityMeasure (mixed ρ n f) := by
  let _ := gas_probability n
  have hm := (sample_meas (n:=n) hf.meas).ennreal_ofReal
  refine ⟨?_⟩
  rw [mixed,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := lintegral_map (μ:=ρ.prod (πN n)) hm hp.coords.measurable
  rw [hp.coords.map_eq,hp.product f hf] at h
  exact h.symm

lemma expectation_eq {ρ : Measure Frame} [SigmaFinite ρ]
    (hf : Density volume f) {A : Set (Frame × Gas n)} (ha : MeasurableSet A) :
    expectation ρ n f A = mixed ρ n f A := by
  let _ := gas_probability n
  have hm := ((sample_meas (n:=n) hf.meas).comp physical_meas).ennreal_ofReal
  rw [mixed,withDensity_apply _ ha,← lintegral_indicator ha,
    lintegral_prod (A.indicator (fun p => ENNReal.ofReal (sectionF f p.1 p.2)))
      (hm.indicator ha).aemeasurable]
  rfl

lemma together {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (h1 : 7/8 < P A) (h2 : 7/8 < P B) (h3 : 7/8 < P C) :
    1/2 ≤ P (A ∩ B ∩ C) := by
  have he (S : Set Ω) (hs : MeasurableSet S) (h : 7/8 < P S) : P Sᶜ ≤ 1/8 := by
    rw [prob_compl_eq_one_sub hs]
    refine (tsub_le_tsub_left h.le _).trans ?_
    rw [tsub_le_iff_right,← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h : P (A ∩ B ∩ C)ᶜ ≤ 1/2 := by
    rw [compl_inter,compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add (he _ ha h1) (he _ hb h2))) (he _ hc h3)).trans ?_)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hq := prob_compl_eq_one_sub ((ha.inter hb).inter hc).compl (μ:=P)
  rw [compl_compl] at hq
  rw [hq]
  exact le_trans (by norm_num : (1/2:ℝ≥0∞) ≤ 1 - 1/2) (tsub_le_tsub_left h _)

lemma empirical_moment (hf : normed f) (hφ : LipTest φ K) :
    hasMoment f φ := by
  apply ((density_integrable hf.1).norm.const_mul K).mono'
    (hφ.2.2.2.1.mul hf.1.meas).aestronglyMeasurable
  filter_upwards with v
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (φ v)]
  exact mul_le_mul_of_nonneg_right (hφ.2.1 v) (norm_nonneg _)

lemma empirical_tail (hf : normed f) (L : ℝ) : hasMoment f (high L) := by
  have hi : Integrable (fun v => ‖v‖^2 * f v) := by
    by_contra h
    have hh := hf.2.2.2
    rw [integral_undef h] at hh
    norm_num at hh
  refine (hi.indicator (measurableSet_lt (measurable_const (a:=L))
    (show Measurable (fun v : V => ‖v‖^2) by fun_prop))).congr ?_
  filter_upwards with v
  simp [Set.indicator,high,ite_mul]

lemma typical_mass [∀ n, SigmaFinite (ρ n)] (hp : ∀ n, 2 ≤ n → PolarVolume n (ρ n))
    (hl : SampleLLN ρ) (hf : normed f) (hφ : LipTest φ K)
    (hL : 48 ≤ L) (ht : mean f (high (L/6)) < 1/4)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hr : r + 10*K*δ < mean f φ) :
    ∀ᶠ n in atTop, 1/2 ≤ expectation (ρ n) n f (regionEvent n φ L (r+5*K*δ) δ) := by
  let w := fun v => -high (L/6) v
  have hm : Measurable w := (high_measurable' _).neg
  have hw : hasMoment f w := by
    simpa only [w,hasMoment,neg_mul,Pi.neg_def] using
      (show Integrable (fun v => -(high (L/6) v * f v)) from (empirical_tail hf (L/6)).neg)
  have hc : -(1/3) < mean f w := by
    simp only [mean,w,neg_mul,integral_neg]
    unfold mean at ht
    linarith
  have h7 : (7/8 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨h1,h2⟩ := hl f hf
  have h3 := h2 φ hφ.2.2.2.1 (empirical_moment hf hφ) _ hr
  have h4 := h2 w hm hw _ hc
  filter_upwards [eventually_ge_atTop 2,(h1 δ hd).eventually (lt_mem_nhds h7),
    h3.eventually (lt_mem_nhds h7),h4.eventually (lt_mem_nhds h7)] with n hn ha hb hc'
  let _ := gas_probability n
  let _ := mixed_prob (hp n hn) hf.1
  have hA : MeasurableSet (macroEvent n δ) := (near_meas δ).preimage measurable_fst
  have hB := empirical_event n hφ.2.2.2.1 (r+10*K*δ)
  have hC := empirical_event n hm (-(1/3))
  have htog := together (P:=mixed (ρ n) n f) hA hB hC
    (lt_of_lt_of_eq ha (expectation_eq hf.1 hA))
    (lt_of_lt_of_eq hb (expectation_eq hf.1 hB))
    (lt_of_lt_of_eq hc' (expectation_eq hf.1 hC))
  rw [regionEvent,expectation_eq hf.1 ((near_meas _).prod (event_meas n hφ.2.2.2.1 _ _))]
  apply htog.trans
  apply measure_mono_ae
  have hs : ∀ᵐ p ∂mixed (ρ n) n f, energy p.2 = 3 * Count n := by
    apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact Measure.quasiMeasurePreserving_snd.ae ((gas_shell n).mono fun _ h => h.1)
  filter_upwards [hs] with p hx h
  have hy : p.1 ∈ near δ := h.1.1
  have ht' : -(1/3) < psi w (physical p.1 p.2) := h.2
  have hpsi : psi (high (L/6)) (physical p.1 p.2) < 1/3 := by
    simp only [psi,w,Finset.sum_neg_distrib,neg_div,neg_lt_neg_iff] at ht'
    exact ht'
  refine ⟨hy,empirical_good hy hu hL p.2 hpsi,?_⟩
  have hv : r+10*K*δ < psi φ (physical p.1 p.2) := h.1.2
  have hx' := (abs_le.mp (empirical_lip hy _ hx φ hφ)).2
  linarith only [hx',hv]

/-- A single empirical test on the standardized velocities is exponentially
unlikely under the uniform shell. The comparison uses independent Gaussian
coordinates with center and scale in a small fixed window. -/
lemma gaussian_event (hν : GaussianPolar ν) (hn : 2 ≤ n)
    (hφ : LipTest φ K) (hδ : 1/2 ≤ ν n (near δ)) (r L : ℝ) :
    ENNReal.ofReal (exp (r * Count n)) * πN n (event n φ L (r+5*K*δ)) ≤ 2 := by
  let _ := gas_probability n
  let _ := hν.probability n
  let E := event n φ L (r+5*K*δ)
  let c := ENNReal.ofReal (exp (r * Count n))
  let I := fun y : Frame => ∫⁻ x, ENNReal.ofReal (exp (∑ i, φ (physical y x i))) ∂πN n
  have he := event_meas n hφ.2.2.2.1 L (r+5*K*δ)
  have hsmall (y : Frame) (hy : y ∈ near δ) : c * πN n E ≤ I y := by
    rw [← setLIntegral_const,← lintegral_indicator he]
    apply lintegral_mono_ae
    filter_upwards [gas_shell n] with x hx
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      have h1 : r+5*K*δ < psi φ x := h.2
      have h2 := (abs_le.mp (empirical_lip hy _ hx.1 φ hφ)).1
      have h3 : r < psi φ (physical y x) := by linarith only [h1,h2]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        ((lt_div_iff₀ (by unfold Count; positivity : 0 < Count n)).mp h3).le)
    rw [indicator_of_notMem h]
    exact bot_le
  have hbig : (∫⁻ y, I y ∂ν n) ≤ 1 := by
    unfold I
    rw [hν.factor φ hφ.2.2.2.1 ⟨K,hφ.2.1⟩ n hn]
    exact pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr hφ.2.2.2.2)
  have h : (1/2:ℝ≥0∞) * (c * πN n E) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hδ bot_le).trans
    rw [mul_comm (ν n (near δ)),← setLIntegral_const,← lintegral_indicator (near_meas δ)]
    apply le_trans _ hbig
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ near δ
    · rw [indicator_of_mem hy]
      exact hsmall _ hy
    rw [indicator_of_notMem hy]
    exact bot_le
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ≥0∞) ≤ 2 from bot_le)
  rw [← mul_assoc, one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul,mul_one] at hh
  exact hh

end KacRelaxation.Soft
