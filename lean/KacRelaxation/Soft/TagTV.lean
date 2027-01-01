-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

/-- Radon-Nikodym: an absolutely continuous probability measure has a
measurable real density. -/
private lemma exists_density (μ : Measure V) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure V)) :
    ∃ q : V → ℝ, Density volume q ∧ Integrable q ∧ μ = law volume q ∧
      ∀ s : Set V, (∫ v in s, q v) = μ.real s := by
  have hmass : (∫ v, (μ.rnDeriv volume v).toReal) = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hlaw : law volume (fun v => (μ.rnDeriv volume v).toReal) = μ := by
    have h1 : law volume (fun v => (μ.rnDeriv volume v).toReal) =
        (volume : Measure V).withDensity (μ.rnDeriv volume) := by
      unfold law
      refine withDensity_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ (volume : Measure V)] with v hv
      exact ENNReal.ofReal_toReal hv.ne
    exact h1.trans (Measure.withDensity_rnDeriv_eq μ volume hμ)
  exact ⟨fun v => (μ.rnDeriv volume v).toReal,
    { meas := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
      nonneg := Eventually.of_forall fun v => ENNReal.toReal_nonneg
      mass := hmass },
    Measure.integrable_toReal_rnDeriv, hlaw.symm,
    fun s => Measure.setIntegral_toReal_rnDeriv hμ s⟩

/-- Two functions of mass one: the L¹ distance is twice the integral of the
positive part of the difference. -/
private lemma l1_le {p q : V → ℝ} (hqm : Measurable q) (hpm : Measurable p)
    (hq : Integrable q) (hp : Integrable p)
    (hq1 : (∫ v, q v) = 1) (hp1 : (∫ v, p v) = 1) {c : ℝ}
    (hs : ∀ s : Set V, MeasurableSet s →
      (∫ v in s, q v) ≤ (∫ v in s, p v) + c / 2) :
    (∫ v, |q v - p v|) ≤ c := by
  obtain ⟨A, hAdef⟩ : ∃ A : Set V, A = {v | p v ≤ q v} := ⟨_, rfl⟩
  have hA : MeasurableSet A := by
    rw [hAdef]
    exact measurableSet_le hpm hqm
  have hd : Integrable (fun v => q v - p v) := hq.sub hp
  have hi : Integrable (A.indicator (fun v => q v - p v)) := hd.indicator hA
  have hi2 : Integrable (fun v => 2 * A.indicator (fun v => q v - p v) v) :=
    hi.const_mul 2
  have hqA : Integrable q (volume.restrict A) := hq.integrableOn
  have hpA : Integrable p (volume.restrict A) := hp.integrableOn
  have hpt : ∀ v, |q v - p v| =
      2 * A.indicator (fun v => q v - p v) v - (q v - p v) := by
    intro v
    by_cases hv : p v ≤ q v
    · have hvA : v ∈ A := by
        rw [hAdef]
        exact hv
      have e : A.indicator (fun v => q v - p v) v = q v - p v :=
        indicator_of_mem hvA _
      rw [e, abs_of_nonneg (sub_nonneg.mpr hv)]
      ring
    · have hvA : v ∉ A := by
        rw [hAdef]
        exact hv
      have e : A.indicator (fun v => q v - p v) v = 0 :=
        indicator_of_notMem hvA _
      have hneg : q v - p v < 0 := sub_neg.mpr (not_le.mp hv)
      rw [e, abs_of_neg hneg]
      ring
  have h1 : (∫ v, |q v - p v|) =
      ∫ v, (2 * A.indicator (fun v => q v - p v) v - (q v - p v)) :=
    integral_congr_ae (Eventually.of_forall hpt)
  have h2 : (∫ v, (2 * A.indicator (fun v => q v - p v) v - (q v - p v))) =
      (∫ v, 2 * A.indicator (fun v => q v - p v) v) - ∫ v, (q v - p v) :=
    integral_sub hi2 hd
  have h3 : (∫ v, 2 * A.indicator (fun v => q v - p v) v) =
      2 * ∫ v, A.indicator (fun v => q v - p v) v :=
    integral_const_mul 2 _
  have h4 : (∫ v, A.indicator (fun v => q v - p v) v) =
      ∫ v in A, (q v - p v) :=
    integral_indicator hA
  have h5 : (∫ v in A, (q v - p v)) = (∫ v in A, q v) - ∫ v in A, p v :=
    integral_sub hqA hpA
  have h6 : (∫ v, (q v - p v)) = (∫ v, q v) - ∫ v, p v :=
    integral_sub hq hp
  have h7 := hs A hA
  rw [h1, h2, h3, h4, h5, h6, hq1, hp1]
  linarith

private lemma law_probability {g : Gas n → ℝ} (hg : Density (πN n) g) :
    IsProbabilityMeasure (law (πN n) g) := by
  have hi : Integrable g (πN n) := density_integrable hg
  have hnn : 0 ≤ᵐ[πN n] g := by
    filter_upwards [hg.nonneg] with x hx using hx
  refine ⟨?_⟩
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hnn, hg.mass, ENNReal.ofReal_one]

/-- Testing with an indicator gives the mass under the first marginal. -/
private lemma avg_test {g : Gas n → ℝ} (hg : Density (πN n) g)
    {s : Set V} (hs : MeasurableSet s) :
    avg g (s.indicator (fun _ => 1)) =
      ((law (πN n) g).map (fun x => x 0)).real s := by
  have hX : Measurable (fun x : Gas n => x 0) := measurable_pi_apply (0 : Idx n)
  obtain ⟨P, hPdef⟩ : ∃ P : Set (Gas n), P = (fun x : Gas n => x 0) ⁻¹' s :=
    ⟨_, rfl⟩
  have hP : MeasurableSet P := by
    rw [hPdef]
    exact hX hs
  have hi : Integrable g ((πN n).restrict P) :=
    (density_integrable hg).integrableOn
  have hnn : 0 ≤ᵐ[(πN n).restrict P] g := by
    filter_upwards [ae_restrict_of_ae hg.nonneg] with x hx using hx
  have h1 : avg g (s.indicator (fun _ => 1)) = ∫ x in P, g x ∂πN n := by
    rw [← integral_indicator hP]
    unfold avg
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change s.indicator (fun _ => (1:ℝ)) (x 0) * g x = P.indicator g x
    by_cases hx : x 0 ∈ s
    · have hx' : x ∈ P := by
        rw [hPdef]
        exact hx
      have e1 : s.indicator (fun _ => (1:ℝ)) (x 0) = 1 := indicator_of_mem hx _
      have e2 : P.indicator g x = g x := indicator_of_mem hx' _
      rw [e1, e2, one_mul]
    · have hx' : x ∉ P := by
        rw [hPdef]
        exact hx
      have e1 : s.indicator (fun _ => (1:ℝ)) (x 0) = 0 := indicator_of_notMem hx _
      have e2 : P.indicator g x = 0 := indicator_of_notMem hx' _
      rw [e1, e2, zero_mul]
  have h2 : ((law (πN n) g).map (fun x => x 0)) s =
      ENNReal.ofReal (∫ x in P, g x ∂πN n) := by
    rw [Measure.map_apply hX hs, ← hPdef]
    unfold law
    rw [withDensity_apply _ hP]
    exact (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
  rw [h1, measureReal_def, h2, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

private lemma gaussian_measurable : Measurable gaussian := by
  unfold gaussian
  fun_prop

theorem near_of_tests {g : Gas n → ℝ} (hg : Density (πN n) g)
    (hbase : (πN n).map (fun x => x 0) ≪ (volume : Measure V))
    (hm : Integrable gaussian) (hm1 : (∫ x, gaussian x) = 1)
    (ε : ℝ)
    (ht : ∀ s : Set V, MeasurableSet s →
      avg g (s.indicator (fun _ => 1)) ≤ (∫ v in s, gaussian v) + ε/2) :
    Near g ε := by
  have hX : Measurable (fun x : Gas n => x 0) := measurable_pi_apply (0 : Idx n)
  haveI hlaw : IsProbabilityMeasure (law (πN n) g) := law_probability hg
  haveI hprob : IsProbabilityMeasure ((law (πN n) g).map (fun x => x 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr hlaw
  have hac : law (πN n) g ≪ πN n := by
    unfold law
    exact withDensity_absolutelyContinuous _ _
  have hmap : (law (πN n) g).map (fun x => x 0) ≪ (volume : Measure V) :=
    (hac.map hX).trans hbase
  obtain ⟨q, hq, hqi, hqlaw, hqset⟩ := exists_density _ hmap
  unfold Near
  refine ⟨q, hq, hqlaw, ?_⟩
  refine l1_le hq.meas gaussian_measurable hqi hm hq.mass hm1 ?_
  intro s hs
  rw [hqset s, ← avg_test hg hs]
  exact ht s hs

end KacRelaxation.Soft
