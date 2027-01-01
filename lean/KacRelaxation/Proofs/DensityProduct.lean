-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.AnalyticSplit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

theorem product_le_scaled {E : Type} [MeasurableSpace E] {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) (d : ℕ) :
    Measure.pi (fun _ : Fin d => μ) ≤ c^d • Measure.pi (fun _ : Fin d => ν) := by
  induction d with
  | zero => rw [pow_zero, one_smul, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ d ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => E) 0).symm
    have he (ρ : Measure E) [SigmaFinite ρ] : MeasurePreserving e
        (ρ.prod (Measure.pi (fun _ : Fin d => ρ))) (Measure.pi (fun _ => ρ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => ρ) 0).symm
    have hp := Measure.map_mono (Measure.prod_mono h ih) e.measurable
    rwa [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ',
      Measure.map_smul _ e.measurable.aemeasurable, (he μ).map_eq, (he ν).map_eq] at hp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma compactDensity_pi {ρ : Measure E} [SigmaFinite ρ] (h : CompactDensity ρ) (d : ℕ) :
    CompactDensity (Measure.pi (fun _ : Fin d => ρ)) := by
  obtain ⟨μ,hμ,K,C,hK,hC,hbox⟩ := h
  have hle : ρ ≤ ENNReal.ofReal C • μ.restrict K := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply,Measure.restrict_apply hS]
    exact hbox S hS
  have hpi := product_le_scaled hle d
  let W : Set (Fin d → E) := Set.univ.pi (fun _ => K)
  have hw : IsCompact W := isCompact_univ_pi (fun _ => hK)
  refine ⟨Measure.pi (fun _ => μ),inferInstance,W,C^d,hw,pow_pos hC _,?_⟩
  intro S hS
  rw [ENNReal.ofReal_pow hC.le,← Measure.restrict_apply hS,← smul_eq_mul,
    ← smul_apply,Measure.restrict_pi_pi]
  exact hpi S

/-- Each compact subset admits a uniform lower bound for the density. -/
def PositiveDensity (ρ : Measure E) : Prop :=
  ∃ μ : Measure E, μ.IsAddHaarMeasure ∧ ∀ K : Set E, IsCompact K →
    ∃ C : ℝ, 0 < C ∧ μ.restrict K ≤ ENNReal.ofReal C • ρ

lemma positiveDensity_pi {ρ : Measure E} [SigmaFinite ρ] (h : PositiveDensity ρ) (d : ℕ) :
    PositiveDensity (Measure.pi (fun _ : Fin d => ρ)) := by
  obtain ⟨μ,hμ,hbox⟩ := h
  refine ⟨Measure.pi (fun _ => μ),inferInstance,?_⟩
  intro K hK
  let T := ⋃ i : Fin d, (fun z : Fin d → E => z i) '' K
  have ht : IsCompact T := isCompact_iUnion (fun i => hK.image (continuous_apply i))
  obtain ⟨C,hC,hT⟩ := hbox T ht
  have hsub : K ⊆ Set.univ.pi (fun _ => T) :=
    fun z hz i _ => mem_iUnion.mpr ⟨i,z,hz,rfl⟩
  refine ⟨C^d,pow_pos hC _, (Measure.restrict_mono hsub le_rfl).trans ?_⟩
  rw [Measure.restrict_pi_pi, ENNReal.ofReal_pow hC.le]
  exact product_le_scaled hT d

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma positiveDensity_map {ρ : Measure E} (h : PositiveDensity ρ) (e : E ≃L[ℝ] F) :
    PositiveDensity (ρ.map e) := by
  obtain ⟨μ,hμ,hbox⟩ := h
  refine ⟨μ.map e,inferInstance,?_⟩
  intro K hK
  obtain ⟨C,hC,hT⟩ := hbox (e ⁻¹' K) (e.toHomeomorph.isCompact_preimage.mpr hK)
  refine ⟨C,hC,?_⟩
  have hp := Measure.map_mono hT e.continuous.measurable
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable] at hp
  rwa [Measure.restrict_map e.continuous.measurable hK.measurableSet]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma compactDensity_map {ρ : Measure E} (h : CompactDensity ρ) (e : E ≃L[ℝ] F) :
    CompactDensity (ρ.map e) := by
  obtain ⟨μ,hμ,K,C,hK,hC,hbox⟩ := h
  refine ⟨μ.map e,inferInstance,e '' K,C,hK.image e.continuous,hC,?_⟩
  intro S hS
  rw [Measure.map_apply e.continuous.measurable hS, Measure.map_apply e.continuous.measurable
    (hS.inter (hK.image e.continuous).measurableSet),preimage_inter,
    Set.preimage_image_eq _ e.injective]
  exact hbox _ (e.continuous.measurable hS)

open ProbabilityTheory

theorem real_positive_density : PositiveDensity (gaussianReal 0 1) := by
  refine ⟨volume,inferInstance,?_⟩
  intro K hK
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  obtain ⟨a,_,ha⟩ := (hK.insert (0:ℝ)).exists_isMinOn (insert_nonempty _ _) hc.continuousOn
  let d := gaussianPDFReal 0 1 a
  have hd : 0 < d := gaussianPDFReal_pos 0 1 a one_ne_zero
  refine ⟨d⁻¹,by positivity,Measure.le_iff.mpr ?_⟩
  intro S hS
  rw [Measure.restrict_apply hS,smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos hd]
  refine le_trans ?_ (mul_le_mul_right (measure_mono (inter_subset_left (s:=S) (t:=K))) _)
  apply cancel_threshold hd
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ (hS.inter hK.measurableSet),
    ← setLIntegral_const]
  exact setLIntegral_mono' (hS.inter hK.measurableSet) fun _ hx =>
    ENNReal.ofReal_le_ofReal (ha (mem_insert_of_mem _ hx.2))

theorem gas_positive_density (n : ℕ) :
    PositiveDensity (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  apply positiveDensity_pi _ (n+2)
  unfold V
  rw [← map_pi_eq_stdGaussian]
  exact positiveDensity_map (positiveDensity_pi real_positive_density 3)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

end Shell

end KacRelaxation
