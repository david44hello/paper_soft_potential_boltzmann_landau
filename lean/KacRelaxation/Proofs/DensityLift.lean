-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.DensityProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

variable {E H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

lemma compactDensity_prod {ρ : Measure E} {τ : Measure H} [SigmaFinite τ]
    (hρ : CompactDensity ρ) (hτ : CompactDensity τ) : CompactDensity (ρ.prod τ) := by
  obtain ⟨μ,hμ,K,A,hK,hA,ha⟩ := hρ
  obtain ⟨ν,hν,T,B,hT,hB,hb⟩ := hτ
  have hle : ρ ≤ ENNReal.ofReal A • μ.restrict K := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply,Measure.restrict_apply hS]
    exact ha S hS
  have hle' : τ ≤ ENNReal.ofReal B • ν.restrict T := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply,Measure.restrict_apply hS]
    exact hb S hS
  have hp := Measure.prod_mono hle hle'
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul hA.le,Measure.prod_restrict] at hp
  refine ⟨μ.prod ν,inferInstance,K ×ˢ T,A*B,hK.prod hT,by positivity,?_⟩
  intro S hS
  have h := hp S
  rwa [smul_apply,smul_eq_mul,Measure.restrict_apply hS] at h

lemma ball_law (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ τ : Measure E, IsProbabilityMeasure τ ∧ CompactDensity τ := by
  let μ : Measure E := Measure.addHaar
  let K := Metric.closedBall (0:E) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have h : 0 < μ K := Metric.measure_closedBall_pos μ _ one_pos
  let c := (μ K).toReal
  have hc : 0 < c := ENNReal.toReal_pos h.ne' hk.measure_lt_top.ne
  refine ⟨(μ K)⁻¹ • μ.restrict K,⟨?_⟩,μ,inferInstance,K,c⁻¹,hk,by positivity,?_⟩
  · rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h.ne' hk.measure_lt_top.ne]
  intro S hS
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hS,ENNReal.ofReal_inv_of_pos hc,
    show ENNReal.ofReal c = μ K from ENNReal.ofReal_toReal hk.measure_lt_top.ne]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace H] [BorelSpace H] in
lemma split_map (f : E →ₗ[ℝ] E) (J : H ≃ₗ[ℝ] LinearMap.range f) :
    ∃ e : (H × LinearMap.ker f) ≃L[ℝ] E, ∀ p, f (e p) = J p.1 := by
  obtain ⟨W,hw⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let w := f.kerComplementEquivRange hw.symm
  let u := J.trans w.symm
  let e := (u.prodCongr (LinearEquiv.refl ℝ (LinearMap.ker f))).trans
    (W.prodEquivOfIsCompl (LinearMap.ker f) hw.symm)
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  intro p
  change f ((u p.1 : E) + (p.2 : E)) = _
  rw [map_add,LinearMap.mem_ker.mp p.2.property, add_zero]
  exact congrArg Subtype.val (w.apply_symm_apply (J p.1))

theorem lift_law (f : E →ₗ[ℝ] E) (J : H ≃ₗ[ℝ] LinearMap.range f)
    {ρ : Measure H} [IsProbabilityMeasure ρ] (hρ : CompactDensity ρ) :
    ∃ σ : Measure E, IsProbabilityMeasure σ ∧ CompactDensity σ ∧
      σ.map f = ρ.map (fun y => (J y : E)) := by
  obtain ⟨τ,hτ,hT⟩ := ball_law (LinearMap.ker f)
  obtain ⟨e,he⟩ := split_map f J
  have hm : Measurable e := e.continuous.measurable
  have hf : Measurable f := f.continuous_of_finiteDimensional.measurable
  have hj : Measurable (fun y => (J y : E)) :=
    continuous_subtypeVal.measurable.comp J.toContinuousLinearEquiv.continuous.measurable
  refine ⟨(ρ.prod τ).map e,⟨by rw [Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,measure_univ]⟩,
    compactDensity_map (compactDensity_prod hρ hT) e,?_⟩
  rw [Measure.map_map hf hm,show f ∘ e = (fun y => (J y : E)) ∘ Prod.fst from funext he,
    ← Measure.map_map hj measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

end Shell

end KacRelaxation
