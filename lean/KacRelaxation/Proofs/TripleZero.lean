-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.GasHeat
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

theorem cond_zero {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Density μ f) : ∀ᵐ x ∂μ, (μ[f | m]) x = 0 → f x = 0 := by
  let S := {x | (μ[f | m]) x = 0}
  have hS : MeasurableSet[m] S :=
    measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const
  have hS' : MeasurableSet S := hm S hS
  have he : (∫ x in S, f x ∂μ) = 0 := by
    rw [← setIntegral_condExp hm (density_integrable hf) hS]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf.nonneg)
    (density_integrable hf).integrableOn).mp he
  exact (ae_restrict_iff' (μ := μ) (p := fun x => f x = 0) hS').mp hz

variable {n : ℕ} {f g : Field n}

theorem initial_cost (hf : Density (πN n) f) (hg : g =ᵐ[πN n] (πN n)[f | outsideTriple n]) :
    cost f g (fun x => 1 + tripleEnergy x) = tripleCost 2 f := by
  let _ := gas_probability n
  have hm : outsideTriple n ≤ (inferInstance : MeasurableSpace (Gas n)) := by
    apply Measurable.comap_le
    exact Measurable.of_eval fun i => measurable_pi_apply i.val
  refine integral_congr_ae ?_
  filter_upwards [hg, cond_zero hm hf] with x hx hz
  rw [show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
  by_cases h0 : f x = 0
  · simp [h0]
  have h1 : (πN n)[f | outsideTriple n] x ≠ 0 := mt hz h0
  rw [hx, Real.log_div h0 h1, mul_assoc]

end KacRelaxation.Triples
