-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

namespace Boxed
variable {f : Ω → ℝ}

theorem part (hf : Boxed f B) (μ : Measure Ω) : Tightening.Part μ f :=
  ⟨hf.meas, ae_of_all _ fun x => (hf.bound x).1, B, ae_of_all _ fun x => (hf.bound x).2⟩

theorem integrable [IsProbabilityMeasure μ] (hf : Boxed f B) : Integrable f μ :=
  (hf.part μ).integrable

theorem entropy [IsProbabilityMeasure μ] (hf : Boxed f B) :
    Integrable (fun x => f x * log (f x)) μ :=
  (hf.part μ).comp continuous_mul_log.continuousOn

theorem mean [IsProbabilityMeasure μ] (hf : Boxed f B) :
    (∫ x, f x ∂μ) ∈ Icc 0 B := by
  refine ⟨integral_nonneg (fun x => (hf.bound x).1), ?_⟩
  simpa using integral_mono hf.integrable (integrable_const (μ := μ) B)
    (fun x => (hf.bound x).2)

theorem precomp {X : Type*} [MeasurableSpace X] {u : X → Ω} (hf : Boxed f B)
    (hu : Measurable u) : Boxed (fun x => f (u x)) B :=
  ⟨hf.meas.comp hu, fun x => hf.bound (u x)⟩

end Boxed

end KacRelaxation.Sphere
