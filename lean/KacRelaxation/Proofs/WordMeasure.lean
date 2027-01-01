-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordAnalytic
public import KacRelaxation.Proofs.ParamProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

def averageOp (ρ : Measure Op) (g : Op → ℝ≥0∞) := ∫⁻ A, g A ∂ρ

def parameters (ρ : Measure Op) (d : ℕ) : Measure (Fin d → Op) :=
  Measure.pi fun _ => ρ

theorem accumulate_pi (ρ : Measure Op) [IsProbabilityMeasure ρ] (w : List (Label n))
    (g : (Fin w.length → Op) → ℝ≥0∞) (hg : Measurable g) :
    accumulate (averageOp ρ) w g = ∫⁻ A, g A ∂parameters ρ w.length := by
  induction w with
  | nil => exact (integrate_nil ρ g).symm
  | cons e w ih =>
    rw [accumulate,averageOp]
    refine Eq.trans ?_ (integrate_cons ρ g hg).symm
    exact lintegral_congr (fun a => ih _ (hg.comp (cons_meas a)))

theorem endpoint_cont (w : List (Label n)) (B : Fin w.length → Frame) (x : Gas n) :
    Continuous (fun A => endpoint w B A x) := by
  have h : Continuous (fun q : Gas n × (Fin w.length → Op) => endpoint w B q.2 q.1) :=
    continuous_iff_continuousAt.mpr (fun p => (endpoint_analytic w B p).continuousAt)
  exact h.comp (show Continuous (fun A : Fin w.length → Op => (x,A)) from
    continuous_const.prodMk continuous_id)

theorem arrival_eq (ρ : Measure Op) [IsProbabilityMeasure ρ] (hρ : UniformAction (averageOp ρ))
    {S : Set (Gas n)} (hS : MeasurableSet S) (w : List (Label n))
    (B : Fin w.length → Frame) (x : Gas n) :
    arrival S w x = parameters ρ w.length ((fun A => endpoint w B A x) ⁻¹' S) := by
  have hm := (endpoint_cont w B x).measurable
  have hI : Measurable (fun A => S.indicator (fun _ => (1:ℝ≥0∞)) (endpoint w B A x)) :=
    (measurable_const.indicator hS).comp hm
  rw [← word_law hρ hS w B x,accumulate_pi ρ w _ hI]
  change (∫⁻ A, ((fun A => endpoint w B A x) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) A
    ∂parameters ρ w.length) = _
  rw [lintegral_indicator (hm hS),setLIntegral_one]

end Shell

end KacRelaxation
