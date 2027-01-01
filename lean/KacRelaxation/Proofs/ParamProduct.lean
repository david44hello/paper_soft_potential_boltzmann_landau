-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

variable {E : Type} [MeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]

theorem integrate_cons {d : ℕ} (g : (Fin (d+1) → E) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ A, g A ∂Measure.pi (fun _ => ρ)) =
      ∫⁻ a, ∫⁻ A : Fin d → E, g (Fin.cons a A) ∂Measure.pi (fun _ => ρ) ∂ρ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => E) 0).symm
  have he : MeasurePreserving e (ρ.prod (Measure.pi (fun _ : Fin d => ρ)))
      (Measure.pi (fun _ => ρ)) := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (d+1) => ρ) 0).symm
  rw [← he.map_eq,lintegral_map hg he.measurable,
    lintegral_prod (fun z => g (e z)) (hg.comp he.measurable).aemeasurable]
  simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero,cast_eq]

theorem integrate_nil (g : (Fin 0 → E) → ℝ≥0∞) :
    (∫⁻ A, g A ∂Measure.pi (fun _ => ρ)) = g Fin.elim0 := by
  have hc : g = fun _ => g Fin.elim0 := funext fun a => congrArg g (Subsingleton.elim a _)
  conv_lhs => rw [hc,lintegral_const,measure_univ,mul_one]

theorem cons_meas {d : ℕ} (a : E) :
    Measurable (fun A : Fin d → E => (Fin.cons a A : Fin (d+1) → E)) := by
  refine measurable_pi_iff.mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => simp [measurable_const]
  | succ j => simpa using (measurable_pi_apply j : Measurable fun A : Fin d → E => A j)

end Shell

end KacRelaxation
