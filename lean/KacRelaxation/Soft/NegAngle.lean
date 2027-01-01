-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem negative_angle :
    MeasurePreserving (fun a : V => -a) angular angular := by
  let e : V ≃ₗᵢ[ℝ] V :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := fun x y => neg_add x y
      map_smul' := fun c x => (smul_neg c x).symm
      norm_map' := fun x => norm_neg x }
  have hneg : (stdGaussian V).map (fun x : V => -x) = stdGaussian V := by
    change (stdGaussian V).map e = stdGaussian V
    exact stdGaussian_map e
  have hn : Measurable (fun a : V => -a) := continuous_neg.measurable
  have hr : Measurable (fun v : V => ‖v‖⁻¹ • v) := by
    fun_prop
  have hcomm :
      (fun a : V => -a) ∘ (fun v : V => ‖v‖⁻¹ • v) =
        (fun v : V => ‖v‖⁻¹ • v) ∘ (fun a : V => -a) := by
    funext v
    simp only [Function.comp_apply, norm_neg, smul_neg]
  refine ⟨hn, ?_⟩
  unfold angular
  rw [Measure.map_map hn hr, hcomm, ← Measure.map_map hr hn, hneg]

end KacRelaxation.Soft
