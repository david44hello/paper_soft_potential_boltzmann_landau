-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure ν] {T : X → Y → X} {W : X → Y → ℝ≥0∞}

theorem joint_meas {g : X → X → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hT : Measurable (Function.uncurry T)) (hW : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (fun v u => W v u * g v (T v u))) :=
  hW.mul (hg.comp (measurable_fst.prodMk hT))

theorem refresh_swap
    (hT : Measurable (Function.uncurry T)) (hW : Measurable (Function.uncurry W))
    (hμ : ∀ g : X → ℝ≥0∞, Measurable g →
      (∫⁻ x, g x ∂μ) = ∫⁻ x, ∫⁻ y, g (T x y) ∂ν ∂μ)
    (hs : ∀ x, ∀ᵐ u ∂ν, ∀ᵐ w ∂ν,
      T (T x u) w = T x w ∧ T (T x w) u = T x u ∧ W (T x u) w = W (T x w) u)
    (g : X → X → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ v, ∫⁻ u, W v u * g v (T v u) ∂ν ∂μ) =
      ∫⁻ v, ∫⁻ u, W v u * g (T v u) v ∂ν ∂μ := by
  let a := fun v u => W v u * g v (T v u)
  let b := fun v u => W v u * g (T v u) v
  have ha : Measurable (Function.uncurry a) := joint_meas hg hT hW
  have hb : Measurable (Function.uncurry b) := joint_meas
    (g := fun x y => g y x) (hg.comp measurable_swap) hT hW
  change (∫⁻ v, ∫⁻ u, a v u ∂ν ∂μ) = ∫⁻ v, ∫⁻ u, b v u ∂ν ∂μ
  rw [hμ (fun v => ∫⁻ u, a v u ∂ν) (ha.lintegral_prod_right' (ν := ν)), hμ (fun v => ∫⁻ u, b v u ∂ν)
    (hb.lintegral_prod_right' (ν := ν))]
  apply lintegral_congr
  intro v
  have hm : Measurable (T v) := hT.comp
    (show Measurable (fun u : Y => (v,u)) from measurable_const.prodMk measurable_id)
  have hx : Measurable (Function.uncurry (fun u w => b (T v u) w)) :=
    hb.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  conv_rhs => rw [lintegral_lintegral_swap hx.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hs v] with u hu
  apply lintegral_congr_ae
  filter_upwards [hu] with w hw
  simp only [a, b, hw.1, hw.2.1, hw.2.2]

end KacRelaxation
