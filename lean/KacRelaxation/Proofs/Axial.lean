-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Mirror

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open ProbabilityTheory InnerProductGeometry

theorem angular_isometry (T : V ≃ₗᵢ[ℝ] V) : MeasurePreserving T angular angular := by
  have hm := T.continuous.measurable
  let U := fun v : V => ‖v‖⁻¹ • v
  have hu : Measurable U := by unfold U; fun_prop
  have he : T ∘ U = U ∘ T := by
    funext v
    simp only [Function.comp_apply, U, map_smul, T.norm_map]
  refine ⟨hm, ?_⟩
  change ((stdGaussian V).map U).map T = (stdGaussian V).map U
  rw [Measure.map_map hm hu, he, ← Measure.map_map hu hm, stdGaussian_map T]

theorem mirror_law : MirrorLaw := by
  intro a _
  have he : mirror a = ⇑(Submodule.span ℝ ({a} : Set V)).reflection := by
    funext u
    rw [Submodule.reflection_singleton_apply, mirror, two_smul, ← add_smul]
    congr 2
    ring_nf
    rfl
  rw [he]
  exact angular_isometry _

theorem reflected_change {k C : ℝ} (ht : CenteredPower k C) {v w u : V}
    (h : v - w ≠ 0) (hu : ‖u‖ = 1)
    (hg : (‖v-w‖ ^ 2 * inner ℝ (v+w) u - inner ℝ (v+w) (v-w) * inner ℝ (v-w) u)^2 ≤
      (4 * ‖v‖ ^ 2 * ‖w‖ ^ 2) * (‖v-w‖ ^ 2 - (inner ℝ (v-w) u)^2)) :
    (energyChange k v w u + energyChange k v w (mirror (v-w) u))/2 ≤
      fraction (angle (v-w) u) * energyDrift k C (‖v‖^2) (‖w‖^2) := by
  have hu' := (mirror_norm h u).trans hu
  have hm := post_sq v w (mirror (v-w) u) hu'
  rw [mirror_dot h hu] at hm
  have hp := post_sq v w u hu
  have he := post_energy v w u hu
  have he' := post_energy v w _ hu'
  have hd := fraction_bounds (angle (v-w) u)
  have hz := transverse_fraction h hu hg
  rcases le_total 0 (cos (angle (v-w) u)) with hc|hc
  · refine symmetric_change ht (sq_nonneg _) (sq_nonneg _) hd.1 hd.2.1 hz
      ?_ ?_ ?_ ?_ (.inl ⟨rfl,rfl⟩) <;>
      rw [fraction, abs_of_nonneg hc] <;> linarith only [hp, hm, he, he']
  · have hs : energyDrift k C (‖v‖^2) (‖w‖^2) = energyDrift k C (‖w‖^2) (‖v‖^2) := by
      unfold energyDrift
      ring
    rw [hs]
    rw [mul_right_comm (4 * fraction _) (‖v‖ ^ 2) (‖w‖ ^ 2)] at hz
    refine symmetric_change ht (sq_nonneg _) (sq_nonneg _) hd.1 hd.2.1 hz
      ?_ ?_ ?_ ?_ (.inr ⟨rfl,rfl⟩) <;>
      rw [fraction, abs_of_nonpos hc] <;> linarith only [hp, hm, he, he']

end KacRelaxation
