-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Axial
public import KacRelaxation.Proofs.CutBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry
variable {k C : ℝ} {b : Kernel}

theorem angle_fixed_measurable (a : V) : Measurable (fun u : V => angle a u) := by
  unfold angle
  apply Real.continuous_arccos.measurable.comp
  exact (continuous_const.inner continuous_id).measurable.div
    (measurable_const.mul measurable_id.norm)

private theorem weight_integrable (hb : Cutoff b) (a : V)
    {g : V → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ u, ‖u‖ = 1 → ‖g u‖ ≤ B) :
    Integrable (fun u => b (angle a u) * g u) angular := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := hb.bound
  have hθ := angle_fixed_measurable a
  refine (integrable_const (μ := angular) (A*B)).mono'
    (((hb.1.1.comp hθ).mul hm).aestronglyMeasurable) ?_
  filter_upwards [angular_unit] with u hu
  have hd : angle a u ∈ Icc (0:ℝ) π := ⟨angle_nonneg .., angle_le_pi ..⟩
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hb.1.2 _ hd)]
  exact mul_le_mul (ha _ hd) (hB _ hu) (norm_nonneg _) hA.le

theorem energy_integrable (hk : 2 ≤ k) (hb : Cutoff b) (v w : V) :
    Integrable (fun u => b (angle (v-w) u) * energyChange k v w u) angular := by
  have hk' : 0 ≤ 2*k := by linarith
  have h : Continuous (energyChange k v w) := by
    unfold energyChange post
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn h.continuousOn
  exact weight_integrable hb _ h.measurable (B := M)
    fun u hu => hM u (by simpa [Metric.mem_sphere] using hu)

theorem fraction_integrable (hb : Cutoff b) (a : V) :
    Integrable (fun u => b (angle a u) * fraction (angle a u)) angular := by
  have hθ := angle_fixed_measurable a
  refine weight_integrable hb a (g := fun u => fraction (angle a u)) ?_ (B := 1/2) ?_
  · unfold fraction
    fun_prop
  intro u _
  rw [Real.norm_eq_abs, abs_of_nonneg (fraction_bounds _).1]
  exact (fraction_bounds _).2.1

theorem mirror_mean (hk : 2 ≤ k) (hb : Cutoff b) {v w : V} (h : v-w ≠ 0)
    (hr : ∀ u, ‖u‖ = 1 →
      (energyChange k v w u + energyChange k v w (mirror (v-w) u))/2 ≤
        fraction (angle (v-w) u) * energyDrift k C (‖v‖^2) (‖w‖^2)) :
    maxwellPair b k v w ≤ (∫ u, b (angle (v-w) u) * fraction (angle (v-w) u) ∂angular) *
      energyDrift k C (‖v‖^2) (‖w‖^2) := by
  let f := fun u => b (angle (v-w) u) * energyChange k v w u
  let T := mirror (v-w)
  have hm : MeasurePreserving T angular angular := mirror_law _ h
  have hf : Integrable f angular := energy_integrable hk hb v w
  have hfm : Integrable f (angular.map T) := by rwa [hm.map_eq]
  have he := integral_map hm.measurable.aemeasurable hfm.aestronglyMeasurable
  rw [hm.map_eq] at he
  have hi : Integrable (fun u => f (T u)) angular :=
    (integrable_map_measure hfm.aestronglyMeasurable hm.measurable.aemeasurable).mp hfm
  have hpair : maxwellPair b k v w = ∫ u, f u ∂angular := by
    simp only [maxwellPair, rate, Real.rpow_zero, one_mul, f, energyChange]
  rw [hpair, ← integral_mul_const]
  calc
    _ = ∫ u, (f u + f (T u)) / 2 ∂angular := by
      rw [integral_div, integral_add hf hi, ← he]
      ring
    _ ≤ _ := by
      refine integral_mono_ae ((hf.add hi).div_const _)
        ((fraction_integrable hb _).mul_const _) ?_
      filter_upwards [angular_unit] with u hu
      have hn := hb.1.2 (angle (v-w) u) ⟨angle_nonneg .., angle_le_pi ..⟩
      simp only [f, T, mirror_angle h]
      linarith only [mul_le_mul_of_nonneg_left (hr u hu) hn]

end KacRelaxation
