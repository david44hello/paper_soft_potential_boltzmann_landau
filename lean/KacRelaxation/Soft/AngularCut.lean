-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Jensen

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry
variable {d : Data} {b : Profile} {Λ : ℝ}

lemma step_range (j : ℕ) : stepSize j ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold stepSize; positivity, one_div_le_one_div_of_le one_pos
    (by simp) |>.trans (by norm_num : (1:ℝ)/1 ≤ 1)⟩

theorem bounded_cutoff (hv : Valid d) (hm : Matches d (.jump b)) (j : ℕ) :
    Cutoff (boundedProfile b j) := by
  cases d with
  | diffusion => exact False.elim hm
  | grazing m a ν =>
    obtain ⟨hm0,ha,ha',hν,_⟩ := hv
    obtain ⟨hb,hlo⟩ := hm
    have hM : 0 < (j:ℝ)+1 := by positivity
    have hme : Measurable (boundedProfile b j) :=
      ((hb.comp continuous_cos.measurable).min measurable_const).ennreal_toReal
    have hf (θ : ℝ) : min (b (cos θ)) (ENNReal.ofReal (j+1)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right ..)
    refine ⟨⟨hme,fun _ _ => ENNReal.toReal_nonneg⟩,
      ⟨a,min (m*a^(-2-ν)) (j+1),ha,by linarith, lt_min (by positivity) hM,?_⟩,
      ⟨j+1,?_⟩⟩
    · intro θ hθ
      have hl : m*a^(-2-ν) ≤ m*θ^(-2-ν) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθ.1 hθ.2 (by linarith)) hm0.le
      apply (ENNReal.ofReal_le_iff_le_toReal (hf θ)).mp
      exact le_min ((ENNReal.ofReal_le_ofReal ((min_le_left ..).trans hl)).trans (hlo θ hθ))
        (ENNReal.ofReal_le_ofReal (min_le_right ..))
    · intro θ _
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right ..)).trans_eq
        (ENNReal.toReal_ofReal hM.le)

lemma same_fraction (h : Isotropy) (B : Kernel) (hb : Cutoff B)
    {a z : V} (ha : a ≠ 0) (hz : z ≠ 0) :
    fractionMass B a = fractionMass B z := by
  have hu : Measurable (fun θ => B θ * fraction θ) := hb.1.1.mul (by unfold fraction; fun_prop)
  have he (u : V) := integral_map (μ:=angular) (angle_fixed_measurable u).aemeasurable
    (hu.aestronglyMeasurable (μ:=angular.map (angle u)))
  exact (he a).symm.trans (by rw [h a z ha hz]; exact he z)

theorem fraction_control (iso : Isotropy) (hv : Valid d) (hm : Matches d (.jump b))
    (hl : 0 < Λ) (hΛ : sinBound Λ (.jump b)) (j : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ Λ ∧ ∀ a, a ≠ 0 → fractionMass (boundedProfile b j) a = r := by
  let z : V := EuclideanSpace.single 0 1
  have hz : ‖z‖ = 1 := by simp [z]
  have hne := norm_ne_zero_iff.mp (by rw [hz]; norm_num : ‖z‖ ≠ 0)
  let B := boundedProfile b j
  have hb : Cutoff B := bounded_cutoff hv hm j
  refine ⟨fractionMass B z,?_,?_,fun a h => same_fraction iso B hb h hne⟩
  · exact integral_nonneg fun u =>
      mul_nonneg ENNReal.toReal_nonneg (fraction_bounds _).1
  apply (ENNReal.ofReal_le_ofReal_iff hl.le).mp
  unfold fractionMass
  rw [ofReal_integral_eq_lintegral_ofReal (fraction_integrable hb _)
    (ae_of_all _ fun u => mul_nonneg ENNReal.toReal_nonneg (fraction_bounds _).1)]
  refine le_trans ?_ (hΛ z hz)
  apply lintegral_mono_ae
  filter_upwards [angular_unit] with u hu
  have he : cos (angle z u) = inner ℝ u z := by
    rw [cos_angle,hz,hu,mul_one,div_one,real_inner_comm]
  have hf : fraction (angle z u) ≤ 1 - inner ℝ u z ^ 2 := by
    rw [← he,fraction]
    nlinarith [abs_nonneg (cos (angle z u)), Real.abs_cos_le_one (angle z u),
      sq_abs (cos (angle z u))]
  rw [ENNReal.ofReal_mul (show 0 ≤ B (angle z u) from ENNReal.toReal_nonneg),mul_comm]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hf) ?_
  unfold B boundedProfile
  rw [he]
  exact ENNReal.ofReal_toReal_le.trans (min_le_left ..)

end KacRelaxation.Soft
