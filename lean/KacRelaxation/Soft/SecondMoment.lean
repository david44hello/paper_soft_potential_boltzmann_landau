-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.AngularCut
public import KacRelaxation.Soft.JumpMeasure

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry
variable {n : ℕ} {i j : Idx n} {γ : ℝ} {b : Profile}

def jumpMoment (b : Profile) (γ : ℝ) (i j : Idx n) :=
  ∫⁻ x, ∫⁻ u, (weight γ ‖x i-x j‖ * b (cosine (x i-x j) u)) *
    ENNReal.ofReal (‖x i-x j‖^2 * (1-cosine (x i-x j) u)) ∂angular ∂πN n

def angleFactor (b : Profile) (z : V) :=
  ∫⁻ u, ENNReal.ofReal (1-cosine z u) * b (cosine z u) ∂angular

lemma angle_factor (iso : Isotropy) (hb : Measurable b) {z a : V} (hz : z ≠ 0) (ha : a ≠ 0) :
    angleFactor b z = angleFactor b a := by
  let q := fun θ => ENNReal.ofReal (1 - cos θ) * b (cos θ)
  have hq : Measurable q :=
    (measurable_const.sub continuous_cos.measurable).ennreal_ofReal.mul
      (hb.comp continuous_cos.measurable)
  have he (x : V) : angleFactor b x = ∫⁻ θ, q θ ∂angular.map (angle x) := by
    rw [lintegral_map hq (angle_fixed_measurable x)]
    apply lintegral_congr_ae
    filter_upwards [angular_unit] with u hu
    have hh : cos (angle x u) = cosine x u := by
      rw [cos_angle,hu,mul_one,cosine,real_inner_smul_left]
      ring
    simp only [q,hh]
  rw [he,he,iso _ _ hz ha]

lemma speed_envelope (hg : γ ∈ Icc (-2:ℝ) 0) {x r : ℝ} (hx : 1 ≤ x)
    (hr : 0 ≤ r) (hu : r^2 ≤ x) :
    weight γ r * ENNReal.ofReal (r^2) ≤ ENNReal.ofReal x := by
  rcases hr.eq_or_lt with hz|hp
  · simp [← hz]
  rw [weight,ENNReal.ofReal_rpow_of_pos hp,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : r^γ * r^2 = (r^2)^(1+γ/2) := by
    rw [Real.rpow_add (by positivity),Real.rpow_one,mul_comm]
    congr 1
    rw [← Real.rpow_two,← Real.rpow_mul hp.le,show 2*(γ/2)=γ by ring]
  rw [he]
  exact (Real.rpow_le_rpow (sq_nonneg _) hu (by linarith [hg.1] : 0 ≤ 1+γ/2)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by linarith [hg.2] : 1+γ/2 ≤ 1)).trans_eq
      (Real.rpow_one _))

lemma pair_radius (x : Gas n) (hx : energy x = 3*Count n) (h : i ≠ j) :
    ‖x i-x j‖^2 ≤ 6*Count n := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖x i‖^2)
    (Finset.subset_univ ({i,j} : Finset (Idx n))) (fun _ _ _ => sq_nonneg _)
  unfold energy at hx
  rw [Finset.sum_pair h,hx] at hs
  nlinarith [norm_sub_le (x i) (x j),norm_nonneg (x i-x j),sq_nonneg (‖x i‖ - ‖x j‖)]

theorem moment_finite (iso : Isotropy) (hb : Measurable b) (hw : weakAngle (.jump b))
    (hg : γ ∈ Icc (-2:ℝ) 0) (h : i ≠ j) :
    jumpMoment b γ i j ≠ ∞ := by
  let _ := gas_probability n
  let z : V := EuclideanSpace.single 0 1
  have hz : ‖z‖ = 1 := by simp [z]
  have ha : angleFactor b z ≠ ∞ := by
    have he (u : V) : cosine z u = inner ℝ u z := by
      rw [cosine,hz,inv_one,one_smul,real_inner_comm]
    simp only [angleFactor,he]
    exact hw z hz
  have hN : 1 ≤ Count n := by unfold Count; exact_mod_cast (show 1 ≤ n+2 by omega)
  have he : ∀ᵐ x ∂πN n, (∫⁻ u, (weight γ ‖x i-x j‖ * b (cosine (x i-x j) u)) *
      ENNReal.ofReal (‖x i-x j‖^2 * (1-cosine (x i-x j) u)) ∂angular) ≤
      ENNReal.ofReal (6*Count n) * angleFactor b z := by
    filter_upwards [gas_shell n] with x hx
    by_cases hh : x i-x j = 0
    · simp [hh]
    rw [← angle_factor iso hb hh (show z ≠ 0 by intro h; simp [h] at hz),angleFactor,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro u
    dsimp only
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (speed_envelope hg (by linarith) (norm_nonneg _) (pair_radius x hx.1 h)) bot_le)
    ac_rfl
  have hle := lintegral_mono_ae he
  rw [lintegral_const,measure_univ,mul_one] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hle

end KacRelaxation.Soft
