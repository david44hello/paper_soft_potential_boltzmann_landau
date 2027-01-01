-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Povzner
public import KacRelaxation.Proofs.MirrorMean
public import KacRelaxation.Proofs.GramEnergy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry
variable {x y k a d z : ℝ} {v w u : V}

lemma angular_mix (hk : 2 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : d ∈ Icc (0:ℝ) 1)
    (ha : a = (1-d)*x + d*y) (hz : 0 ≤ a+z) (hz' : 0 ≤ a-z)
    (h1 : a+z ≤ x+y) (h2 : a-z ≤ x+y) :
    ((a+z)^k + (a-z)^k)/2 ≤ (1-d)*x^k + d*y^k + k*(k-1)*(x+y)^(k-2)*z^2 := by
  have h : a^k ≤ (1-d)*x^k + d*y^k := by
    rw [ha]
    exact (convexOn_rpow (by linarith : 1 ≤ k)).2 hx hy
      (sub_nonneg.mpr hd.2) hd.1 (by ring)
  linarith only [h,rpow_mean_sub_le hk hz hz' h1 h2]

lemma angular_z (h : v-w ≠ 0) (hu : ‖u‖ = 1) :
    ((‖v-w‖ * inner ℝ (v+w) u - (‖v‖^2 - ‖w‖^2)*cos (angle (v-w) u))/2)^2 ≤
      4 * fraction (angle (v-w) u) * (‖v-w‖^2 * ‖w‖^2) := by
  have hr := norm_pos_iff.mpr h
  have he : inner ℝ (v-w) u = ‖v-w‖ * cos (angle (v-w) u) := by
    rw [cos_angle,hu,mul_one]
    field_simp
  have hg := transverse_gram v w u hu
  have hd : inner ℝ (v+w) (v-w) = ‖v‖^2 - ‖w‖^2 := by
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm w v]
    ring
  rw [hd,he] at hg
  have hw : 0 ≤ wedge v w := by
    have h1 := norm_inner_le_norm (𝕜:=ℝ) v w
    rw [Real.norm_eq_abs] at h1
    unfold wedge
    apply sub_nonneg.mpr
    rw [← mul_pow]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (show 0 ≤ ‖v‖*‖w‖ by positivity)])
  refine le_trans (b := (1 - cos (angle (v-w) u) ^ 2) * wedge v w) ?_
    (mul_le_mul (fraction_bounds _).2.2 (wedge_bound v w) hw
      (mul_nonneg (by norm_num) (fraction_bounds _).1))
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖v-w‖ ^ 2 by positivity)
  unfold wedge
  linarith only [hg]

lemma mirror_quad (hk : 2 ≤ k) (h : v-w ≠ 0) (hu : ‖u‖ = 1) :
    (energyChange k v w u + energyChange k v w (mirror (v-w) u))/2 ≤
      fraction (angle (v-w) u) *
        (8*k*(k-1)*(‖v‖^2+‖w‖^2)^(k-2)* (‖v-w‖^2 * ‖w‖^2)) := by
  let x := ‖v‖^2
  let y := ‖w‖^2
  let θ := angle (v-w) u
  let d := (1 - cos θ)/2
  let z := (‖v-w‖ * inner ℝ (v+w) u - (x-y)*cos θ)/2
  let a := (1-d)*x+d*y
  let b := (1-d)*y+d*x
  let u' := mirror (v-w) u
  have hu' : ‖u'‖ = 1 := (mirror_norm h u).trans hu
  have hm := post_sq v w u' hu'
  unfold u' at hm
  rw [mirror_dot h hu] at hm
  have hp := post_sq v w u hu
  have he := post_energy v w u hu
  have he' := post_energy v w u' hu'
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hd : d ∈ Icc (0:ℝ) 1 := by
    unfold d
    exact ⟨by linarith [Real.cos_le_one θ],by linarith [Real.neg_one_le_cos θ]⟩
  have hs : a+b=x+y := by unfold a b; ring
  have ha : ‖post v w u‖^2 = a+z := by
    unfold a z d θ x y
    linarith only [hp]
  have ha' : ‖post v w u'‖^2 = a-z := by
    unfold a z d θ x y u'
    linarith only [hm]
  have hb : ‖post v w (-u)‖^2 = b-z := by change _ = x+y at he; linarith only [he,ha,hs]
  have hb' : ‖post v w (-u')‖^2 = b+z := by change _ = x+y at he'; linarith only [he',ha',hs]
  have h1 := (sq_nonneg _).trans_eq ha
  have h2 := (sq_nonneg _).trans_eq ha'
  have h3 := (sq_nonneg _).trans_eq hb
  have h4 := (sq_nonneg _).trans_eq hb'
  have H := angular_mix hk hx hy hd rfl h1 h2 (by linarith) (by linarith)
  have H' := angular_mix hk hy hx hd rfl h4 h3 (by linarith) (by linarith)
  rw [add_comm y x] at H'
  have hz : z^2 ≤ 4 * fraction θ * (‖v-w‖^2 * ‖w‖^2) := angular_z h hu
  have hkp : 0 < k-1 := by linarith
  have hk0 : 0 < k := by linarith
  have hl := mul_le_mul_of_nonneg_left hz (show 0 ≤ k*(k-1)*(x+y)^(k-2) by positivity)
  have heq (s : V) : ‖s‖^(2*k) = (‖s‖^2)^k := by
    rw [Real.rpow_mul (norm_nonneg _),Real.rpow_two]
  change (energyChange k v w u + energyChange k v w u')/2 ≤ fraction θ *
    (8*k*(k-1)*(x+y)^(k-2)* (‖v-w‖^2 * ‖w‖^2))
  simp only [energyChange,heq,ha,ha',hb,hb']
  change ((a+z)^k+(b-z)^k-(x^k+y^k)+((a-z)^k+(b+z)^k-(x^k+y^k)))/2 ≤ _
  dsimp only [a,b] at *
  linarith only [H,H',hl]

theorem reflected_mean {b : Kernel} {U : ℝ} (hk : 2 ≤ k) (hb : Cutoff b) {v w : V} (h : v-w ≠ 0)
    (hr : ∀ u, ‖u‖ = 1 →
      (energyChange k v w u + energyChange k v w (mirror (v-w) u))/2 ≤
        fraction (angle (v-w) u) * U) :
    maxwellPair b k v w ≤ (∫ u, b (angle (v-w) u) * fraction (angle (v-w) u) ∂angular) *
      U := by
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

end KacRelaxation.Soft
