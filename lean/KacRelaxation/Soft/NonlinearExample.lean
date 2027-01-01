-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.CrossIntegral
public import KacRelaxation.Soft.BlendEntropy
public import KacRelaxation.Soft.CrossDiss
public import KacRelaxation.Soft.TagInitial

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {γ δ L t p : ℝ} {u w : V} {b : Profile}

theorem doublet_entropy (l : BellLaw) (h : Balanced u w t p) :
    finiteRelative (blend p (bell u t) (bell w (narrow p))) ∧
    relative (blend p (bell u t) (bell w (narrow p))) ∈ Icc 2 5 := by
  have hp := narrow_pos p
  obtain ⟨hi,h1⟩ := l.entropy u _ h.warm
  obtain ⟨hj,h2⟩ := l.entropy w _ hp
  obtain ⟨he,hlo,hhi⟩ := blend_entropy h.pos (by linarith [h.small])
    (l.density u _ h.warm) (l.density w _ hp) (bell_pos _ h.warm) (bell_pos _ hp) hi hj
  rw [h1,h2] at hlo hhi
  exact ⟨he,doublet_entropy_bounds h hlo hhi⟩

lemma price_bound (pr : PolarRefresh) (hb : cutoff b) (γ : ℝ) (f : V → ℝ)
    (g : PairSpace → ℝ≥0∞) (hg : Measurable g)
    (hh : ∀ v w a, ‖a‖ = 1 →
      diss (f v * f w) (f (post v w a) * f (post v w (-a))) ≤ ENNReal.ofReal 40 *
        (g (v,w) + g (scatter (v,w) a))) :
    jumpNL b γ f ≤ ENNReal.ofReal 40 * ∫⁻ v : V, ∫⁻ w : V, weight γ ‖v-w‖ * g (v,w) := by
  have he := pair_average pr hb γ g hg
  rw [jumpNL,ENNReal.div_le_iff (by norm_num) (by norm_num)]
  rw [mul_assoc,mul_comm _ (2 : ℝ≥0∞),← he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [angular_unit] with a ha
  rw [mul_left_comm (ENNReal.ofReal 40)]
  exact mul_le_mul_of_nonneg_left (hh v w a ha) bot_le

theorem doublet_production (l : BellLaw) (pr : PolarRefresh) (hb : cutoff b)
    (h : Balanced u w t p) (hs : speedSmall γ L δ) (hδ : 0 < δ) (hd : L ≤ ‖u-w‖) :
    jumpNL b γ (blend p (bell u t) (bell w (narrow p))) ≤ ENNReal.ofReal (80 * δ) := by
  have hp := narrow_pos p
  let g := fun z : PairSpace => ENNReal.ofReal (cross (bell u t) (bell w (narrow p)) z.1 z.2)
  have hm : Measurable g := by
    have hf := (bell_smooth u t).continuous.measurable
    have hg := (bell_smooth w (narrow p)).continuous.measurable
    unfold g cross
    fun_prop
  refine (price_bound pr hb γ _ g hm ?_).trans ?_
  · intro v z a ha
    exact cross_diss h.pos (by linarith [h.small]) (bell_pos _ h.warm) (bell_pos _ hp)
      (overlap_log h) v z _ _ (bell_collision u v z a t ha).symm
      (bell_collision w v z a (narrow p) ha).symm
  have hv : t + narrow p ∈ Icc (9/10:ℝ) (3/2) := by
    constructor <;> linarith [h.broad.1,h.broad.2,h.thin]
  refine (mul_le_mul_of_nonneg_left (cross_speed l hs hd h.warm hp hv)
    (bot_le : 0 ≤ ENNReal.ofReal 40)).trans_eq ?_
  rw [← ENNReal.ofReal_add hδ.le hδ.le,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem nonlinear_cutoff (l : BellLaw) (pr : PolarRefresh) (g : GaussianIntegrals) :
    NonlinearFailure := by
  intro k hk
  obtain ⟨B,hB,hm⟩ := moment_doublet l hk
  refine ⟨B,hB,fun γ hg => ⟨80,by norm_num,?_⟩⟩
  intro b hb R hR
  have hδ : 0 < R^γ := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨L,hL,hs⟩ := remote_speed hg.2 (g.localPower γ hg.1) zero_lt_one
    (g.finite 3 (by norm_num)) hδ
  let w : V := EuclideanSpace.single 0 (L+1)
  obtain ⟨u,t,p,h,hp⟩ := balanced_choice w k
  have hw : ‖w‖ = L+1 := by simp [w,abs_of_nonneg (by linarith : 0 ≤ L+1)]
  have hd : L ≤ ‖u-w‖ := by
    have ht := abs_le.mp (abs_norm_sub_norm_le u w)
    nlinarith [h.close]
  obtain ⟨hi,hq⟩ := hm u w t p h hp
  obtain ⟨hj,he⟩ := doublet_entropy l h
  refine ⟨_,normed_doublet l h,?_,hi,hq,hj,he,doublet_production l pr hb h hs hδ hd⟩
  exact (contDiff_const.mul (bell_smooth u t)).add
    (contDiff_const.mul (bell_smooth w (narrow p)))

end KacRelaxation.Soft
