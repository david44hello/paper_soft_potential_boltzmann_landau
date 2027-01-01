-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Word
public import KacRelaxation.Soft.TailMass
public import KacRelaxation.Soft.TailTight
public import KacRelaxation.Soft.ScaleDiff
public import KacRelaxation.Soft.ScaleJump
public import KacRelaxation.Soft.Scale

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Shell

lemma root_zero {G : X → ℝ} (hf : Density μ G) :
    Integrable (fun x => root G 0 x ^ 2) μ ∧
    (∫ x, root G 0 x ^ 2 ∂μ) = 1 ∧ ∀ s, massAbove μ G s = Tail G 0 s := by
  have he : (fun x => root G 0 x ^ 2) =ᵐ[μ] G := by
    filter_upwards [hf.nonneg] with x hx
    simp [root,sq_sqrt hx]
  refine ⟨(density_integrable hf).congr he.symm, (integral_congr_ae he).trans hf.mass,?_⟩
  intro s
  unfold Tail massAbove
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  simp [hx]

lemma log_bound {G : X → ℝ} (hf : Density μ G) {D C b : ℝ} (hd : 0 ≤ D)
    (hc : 0 < C) (hb : 0 < b)
    (h : ∀ s, 0 ≤ s → Tail G 0 s ≤ ENNReal.ofReal (C * (D+1) * exp (-b*s))) :
    FiniteH μ G ∧ H μ G ≤ (1/b) * log (1+D) + C/b := by
  let _ := gas_probability 1
  let T := (1/b) * log (1+D)
  have ht : 0 ≤ T := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  apply entropy_from_log_tail hf hc.le hb ht
  intro s hs
  rw [(root_zero hf).2.2]
  apply (h (s+T) (by linarith)).trans
  apply le_of_eq
  have hT : -b * T = -log (1+D) := by unfold T; field_simp
  rw [mul_add (-b) s T, hT, Real.exp_add, Real.exp_neg (log (1+D)), Real.exp_log (by positivity)]
  congr 1
  field_simp
  <;> ring

lemma tight_bound {G : X → ℝ} (hf : Density μ G) (hi : FiniteH μ G)
    {D C b P : ℝ} (hd : 0 ≤ D) (hc : 0 < C) (hb : 0 < b) (hp : 0 < P)
    (hr : Integrable (fun x => root G 1 x ^ 2) μ)
    (hm : (∫ x, root G 1 x ^ 2 ∂μ) ≤ P*D)
    (h : ∀ s, 0 ≤ s → Tail G 1 s ≤
      ENNReal.ofReal (C * (D + ∫ x, root G 1 x ^ 2 ∂μ) * exp (-b*s))) :
    H μ G ≤ (12*P + 4*C*(1+P)/b) * D := by
  let _ := gas_probability 1
  have he (s : ℝ) (hs : 0 ≤ s) :
      massAbove μ G (s + log 4) ≤ ENNReal.ofReal (4*C*((1+P)*D)*exp (-b*s)) := by
    refine (tail_sqrt hf s hs).trans ?_
    apply (mul_le_mul_right (h s hs) 4).trans
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc.le)
      (Real.exp_pos (-b*s)).le
    linarith
  obtain ⟨ht,hb'⟩ := log_tail hf (by positivity) hb (Real.log_nonneg (by norm_num)) he
  apply (tight_integral hf hi hr ht).trans
  unfold root at hm
  calc
    _ ≤ 12*(P*D) + 4*C*((1+P)*D)/b := add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) hb'
    _ = _ := by ring

/-- Logarithmic and tight inequalities from one-step estimates, uniform
refresh smoothing and the comparison of the root variance to production. -/
theorem three_from_control {d : Data} {ν A P : ℝ} (hν : 0 < ν) (ha : 0 < A) (hp : 0 < P)
    (interval : IntervalSublevel) (cells : FiberCells) (axis : AxisAngleFormula)
    (control : Control d ν A P) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Three d a b c := by
  let _ := gas_probability 1
  have hw := estimate_of_split (split_of_local (local_smoothing interval cells axis 1))
  obtain ⟨C,b,hC,hb,h⟩ := tail_from_word hw ha hν
  refine ⟨1/b,C/b,12*P+4*C*(1+P)/b,by positivity,by positivity,by positivity,?_⟩
  intro m hm G hf hD
  obtain ⟨hs,hg⟩ := control m hm G hf hD
  obtain ⟨hr,h1,_⟩ := root_zero hf
  have ht := h G hf 0 _ ENNReal.toReal_nonneg hr (hs 0)
  rw [h1] at ht
  obtain ⟨hi,hu⟩ := log_bound hf ENNReal.toReal_nonneg hC hb ht
  have hi' : Integrable (fun x => root G 1 x ^ 2) μ := (root_variance hf).1
  exact ⟨hi,hu,tight_bound hf hi ENNReal.toReal_nonneg hC hb hp hi' hg
    (h G hf 1 _ ENNReal.toReal_nonneg hi' (hs 1))⟩

theorem rescale {d : Data} {A B C : ℝ} (ha : 0 < A) (hc : 0 < C)
    (base : Three d A B C) : Rescaled d A B C := by
  intro m hm γ e hγ he G hf D hd
  have hr : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e := by
    filter_upwards [gas_shell 1] with x hx
    exact fun i j h => shell_radius hx.1 i j h he
  have hs : raw m 0 1 G ≤ ENNReal.ofReal ((2*e)^(|γ|/2)) * D := by
    cases m with
    | jump b => exact jump_scaled hγ he b G hr
    | landau => exact diffusion_scaled hγ he G hr
  have hb : ENNReal.ofReal ((2*e)^(|γ|/2)) * D ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd
  obtain ⟨hi,hl,ht⟩ := base m hm G hf (ne_top_of_le_ne_top hb hs)
  have hv := ENNReal.toReal_mono hb hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hv
  refine ⟨hi,ht.trans ?_,hl.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hc.le
  · have hw := Real.log_le_log (show 0 < 1 + (raw m 0 1 G).toReal by positivity)
      (add_le_add_right hv 1)
    linarith only [mul_le_mul_of_nonneg_left hw ha.le, absorb (γ := γ) he ha.le
      (show 0 ≤ D.toReal from ENNReal.toReal_nonneg)]

end KacRelaxation.Soft
