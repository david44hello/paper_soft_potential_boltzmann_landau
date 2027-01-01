-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Radial
public import KacRelaxation.Proofs.PeelTail
public import KacRelaxation.Soft.ParticleData
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def Controls (S : ℝ → (Gas n → ℝ) → Gas n → ℝ) (w : V → ℝ) (A p : ℝ) :=
  ∀ g, Positive g → ∀ t, 0 ≤ t →
    pairing (psi w) (S t g) ≤ pairing (psi w) g + A * (1+t)^p * ∫ x, g x ∂πN n

lemma pairing_integrable {W g : Gas n → ℝ} (hw : Continuous W) (hg : Positive g) :
    Integrable (fun x => W x * g x) (πN n) := by
  obtain ⟨B,hb⟩ := (Shell.compact_shell n).exists_bound_of_continuousOn hw.continuousOn
  exact Peel.weight_int hg.2.2 hw.measurable
    ((gas_shell n).mono fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx)

lemma growth_compare {u : ℝ → ℝ} (hc : ContinuousOn u (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a)
    (hd : ∀ t, 0 < t → ∃ d, HasDerivAt u d t ∧ d ≤ a * (b-u t))
    (t : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : 0 ≤ u 0) :
    u t ≤ u 0 + b := by
  let v := fun s => exp (a*s) * (u s-b)
  have hm : AntitoneOn v (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((show Continuous (fun s => exp (a*s)) by fun_prop).continuousOn.mul
        (hc.sub continuousOn_const))
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d,h,_⟩ := hd s hs
      exact DifferentiableAt.differentiableWithinAt
        ((by fun_prop : DifferentiableAt ℝ (fun s => exp (a*s)) s).mul
          (h.differentiableAt.sub_const _))
    intro s hs
    rw [interior_Ici] at hs
    obtain ⟨d,h,h1⟩ := hd s hs
    have he := (((hasDerivAt_id' s).const_mul a).exp).mul (h.sub_const b)
    change deriv (fun s => exp (a*s) * (u s-b)) s ≤ 0
    refine he.deriv.trans_le ?_
    linarith only [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a*s)).le]
  have h := hm (show 0 ∈ Ici (0:ℝ) from le_rfl) ht ht
  simp only [v,mul_zero,exp_zero,one_mul] at h
  have hp := Real.one_le_exp_iff.mpr (mul_nonneg ha ht)
  nlinarith [mul_le_mul_of_nonneg_right hp hu]

lemma linear_compare {u : ℝ → ℝ} (hc : ContinuousOn u (Ici 0)) {a : ℝ}
    (hd : ∀ t, 0 < t → ∃ d, HasDerivAt u d t ∧ d ≤ a)
    (t : ℝ) (ht : 0 ≤ t) : u t ≤ u 0 + a*t := by
  let v := fun s => u s - a*s
  have hm : AntitoneOn v (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (hc.sub (continuous_const.mul continuous_id).continuousOn)
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d,h,_⟩ := hd s hs
      exact (h.sub ((hasDerivAt_id' s).const_mul a)).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    obtain ⟨d,h,h1⟩ := hd s hs
    change deriv (fun s => u s - a*s) s ≤ 0
    refine (h.sub ((hasDerivAt_id' s).const_mul a)).deriv.trans_le ?_
    linarith
  have h := hm (show 0 ∈ Ici (0:ℝ) from le_rfl) ht ht
  unfold v at h
  linarith

theorem forward_control {S : ℝ → (Gas n → ℝ) → Gas n → ℝ} {J : ℕ → Gas n → ℝ}
    {w : V → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (h : App S (psi w) J) {A p : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k, (p = 1 ∧ ∀ x, energy x = 3*Count n → J k x ≤ A) ∨
        (p = 0 ∧ ∃ b : ℝ, 0 ≤ b ∧ ∀ x, energy x = 3*Count n →
          J k x ≤ b * (A - psi w x))) : Controls S w A p := by
  intro g hg t ht
  obtain ⟨X,hX,hL⟩ := h g hg
  have hm : 0 ≤ ∫ x, g x ∂πN n := integral_nonneg_of_ae hg.2.1
  have hc : Continuous (psi (n:=n) w) := by unfold psi; fun_prop
  apply le_of_tendsto (hL t ht)
  filter_upwards with k
  obtain ⟨hP,h0,hc',hd⟩ := hX k
  have hstart : pairing (psi w) (X k 0) = pairing (psi w) g :=
    integral_congr_ae (h0.mono fun x hx => congrArg (psi w x * ·) hx)
  rcases hb k with ⟨rfl,hlinear⟩ | ⟨rfl,b,hb,hJ⟩
  · have h1 : pairing (psi w) (X k t) ≤ pairing (psi w) (X k 0) +
        (A * ∫ x, g x ∂πN n) * t := by
      apply linear_compare hc' _ t ht
      intro s hs
      obtain ⟨hi,he⟩ := hd s hs
      obtain ⟨hp,hg'⟩ := hP s hs.le
      refine ⟨_,he,?_⟩
      rw [← hg',← integral_const_mul]
      apply integral_mono_ae hi (hp.2.2.const_mul A)
      filter_upwards [gas_shell n,hp.2.1] with x hx hp'
      exact mul_le_mul_of_nonneg_right (hlinear x hx.1) hp'
    rw [hstart] at h1
    rw [Real.rpow_one]
    linarith only [h1,mul_nonneg hA hm]
  · rw [Real.rpow_zero,mul_one,← hstart]
    refine growth_compare hc' hb ?_ t ht (mul_nonneg hA hm) ?_
    · intro s hs
      obtain ⟨hi,he⟩ := hd s hs
      obtain ⟨hp,hg'⟩ := hP s hs.le
      refine ⟨_,he,?_⟩
      have hI := pairing_integrable hc hp
      rw [← hg',pairing,pairing,← integral_const_mul,
        ← integral_sub (hp.2.2.const_mul A) hI,← integral_const_mul]
      apply integral_mono_ae hi (((hp.2.2.const_mul A).sub hI).const_mul b)
      filter_upwards [gas_shell n,hp.2.1] with x hx hp'
      simpa only [Pi.sub_apply,← sub_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right (hJ x hx.1) hp'
    apply integral_nonneg_of_ae
    filter_upwards [(hP 0 le_rfl).1.2.1] with x hx
    exact mul_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => hw0 _))
      (by unfold Count; positivity)) hx

end KacRelaxation.Soft
