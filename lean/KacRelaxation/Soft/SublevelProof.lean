-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Sublevel

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma apart {a b D t : ℝ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hd : 0 < D) (h : ∀ z ∈ Ioo a b, D ≤ |deriv g z|)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hx' : |g x| < D*t) (hxy : x + 2*t < y) (ht : 0 < t) :
    D*t ≤ |g y| := by
  have hlt : x < y := by linarith
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn hg.differentiableOn
  have hz' := h z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hlt),le_div_iff₀ (sub_pos.mpr hlt)] at hz'
  have h1 := abs_sub (g y) (g x)
  nlinarith only [hx',h1,hz',mul_lt_mul_of_pos_left hxy hd]

private lemma sublevel_radius (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a b D t : ℝ) (hd : 0 < D) (ht : 0 < t)
    (h : ∀ x ∈ Ioo a b, D ≤ |iteratedDeriv n f x|) :
    volume ({x | |f x| ≤ D * t^n / 2} ∩ Ioo a b) ≤ ENNReal.ofReal (4 * 3^n * t) := by
  induction n generalizing a b D with
  | zero =>
    have he : {x | |f x| ≤ D * t^0 / 2} ∩ Ioo a b = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,hx'⟩
      have hh := h x hx'
      simp only [Set.mem_ofPred_eq,pow_zero,mul_one] at hx
      simp only [iteratedDeriv_zero] at hh
      linarith
    rw [he,measure_empty]
    exact bot_le
  | succ n ih =>
    let g := iteratedDeriv n f
    have hg : Differentiable ℝ g := hf.differentiable_iteratedDeriv n (by simp)
    have hs : ∀ z ∈ Ioo a b, D ≤ |deriv g z| := by
      simpa only [iteratedDeriv_succ,g] using h
    let E := {x | |f x| ≤ D * t^(n+1) / 2}
    have hstep (u v : ℝ) (hu : ∀ x ∈ Ioo u v, D*t ≤ |g x|) :
        volume (E ∩ Ioo u v) ≤ ENNReal.ofReal (4 * 3^n * t) := by
      unfold E
      rw [show D * t^(n+1) = D*t * t^n by ring]
      exact ih u v (D*t) (mul_pos hd ht) hu
    have h3 : 1 ≤ (3:ℝ)^n := one_le_pow₀ (by norm_num)
    by_cases hsmall : ∃ x ∈ Ioo a b, |g x| < D*t
    case neg =>
      refine (hstep a b fun x hx => le_of_not_gt fun he => hsmall ⟨x,hx,he⟩).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      nlinarith [mul_pos (by positivity : 0 < (3:ℝ)^n) ht]
    obtain ⟨x,hx,hx'⟩ := hsmall
    have hr : volume (E ∩ Ioo (x+2*t) b) ≤ ENNReal.ofReal (4 * 3^n * t) := by
      refine hstep _ _ fun y hy => ?_
      exact apart hg hd hs hx ⟨by linarith [hx.1,hy.1],hy.2⟩ hx' hy.1 ht
    have hl : volume (E ∩ Ioo a (x-2*t)) ≤ ENNReal.ofReal (4 * 3^n * t) := by
      refine hstep _ _ fun y hy => ?_
      by_contra! h'
      have hy' : y ∈ Ioo a b := ⟨hy.1,by linarith [hx.2,hy.2]⟩
      exact (not_lt.mpr (apart hg hd hs hy' hx h' (by linarith [hy.2]) ht)) hx'
    have hm : volume (Icc (x-2*t) (x+2*t)) ≤ ENNReal.ofReal (4 * 3^n * t) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hsub : E ∩ Ioo a b ⊆ (E ∩ Ioo a (x-2*t)) ∪ Icc (x-2*t) (x+2*t) ∪
        (E ∩ Ioo (x+2*t) b) := by
      rintro y ⟨hy,ha,hb⟩
      rcases lt_or_ge y (x-2*t) with h1|h1
      · exact Or.inl (Or.inl ⟨hy,ha,h1⟩)
      rcases le_or_gt y (x+2*t) with h2|h2
      · exact Or.inl (Or.inr ⟨h1,h2⟩)
      exact Or.inr ⟨hy,h2,hb⟩
    apply (measure_mono hsub).trans
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add hl hm)) hr).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- The sublevel estimate follows by discarding a short interval about
a point of small penultimate derivative and applying induction on both sides. -/
theorem divided_differences : DividedDifferences := by
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨4 * 3^n * (2:ℝ)^(1/(n:ℝ)),by positivity,?_⟩
  intro a b D s _ hd hs f hf h
  let t := (2*(s/D))^(1/(n:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have he : D * t^n / 2 = s := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn',Real.rpow_one]
    field_simp
  have hr := sublevel_radius n f hf a b D t hd ht h
  rw [he] at hr
  apply hr.trans_eq
  unfold t
  rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]

end KacRelaxation.Soft
