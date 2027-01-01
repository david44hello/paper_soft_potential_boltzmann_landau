-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Jensen
public import KacRelaxation.Proofs.MovingDiss
public import KacRelaxation.Soft.AngularCut

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {γ : ℝ}

lemma eta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eta x := by
  have h := InformationTheory.klFun_nonneg hx
  unfold InformationTheory.klFun at h
  unfold eta
  linarith only [h]

lemma eta_up {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x+1) :
    eta y ≤ 2 * (|x*log x| + x*log 2) + 4 := by
  have h2 : 0 ≤ x * log 2 := mul_nonneg hx (log_nonneg (by norm_num))
  have h0 : 0 ≤ 2 * (|x*log x| + x*log 2) := by positivity
  by_cases hl : y ≤ 2
  · have h3 : log y ≤ 1 := by
      rcases hy.eq_or_lt with h'|hp
      · simp [← h']
      exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
    unfold eta
    nlinarith
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have h4 := Real.log_le_log hy' (show y ≤ x*2 by linarith)
  rw [Real.log_mul hx'.ne' (by norm_num)] at h4
  have h5 := mul_le_mul (show y ≤ 2*x by linarith) h4
    (Real.log_nonneg (by linarith)) (by positivity)
  unfold eta
  linarith only [hy,h5,le_abs_self (x * log x)]

lemma eta_fin {g : Gas n → ℝ} (hg : Positive g)
    (h : Integrable (eta ∘ g) (πN n)) : FiniteH (πN n) g := by
  let _ := gas_probability n
  refine ((h.add hg.2.2).sub (integrable_const 1)).congr ?_
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,eta]
  ring

lemma entropy_good {S : Operator n} (hs : HeatCalculus (form m γ) S)
    {f g : Gas n → ℝ} (hf : Good f) (hi : FiniteH (πN n) f)
    (t : ℝ) (ht : 0 ≤ t) (he : g =ᵐ[πN n] S t f) (hm : Measurable g) :
    Good g ∧ FiniteH (πN n) g ∧
    ∀ K, 0 ≤ K → Capped (πN n) f K → Capped (πN n) g K := by
  have hp := positive_of_density hf.1
  have hj := hs.positive _ hp t ht
  have hg : Positive g :=
    ⟨hm, (he.and hj.2.1).mono fun x h => h.2.trans_eq h.1.symm, hj.2.2.congr he.symm⟩
  refine ⟨⟨⟨hm,hg.2.1,(integral_congr_ae he).trans ((hs.mass _ hp t ht).trans hf.1.mass)⟩,
    ?_⟩,eta_fin hg ?_,?_⟩
  · intro e
    filter_upwards [he,(gas_permute e).quasiMeasurePreserving.ae he,hs.symmetry _ hp hf.2 t ht e]
      with x h he' h'
    exact he'.trans (h'.trans h.symm)
  · have hf' := (eta_map hf.1 hi).1
    have hu := hs.jensen _ hp _ eta_convex hf' t ht
    apply (hs.positive _ hf' t ht).2.2.mono'
      (show Measurable (eta ∘ g) by unfold eta Function.comp; fun_prop).aestronglyMeasurable
    filter_upwards [he,hg.2.1,hu] with x hx hp' hu'
    change ‖eta (g x)‖ ≤ _
    rw [Real.norm_of_nonneg (eta_nonneg hp'),hx]
    exact hu'
  intro K _ hk
  filter_upwards [he,hs.order _ hp t ht (exp (K * Count n)) (exp_pos _).le hk] with x hx hh
  exact hx.trans_le hh

end KacRelaxation.Soft
