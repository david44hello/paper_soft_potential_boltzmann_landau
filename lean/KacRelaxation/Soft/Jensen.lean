-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Forward

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

lemma positive_of_density (hf : Density (πN n) F) : Positive F :=
  ⟨hf.meas,hf.nonneg,density_integrable hf⟩

lemma eta_map (hf : Density (πN n) F) (hi : FiniteH (πN n) F) :
    Positive (eta ∘ F) ∧ (∫ x, eta (F x) ∂πN n) = H (πN n) F := by
  let _ := gas_probability n
  have hF := density_integrable hf
  have hs : Integrable (fun x => F x * log (F x) - F x) (πN n) := hi.sub hF
  have hone := integrable_const (μ:=πN n) (1:ℝ)
  refine ⟨⟨((hf.meas.mul hf.meas.log).sub hf.meas).add measurable_const,?_,hs.add hone⟩,?_⟩
  · filter_upwards [hf.nonneg] with x hx
    have h := InformationTheory.klFun_nonneg hx
    change 0 ≤ eta (F x)
    unfold InformationTheory.klFun at h
    unfold eta
    linarith only [h]
  unfold eta H
  rw [integral_add hs hone, integral_sub hi hF, hf.mass]
  simp

private lemma coordinate_integral_eq_avg (hf : Good F)
    (u : V → ℝ) (hu : Measurable u) (i : Idx n) :
    (∫ x, u (x i) * F x ∂πN n) = avg F u := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  let g : Gas n → ℝ := fun x => u (x 0) * F x
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hm₀ : Measurable (fun x : Gas n => u (x 0)) :=
    hu.comp (measurable_pi_apply (0 : Idx n))
  have hm : Measurable g := hm₀.mul hf.1.meas
  calc
    (∫ x, u (x i) * F x ∂πN n) =
        ∫ x : Gas n, g (x ∘ e) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hf.2 e] with x hx
      change u (x i) * F x = u (x (e 0)) * F (x ∘ e)
      rw [he, hx]
    _ = avg F u := by
      have hmap := integral_map (μ := πN n)
        (gas_permute e).measurable.aemeasurable hm.aestronglyMeasurable
      rw [(gas_permute e).map_eq] at hmap
      exact hmap.symm

lemma pairing_average (hf : Good F) {w : V → ℝ} (hw : Continuous w) :
    pairing (psi w) F = avg F w := by
  have hi (i : Idx n) : Integrable (fun x => w (x i) * F x) (πN n) :=
    pairing_integrable (hw.comp (continuous_apply i)) (positive_of_density hf.1)
  have hn : 0 < Count n := by unfold Count; positivity
  simp only [pairing,psi,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [coordinate_integral_eq_avg hf w hw.measurable,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin]
  exact mul_div_cancel_left₀ _ hn.ne'

lemma pairing_weighted (F : Gas n → ℝ) (w : V → ℝ) :
    weighted F w = pairing (psi w) (eta ∘ F) / Count n := by
  simp only [weighted,pairing,Function.comp_apply,mul_comm]

lemma eta_convex : ConvexOn ℝ (Ici (0:ℝ)) eta := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := convexOn_mul_log.2 hx hy ha hb hab
  simp only [eta,smul_eq_mul] at h ⊢
  linarith

theorem jensen_transfer {w : V → ℝ} {A p : ℝ} {S : Operator n}
    (hS : Markov S) (hC : Controls S w A p)
    (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : Gas n → ℝ} (hf : Good F) (hi : FiniteH (πN n) F)
    (hg : Good g) (hj : FiniteH (πN n) g)
    (t : ℝ) (ht : 0 ≤ t) (he : g =ᵐ[πN n] S t F) :
    avg g w ≤ avg F w + A * (1+t)^p ∧
    weighted g w ≤ weighted F w + A * (1+t)^p * h (πN n) F := by
  have hp := positive_of_density hf.1
  obtain ⟨hE,hH⟩ := eta_map hf.1 hi
  have hpw : Continuous (psi (n:=n) w) := by unfold psi; fun_prop
  constructor
  · rw [← pairing_average hg hw,← pairing_average hf hw]
    have h1 := hC F hp t ht
    rw [hf.1.mass,mul_one] at h1
    refine le_trans (le_of_eq ?_) h1
    exact integral_congr_ae (he.mono fun x hx => congrArg (psi w x * ·) hx)
  · rw [pairing_weighted,pairing_weighted,h,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by unfold Count; positivity)
    have h1 := hC (eta ∘ F) hE t ht
    simp only [Function.comp_apply,hH] at h1
    apply le_trans _ h1
    apply integral_mono_ae (pairing_integrable hpw (eta_map hg.1 hj).1)
      (pairing_integrable hpw (hS.positive _ hE t ht))
    filter_upwards [he,hS.jensen _ hp eta eta_convex hE t ht] with x hx hu
    simp only [Function.comp_apply,hx]
    exact mul_le_mul_of_nonneg_left hu
      (div_nonneg (Finset.sum_nonneg fun _ _ => hw0 _) (by unfold Count; positivity))

end KacRelaxation.Soft
