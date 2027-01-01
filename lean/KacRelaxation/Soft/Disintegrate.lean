-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma disintegration_angular_probability : IsProbabilityMeasure angular := by
  have hm : Measurable (fun v : V => ‖v‖⁻¹ • v) :=
    measurable_id.norm.inv.smul measurable_id
  constructor
  unfold angular
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma disintegration_turn_measurable (e : Edge) :
    Measurable (fun z : X × V => turn3 e z.1 z.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  by_cases hi : i = e 1
  · subst i
    simp only [turn3, changePair, Function.update_self, post]
    fun_prop
  by_cases hj : i = e 0
  · simp only [turn3, changePair, Function.update_of_ne hi]
    subst i
    simp only [Function.update_self, post]
    fun_prop
  simp only [turn3, changePair, Function.update_of_ne hi, Function.update_of_ne hj]
  fun_prop

private lemma disintegration_angle_measurable (e : Edge) :
    Measurable (fun z : X × V => ang e z.1 z.2) := by
  have hd : Measurable (fun z : X × V => z.1 (e 0) - z.1 (e 1)) := by
    fun_prop
  have hm : Continuous (fun q : V × V => inner ℝ q.1 q.2) := by
    fun_prop
  exact Real.continuous_arccos.measurable.comp
    (hm.measurable.comp ((hd.norm.inv.smul hd).prodMk measurable_snd))

private lemma disintegration_average_measurable {F : X × V → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun x : X => ∫⁻ a, F (x, a) ∂angular) := by
  letI : IsProbabilityMeasure angular := disintegration_angular_probability
  first
  | exact hF.lintegral_prod_right'
  | exact hF.lintegral_prod_right
  | apply Measurable.lintegral_prod_right
    exact hF

private lemma disintegration_average (p : PairLaw) (e : Edge)
    (G : X → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, G x ∂μ) = ∫⁻ x, ∫⁻ a, G (turn3 e x a) ∂angular ∂μ := by
  letI : IsProbabilityMeasure angular := disintegration_angular_probability
  have hm : Measurable (Function.uncurry (fun x _ : X => G x)) :=
    hG.comp measurable_fst
  have h := p.exchange e (fun x _ => G x) hm
  simpa only [lintegral_const, measure_univ, mul_one] using h

private lemma disintegration_turn_fiber (e : Edge) (x : X) (a : V)
    (hx : x (e 0) ≠ x (e 1)) (ha : ‖a‖ = 1) :
    turn3 e (turn3 e x a) = turn3 e x ∧
    ang e (turn3 e x a) = (fun b : V => Real.arccos (inner ℝ a b)) := by
  have he : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h0 : turn3 e x a (e 0) = post (x (e 0)) (x (e 1)) a := by
    simp only [turn3, changePair, Function.update_of_ne he, Function.update_self]
  have h1 : turn3 e x a (e 1) = post (x (e 0)) (x (e 1)) (-a) := by
    simp only [turn3, changePair, Function.update_self]
  have hsum : turn3 e x a (e 0) + turn3 e x a (e 1) =
      x (e 0) + x (e 1) := by
    rw [h0, h1]
    simp only [post, smul_neg]
    module
  have hdiff : turn3 e x a (e 0) - turn3 e x a (e 1) =
      ‖x (e 0) - x (e 1)‖ • a := by
    rw [h0, h1]
    simp only [post, smul_neg]
    module
  have hnorm : ‖turn3 e x a (e 0) - turn3 e x a (e 1)‖ =
      ‖x (e 0) - x (e 1)‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (norm_nonneg _), ha, mul_one]
  have hpost (b : V) :
      post (turn3 e x a (e 0)) (turn3 e x a (e 1)) b =
        post (x (e 0)) (x (e 1)) b := by
    unfold post
    rw [hsum, hnorm]
  constructor
  · funext b
    change changePair (e 0) (e 1) (turn3 e x a) b =
      changePair (e 0) (e 1) x b
    unfold changePair
    rw [hpost b, hpost (-b)]
    funext i
    by_cases hi : i = e 1
    · subst i
      simp only [Function.update_self]
    simp only [Function.update_of_ne hi]
    by_cases hj : i = e 0
    · subst i
      simp only [Function.update_self]
    simp only [turn3, changePair, Function.update_of_ne hi, Function.update_of_ne hj]
  · funext b
    have hn : ‖x (e 0) - x (e 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    unfold ang cosine
    rw [hnorm, hdiff, smul_smul, inv_mul_cancel₀ hn, one_smul]

set_option maxHeartbeats 4000000

private lemma disintegration_section_indicator
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (S : Set (α × β)) (hS : MeasurableSet S)
    (F : α × β → ℝ≥0∞) (x : α) :
    (∫⁻ b, S.indicator F (x, b) ∂ν) =
      ∫⁻ b in {b : β | (x, b) ∈ S}, F (x, b) ∂ν := by
  have mx : Measurable (fun b : β => (x, b)) :=
    measurable_const.prodMk measurable_id
  have hsec : MeasurableSet {b : β | (x, b) ∈ S} :=
    hS.preimage mx
  rw [← lintegral_indicator hsec]
  apply lintegral_congr_ae
  filter_upwards with b
  by_cases hb : (x, b) ∈ S <;> simp [Set.indicator, hb]

private lemma disintegration_restricted (p : PairLaw) (hd : UnitDirections)
    (e : Edge) (u : X → ℝ) (hu : Measurable u)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ x, ∫⁻ b in {b : V | ang e x b ∈ s},
      ENNReal.ofReal ((u x - u (turn3 e x b)) ^ 2) ∂angular ∂μ) =
    ∫⁻ x, ∫⁻ a, ∫⁻ b in {b : V | Real.arccos (inner ℝ a b) ∈ s},
      ENNReal.ofReal ((u (turn3 e x a) - u (turn3 e x b)) ^ 2)
        ∂angular ∂angular ∂μ := by
  let S : Set (X × V) := {z | ang e z.1 z.2 ∈ s}
  let F : X × V → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((u z.1 - u (turn3 e z.1 z.2)) ^ 2)
  have hS : MeasurableSet S :=
    hs.preimage (disintegration_angle_measurable e)
  have hF : Measurable F := by
    have h : Measurable (fun z : X × V => u z.1 - u (turn3 e z.1 z.2)) :=
      (hu.comp measurable_fst).sub (hu.comp (disintegration_turn_measurable e))
    exact (h.pow_const 2).ennreal_ofReal
  let G : X → ℝ≥0∞ := fun x => ∫⁻ b, S.indicator F (x, b) ∂angular
  have mG : Measurable G :=
    disintegration_average_measurable (F := S.indicator F) (hF.indicator hS)
  have hG (x : X) : G x =
      ∫⁻ b in {b : V | ang e x b ∈ s},
        ENNReal.ofReal ((u x - u (turn3 e x b)) ^ 2) ∂angular := by
    exact disintegration_section_indicator angular S hS F x
  calc
    _ = ∫⁻ x, G x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards with x
      exact (hG x).symm
    _ = ∫⁻ x, ∫⁻ a, G (turn3 e x a) ∂angular ∂μ :=
      disintegration_average p e G mG
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hd.2 e] with x hx
      apply lintegral_congr_ae
      filter_upwards [hd.1] with a ha
      obtain ⟨ht, hangle⟩ := disintegration_turn_fiber e x a hx ha
      rw [hG, hangle, ht]

private lemma disintegration_finite_average (p : PairLaw) (e : Edge)
    (g : X → ℝ≥0∞) (hg : Measurable g)
    (hfin : (∫⁻ x, g x ∂μ) < ∞) :
    ∀ᵐ x ∂μ, (∫⁻ a, g (turn3 e x a) ∂angular) < ∞ := by
  letI := gas_probability 1
  letI : IsProbabilityMeasure angular := disintegration_angular_probability
  have hm : Measurable (fun x : X => ∫⁻ a, g (turn3 e x a) ∂angular) :=
    disintegration_average_measurable
      (F := fun z : X × V => g (turn3 e z.1 z.2))
      (hg.comp (disintegration_turn_measurable e))
  have hf : (∫⁻ x, ∫⁻ a, g (turn3 e x a) ∂angular ∂μ) < ∞ := by
    rw [← disintegration_average p e g hg]
    exact hfin
  exact ae_lt_top hm hf.ne

private lemma disintegration_integrable (p : PairLaw)
    (e : Edge) (u : X → ℝ) (hu : Measurable u)
    (hi : Integrable (fun x => u x ^ 2) μ) :
    ∀ᵐ x ∂μ, Integrable (fun a => u (turn3 e x a) ^ 2) angular := by
  let g : X → ℝ≥0∞ := fun x => ‖u x ^ 2‖ₑ
  have hsq : Measurable (fun x : X => u x ^ 2) := hu.pow_const 2
  have hg : Measurable g := hsq.enorm
  have hfin : (∫⁻ x, g x ∂μ) < ∞ := hi.hasFiniteIntegral
  filter_upwards [disintegration_finite_average p e g hg hfin] with x hx
  have mx : Measurable (fun a : V => (x, a)) :=
    measurable_const.prodMk measurable_id
  have mt : Measurable (fun a : V => turn3 e x a) :=
    (disintegration_turn_measurable e).comp mx
  exact ⟨(hsq.comp mt).aestronglyMeasurable, hx⟩

theorem chord_disintegration (p : PairLaw) (hd : UnitDirections)
    (e : Edge) (u : X → ℝ) (hu : Measurable u) (hi : Integrable (fun x => u x ^ 2) μ)
    (r : ℝ) :
    fullSq e u = (∫⁻ x, freeChord (fun a => u (turn3 e x a)) ∂μ) ∧
    jumpSq e u r = (∫⁻ x, chord (fun a => u (turn3 e x a)) r ∂μ) ∧
    (∀ᵐ x ∂μ, Integrable (fun a => u (turn3 e x a) ^ 2) angular) := by
  refine ⟨?_, ?_, disintegration_integrable p e u hu hi⟩
  · simpa [fullSq, freeChord] using
      disintegration_restricted p hd e u hu Set.univ MeasurableSet.univ
  · exact disintegration_restricted p hd e u hu (Ioc 0 r) measurableSet_Ioc

end KacRelaxation.Soft
