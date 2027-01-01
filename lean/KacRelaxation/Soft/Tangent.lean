-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc
public import KacRelaxation.Soft.PairDirection

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open PairDirection

private lemma post_difference (v w a : V) :
    post v w a - post v w (-a) = ‖v - w‖ • a := by
  unfold post
  rw [smul_neg, ← smul_sub]
  have h : v + w + ‖v - w‖ • a - (v + w + -(‖v - w‖ • a)) =
      (2 : ℝ) • (‖v - w‖ • a) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

private lemma tangent_antipodal (a v : V) :
    tangent (-a) v = tangent a v := by
  simp only [tangent, inner_neg_left, neg_smul, smul_neg, neg_neg]

private def pointEnergy (u : X → ℝ) (i j : Idx 1) (x : X) (r : ℝ) (a : V) :=
  ∑ k : Fin 3,
    (fderiv ℝ u x (pairLinear i j r
      (tangent a (EuclideanSpace.single k 1)))) ^ 2

private lemma grad_energy (u : X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx 1) (x : X) :
    gradSq u i j x =
      pointEnergy u i j x ‖x i - x j‖ (‖x i - x j‖⁻¹ • (x i - x j)) := by
  simp only [gradSq, pointEnergy, pair_fderiv u hu, pair_self]

private lemma grad_measurable (u : X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx 1) :
    Measurable (gradSq u i j) := by
  let d : X → V := fun x => x i - x j
  let a : X → V := fun x => ‖d x‖⁻¹ • d x
  have hd : Continuous d := by
    unfold d
    fun_prop
  have ha : Measurable a :=
    hd.measurable.norm.inv.smul hd.measurable
  have hdu : Continuous (fderiv ℝ u) :=
    hu.continuous_fderiv (by simp)
  have hG : Continuous (fun z : X × V =>
      pointEnergy u i j z.1 ‖d z.1‖ z.2) := by
    simp only [pointEnergy, pairLinear_apply, tangent]
    fun_prop
  have hm : Measurable (fun x : X => (x, a x)) := by
    fun_prop
  have heq : gradSq u i j =
      fun x => pointEnergy u i j x ‖d x‖ (a x) := by
    funext x
    exact grad_energy u hu i j x
  rw [heq]
  exact hG.measurable.comp hm

private lemma sorted_grad (u : X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx 1) (hij : i ≠ j) (x : X) :
    gradSq u (min i j) (max i j) x = gradSq u i j x := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  rw [min_eq_right h, max_eq_left h, grad_energy u hu j i x,
    grad_energy u hu i j x, norm_sub_rev (x j) (x i),
    ← neg_sub (x i) (x j), smul_neg]
  simp only [pointEnergy, tangent_antipodal, pairLinear_apply, pairVel_swap i j hij,
    smul_neg, map_neg, neg_sq]

private lemma grad_after_pair (u : X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx 1) (x : X) (a : V) (hx : x i ≠ x j) (ha : ‖a‖ = 1) :
    gradSq u (min i j) (max i j) (changePair i j x a) =
      ∑ k : Fin 3, (fderiv ℝ (fun b => u (changePair i j x b)) a
        (tangent a (EuclideanSpace.single k 1))) ^ 2 := by
  have hij : i ≠ j := fun h => hx (congrArg x h)
  let y := changePair i j x a
  have hdiff : y i - y j = ‖x i - x j‖ • a := by
    simp only [y, changePair, Function.update_of_ne hij, Function.update_self]
    exact post_difference (x i) (x j) a
  have hn : ‖y i - y j‖ = ‖x i - x j‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      ha, mul_one]
  have hd : ‖y i - y j‖⁻¹ • (y i - y j) = a := by
    rw [hn, hdiff, smul_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)), one_smul]
  change gradSq u (min i j) (max i j) y = _
  rw [sorted_grad u hu i j hij y, grad_energy u hu i j y, hd, hn]
  simp only [pointEnergy, y, pair_fderiv u hu]

private lemma angular_univ_eq_one :
    angular Set.univ = 1 := by
  have hid : Measurable (fun v : V => v) := measurable_id
  have hm : Measurable (fun v : V => ‖v‖⁻¹ • v) :=
    hid.norm.inv.smul hid
  rw [angular, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma exchange_single (p : PairLaw) (e : Edge)
    (G : X → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, ∫⁻ a, G (turn3 e x a) ∂angular ∂μ) = ∫⁻ x, G x ∂μ := by
  have he := p.exchange e (fun x _ => G x) (by
    change Measurable (fun q : X × X => G q.1)
    exact hG.comp measurable_fst)
  simpa only [lintegral_const, angular_univ_eq_one, mul_one] using he.symm

theorem gradient_disintegration (p : PairLaw) (hd : UnitDirections)
    (e : Edge) (u : X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    (∫⁻ x, surfaceD (fun a => u (turn3 e x a)) ∂μ) = cost e u ∧
    (∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun a => u (turn3 e x a))) := by
  constructor
  · let G : X → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (gradSq u (min (e 0) (e 1)) (max (e 0) (e 1)) x)
    have hG : Measurable G :=
      (grad_measurable u hu (min (e 0) (e 1)) (max (e 0) (e 1))).ennreal_ofReal
    refine Eq.trans ?_ (exchange_single p e G hG)
    apply lintegral_congr_ae
    filter_upwards [hd.2 e] with x hx
    unfold surfaceD
    apply lintegral_congr_ae
    filter_upwards [hd.1] with a ha
    exact congrArg ENNReal.ofReal (grad_after_pair u hu (e 0) (e 1) x a hx ha).symm
  · intro x
    exact hu.comp (pair_smooth (e 0) (e 1) x)

end KacRelaxation.Soft
