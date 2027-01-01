-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma arc_angular_probability : IsProbabilityMeasure angular := by
  have hm : Measurable (fun v : V => ‖v‖⁻¹ • v) := by
    fun_prop
  constructor
  unfold angular
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma arc_turn_measurable (e : Edge) :
    Measurable (fun p : X × V => turn3 e p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro k
  by_cases hj : k = e 1
  · subst k
    simp only [turn3, changePair, Function.update_self, post]
    fun_prop
  by_cases hi : k = e 0
  · subst k
    simp only [turn3, changePair, Function.update_of_ne hj,
      Function.update_self, post]
    fun_prop
  · simp only [turn3, changePair, Function.update_of_ne hj,
      Function.update_of_ne hi]
    fun_prop

private lemma arc_three_squares (a b c d : ℝ) :
    ENNReal.ofReal ((a - b)^2) ≤
      3 * (ENNReal.ofReal ((a - c)^2) +
        (ENNReal.ofReal ((b - d)^2) + ENNReal.ofReal ((c - d)^2))) := by
  have h : (a - b)^2 ≤
      3 * ((a - c)^2 + ((b - d)^2 + (c - d)^2)) := by
    nlinarith only [sq_nonneg ((a - c) + (b - d)),
      sq_nonneg ((a - c) - (c - d)),
      sq_nonneg ((b - d) + (c - d))]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  norm_num

private lemma arc_integral_sum {α : Type*} [MeasurableSpace α]
    (m : Measure α) (a b c : α → ℝ≥0∞)
    (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, 3 * (a x + (b x + c x)) ∂m) =
      3 * ((∫⁻ x, a x ∂m) + ((∫⁻ x, b x ∂m) + (∫⁻ x, c x ∂m))) := by
  have h3 : (3 : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [lintegral_const_mul' _ _ h3, lintegral_add_left ha, lintegral_add_left hb]

private lemma arc_restrict_le (s : Set V) (f : V → ℝ≥0∞) :
    (∫⁻ ω in s, f ω ∂angular) ≤ ∫⁻ ω, f ω ∂angular := by
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private lemma arc_section_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (R : α → β → ℝ≥0∞) (hR : Measurable (Function.uncurry R)) (x : α) :
    Measurable (R x) := by
  have hm : Measurable (fun ω : β => (x, ω)) := by fun_prop
  change Measurable ((Function.uncurry R) ∘ (fun ω : β => (x, ω)))
  exact hR.comp hm

private lemma arc_integral_cap (s : Set V) (a : ℝ≥0∞)
    (b c f : V → ℝ≥0∞) (hb : Measurable b)
    (hf : ∀ ω, f ω ≤ 3 * (a + (b ω + c ω))) :
    (∫⁻ ω in s, f ω ∂angular) ≤
      3 * (a + ((∫⁻ ω, b ω ∂angular) + (∫⁻ ω in s, c ω ∂angular))) := by
  letI : IsProbabilityMeasure angular := arc_angular_probability
  have hfirst : (∫⁻ _ω in s, a ∂angular) ≤ a := by
    calc
      _ ≤ ∫⁻ _ω, a ∂angular := arc_restrict_le s (fun _ => a)
      _ = a := by simp
  have hsecond : (∫⁻ ω in s, b ω ∂angular) ≤ ∫⁻ ω, b ω ∂angular :=
    arc_restrict_le s b
  calc
    _ ≤ ∫⁻ ω in s, 3 * (a + (b ω + c ω)) ∂angular :=
      lintegral_mono hf
    _ = 3 * ((∫⁻ _ω in s, a ∂angular) +
        ((∫⁻ ω in s, b ω ∂angular) + (∫⁻ ω in s, c ω ∂angular))) :=
      arc_integral_sum (angular.restrict s) (fun _ => a) b c measurable_const hb
    _ ≤ 3 * (a + ((∫⁻ ω, b ω ∂angular) + (∫⁻ ω in s, c ω ∂angular))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hfirst (add_le_add hsecond le_rfl)) (by positivity)

private lemma arc_exchange_error (pairs : PairLaw) (e : Edge)
    (E : X → ℝ≥0∞) (hE : Measurable E) :
    (∫⁻ x, ∫⁻ ω, E (turn3 e x ω) ∂angular ∂μ) = ∫⁻ x, E x ∂μ := by
  letI : IsProbabilityMeasure angular := arc_angular_probability
  have hm : Measurable (Function.uncurry (fun (x _ : X) => E x)) := by
    change Measurable (fun p : X × X => E p.1)
    exact hE.comp measurable_fst
  calc
    _ = (∫⁻ x, ∫⁻ _ω, E x ∂angular ∂μ) :=
      (pairs.exchange e (fun x _ => E x) hm).symm
    _ = ∫⁻ x, E x ∂μ := by
      simp only [lintegral_const, measure_univ, mul_one]

private lemma arc_finish (a b c : ℝ≥0∞) (h : b = a) :
    3 * (a + (b + c)) = 6 * a + 3 * c := by
  rw [h]
  ring

set_option maxHeartbeats 1600000 in
theorem approx_jump (pairs : PairLaw) (e : Edge) (r : ℝ)
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v) :
    jumpSq e u r ≤ 6 * squareError u v + 3 * jumpSq e v r := by
  letI : IsProbabilityMeasure angular := arc_angular_probability
  let E : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((u x - v x)^2)
  have hE : Measurable E := by
    unfold E
    fun_prop
  let R : X → V → ℝ≥0∞ := fun x ω => E (turn3 e x ω)
  have hR : Measurable (Function.uncurry R) := by
    exact hE.comp (arc_turn_measurable e)
  let T : X → ℝ≥0∞ := fun x => ∫⁻ ω, R x ω ∂angular
  have hT : Measurable T := by
    change Measurable (fun x : X => ∫⁻ ω, R x ω ∂angular)
    first
    | exact hR.lintegral_prod_right'
    | exact hR.lintegral_prod_right
  have hT_int : (∫⁻ x, T x ∂μ) = squareError u v :=
    arc_exchange_error pairs e E hE
  let J : X → ℝ≥0∞ := fun x =>
    ∫⁻ ω in cap e x r, ENNReal.ofReal ((v x - v (turn3 e x ω))^2) ∂angular
  have hpoint (x : X) :
      (∫⁻ ω in cap e x r,
        ENNReal.ofReal ((u x - u (turn3 e x ω))^2) ∂angular) ≤
        3 * (E x + (T x + J x)) := by
    let D : V → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal ((v x - v (turn3 e x ω))^2)
    let F : V → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal ((u x - u (turn3 e x ω))^2)
    have hRx : Measurable (R x) := arc_section_measurable R hR x
    have hF (ω : V) : F ω ≤ 3 * (E x + (R x ω + D ω)) :=
      arc_three_squares (u x) (u (turn3 e x ω)) (v x) (v (turn3 e x ω))
    exact arc_integral_cap (cap e x r) (E x) (R x) D F hRx hF
  calc
    jumpSq e u r ≤ ∫⁻ x, 3 * (E x + (T x + J x)) ∂μ := by
      unfold jumpSq
      exact lintegral_mono hpoint
    _ = 3 * ((∫⁻ x, E x ∂μ) +
        ((∫⁻ x, T x ∂μ) + (∫⁻ x, J x ∂μ))) :=
      arc_integral_sum μ E T J hE hT
    _ = 6 * squareError u v + 3 * jumpSq e v r :=
      arc_finish (squareError u v) (∫⁻ x, T x ∂μ) (jumpSq e v r) hT_int

end KacRelaxation.Soft
