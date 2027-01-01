-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Slice

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem slice_preserve (e : Equiv.Perm (Idx n)) (hme : Measurable (Function.uncurry (slice e)))
    (law : ∀ f : Gas n → ℝ, Measurable f → Integrable f (πN n) →
       (∫ v, ∫ y, f (slice e v y) ∂πN 1 ∂πN n) = ∫ x, f x ∂πN n) :
    MeasurePreserving (Function.uncurry (slice e)) ((πN n).prod (πN 1)) (πN n) := by
  letI := gas_probability n
  letI := gas_probability 1
  refine ⟨hme, ?_⟩
  ext s hs
  rw [Measure.map_apply hme hs]
  let T := Function.uncurry (slice e)
  let f : Gas n → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hi : Integrable f (πN n) := (integrable_const (1 : ℝ)).indicator hs
  have hp : MeasurableSet (T ⁻¹' s) := hme hs
  have hpre : (fun z => f (T z)) =
      (T ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : T z ∈ s <;> simp [f, Set.indicator, Set.mem_preimage, hz]
  have hprod : Integrable (fun z => f (T z)) ((πN n).prod (πN 1)) := by
    rw [hpre]
    exact (integrable_const (1 : ℝ)).indicator hp
  have heq : (∫ z, f (T z) ∂(πN n).prod (πN 1)) = ∫ x, f x ∂πN n := by
    rw [integral_prod _ hprod]
    exact law f hf hi
  rw [hpre] at heq
  simp only [f, integral_indicator hp, integral_indicator hs, setIntegral_const,
    smul_eq_mul, mul_one] at heq
  change (((πN n).prod (πN 1)) (T ⁻¹' s)).toReal = ((πN n) s).toReal at heq
  have h := congrArg ENNReal.ofReal heq
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

private lemma threeSum_one (w : Idx 1 → Idx 1 → ℝ≥0∞) :
    threeSum (n := 1) w = w 0 1 + w 0 2 + w 1 2 := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  change (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, w i j) = _
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Finset.sum_insert h12, Finset.sum_singleton, Finset.sum_empty,
    add_zero, add_assoc]

theorem draw_total (hn : 2 ≤ n) (e : Equiv.Perm (Idx n))
    (law : MeasurePreserving (Function.uncurry (slice e)) ((πN n).prod (πN 1)) (πN n))
    (w : Idx n → Idx n → Gas n → ℝ≥0∞) (hm : ∀ i j, Measurable (w i j)) :
    Measurable (draw hn e w) ∧
    (∫⁻ v, draw hn e w v ∂πN n) =
      (∫⁻ x, w (index hn e 0) (index hn e 1) x ∂πN n) +
      (∫⁻ x, w (index hn e 0) (index hn e 2) x ∂πN n) +
      (∫⁻ x, w (index hn e 1) (index hn e 2) x ∂πN n) := by
  letI := gas_probability n
  letI := gas_probability 1
  let g : Idx 1 → Idx 1 → Gas n → ℝ≥0∞ := fun i j v =>
    ∫⁻ y, w (index hn e i) (index hn e j) (slice e v y) ∂πN 1
  have hm' (i j : Idx 1) : Measurable (fun z : Gas n × Gas 1 =>
      w (index hn e i) (index hn e j) (Function.uncurry (slice e) z)) :=
    (hm (index hn e i) (index hn e j)).comp law.measurable
  have hg (i j : Idx 1) : Measurable (g i j) := by
    first
    | exact (hm' i j).lintegral_prod_right'
    | exact (hm' i j).lintegral_prod_right
  have hval (i j : Idx 1) :
      (∫⁻ v, g i j v ∂πN n) =
        ∫⁻ x, w (index hn e i) (index hn e j) x ∂πN n := by
    calc
      _ = ∫⁻ z, w (index hn e i) (index hn e j)
          (Function.uncurry (slice e) z) ∂(πN n).prod (πN 1) :=
        (lintegral_prod _ (hm' i j).aemeasurable).symm
      _ = ∫⁻ x, w (index hn e i) (index hn e j) x
          ∂Measure.map (Function.uncurry (slice e)) ((πN n).prod (πN 1)) :=
        (lintegral_map (hm (index hn e i) (index hn e j)) law.measurable).symm
      _ = _ := by rw [law.map_eq]
  have hd : draw hn e w = fun v => g 0 1 v + g 0 2 v + g 1 2 v := by
    funext v
    exact threeSum_one (fun i j => g i j v)
  have hsum : Measurable (fun v => g 0 1 v + g 0 2 v) :=
    (hg 0 1).add (hg 0 2)
  rw [hd]
  refine ⟨hsum.add (hg 1 2), ?_⟩
  change (∫⁻ v, g 0 1 v + g 0 2 v + g 1 2 v ∂πN n) = _
  rw [lintegral_add_left hsum, lintegral_add_left (hg 0 1),
    hval 0 1, hval 0 2, hval 1 2]

end KacRelaxation.Soft
