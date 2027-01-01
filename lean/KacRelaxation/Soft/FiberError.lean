-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma tendsto_zero_of_finite_sum (a : ℕ → ℝ≥0∞)
    (ha : (∑' k, a k) < ∞) :
    Tendsto a atTop (𝓝 0) := by
  have hs : Summable (fun k => (a k).toReal) :=
    ENNReal.summable_toReal ha.ne
  have hf (k : ℕ) : a k ≠ ∞ := by
    have hle : a k ≤ ∑' i, a i := ENNReal.le_tsum k
    exact (lt_of_le_of_lt hle ha).ne
  have heq : (fun k => ENNReal.ofReal (a k).toReal) = a :=
    funext fun k => ENNReal.ofReal_toReal (hf k)
  have ht : Tendsto (fun k => ENNReal.ofReal (a k).toReal) atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hs.tendsto_atTop_zero
  rw [heq, ENNReal.ofReal_zero] at ht
  exact ht

private lemma geometric_sum_finite :
    (∑' k : ℕ, (1/2 : ℝ≥0∞)^k) < ∞ := by
  have hh : (1/2 : ℝ≥0∞) < 1 :=
    ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  rw [ENNReal.tsum_geometric]
  apply lt_top_iff_ne_top.mpr
  rw [Ne, ENNReal.inv_eq_top]
  exact (tsub_pos_of_lt hh).ne'

variable {n : ℕ}
theorem section_convergence {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Gas n → X → Gas n)
    (law : MeasurePreserving (Function.uncurry T) ((πN n).prod μ) (πN n))
    (u : Gas n → ℝ) (hu : Measurable u)
    (v : ℕ → Gas n → ℝ) (hv : ∀ k, Measurable (v k))
    (he : ∀ k, squareError u (v k) ≤ (1/2 : ℝ≥0∞)^k) :
    ∀ᵐ x ∂πN n, Tendsto (fun k => ∫⁻ y, ENNReal.ofReal ((u (T x y) - v k (T x y))^2) ∂μ) atTop (𝓝 0) := by
  let f (k : ℕ) (z : Gas n) := ENNReal.ofReal ((u z - v k z)^2)
  have hf (k : ℕ) : Measurable (f k) := by
    unfold f
    fun_prop
  let g (k : ℕ) (x : Gas n) := ∫⁻ y, f k (T x y) ∂μ
  have hg (k : ℕ) : Measurable (g k) := by
    have hm : Measurable (Function.uncurry (fun x y => f k (T x y))) :=
      (hf k).comp law.measurable
    unfold g
    exact hm.lintegral_prod_right
  have hbound (k : ℕ) :
      (∫⁻ x, g k x ∂πN n) ≤ (1/2 : ℝ≥0∞)^k := by
    calc
      (∫⁻ x, g k x ∂πN n) =
          ∫⁻ p, f k (Function.uncurry T p) ∂(πN n).prod μ :=
        (lintegral_prod (μ := πN n) (ν := μ)
          (f k ∘ Function.uncurry T)
          ((hf k).comp law.measurable).aemeasurable).symm
      _ = ∫⁻ z, f k z ∂Measure.map (Function.uncurry T)
            ((πN n).prod μ) :=
        (lintegral_map (hf k) law.measurable).symm
      _ ≤ (1/2 : ℝ≥0∞)^k := by
        rw [law.map_eq]
        exact he k
  have hsum : (∫⁻ x, ∑' k, g k x ∂πN n) < ∞ := by
    rw [lintegral_tsum (fun k => (hg k).aemeasurable)]
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) geometric_sum_finite
  have hmeas : Measurable (fun x => ∑' k, g k x) := by
    have hfin (s : Finset ℕ) : Measurable (fun x => ∑ k ∈ s, g k x) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hg i).add ih
    simp only [ENNReal.tsum_eq_iSup_sum]
    first
    | exact Measurable.iSup hfin
    | exact measurable_iSup hfin
  have hae : ∀ᵐ x ∂πN n, (∑' k, g k x) < ∞ :=
    ae_lt_top hmeas hsum.ne
  filter_upwards [hae] with x hx
  exact tendsto_zero_of_finite_sum (fun k => g k x) hx

end KacRelaxation.Soft
