-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SliceJacobian

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

variable {E H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

def offsets (K : Set E) (T : Set H) (L : H →L[ℝ] E) : Set E :=
  (fun p : E × H => p.1 - L p.2) '' (K ×ˢ T)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem compact_offsets {K : Set E} {T : Set H} (hK : IsCompact K) (hT : IsCompact T)
    (L : H →L[ℝ] E) : IsCompact (offsets K T L) :=
  (hK.prod hT).image (by fun_prop)

/-- Average over parallel translates. The shifts can even have a kernel.
Both line estimates and full-dimensional changes of variables use this. -/
theorem translated_volume (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ν : Measure H) [Measure.IsAddHaarMeasure ν]
    {K : Set E} {T : Set H} (hK : IsCompact K) (hT : IsCompact T)
    (L : H →L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ K)
    {bnd : ℝ≥0∞} (h : ∀ a ∈ offsets K T L, ν ((fun t => a + L t) ⁻¹' S ∩ T) ≤ bnd) :
    μ S * ν T ≤ bnd * μ (offsets K T L) := by
  let W := offsets K T L
  have hw : MeasurableSet W := (compact_offsets hK hT L).measurableSet
  let U := (fun p : E × H => p.1 + L p.2) ⁻¹' S
  have hu : MeasurableSet U := (show Continuous (fun p : E × H => p.1 + L p.2) by
    fun_prop).measurable hS
  have hp (t : H) (ht : t ∈ T) : μ.restrict W ((fun a => (a,t)) ⁻¹' U) = μ S := by
    change μ.restrict W ((fun a => a + L t) ⁻¹' S) = μ S
    rw [Measure.restrict_apply ((by fun_prop : Measurable (fun a => a + L t)) hS),
      inter_eq_left.mpr _, measure_preimage_add_right]
    intro a ha
    exact ⟨(a + L t,t),⟨hs ha,ht⟩,add_sub_cancel_right _ _⟩
  calc
    μ S * ν T = ((μ.restrict W).prod (ν.restrict T)) U := by
      rw [Measure.prod_apply_symm hu, ← setLIntegral_const]
      exact setLIntegral_congr_fun hT.measurableSet (fun t ht => (hp t ht).symm)
    _ ≤ bnd * μ W := by
      rw [Measure.prod_apply hu, ← setLIntegral_const]
      apply setLIntegral_mono' hw
      intro a ha
      rw [Measure.restrict_apply (measurable_prodMk_left hu)]
      exact h a ha

theorem translation_constant (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ν : Measure H) [Measure.IsAddHaarMeasure ν]
    {K : Set E} {T : Set H} (hK : IsCompact K) (hT : IsCompact T)
    (ht : 0 < ν T) (L : H →L[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set E, MeasurableSet S → S ⊆ K → ∀ u : ℝ≥0∞,
      (∀ a ∈ offsets K T L, ν ((fun t => a + L t) ⁻¹' S ∩ T) ≤ u) →
      μ S ≤ ENNReal.ofReal C * u := by
  let q := μ (offsets K T L) * (ν T)⁻¹
  have hq : q ≠ ∞ := ENNReal.mul_ne_top (compact_offsets hK hT L).measure_lt_top.ne
    (ENNReal.inv_ne_top.mpr ht.ne')
  refine ⟨q.toReal + 1, by positivity, ?_⟩
  intro S hS hs u hu
  have h := translated_volume μ ν hK hT L hS hs hu
  have ht' : ν T ≠ ∞ := hT.measure_lt_top.ne
  calc
    μ S = μ S * ν T * (ν T)⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel ht.ne' ht', mul_one]
    _ ≤ u * μ (offsets K T L) * (ν T)⁻¹ := mul_le_mul_left h _
    _ = q * u := by unfold q; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_left
      exact (ENNReal.ofReal_toReal hq).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end Shell

end KacRelaxation
