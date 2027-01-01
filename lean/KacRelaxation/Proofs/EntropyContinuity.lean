-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma compact_continuous_estimate {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : IsCompact s) {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s,
      |g x - g y| ≤ ε + C * dist x y := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  let C := (|A| + |A|) / δ
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hbound (z : E) (hz : z ∈ s) : |g z| ≤ |A| := by
    rw [← Real.norm_eq_abs]
    exact (hA z hz).trans (le_abs_self A)
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist x y) δ with hd | hd
  · have hxy : dist (g x) (g y) < ε := by
      apply hu <;> assumption
    rw [Real.dist_eq] at hxy
    exact hxy.le.trans (le_add_of_nonneg_right (mul_nonneg hC dist_nonneg))
  · calc
      |g x - g y| ≤ |g x| + |g y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (g x) (g y)
      _ ≤ |A| + |A| := add_le_add (hbound x hx) (hbound y hy)
      _ = C * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_left hd hC
      _ ≤ ε + C * dist x y := le_add_of_nonneg_left hε.le

theorem entropy_continuity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {F : ℝ → Ω → ℝ}
    {B : ℝ} (hB : 0 < B) (hf : Measurable f) (hm : ∀ t, 0 < t → Measurable (F t))
    (hbf : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) B)
    (hb : ∀ t, 0 < t → ∀ᵐ x ∂μ, F t x ∈ Icc (0 : ℝ) B)
    (hl : Tendsto (fun t => ∫ x, |F t x - f x| ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0))
    {w : Ω → ℝ} (hw : Measurable w) (hc : ∃ M : ℝ, ∀ᵐ x ∂μ, |w x| ≤ M) :
    Tendsto (fun t => ∫ x, w x * (F t x * log (F t x)) ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, w x * (f x * log (f x)) ∂μ)) := by
  obtain ⟨M, hM⟩ := hc
  have hwB : ∀ᵐ x ∂μ, w x ∈ Icc (-M) M := by
    filter_upwards [hM] with x hx
    exact abs_le.mp hx
  let s : Set (ℝ × ℝ) := (Icc (-M) M) ×ˢ (Icc (0 : ℝ) B)
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℝ := fun p => p.1 * (p.2 * log p.2)
  have hg : Continuous g :=
    continuous_fst.mul (Real.continuous_mul_log.comp continuous_snd)
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  have hint (u : Ω → ℝ) (hu : Measurable u)
      (huB : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) B) :
      Integrable (fun x => g (w x, u x)) μ := by
    refine (integrable_const (μ := μ) A).mono' ?_ ?_
    · exact (hg.measurable.comp (hw.prodMk hu)).aestronglyMeasurable
    · filter_upwards [hwB, huB] with x hx hy
      exact hA (w x, u x) ⟨hx, hy⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨C, hC, hest⟩ := compact_continuous_estimate hs hg (half_pos hε)
  have htend :
      Tendsto (fun t => ε / 2 + C * (∫ x, |F t x - f x| ∂μ))
        (𝓝[>] (0 : ℝ)) (𝓝 (ε / 2 + C * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hl)
  have he : ε / 2 + C * 0 < ε := by linarith
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Iio_mem_nhds he)]
    with t ht hsmall
  have ht' : 0 < t := ht
  change ε / 2 + C * (∫ x, |F t x - f x| ∂μ) < ε at hsmall
  have hD : Integrable (fun x => |F t x - f x|) μ := by
    refine (integrable_const (μ := μ) B).mono' ?_ ?_
    · have hmeas : Measurable (fun x => |F t x - f x|) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hm t ht').sub hf).norm
      exact hmeas.aestronglyMeasurable
    · filter_upwards [hb t ht', hbf] with x hx hy
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hmajor : Integrable (fun x => ε / 2 + C * |F t x - f x|) μ :=
    (integrable_const (μ := μ) (ε / 2)).add (hD.const_mul C)
  have hcost : (∫ x, ε / 2 + C * |F t x - f x| ∂μ) < ε := by
    rw [integral_add (integrable_const (μ := μ) (ε / 2)) (hD.const_mul C),
      integral_const_mul, integral_const]
    simpa [Measure.real] using hsmall
  rw [Real.dist_eq]
  change |(∫ x, g (w x, F t x) ∂μ) - (∫ x, g (w x, f x) ∂μ)| < ε
  rw [← integral_sub (hint (F t) (hm t ht') (hb t ht')) (hint f hf hbf),
    ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hmajor ?_) hcost
  filter_upwards [hwB, hb t ht', hbf] with x hwx htx hfx
  rw [Real.norm_eq_abs]
  have hd : dist (w x, F t x) (w x, f x) = |F t x - f x| := by
    rw [Prod.dist_eq]
    change max (dist (w x) (w x)) (dist (F t x) (f x)) = _
    rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  have hxy := hest (w x, F t x) ⟨hwx, htx⟩ (w x, f x) ⟨hwx, hfx⟩
  rw [hd] at hxy
  exact hxy

end KacRelaxation
