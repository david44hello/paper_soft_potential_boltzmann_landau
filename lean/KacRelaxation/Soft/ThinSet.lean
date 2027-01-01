-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma rare_tendsto_zero :
    Tendsto rare atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hc : Tendsto Count atTop atTop := hcast.comp hnat
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc)

private lemma thin_ball_tendsto (ν : Measure V) [IsFiniteMeasure ν]
    {A S : Set V} (hA : MeasurableSet A) (hS : MeasurableSet S)
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ᵐ x ∂ν, ∀ᶠ r in l, x ∈ Metric.ball (0 : V) r ↔ x ∈ S) :
    Tendsto (fun r : ℝ => ν.real (A ∩ Metric.ball (0 : V) r)) l
      (𝓝 (ν.real (A ∩ S))) := by
  classical
  let F : Set V → V → ℝ := fun s => s.indicator (fun _ => (1 : ℝ))
  have hint (s : Set V) (hs : MeasurableSet s) :
      (∫ x, F s x ∂ν) = ν.real s := by
    dsimp only [F]
    rw [integral_indicator hs, setIntegral_const]
    simp [Measure.real]
  have hball (r : ℝ) :
      (∫ x, F (A ∩ Metric.ball (0 : V) r) x ∂ν) =
        ν.real (A ∩ Metric.ball (0 : V) r) :=
    hint _ (hA.inter Metric.isOpen_ball.measurableSet)
  simp_rw [← hball, ← hint _ (hA.inter hS)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : V => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun r => ?_
    have hc : Measurable (fun _ : V => (1 : ℝ)) := measurable_const
    exact (hc.indicator (hA.inter Metric.isOpen_ball.measurableSet)).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    simp only [F, Set.indicator_apply]
    split <;> simp
  · filter_upwards [hlim] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with r hr
    simp only [F, Set.indicator_apply, Set.mem_inter_iff, hr]

private lemma thin_ball_continuous (ν : Measure V) [IsFiniteMeasure ν]
    (hac : ν ≪ (volume : Measure V))
    {A : Set V} (hA : MeasurableSet A) :
    Continuous (fun r : ℝ => ν.real (A ∩ Metric.ball (0 : V) r)) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  change Tendsto (fun t : ℝ => ν.real (A ∩ Metric.ball (0 : V) t))
    (𝓝 r) (𝓝 (ν.real (A ∩ Metric.ball (0 : V) r)))
  refine thin_ball_tendsto ν hA Metric.isOpen_ball.measurableSet ?_
  have hnull : ν (Metric.sphere (0 : V) r) = 0 := by
    apply hac
    apply Measure.addHaar_sphere
  have hae : ∀ᵐ x ∂ν, dist x (0 : V) ≠ r := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact hnull
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · filter_upwards [Ioi_mem_nhds hx] with t ht
    exact iff_of_true (Metric.mem_ball.mpr ht) (Metric.mem_ball.mpr hx)
  · filter_upwards [Iio_mem_nhds hx] with t ht
    have ht' : t < dist x (0 : V) := ht
    simp only [Metric.mem_ball]
    exact iff_of_false (not_lt_of_ge ht'.le) (not_lt_of_ge hx.le)

private lemma thin_subset_measure_eq (ν : Measure V) [IsFiniteMeasure ν]
    (hac : ν ≪ (volume : Measure V))
    {A : Set V} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) (hlt : t < ν.real A) :
    ∃ B : Set V, MeasurableSet B ∧ B ⊆ A ∧ ν.real B = t := by
  let g : ℝ → ℝ := fun r => ν.real (A ∩ Metric.ball (0 : V) r)
  have hcont : Continuous g := thin_ball_continuous ν hac hA
  have htop : Tendsto g atTop (𝓝 (ν.real A)) := by
    have h := thin_ball_tendsto ν hA MeasurableSet.univ (l := atTop) (by
      refine Eventually.of_forall fun x => ?_
      filter_upwards [eventually_gt_atTop (dist x (0 : V))] with r hr
      exact iff_of_true (Metric.mem_ball.mpr hr) (Set.mem_univ _))
    simpa only [g, Set.inter_univ] using h
  have hzero : g 0 = 0 := by
    have he : Metric.ball (0 : V) (0 : ℝ) = ∅ := by
      ext x
      simp [Metric.mem_ball, not_lt_of_ge dist_nonneg]
    simp [g, he, Measure.real]
  have hgt : ∀ᶠ r in atTop, t < g r :=
    htop.eventually (Ioi_mem_nhds hlt)
  obtain ⟨r, hr, hgr⟩ := ((eventually_ge_atTop (0 : ℝ)).and hgt).exists
  have hmem : t ∈ Icc (g 0) (g r) := by
    rw [hzero]
    exact ⟨ht, hgr.le⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hr hcont.continuousOn hmem
  exact ⟨A ∩ Metric.ball (0 : V) s, hA.inter Metric.isOpen_ball.measurableSet,
    Set.inter_subset_left, hs⟩

theorem thin_set {μ : ℕ → Measure V} (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hac : ∀ᶠ n in atTop, μ n ≪ (volume : Measure V))
    {A : Set V} (hA : MeasurableSet A)
    {p : ℝ} (hp : 0 < p) (hmass : Tendsto (fun n => (μ n).real A) atTop (𝓝 p)) :
    ∀ᶠ n in atTop, ∃ B : Set V, MeasurableSet B ∧ B ⊆ A ∧ (μ n).real B = rare n := by
  obtain ⟨q, hq, hqp⟩ := exists_between hp
  have hr : ∀ᶠ n in atTop, rare n < q :=
    rare_tendsto_zero.eventually (Iio_mem_nhds hq)
  have hm : ∀ᶠ n in atTop, q < (μ n).real A :=
    hmass.eventually (Ioi_mem_nhds hqp)
  filter_upwards [hac, hr, hm] with n hn hrn hmn
  letI : IsProbabilityMeasure (μ n) := hprob n
  exact thin_subset_measure_eq (μ n) hn hA (Real.exp_pos _).le (hrn.trans hmn)

end KacRelaxation.Soft
