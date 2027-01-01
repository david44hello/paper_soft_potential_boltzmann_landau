-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

private lemma high_meas (L : ℝ) : Measurable (high L) := by
  have hm : Measurable (fun v : V => ‖v‖ ^ 2) := by
    fun_prop
  have hs : MeasurableSet {v : V | L < ‖v‖ ^ 2} :=
    measurableSet_lt measurable_const hm
  unfold high
  exact Measurable.ite hs hm measurable_const

private lemma high_nonneg (L : ℝ) (v : V) : 0 ≤ high L v := by
  unfold high
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma shell_sq_le (x : Gas n) (hx : energy x = 3 * Count n)
    (i : Idx n) : ‖x i‖ ^ 2 ≤ 3 * Count n := by
  rw [← hx]
  unfold energy
  exact Finset.single_le_sum (f := fun j : Idx n => ‖x j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private lemma integrable_weight (hf : Density (πN n) F)
    {w : V → ℝ} (hm : Measurable w) {C : ℝ}
    (hC : ∀ v : V, ‖v‖ ^ 2 ≤ 3 * Count n → ‖w v‖ ≤ C)
    (i : Idx n) :
    Integrable (fun x : Gas n => w (x i) * F x) (πN n) := by
  have hproj : Measurable (fun x : Gas n => x i) := measurable_pi_apply i
  refine ((density_integrable hf).norm.const_mul C).mono' ?_ ?_
  · exact ((hm.comp hproj).mul hf.meas).aestronglyMeasurable
  · filter_upwards [gas_shell n] with x hx
    change ‖w (x i) * F x‖ ≤ C * ‖F x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hC (x i) (shell_sq_le x hx.1 i)) (norm_nonneg _)

private lemma integrable_high (hf : Density (πN n) F) (L : ℝ)
    (i : Idx n) :
    Integrable (fun x : Gas n => high L (x i) * F x) (πN n) := by
  refine integrable_weight hf (high_meas L) (C := 3 * Count n) ?_ i
  intro v hv
  unfold high
  split
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hv
  · rw [norm_zero]
    exact (sq_nonneg _).trans hv

private lemma integrable_continuous_weight (hf : Density (πN n) F)
    (w : V → ℝ) (hw : Continuous w) (i : Idx n) :
    Integrable (fun x : Gas n => w (x i) * F x) (πN n) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : V) (√(3 * Count n))).exists_bound_of_continuousOn
      hw.continuousOn
  refine integrable_weight hf hw.measurable (C := C) ?_ i
  intro v hv
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hv

theorem avg_high (hf : Density (πN n) F) (w : V → ℝ) (hw : Continuous w)
    {B L : ℝ} (h : ∀ v, high L v ≤ B * w v) :
    avg F (high L) ≤ B * avg F w := by
  have iw := integrable_continuous_weight hf w hw 0
  unfold avg
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_high hf L 0) (iw.const_mul B) ?_
  filter_upwards [hf.nonneg] with x hx
  change high L (x 0) * F x ≤ B * (w (x 0) * F x)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h (x 0)) hx

private lemma bad_meas (L : ℝ) (n : ℕ) : MeasurableSet (bad L n) := by
  have hm (s : Finset (Idx n)) :
      Measurable (fun x : Gas n => ∑ i ∈ s, high L (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hp : Measurable (fun x : Gas n => x i) := measurable_pi_apply i
      exact ((high_meas L).comp hp).add ih
  have hp : Measurable (psi (n := n) (high L)) := by
    unfold psi
    exact (hm Finset.univ).div measurable_const
  unfold bad
  exact measurableSet_lt measurable_const hp

private lemma integral_high_eq (hf : Good F) (L : ℝ) (i : Idx n) :
    (∫ x, high L (x i) * F x ∂πN n) = avg F (high L) := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  let τ : Gas n → Gas n := fun x => x ∘ e
  let g : Gas n → ℝ := fun x => high L (x 0) * F x
  have he : e 0 = i := Equiv.swap_apply_left 0 i
  have hτ : MeasurePreserving τ (πN n) (πN n) := gas_permute e
  have hg : AEStronglyMeasurable g ((πN n).map τ) := by
    rw [hτ.map_eq]
    exact (integrable_high hf.1 L 0).aestronglyMeasurable
  calc
    (∫ x, high L (x i) * F x ∂πN n) =
        ∫ x, g (τ x) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hf.2 e] with x hx
      change high L (x i) * F x = high L (x (e 0)) * F (x ∘ e)
      rw [hx, he]
    _ = ∫ x, g x ∂((πN n).map τ) :=
      (integral_map hτ.measurable.aemeasurable hg).symm
    _ = ∫ x, g x ∂πN n := by rw [hτ.map_eq]
    _ = avg F (high L) := rfl

private lemma high_sum_integral (hf : Good F) (L : ℝ) (s : Finset (Idx n)) :
    Integrable (fun x : Gas n => ∑ i ∈ s, high L (x i) * F x) (πN n) ∧
    (∫ x, ∑ i ∈ s, high L (x i) * F x ∂πN n) =
      ∑ _i ∈ s, avg F (high L) := by
  induction s using Finset.induction_on with
  | empty =>
    letI := gas_probability n
    simp only [Finset.sum_empty]
    refine ⟨integrable_const (0 : ℝ), ?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi' := integrable_high hf.1 L i
    refine ⟨hi'.add ih.1, ?_⟩
    rw [integral_add hi' ih.1, integral_high_eq hf L i, ih.2]

private lemma bad_high_sum {L : ℝ} (hl : 48 ≤ L) {x : Gas n}
    (hx : x ∈ bad L n) :
    Count n ≤ ∑ i, high (L/3) (x i) := by
  have hn : 0 < Count n := by
    unfold Count
    positivity
  change 3 / 2 < (∑ i, high L (x i)) / Count n at hx
  have h₁ := (lt_div_iff₀ hn).mp hx
  have h₂ : Count n ≤ ∑ i, high L (x i) := by
    linarith only [hn, h₁]
  refine h₂.trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hh : L < ‖x i‖ ^ 2
  · have ht : L / 3 < ‖x i‖ ^ 2 := by
      linarith only [hl, hh]
    simp only [high, if_pos hh, if_pos ht]
    exact le_rfl
  · calc
      high L (x i) = 0 := by simp [high, hh]
      _ ≤ high (L/3) (x i) := high_nonneg _ _

private lemma cap_pointwise {K L : ℝ} (hk : 0 ≤ K) (hl : 48 ≤ L)
    (x : Gas n) (hF : 0 ≤ F x) (hc : F x ≤ exp (K * Count n)) :
    (bad L n).indicator (fun v => F v * log (F v)) x ≤
      K * (∑ i, high (L/3) (x i) * F x) := by
  by_cases hx : x ∈ bad L n
  · rw [Set.indicator_of_mem hx]
    by_cases hz : F x = 0
    · simp [hz]
    have hp : 0 < F x := lt_of_le_of_ne hF (Ne.symm hz)
    have hlog := Real.log_le_log hp hc
    rw [Real.log_exp] at hlog
    calc
      F x * log (F x) ≤ F x * (K * Count n) :=
        mul_le_mul_of_nonneg_left hlog hF
      _ = K * (Count n * F x) := by ring
      _ ≤ K * ((∑ i, high (L/3) (x i)) * F x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (bad_high_sum hl hx) hF) hk
      _ = K * (∑ i, high (L/3) (x i) * F x) := by
        rw [Finset.sum_mul]
  · simp only [Set.indicator, if_neg hx]
    exact mul_nonneg hk
      (Finset.sum_nonneg fun i _ => mul_nonneg (high_nonneg _ _) hF)

theorem outside_cap (hf : Good F) (hi : FiniteH (πN n) F)
    {K L : ℝ} (hk : 0 ≤ K) (hc : Capped (πN n) F K) (hl : 48 ≤ L) :
    outsideH L F ≤ K * avg F (high (L/3)) := by
  have hn : 0 < Count n := by
    unfold Count
    positivity
  have hb := bad_meas L n
  obtain ⟨isum, hsum⟩ := high_sum_integral hf (L/3) Finset.univ
  have hcard : (Finset.univ : Finset (Idx n)).card = n + 2 := by
    rw [Finset.card_univ]
    exact Fintype.card_fin _
  unfold FiniteH at hi
  unfold Capped at hc
  unfold outsideH
  apply (div_le_iff₀ hn).2
  rw [← integral_indicator hb]
  calc
    _ ≤ ∫ x, K * (∑ i, high (L/3) (x i) * F x) ∂πN n := by
      refine integral_mono_ae (hi.indicator hb) (isum.const_mul K) ?_
      filter_upwards [hf.1.nonneg, hc] with x hF hcap
      exact cap_pointwise hk hl x hF hcap
    _ = K * avg F (high (L/3)) * Count n := by
      rw [integral_const_mul, hsum, Finset.sum_const, hcard, nsmul_eq_mul]
      unfold Count
      ring

end KacRelaxation.Soft
