-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma remote_small_factor (M : ℝ≥0∞) (hM : M ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a * M ≤ ENNReal.ofReal ε := by
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  let a := ε / (M.toReal + 1)
  have ha : 0 < a := div_pos hε (by positivity)
  refine ⟨a, ha, ?_⟩
  calc
    ENNReal.ofReal a * M = ENNReal.ofReal (a * M.toReal) := by
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hM]
    _ ≤ ENNReal.ofReal ε := by
      apply ENNReal.ofReal_le_ofReal
      calc
        a * M.toReal ≤ a * (M.toReal + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ha.le
        _ = ε := div_mul_cancel₀ _ (by positivity)

private lemma remote_weight_eq {γ r : ℝ} (hγ : γ < 0) (hr : 0 < r) :
    weight γ r = ENNReal.ofReal (r ^ γ) := by
  unfold weight
  rw [← neg_neg γ, ENNReal.rpow_neg, Real.rpow_neg hr.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _),
    ENNReal.ofReal_rpow_of_nonneg hr.le (neg_nonneg.mpr hγ.le)]

private lemma remote_weight_le_one {γ r : ℝ} (hγ : γ < 0) (hr : 1 ≤ r) :
    weight γ r ≤ 1 := by
  have hp : r ^ γ ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hr hγ.le
  rw [remote_weight_eq hγ (lt_of_lt_of_le zero_lt_one hr)]
  exact (ENNReal.ofReal_le_ofReal hp).trans_eq ENNReal.ofReal_one

private def remoteKernel (γ R : ℝ) (x : V) : ℝ≥0∞ :=
  (Metric.ball (0 : V) R).indicator (fun _ => (1 : ℝ≥0∞)) x +
  (Metric.ball (0 : V) 1).indicator (fun y => weight γ ‖y‖) x

private lemma remoteKernel_finite {γ : ℝ} (hlocal : localSpeed γ ≠ ∞)
    (R : ℝ) : (∫⁻ x : V, remoteKernel γ R x) ≠ ∞ := by
  have hball : volume (Metric.ball (0 : V) R) ≠ ∞ := by
    exact ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : V) R).measure_lt_top)
  unfold remoteKernel
  rw [lintegral_add_left (measurable_const.indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball,
    lintegral_indicator measurableSet_ball]
  refine ENNReal.add_ne_top.mpr ⟨?_, hlocal⟩
  simpa [lintegral_const] using hball

private lemma remoteKernel_bound {γ R : ℝ} (hγ : γ < 0)
    (x : V) (hx : ‖x‖ < R) :
    weight γ ‖x‖ ≤ remoteKernel γ R x := by
  unfold remoteKernel
  by_cases h : ‖x‖ < 1
  · have hx1 : x ∈ Metric.ball (0 : V) 1 := by
      simpa [Metric.mem_ball] using h
    rw [Set.indicator_of_mem hx1]
    exact le_add_of_nonneg_left bot_le
  · have hxR : x ∈ Metric.ball (0 : V) R := by
      simpa [Metric.mem_ball] using hx
    rw [Set.indicator_of_mem hxR]
    exact (remote_weight_le_one hγ (le_of_not_gt h)).trans
      (le_add_of_nonneg_right bot_le)

private lemma remote_gaussian_limit (C : ℝ) :
    Tendsto (fun r : ℝ => C * exp (-r^2/3)) atTop (𝓝 0) := by
  have harg : Tendsto (fun r : ℝ => -r^2/3) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (1 - 3*b)] with r hr
    nlinarith [sq_nonneg (r - 1/2)]
  simpa only [Function.comp_def, mul_zero] using
    (Real.tendsto_exp_atBot.comp harg).const_mul C

private lemma remote_shift_integral (γ R b : ℝ) (w : V) :
    (∫⁻ v : V, ENNReal.ofReal b * remoteKernel γ R (-w + v)) =
      ENNReal.ofReal b * (∫⁻ v : V, remoteKernel γ R v) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left_eq_self]

theorem remote_speed {γ : ℝ} (hγ : γ < 0) (hlocal : localSpeed γ ≠ ∞)
    {C : ℝ} (hC : 0 < C)
    (hi : Integrable (fun v : V => exp (-‖v‖^2/3))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w : V, L ≤ ‖w‖ →
      (∫⁻ v : V, weight γ ‖w-v‖ * ENNReal.ofReal (C * exp (-‖v‖^2/3))) ≤
        ENNReal.ofReal δ := by
  let G : V → ℝ≥0∞ := fun v => ENNReal.ofReal (C * exp (-‖v‖^2/3))
  have hGm : Measurable G := by
    unfold G
    fun_prop
  have hGfin : (∫⁻ v : V, G v) ≠ ∞ := by
    have hfin : (∫⁻ v : V, (↑‖C * exp (-‖v‖^2/3)‖₊ : ℝ≥0∞)) < ∞ :=
      (hi.const_mul C).2
    refine ne_of_lt (lt_of_le_of_lt ?_ hfin)
    apply lintegral_mono
    intro v
    change ENNReal.ofReal (C * exp (-‖v‖^2/3)) ≤
      (↑‖C * exp (-‖v‖^2/3)‖₊ : ℝ≥0∞)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨a, ha, haG⟩ := remote_small_factor _ hGfin hhalf
  have hpow : Tendsto (fun r : ℝ => r ^ γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hγ)
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hpow.eventually (gt_mem_nhds ha)))
  obtain ⟨b, hb, hbK⟩ :=
    remote_small_factor _ (remoteKernel_finite hlocal R) hhalf
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((remote_gaussian_limit C).eventually (gt_mem_nhds hb))
  refine ⟨max 1 (R + T), le_max_left _ _, ?_⟩
  intro w hw
  have hlarge : R + T ≤ ‖w‖ := (le_max_right _ _).trans hw
  change (∫⁻ v : V, weight γ ‖w-v‖ * G v) ≤ ENNReal.ofReal δ
  calc
    (∫⁻ v : V, weight γ ‖w-v‖ * G v) ≤
        ∫⁻ v : V, ENNReal.ofReal a * G v +
          ENNReal.ofReal b * remoteKernel γ R (-w + v) := by
      refine lintegral_mono ?_
      intro v
      by_cases hv : ‖w - v‖ < R
      · have htri : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
          simpa only [sub_add_cancel] using norm_add_le (w - v) v
        have hvT : T ≤ ‖v‖ := by linarith
        have hg : C * exp (-‖v‖^2/3) < b := hT ‖v‖ hvT
        have hvG : G v ≤ ENNReal.ofReal b :=
          ENNReal.ofReal_le_ofReal hg.le
        have he : ‖-w + v‖ = ‖w - v‖ := by
          rw [add_comm, ← sub_eq_add_neg, norm_sub_rev]
        have hvK : weight γ ‖w - v‖ ≤ remoteKernel γ R (-w + v) := by
          rw [← he]
          exact remoteKernel_bound hγ _ (by rwa [he])
        calc
          weight γ ‖w - v‖ * G v = G v * weight γ ‖w - v‖ := mul_comm _ _
          _ ≤ ENNReal.ofReal b * remoteKernel γ R (-w + v) :=
            mul_le_mul hvG hvK bot_le bot_le
          _ ≤ _ := le_add_of_nonneg_left bot_le
      · have hdist : R ≤ ‖w - v‖ := le_of_not_gt hv
        have hr1 : 1 ≤ ‖w - v‖ := (hR _ hdist).1
        have hrs : ‖w - v‖ ^ γ < a := (hR _ hdist).2
        have hfar : weight γ ‖w - v‖ ≤ ENNReal.ofReal a := by
          rw [remote_weight_eq hγ (lt_of_lt_of_le zero_lt_one hr1)]
          exact ENNReal.ofReal_le_ofReal hrs.le
        exact (mul_le_mul_of_nonneg_right hfar (show 0 ≤ G v from bot_le)).trans
          (le_add_of_nonneg_right bot_le)
    _ = ENNReal.ofReal a * (∫⁻ v : V, G v) +
          ENNReal.ofReal b * (∫⁻ v : V, remoteKernel γ R v) := by
      have ham : Measurable (fun v : V => ENNReal.ofReal a * G v) :=
        measurable_const.mul hGm
      rw [lintegral_add_left ham,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, remote_shift_integral]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
      add_le_add haG hbK
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

end KacRelaxation.Soft
