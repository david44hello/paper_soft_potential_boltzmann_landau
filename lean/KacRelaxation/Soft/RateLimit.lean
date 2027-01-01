-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.LowerJump
public import KacRelaxation.Soft.LowerDiff

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {γ : ℝ} {f : Gas n → ℝ} {F : ℕ → Gas n → ℝ}

theorem smoothed_limit (hf : Density (πN n) f) (hi : FiniteH (πN n) f)
    (hF : ∀ k, Positive (F k))
    (ha : ∀ᵐ x ∂πN n, (∀ k, F k x ≤ f x) ∧ Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => smoothed (stepSize k) (F k)) atTop (𝓝 (H (πN n) f)) := by
  let _ := gas_probability n
  have hc : Continuous eta := (continuous_mul_log.sub continuous_id).add continuous_const
  have he : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← (eta_map hf hi).2]
  refine tendsto_integral_of_dominated_convergence (fun x => 2 * (|f x * log (f x)| +
    f x * log 2) + 4)
    (fun k => (hc.measurable.comp ((hF k).1.add measurable_const)).aestronglyMeasurable)
    (((hi.abs.add ((density_integrable hf).mul_const _)).const_mul _).add (integrable_const _))
    ?_ ?_
  · intro k
    filter_upwards [ha,hf.nonneg,(hF k).2.1] with x hx hp hv
    have hh := add_nonneg hv (step_range k).1.le
    rw [Real.norm_of_nonneg (eta_nonneg hh)]
    exact eta_up hp hh (add_le_add (hx.1 k) (step_range k).2)
  filter_upwards [ha] with x hx
  have h := hx.2.add he
  rw [add_zero] at h
  exact (hc.tendsto _).comp h

def ProfileMeasurable : Model → Prop
  | .jump b => Measurable b
  | .landau => True

lemma compare_smooth (l : RefreshLaw) (hm : ProfileMeasurable m) (γ : ℝ)
    {ε : ℝ} (he : 0 < ε) {u : ℝ → Gas n → ℝ} {g : ℝ → ℝ≥0∞}
    (hc : SmoothedForm (form m γ) u ε g) {t : ℝ} (ht : 0 < t) (hu : Positive (u t)) :
    ENNReal.ofReal (Count n) * production m γ (liftFloor ε (u t)) ≤ g t := by
  obtain ⟨hf,h1,h2⟩ := hc.2.1 t ht
  cases m with
  | landau =>
    have hn : 1 < Count n := by unfold Count; exact_mod_cast (show 1 < n+2 by omega)
    have hn' : 0 < Count n := by linarith
    have hm' : 0 < Count n - 1 := by linarith
    have heq : ENNReal.ofReal (Count n) * ENNReal.ofReal (2/(Count n*(Count n - 1))) * 8 =
        4 * ENNReal.ofReal (4/(Count n-1)) := by
      rw [show (8:ℝ≥0∞) = ENNReal.ofReal (8:ℝ) by norm_num,
        show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,
        ← ENNReal.ofReal_mul hn'.le,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      field_simp
      <;> ring
    apply le_trans _ h2
    rw [production,raw,← mul_assoc,← mul_assoc,heq,mul_assoc]
    exact le_rfl
  | jump b =>
    have hx := jump_polarization l γ hm hu he
    have heq := hx.trans h1.symm
    have hd : form (.jump b) γ (minus ε (u t)) ≠ ∞ :=
      ne_top_of_le_ne_top hf ((le_self_add).trans_eq h1)
    have ha := ENNReal.add_right_inj hd |>.mp heq
    exact le_of_eq <| (ENNReal.mul_right_inj (by norm_num : (4:ℝ≥0∞) ≠ 0)
      (by norm_num)).mp ha

lemma pass_dissipation (l : RefreshLaw) (hm : ProfileMeasurable m)
    {U : ℝ → Gas n → ℝ} (hU : ∀ t, 0 ≤ t → Density (πN n) (U t) ∧ FiniteH (πN n) (U t))
    {X : ℕ → ℝ → Gas n → ℝ} (hx : ∀ k t, 0 ≤ t → Positive (X k t))
    (ha : ∀ t, 0 ≤ t → ∀ᵐ x ∂πN n,
      (∀ k, X k t x ≤ U t x) ∧ Tendsto (fun k => X k t x) atTop (𝓝 (U t x)))
    {g : ℕ → ℝ → ℝ≥0∞} (hc : ∀ k, SmoothedForm (form m γ) (X k) (stepSize k) (g k)) :
    Dissipates (entropy U) (fun t => production m γ (U t)) := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hl (t) (ht : 0 ≤ t) : Tendsto (fun k => ENNReal.ofReal
      (smoothed (stepSize k) (X k t))) atTop (𝓝 (ENNReal.ofReal (H (πN n) (U t)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (smoothed_limit (hU t ht).1
      (hU t ht).2 (fun k => hx k t ht) (ha t ht))
  intro s t hs hst
  let I := Icc s t
  have hmain : ENNReal.ofReal (Count n) * (∫⁻ r in I, production m γ (U r)) ≤
      liminf (fun k => ∫⁻ r in I, g k r) atTop := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_liminf_le (fun k => (hc k).1))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Icc),
      ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff])] with r hr h0
    have hr' := hs.trans hr.1
    have hp : 0 < r := lt_of_le_of_ne hr' h0.symm
    have hd : production m γ (U r) ≤ liminf (fun k =>
        production m γ (liftFloor (stepSize k) (X k r))) atTop := by
      have ho := positive_of_density (hU r hr').1
      clear hc
      cases m with
      | landau => exact lower_diff γ ho (fun k => hx k r hr') (ha r hr')
      | jump b =>
        exact lower_jump l γ hm ho (fun k => hx k r hr')
          ((ha r hr').mono fun _ h => h.2)
    exact (mul_le_mul_of_nonneg_left hd bot_le).trans
      (mul_liminf_le _ _ _ fun k => compare_smooth l hm γ (step_range k).1 (hc k)
        hp (hx k r hr'))
  have he : ENNReal.ofReal (H (πN n) (U t)) +
      ENNReal.ofReal (Count n) * (∫⁻ r in I, production m γ (U r)) ≤
        ENNReal.ofReal (H (πN n) (U s)) := by
    have ht := hl t (hs.trans hst)
    rw [← ht.liminf_eq,← (hl s hs).liminf_eq]
    apply (add_le_add le_rfl hmain).trans
    apply (ENNReal.le_liminf_add _ _).trans
    exact liminf_le_liminf (Eventually.of_forall fun k => (hc k).2.2 s t hs hst)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top).mp
  simp only [mul_add,entropy,h,← ENNReal.ofReal_mul hn.le,mul_div_cancel₀ _ hn.ne']
  exact he

end KacRelaxation.Soft
