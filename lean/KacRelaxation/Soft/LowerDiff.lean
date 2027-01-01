-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Polarize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f u : Gas n → ℝ} {F : ℕ → Gas n → ℝ}

lemma close_trans {u v w : Gas n → ℝ} (hm : Measurable u) (hv : Measurable v)
    {δ : ℝ} (hp : 0 < δ)
    (h : squareError u v < ENNReal.ofReal (δ/5))
    (h' : squareError v w < ENNReal.ofReal (δ/5)) :
    squareError u w < ENNReal.ofReal δ := by
  have h1 : squareError u w ≤
      2 * (squareError u v + squareError v w) := by
    unfold squareError
    rw [← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal ((u x-v x)^2)) from
        ((hm.sub hv).pow_const 2).ennreal_ofReal),
      ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (u x + w x - 2*v x)]
  refine lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h.le h'.le) bot_le)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_lt_ofReal_iff hp]
  linarith

lemma closed_lower (γ ε : ℝ) (hu : Measurable u) (hF : ∀ k, Measurable (F k))
    (h : Tendsto (fun k => squareError u (F k)) atTop (𝓝 0)) :
    closedForm γ 1 ε u ≤ liminf (fun k => closedForm γ 1 ε (F k)) atTop := by
  unfold closedForm
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  have hp : 0 < δ/5 := by positivity
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp))] with k hk
  refine le_iSup_of_le (δ/5) (le_iSup_of_le hp ?_)
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun he => ?_
  exact iInf_le_of_le w (iInf_le_of_le hw
    (iInf_le_of_le (close_trans hu (hF k) hδ hk he) le_rfl))

lemma root_converges (hf : Positive f) (hF : ∀ k, Positive (F k))
    (ha : ∀ᵐ x ∂πN n, (∀ k, F k x ≤ f x) ∧ Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => squareError (fun x => √(f x)) (fun x => √(liftFloor (stepSize k) (F k) x)))
      atTop (𝓝 0) := by
  let _ := gas_probability n
  let b := fun x => 4*(f x+1)
  have hi : Integrable b (πN n) := (hf.2.2.add (integrable_const 1)).const_mul 4
  have hm : 0 ≤ᵐ[πN n] b := hf.2.1.mono fun _ h => mul_nonneg (by norm_num) (add_nonneg h zero_le_one)
  have he : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← lintegral_zero (μ:=πN n)]
  refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (b x))
    (fun k => ((hf.1.sqrt.sub ((hF k).1.add measurable_const).sqrt).pow_const 2).ennreal_ofReal)
    ?_ ?_ ?_
  · intro k
    filter_upwards [hf.2.1,ha,(hF k).2.1] with x hx ha' hx'
    apply ENNReal.ofReal_le_ofReal
    have hz : 0 ≤ liftFloor (stepSize k) (F k) x := add_nonneg hx' (step_range _).1.le
    have hl : liftFloor (stepSize k) (F k) x ≤ f x + 1 := add_le_add (ha'.1 k) (step_range _).2
    unfold b
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hz,
      mul_nonneg (Real.sqrt_nonneg (f x)) (Real.sqrt_nonneg (liftFloor (stepSize k) (F k) x))]
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ha] with x hx
  have hu' := (hx.2.add he).sqrt
  rw [add_zero] at hu'
  simpa only [liftFloor,Function.comp_def,sub_self,zero_pow (by norm_num : 2 ≠ 0),ENNReal.ofReal_zero]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x:=√(f x))).sub hu').pow 2)

theorem lower_diff (γ : ℝ) (hf : Positive f) (hF : ∀ k, Positive (F k))
    (ha : ∀ᵐ x ∂πN n, (∀ k, F k x ≤ f x) ∧ Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    production .landau γ f ≤ liminf
      (fun k => production .landau γ (liftFloor (stepSize k) (F k))) atTop := by
  have hle {c z : ℝ≥0∞} {v : ℕ → ℝ≥0∞} (hu : z ≤ liminf v atTop) :
      c * z ≤ liminf (fun k => c * v k) atTop :=
    (mul_le_mul_of_nonneg_left hu bot_le).trans (mul_liminf_le _ _ _ fun _ => le_rfl)
  simp only [production,raw]
  apply hle
  apply hle
  refine iSup_le fun ε => iSup_le fun he => ?_
  apply (closed_lower γ ε hf.1.sqrt
    (fun k => ((hF k).1.add measurable_const).sqrt) (root_converges hf hF ha)).trans
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    le_iSup_of_le ε (le_iSup_of_le he le_rfl))

end KacRelaxation.Soft
