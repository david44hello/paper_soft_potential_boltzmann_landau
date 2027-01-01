-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SphereGreen

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ : ℝ} {W : Gas n → ℝ}

lemma diff_domain_of_C2 (h : CompactApproximation) (hg : γ ∈ Icc (-2:ℝ) 0)
    (hw : ContDiff ℝ 2 W) : InDiffDomain γ W := by
  let _ := gas_probability n
  have hN : 0 < Count n := by unfold Count; positivity
  let A := Metric.closedBall (0 : Gas n) (√(3*Count n))
  have hA (x : Gas n) (hx : energy x = 3*Count n) : x ∈ A := by
    unfold A
    rw [Metric.mem_closedBall,dist_zero_right,
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [← hx]
    exact Finset.single_le_sum (f:=fun j => ‖x j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  choose f hf he using fun k => h n W hw A (isCompact_closedBall ..) _ (step_range k).1
  have ht : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f,hf,?_,?_⟩
  · have ht' := (ENNReal.continuous_ofReal.tendsto _).comp (ht.pow 2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ENNReal.ofReal_zero,
      Function.comp_def] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => bot_le) (fun k => ?_)
    refine le_trans (b:=∫⁻ _ : Gas n, ENNReal.ofReal (stepSize k ^ 2) ∂πN n) ?_ (by simp)
    apply lintegral_mono_ae
    filter_upwards [gas_shell n] with x hx
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ((he k x (hA x hx.1)).1.trans (le_abs_self _)))
  intro ε hε
  let B := fun r : ℝ => ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ENNReal.ofReal (angularBudget γ r n)
  have hm : Continuous B := by
    have hc : Continuous (fun r => ENNReal.ofReal (angularBudget γ r n)) :=
      ENNReal.continuous_ofReal.comp (by unfold angularBudget; fun_prop)
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => hc
  have h0 : B 0 = 0 := by simp [B,angularBudget]
  have ht' := (hm.tendsto 0).comp ht
  rw [h0] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun k => ?_)
  exact smooth_budget (hw.sub ((hf k).of_le (by simp))) hg (step_range k).1.le
    (fun x hx => (he k x (hA x hx)).2) hε

variable {i j : Idx n} {H : Idx n → Idx n → Gas n → ℝ}

lemma continuous_on_shell {F : Gas n → ℝ} (hf : Continuous F) : Integrable F (πN n) := by
  let _ := gas_probability n
  have hh : Positive (fun _ : Gas n => (1:ℝ)) :=
    ⟨measurable_const,ae_of_all _ fun _ => zero_le_one,integrable_const _⟩
  simpa only [mul_one] using pairing_integrable hf hh

lemma average_refresh (l : RefreshLaw) (h : i ≠ j) {F : Gas n → ℝ} (hf : Continuous F) :
    (∫ x, F x ∂πN n) = ∫ x, ∫ a, F (changePair i j x a) ∂angular ∂πN n := by
  let _ := angle_probability
  let _ := gas_probability n
  have hm := l n i j h
  have hF := hm.integrable_comp_of_integrable (continuous_on_shell hf)
  have he := integral_map (μ:=(πN n).prod angular) hm.measurable.aemeasurable
    hf.measurable.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ hF)

lemma radial_test (γ : ℝ) (k : ℕ) (i j : Idx n) :
    Continuous (fun x : Gas n => radialKernel γ k ‖x i-x j‖) := by
  have hp := (step_range k).1
  exact Continuous.rpow_const (by fun_prop : Continuous
    (fun x : Gas n => ‖x i-x j‖^2 + stepSize k)) (fun x => Or.inl (by positivity))

lemma weak_pair_action (l : RefreshLaw) (hd : Separate n) (hw : WeakTest W H)
    (γ : ℝ) (k : ℕ) (h : i ≠ j) {f : Gas n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x, radialKernel γ k ‖x i-x j‖ * H i j x * f x ∂πN n) =
      -(∫ x, radialKernel γ k ‖x i-x j‖ *
        (∫ a, pairingSphere (W ∘ changePair i j x) (f ∘ changePair i j x) a ∂angular) ∂πN n) := by
  have hc := ((radial_test γ k i j).mul (hw.2.1 i j)).mul hf.continuous
  refine (average_refresh l h hc).trans ?_
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [hd i j h] with x hx
  rw [hw.2.2 i j h x hx f (hf.of_le (by simp)),mul_neg,neg_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [angular_unit] with a ha
  simp only [Pi.mul_apply,(refreshed x h a ha).1,mul_assoc]

theorem generator_test (l : RefreshLaw) (hd : Separate n) (ha : CompactApproximation)
    (hg : γ ∈ Icc (-2:ℝ) 0) (hw : WeakTest W H) : TestedGenerator γ W H := by
  refine ⟨hw.1,hw.2.1,diff_domain_of_C2 ha hg hw.1,?_⟩
  intro k f hf
  let q := fun i j (x : Gas n) => radialKernel γ k ‖x i-x j‖ * H i j x * f x
  have hi (i j) : Integrable (q i j) (πN n) := continuous_on_shell
    (((radial_test γ k i j).mul (hw.2.1 i j)).mul hf.continuous)
  have he (x : Gas n) : diffAction γ H k x * f x =
      4/(Count n-1) * ∑ i, ∑ j ∈ Finset.Ioi i, q i j x := by
    simp only [diffAction,q,radialKernel,mul_assoc,Finset.sum_mul]
  simp only [he]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j),neg_mul,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact weak_pair_action l hd hw γ k (Finset.mem_Ioi.mp hj).ne hf

end KacRelaxation.Soft
