-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.ProjectionLaw
public import KacRelaxation.Soft.TagExchange

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {b : Profile} {γ : ℝ} {i j : Idx n}

lemma speed_finite (h : GaussianIntegrals) (d : DifferenceProjection) (hn : 2 ≤ n)
    (hg : γ ∈ Ioo (-3:ℝ) 0) (hij : i ≠ j) :
    (∫⁻ x, weight γ ‖x i - x j‖ ∂πN n) ≠ ∞ := by
  let _ := gas_probability n
  obtain ⟨c,hc,hm⟩ := d n hn i j hij
  let z : Gas n → V := fun x => x i - x j
  have hz : Measurable z := (measurable_pi_apply i).sub (measurable_pi_apply j)
  let f := (Metric.ball (0:V) 1).indicator (fun v => weight γ ‖v‖)
  have hf : Measurable f := (measurable_id.norm.ennreal_ofReal.pow_const _).indicator
    measurableSet_ball
  have hfi : (∫⁻ x, f (z x) ∂πN n) ≠ ∞ := by
    rw [← lintegral_map hf hz]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono' hm (le_refl f))
    rw [lintegral_smul_measure,smul_eq_mul,show (∫⁻ v : V, f v) = localSpeed γ from
      lintegral_indicator measurableSet_ball _]
    exact ENNReal.mul_ne_top hc (h.localPower _ hg.1)
  have hi : (∫⁻ x, 1 + f (z x) ∂πN n) ≠ ∞ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hfi⟩
  refine ne_top_of_le_ne_top hi (lintegral_mono fun x => ?_)
  change weight γ ‖z x‖ ≤ 1 + f (z x)
  by_cases hx : z x ∈ Metric.ball (0:V) 1
  · unfold f
    rw [indicator_of_mem hx]
    exact le_add_self
  have hr : 1 ≤ ‖z x‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx
  have hp : ‖z x‖ ^ γ ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hr hg.2.le
  rw [weight,ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hr)]
  exact (ENNReal.ofReal_le_ofReal hp).trans (by simp)

lemma intensity_meas (i j : Idx n) (γ : ℝ) (hb : Measurable b) :
    Measurable (Function.uncurry (intensity b γ i j)) := by
  have hz : Measurable (fun p : Gas n × V => p.1 i - p.1 j) := by fun_prop
  have hcos : Measurable (fun p : Gas n × V => cosine (p.1 i - p.1 j) p.2) := by
    unfold cosine
    fun_prop
  exact (hz.norm.ennreal_ofReal.pow_const γ).mul (hb.comp hcos)

lemma finite_intensity (h : GaussianIntegrals) (d : DifferenceProjection)
    (ex : PairExchange) (hn : 2 ≤ n) (hg : γ ∈ Ioo (-3:ℝ) 0)
    (hb : cutoff b) (hij : i ≠ j) :
    (∫⁻ x, ∫⁻ u, intensity b γ i j x u ∂angular ∂πN n) ≠ ∞ := by
  have he := ex n (by omega) b hb γ i j hij (fun _ => 1) measurable_const
  simp only [mul_one] at he
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (speed_finite h d hn hg hij)) ?_
  rw [← he]
  refine lintegral_mono fun x => lintegral_mono fun u => ?_
  dsimp only
  rw [mul_add,mul_one]
  exact self_le_add_right _ _

theorem cutoff_failure (h : GaussianIntegrals) (pf : ProjectionFormula)
    (d : DifferenceProjection) (l : RefreshLaw) (ft : FiniteJumpTheory) :
    FailureGoal := by
  have ex : PairExchange := pair_exchange l (fun _ _ _ h => no_ties h)
  intro γ hg
  refine ⟨16,by norm_num,?_⟩
  intro R hR k₀ hk a ε ha he
  have hd : 0 < R^γ := Real.rpow_pos_of_pos (by linarith) _
  filter_upwards [cutoff_datum h pf hg hd hk ha he,rare_test he.1,
    eventually_ge_atTop 2] with n hn hr hn'
  obtain ⟨B,hb,hs,hi⟩ := hn
  refine ⟨tilt n B,hi,fun b hcut => ?_⟩
  have hN : 2 ≤ Count n := by unfold Count; exact_mod_cast (show 2 ≤ n+2 by omega)
  obtain ⟨S,hS,hsp⟩ := ft n (.jump b) γ (1/(Count n-1)) (one_div_pos.mpr (by linarith))
    changePair (intensity b γ) (fun i j hij => l n i j hij.ne)
    (fun i j _ => intensity_meas i j γ hcut.1)
    (fun _ _ hh => finite_intensity h d ex hn' hg hcut hh.ne) (fun _ => rfl)
  exact cutoff_curve he hr ex (by omega) hb hcut hs hd.le hS hsp

end KacRelaxation.Soft
