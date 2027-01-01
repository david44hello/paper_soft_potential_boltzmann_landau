-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Laplace
public import KacRelaxation.Soft.Modes
public import KacRelaxation.Soft.Tangent
public import KacRelaxation.Soft.Disintegrate
public import KacRelaxation.Soft.CapAlgebra
public import KacRelaxation.Soft.ArcCompare
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma fiber_meas (e : Edge) (x : X) : Measurable (turn3 e x) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = e 1
  · subst i
    simp only [turn3, changePair, Function.update_self, post]
    fun_prop
  by_cases h : i = e 0
  · subst i
    simp only [turn3, changePair, Function.update_of_ne hi, Function.update_self, post]
    fun_prop
  simp only [turn3, changePair, Function.update_of_ne hi, Function.update_of_ne h]
  exact measurable_const

theorem spectral_cap (p : PairLaw) (hd : UnitDirections) (hs : SphereModes)
    (hm : LegendreMarkov) (e : Edge) (u : X → ℝ) (hu : Measurable u)
    (hi : Integrable (fun x => u x ^ 2) μ) {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    ENNReal.ofReal ((1 - cos r)^2/16) * fullSq e u ≤ jumpSq e u r ∧
    (ContDiff ℝ (⊤ : ℕ∞) u →
        jumpSq e u r ≤ ENNReal.ofReal (r^4) * cost e u) := by
  have hb := fun k r hr h => mode_bounds hm (fun _ _ ht => leg_upper ht) leg_continuous
    k (r:=r) hr h
  obtain ⟨hf,hj,hi'⟩ := chord_disintegration p hd e u hu hi r
  rw [hf,hj]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hi'] with x hx
    exact (chord_bounds hs hb _ (hu.comp (fiber_meas e x)) hx hr h).1
  · intro hc
    obtain ⟨he,ha⟩ := gradient_disintegration p hd e u hc
    rw [← he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hi'] with x hx
    exact (chord_bounds hs hb _ (hu.comp (fiber_meas e x)) hx hr h).2 (ha x)

theorem spectral_smooth (p : PairLaw) (hd : UnitDirections) (hs : SphereModes)
    (hm : LegendreMarkov) : SmoothCap := by
  let _ := gas_probability 1
  intro e r hr h u hu
  have hi : Integrable (fun x => u x ^ 2) μ := by
    have ht : ∀ᵐ x ∂μ, x ∈ Shell.shellSet 1 := gas_shell 1
    have hc := (hu.continuous.pow 2).continuousOn.integrableOn_compact (μ:=μ)
      (Shell.compact_shell 1)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ht] at hc
  exact ((spectral_cap p hd hs hm e u hu.continuous.measurable hi hr h).2 hu).trans
    (mul_le_mul_right (single_cost_le e u) _)

theorem spectral_gap (p : PairLaw) (hd : UnitDirections) (hs : SphereModes)
    (hm : LegendreMarkov) (hg : UniformGap) : MaxwellGap := by
  intro r hr hu
  let N : ℝ := Fintype.card Edge
  let J : ℝ := (1 - cos r)^2/16
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hp : 0 < 1 - cos r := by nlinarith [cap_lower hr hu]
  have hj : 0 < J := by unfold J; positivity
  refine ⟨1/4 * N / J,by positivity,?_⟩
  intro u hm' hi B hb hall
  have he : ENNReal.ofReal J * ∑ e, fullSq e u ≤ ENNReal.ofReal (N*B) := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
      (spectral_cap p hd hs hm e u hm' hi hr hu).1.trans (hall e))).trans
    simp [N, ENNReal.ofReal_mul,nsmul_eq_mul]
  have h := mul_le_mul_right (hg u hm' hi) (ENNReal.ofReal J)
  rw [mul_left_comm] at h
  have h' := h.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul hj.le, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)] at h'
  have h'' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
  rw [div_mul_eq_mul_div,le_div_iff₀ hj]
  linarith only [h'']

end KacRelaxation.Soft
