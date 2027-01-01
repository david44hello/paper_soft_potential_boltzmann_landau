-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem entropy_fatou (s : Set (Gas n)) (hs : MeasurableSet s)
    (F : Gas n → ℝ) (hd : Density (πN n) F)
    (g : ℕ → Gas n → ℝ) (b : ℕ → ℝ) (B : ℝ)
    (ht : ∀ᵐ x ∂πN n, Tendsto (fun k => g k x) atTop (𝓝 (F x)))
    (hb : Tendsto b atTop (𝓝 B))
    (hg : ∀ᶠ k in atTop, Density (πN n) (g k) ∧ FiniteH (πN n) (g k) ∧
      (∫ x in s, g k x * log (g k x) ∂πN n) ≤ b k) :
    IntegrableOn (fun x => F x * log (F x)) s (πN n) ∧
      (∫ x in s, F x * log (F x) ∂πN n) ≤ B := by
  let _ := gas_probability n
  let ν := (πN n).restrict s
  let φ := fun t : ℝ => t * log t + 1
  let m := ∫ _ : Gas n, (1:ℝ) ∂ν
  have hp {t : ℝ} (h : 0 ≤ t) : 0 ≤ φ t := by
    have h' := InformationTheory.klFun_nonneg h
    unfold φ
    unfold InformationTheory.klFun at h'
    linarith
  have hc : Continuous φ := continuous_mul_log.add continuous_const
  have hf : 0 ≤ᵐ[ν] fun x => φ (F x) := (ae_restrict_of_ae hd.nonneg).mono
    fun _ hx => hp hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  let u := fun k => g (k + N)
  have hu (k : ℕ) := hN (k + N) (by omega)
  let a := fun k x => ENNReal.ofReal (φ (u k x))
  have ha : ∀ k, Measurable (a k) :=
    fun k => (hc.measurable.comp (hu k).1.meas).ennreal_ofReal
  have he (k : ℕ) : 0 ≤ b (k+N) + m ∧
      (∫⁻ x, a k x ∂ν) ≤ ENNReal.ofReal (b (k+N) + m) := by
    have hi : Integrable (fun x => u k x * log (u k x)) ν :=
      (hu k).2.1.integrableOn
    have hv : 0 ≤ᵐ[ν] (fun x => φ (u k x)) :=
      (ae_restrict_of_ae (hu k).1.nonneg).mono fun _ hx => hp hx
    have hr : (∫ x, φ (u k x) ∂ν) ≤ b (k+N) + m := by
      unfold φ
      rw [integral_add hi (integrable_const _)]
      exact add_le_add (hu k).2.2 le_rfl
    refine ⟨(integral_nonneg_of_ae hv).trans hr,?_⟩
    apply le_trans _ (ENNReal.ofReal_le_ofReal hr)
    exact (ofReal_integral_eq_lintegral_ofReal (hi.add (integrable_const _)) hv).ge
  have hb' := ((tendsto_add_atTop_iff_nat N).mpr hb).add (tendsto_const_nhds (x:=m))
  have hn : 0 ≤ B + m := ge_of_tendsto hb' (Eventually.of_forall fun k => (he k).1)
  have hle : (∫⁻ x, ENNReal.ofReal (φ (F x)) ∂ν) ≤ ENNReal.ofReal (B + m) := by
    refine le_trans ?_ ((lintegral_liminf_le (u:=atTop) (μ:=ν) ha).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae ht] with x hx
      have hl := (ENNReal.continuous_ofReal.comp hc).continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat N).mpr hx)
      exact hl.liminf_eq.ge
    · have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb'
      rw [← hl.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun k => (he k).2)
  have hI : Integrable (fun x => φ (F x)) ν :=
    ⟨(hc.measurable.comp hd.meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi : Integrable (fun x => F x * log (F x)) ν := by
    exact (hI.sub (integrable_const (1:ℝ))).congr
      (ae_of_all _ fun x => add_sub_cancel_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hf] at hle
  have hh := (ENNReal.ofReal_le_ofReal_iff hn).mp hle
  unfold φ at hh
  rw [integral_add hi (integrable_const _)] at hh
  exact ⟨hi,le_of_add_le_add_right hh⟩

end KacRelaxation.Soft
