-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem physical_meas : Measurable (fun p : Frame × Gas n => physical p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable (fun p : Frame × Gas n => p.1.1) := measurable_fst.fst
  have h2 : Measurable (fun p : Frame × Gas n => p.1.2) := measurable_fst.snd
  have h0 : Measurable (fun p : Frame × Gas n => p.2) := measurable_snd
  have h3 : Measurable (fun p : Frame × Gas n => p.2 i) := measurable_pi_iff.1 h0 i
  have h4 : Measurable (fun p : Frame × Gas n => p.1.1 + p.1.2 • p.2 i) :=
    h1.add (h2.smul h3)
  exact h4
theorem two_meas {f : V → ℝ} (hf : Measurable f) {q : V → V → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (i j : Idx n) :
    Measurable (two f q i j) := by
  have hev : ∀ k : Idx n, Measurable (fun v : Gas n => v k) := fun k => measurable_pi_apply k
  have h1 : Measurable (fun v : Gas n => ∏ k ∈ (Finset.univ.erase i).erase j, f (v k)) :=
    Finset.measurable_prod _ fun k _ => hf.comp (hev k)
  have hpair : Measurable (fun v : Gas n => (v i, v j)) := (hev i).prodMk (hev j)
  have h2 := hq.comp hpair
  have h3 := h1.ennreal_ofReal.mul h2
  exact h3
theorem sample_meas {f : V → ℝ} (hf : Measurable f) :
    Measurable (sample (n:=n) f) := by
  have hev : ∀ k : Idx n, Measurable (fun v : Gas n => v k) := fun k => measurable_pi_apply k
  have h1 : Measurable (fun v : Gas n => ∏ k, f (v k)) :=
    Finset.measurable_prod _ fun k _ => hf.comp (hev k)
  exact h1

private theorem pm_sample_nonneg {f : V → ℝ} {v : Gas n} (h : ∀ i, 0 ≤ f (v i)) :
    0 ≤ sample f v := by
  unfold sample
  exact Finset.prod_nonneg fun i _ => h i

private theorem pm_component_nonneg {f : V → ℝ} (hf : Density volume f) :
    ∀ᵐ v : Gas n, ∀ i, 0 ≤ f (v i) := by
  refine ae_all_iff.2 fun i => ?_
  exact Measure.pi_eval_preimage_null (α:=fun _ : Idx n => V)
    (fun _ => (volume : Measure V)) (i:=i) (s:={z | ¬0 ≤ f z}) hf.nonneg

private theorem pm_sample_integrable {ρ : Measure Frame} (hp : PolarVolume n ρ)
    {f : V → ℝ} (hf : Density volume f) :
    Integrable (sample (n:=n) f) volume := by
  have h1 : 0 ≤ᵐ[(volume : Measure (Gas n))] sample (n:=n) f := by
    filter_upwards [pm_component_nonneg (n:=n) hf] with v hv
    exact pm_sample_nonneg hv
  refine ⟨(sample_meas hf.meas).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h1).2 ?_⟩
  rw [hp.product f hf]
  exact ENNReal.one_lt_top

private theorem pm_good {f : V → ℝ} (hf : Measurable f) {y : Frame}
    (hy : ∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (physical y x i)) (hM : 0 < sectionM n f y) :
    Good (sectionD (n:=n) f y) := by
  have hmk : Measurable (fun x : Gas n => (y, x)) := measurable_prodMk_left
  have hph := (physical_meas (n:=n)).comp hmk
  have hS := (sample_meas (n:=n) hf).comp hph
  have hD := hS.const_mul (sectionM n f y)⁻¹
  have hdens : Density (πN n) (sectionD (n:=n) f y) := by
    refine ⟨hD, ?_, ?_⟩
    · filter_upwards [hy] with x hx
      have h : 0 ≤ (sectionM n f y)⁻¹ * sample f (physical y x) :=
        mul_nonneg (inv_nonneg.2 hM.le) (pm_sample_nonneg hx)
      exact h
    · have h1 : ∫ x, (sectionM n f y)⁻¹ * sectionF f y x ∂πN n
          = (sectionM n f y)⁻¹ * ∫ x, sectionF f y x ∂πN n :=
        MeasureTheory.integral_const_mul _ _
      have h2 : (sectionM n f y)⁻¹ * sectionM n f y = 1 := inv_mul_cancel₀ hM.ne'
      exact h1.trans h2
  have hsymm : Symmetric (πN n) (sectionD (n:=n) f y) := by
    intro e
    refine Filter.Eventually.of_forall fun v => ?_
    have h : sample f (physical y (v ∘ e)) = sample f (physical y v) :=
      Equiv.prod_comp e (fun i => f (physical y v i))
    exact congrArg (fun t : ℝ => (sectionM n f y)⁻¹ * t) h
  exact ⟨hdens, hsymm⟩

theorem section_good {ρ : Measure Frame} [SigmaFinite ρ] (hp : PolarVolume n ρ)
    {f : V → ℝ} (hf : Density volume f) :
    ∀ᵐ y ∂ρ, (∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (physical y x i)) ∧
      Integrable (sectionF (n:=n) f y) (πN n) ∧
      (0 < sectionM n f y → Good (sectionD (n:=n) f y)) := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have h2 : ∀ᵐ p ∂(ρ.prod (πN n)), ∀ i, 0 ≤ f (physical p.1 p.2 i) := by
    have h := hp.coords.quasiMeasurePreserving.ae (pm_component_nonneg (n:=n) hf)
    exact h
  have h3 : ∀ᵐ y ∂ρ, ∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (physical y x i) := by
    have h := Measure.ae_ae_of_ae_prod h2
    exact h
  have h4 : ∀ᵐ y ∂ρ, Integrable (sectionF (n:=n) f y) (πN n) := by
    have h := (hp.coords.integrable_comp_of_integrable
      (pm_sample_integrable hp hf)).prod_right_ae
    exact h
  filter_upwards [h3, h4] with y hy hi
  exact ⟨hy, hi, fun hM => pm_good hf.meas hy hM⟩

end KacRelaxation.Soft
