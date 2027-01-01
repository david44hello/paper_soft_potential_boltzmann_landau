-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Boxed
public import KacRelaxation.Proofs.EntropyDual

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f s z : Ω → ℝ} {B M C : ℝ}

theorem Boxed.product (hf : Boxed f B) (hs : Boxed s M) : Boxed (fun x => f x * s x) (B*M) :=
  ⟨hf.meas.mul hs.meas, fun x => ⟨mul_nonneg (hf.bound x).1 (hs.bound x).1,
    mul_le_mul (hf.bound x).2 (hs.bound x).2 (hs.bound x).1
      ((hf.bound x).1.trans (hf.bound x).2)⟩⟩

theorem test_bound (hf : Boxed f B) (hs : Boxed s M) (hz : Boxed z C)
    (hexp : ∀ x, exp (s x) ≤ 1 + z x) (hi : (∫ x, z x ∂μ) ≤ 1) :
    (∫ x, s x * f x ∂μ) ≤ H μ f - (∫ x, f x ∂μ) * log (∫ x, f x ∂μ) + (∫ x, f x ∂μ) := by
  let m := ∫ x, f x ∂μ
  have h0 : 0 ≤ m := hf.mean.1
  rcases h0.eq_or_lt with he|hm
  · have he' : (∫ x, f x ∂μ) = 0 := he.symm
    have hz' : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hf.part μ).nonneg hf.integrable).mp he'
    have ha : (∫ x, s x * f x ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with x hx
      simp [hx]
    have hb : H μ f = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with x hx
      simp [hx]
    rw [ha, hb, he']
    simp
  have hp (x : Ω) : s x * f x ≤ f x * log (f x) - f x * log m - f x + m * (1 + z x) := by
    have h := Tightening.eta_tangent (hf.bound x).1 (s x + log m)
    rw [Real.exp_add, Real.exp_log hm, Tightening.eta] at h
    linarith only [h, mul_le_mul_of_nonneg_right (hexp x) hm.le]
  have ih : Integrable (fun x => (1:ℝ) + z x) μ := (integrable_const _).add hz.integrable
  have il : Integrable (fun x => f x * log m) μ := hf.integrable.mul_const _
  have idiff : Integrable (fun x => f x * log (f x) - f x * log m) μ := hf.entropy.sub il
  have ir : Integrable (fun x => f x * log (f x) - f x * log m - f x) μ :=
    idiff.sub hf.integrable
  have hh := integral_mono (hs.product hf).integrable (ir.add (ih.const_mul m)) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add ir (ih.const_mul m), integral_sub idiff hf.integrable,
    integral_sub hf.entropy il, integral_mul_const, integral_const_mul,
    integral_add (integrable_const _) hz.integrable] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  change _ ≤ H μ f - m * log m - m + m * (1 + (∫ x, z x ∂μ)) at hh
  change _ ≤ H μ f - m * log m + m
  linarith only [hh, mul_le_mul_of_nonneg_left hi hm.le]

end KacRelaxation.Sphere
