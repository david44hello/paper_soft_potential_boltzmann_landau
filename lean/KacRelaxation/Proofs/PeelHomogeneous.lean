-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelFrame

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

private lemma mul_log_div {x m : ℝ} (hm : m ≠ 0) :
    (x / m) * log (x / m) = (x * log x - log m * x) / m := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [Real.log_div hx hm]
    ring

private lemma H_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {B m : ℝ} (hg : Boxed g B) (hm : m ≠ 0) :
    H μ (fun x => g x / m) = (H μ g - log m * ∫ x, g x ∂μ) / m := by
  simp only [H]
  have hpoint : (fun x => (g x / m) * log (g x / m)) =
      fun x => (g x * log (g x) - log m * g x) / m := by
    ext x
    exact mul_log_div hm
  rw [hpoint, integral_div, integral_sub hg.entropy (hg.integrable.const_mul (log m)),
    integral_const_mul]

lemma raw_div {m : ℝ} (hf : Boxed f B) (hm : m ≠ 0) :
    rawEntropy (πN n) (fun x => f x / m) = rawEntropy (πN n) f / m := by
  let _ := gas_probability n
  rw [rawEntropy, rawEntropy, H_div hf hm, integral_div, mul_log_div hm]
  ring

lemma raw_zero (hf : Boxed f B) (hm : (∫ x, f x ∂πN n) = 0) :
    rawEntropy (πN n) f = 0 := by
  let _ := gas_probability n
  have he := (integral_eq_zero_iff_of_nonneg_ae (hf.part _).nonneg hf.integrable).mp hm
  rw [rawEntropy,hm,zero_mul,sub_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  simp [hx]

def Homogeneous (C : ℝ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {f : Gas n → ℝ} {B : ℝ}, Boxed f B → invariant f →
    rawEntropy (πN n) f ≤ C * Count n * (∫ v, weight 2 v * gap f v ∂πN n)

theorem homogeneous (ht : TripleLaw) (hq : ∀ n, 2 ≤ n → Triples.Projection n)
    (hw : WeightedTriples) : ∃ C, 1 ≤ C ∧ Homogeneous C := by
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨C,hC,?_⟩
  intro n hn f B hf hs
  let _ := gas_probability n
  let m := ∫ x, f x ∂πN n
  have hm : 0 ≤ m := hf.mean.1
  have hN : 0 < Count n := by unfold Count; positivity
  have hc : 0 ≤ C := by linarith
  rcases hm.eq_or_lt with hz|hm
  · rw [raw_zero hf hz.symm]
    exact mul_nonneg (by positivity) (integral_nonneg fun v =>
      mul_nonneg (weight_pos _ _).le (gap_nonneg hf _))
  let g := fun x => f x / m
  have hg : Boxed g (B/m) := ⟨hf.meas.div_const _, fun x =>
    ⟨div_nonneg (hf.bound x).1 hm.le,div_le_div_of_nonneg_right (hf.bound x).2 hm.le⟩⟩
  have hd : Density (πN n) g := by
    refine ⟨hg.meas,(hg.part _).nonneg,?_⟩
    unfold g
    rw [integral_div]
    exact div_self hm.ne'
  have hgs : Symmetric (πN n) g := fun e => ae_of_all _ fun v => by simp [g,hs e v]
  have hmain := hw n hn g hd hgs ⟨_,ae_of_all _ (fun x => (hg.bound x).2)⟩
  have hz : rawEntropy (πN n) g = H (πN n) g := by
    rw [rawEntropy,hd.mass,log_one,mul_zero,sub_zero]
  have he (v : Gas n) : weight 2 v * gap g v = weight 2 v * gap f v / m := by
    rw [mul_div_assoc]
    exact congrArg (weight 2 v * ·) (raw_div (orbit_box hf v) hm.ne')
  rw [h,← hz,← gap_cost ht (hq n hn) hn hg hd (by norm_num)] at hmain
  simp only [he] at hmain
  rw [integral_div,show rawEntropy (πN n) g = rawEntropy (πN n) f / m from
    raw_div hf hm.ne'] at hmain
  apply (div_le_div_iff_of_pos_right hm).mp
  refine ((div_le_iff₀ hN).mp hmain).trans_eq ?_
  ring

end KacRelaxation.Peel
