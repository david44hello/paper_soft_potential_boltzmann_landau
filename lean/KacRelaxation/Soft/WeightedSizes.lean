-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

private lemma count_positive (n : ℕ) : 0 < Count n := by
  unfold Count
  positivity

private lemma shell_mem_ball {x : Gas n} (hx : energy x = 3 * Count n)
    (i : Idx n) :
    x i ∈ Metric.closedBall (0 : V) (√(3 * Count n)) := by
  have hle : ‖x i‖ ^ 2 ≤ energy x := by
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Metric.mem_closedBall, dist_zero_right, ← hx]
  calc
    ‖x i‖ = √(‖x i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(energy x) := Real.sqrt_le_sqrt hle

private lemma psi_bounds {x : Gas n} {w : V → ℝ} {B : ℝ}
    (hw : ∀ i, w (x i) ∈ Icc (1 : ℝ) B) :
    psi w x ∈ Icc (1 : ℝ) B := by
  have hc (a : ℝ) : (∑ _i : Idx n, a) = a * Count n := by
    simp [Idx, Count, nsmul_eq_mul, mul_comm]
  unfold psi
  constructor
  · apply (le_div_iff₀ (count_positive n)).2
    rw [← hc 1]
    exact Finset.sum_le_sum fun i _ => (hw i).1
  · apply (div_le_iff₀ (count_positive n)).2
    rw [← hc B]
    exact Finset.sum_le_sum fun i _ => (hw i).2

private lemma integral_le_weighted {g p : Gas n → ℝ} {B : ℝ}
    (hg : Integrable g (πN n)) (h0 : ∀ᵐ x ∂πN n, 0 ≤ g x)
    (hp : Continuous p) (hb : ∀ᵐ x ∂πN n, p x ∈ Icc (1 : ℝ) B) :
    (∫ x, g x ∂πN n) ≤ ∫ x, g x * p x ∂πN n := by
  have hgp : Integrable (fun x => g x * p x) (πN n) := by
    refine (hg.mul_const B).mono'
      (hg.aestronglyMeasurable.mul hp.measurable.aestronglyMeasurable) ?_
    filter_upwards [h0, hb] with x hx hpx
    change ‖g x * p x‖ ≤ g x * B
    have hn : 0 ≤ p x := le_trans zero_le_one hpx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hn)]
    exact mul_le_mul_of_nonneg_left hpx.2 hx
  refine integral_mono_ae hg hgp ?_
  filter_upwards [h0, hb] with x hx hpx
  exact le_mul_of_one_le_right hx hpx.1

theorem weight_majorizes (hf : Density (πN n) F) (hi : FiniteH (πN n) F) (w : V → ℝ)
    (hw : Continuous w) (h1 : ∀ x, 1 ≤ w x) :
    h (πN n) F ≤ weighted F w ∧ 1 ≤ avg F w := by
  letI := gas_probability n
  have hF := density_integrable hf
  unfold FiniteH at hi
  have hs : Integrable (fun x => F x * log (F x) - F x) (πN n) :=
    hi.sub hF
  have hone : Integrable (fun _ : Gas n => (1 : ℝ)) (πN n) :=
    integrable_const _
  have heta : Integrable (fun x => eta (F x)) (πN n) := hs.add hone
  have hen : ∀ᵐ x ∂πN n, 0 ≤ eta (F x) := by
    filter_upwards [hf.nonneg] with x hx
    have hkl : 0 ≤ InformationTheory.klFun (F x) := by
      apply InformationTheory.klFun_nonneg
      exact hx
    unfold InformationTheory.klFun at hkl
    unfold eta
    linarith only [hkl]
  have heq : (∫ x, eta (F x) ∂πN n) = H (πN n) F := by
    unfold eta H
    rw [integral_add hs hone, integral_sub hi hF, hf.mass]
    simp
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : V) (√(3 * Count n))).image hw).bddAbove
  have hb : ∀ᵐ x ∂πN n, ∀ i : Idx n, w (x i) ∈ Icc (1 : ℝ) B := by
    filter_upwards [gas_shell n] with x hx
    intro i
    exact ⟨h1 _, hB (Set.mem_image_of_mem w (shell_mem_ball hx.1 i))⟩
  constructor
  · have hp : Continuous (fun x : Gas n => psi w x) := by
      unfold psi
      fun_prop
    have hpb : ∀ᵐ x ∂πN n, psi w x ∈ Icc (1 : ℝ) B := by
      filter_upwards [hb] with x hx
      exact psi_bounds (x := x) (w := w) hx
    unfold h weighted
    refine div_le_div_of_nonneg_right ?_ (count_positive n).le
    rw [← heq]
    exact integral_le_weighted heta hen hp hpb
  · have hp : Continuous (fun x : Gas n => w (x 0)) := by
      fun_prop
    have hpb : ∀ᵐ x ∂πN n, w (x 0) ∈ Icc (1 : ℝ) B := by
      filter_upwards [hb] with x hx
      exact hx 0
    have hle := integral_le_weighted hF hf.nonneg hp hpb
    rw [hf.mass] at hle
    simpa only [avg, mul_comm] using hle

theorem moment_nonnegative (hf : Density (πN n) F) (k : ℝ) :
    0 ≤ moment (πN n) F k := by
  unfold moment
  apply integral_nonneg_of_ae
  filter_upwards [hf.nonneg] with x hx
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx

end KacRelaxation.Soft
