-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelFactor

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

lemma velocity_range (m : V) {R : ℝ} (hR : 1 ≤ R) (w : V) :
    velocityDensity m R w ∈ Icc (0:ℝ) 1 := by
  unfold velocityDensity
  have hr : 0 < R := by linarith
  refine ⟨by positivity, (mul_le_of_le_one_left (sqrt_nonneg _) ?_).trans ?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    have hπ : 4 ≤ π^2 := by nlinarith [Real.pi_gt_three]
    exact hπ.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR))
  rw [sqrt_le_iff]
  exact ⟨zero_le_one,by rw [one_pow]; exact sub_le_self _ (by positivity)⟩

lemma velocity_mean (hl : VelocityLaw) (hE : 3 ≤ tripleEnergy v)
    {g : V → ℝ} (hg : Boxed g B) (hi : Integrable g volume) (hu : (∫ w, g w) ≤ 1) :
    (∫ y, g (redraw v y 0) ∂πN 1) ≤ 1 := by
  let R := √(2 * tripleEnergy v / 3)
  have hr : 1 ≤ R := by
    rw [show R = √(2 * tripleEnergy v / 3) from rfl, Real.one_le_sqrt]
    linarith
  let q := velocityDensity (tripleMean v) R
  have hq : Boxed q 1 := ⟨by unfold q velocityDensity; fun_prop, velocity_range _ hr⟩
  have hgi : Integrable (fun w => g w * q w) volume := by
    apply Integrable.mono' hi (hg.meas.mul hq.meas).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hg.bound w).1 (hq.bound w).1)]
      exact mul_le_of_le_one_right (hg.bound w).1 (hq.bound w).2
  simp only [redraw,ite_true,scale]
  rw [hl _ _ (by linarith) g _ hg hi]
  exact (integral_mono hgi hi (fun w => mul_le_of_le_one_right
    (hg.bound w).1 (hq.bound w).2)).trans hu

lemma separated (hL : 48 ≤ L) (h0 : L < ‖v 0‖^2) (h1 : ‖v 1‖^2 ≤ L/4) :
    L < tripleSq v ∧ 3 ≤ tripleEnergy v := by
  refine ⟨by unfold tripleSq; linarith [sq_nonneg ‖v 1‖,sq_nonneg ‖v 2‖], ?_⟩
  let m := tripleMean v
  have hu : ‖v 0‖ ≤ ‖v 0 - m‖ + ‖v 1 - m‖ + ‖v 1‖ := by
    have he : v 0 = (v 0 - m) - (v 1 - m) + v 1 := by abel
    calc
      _ = ‖(v 0 - m) - (v 1 - m) + v 1‖ := congrArg norm he
      _ ≤ _ := (norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)
  change 3 ≤ ‖v 0 - m‖^2 + ‖v 1 - m‖^2 + ‖v 2 - m‖^2
  nlinarith only [hL,h0,h1,pow_le_pow_left₀ (norm_nonneg _) hu 2,
    sq_nonneg (‖v 0 - m‖ - ‖v 1 - m‖),
    sq_nonneg (‖v 0 - m‖ + ‖v 1 - m‖ - ‖v 1‖),sq_nonneg ‖v 2 - m‖]

end KacRelaxation.Peel
