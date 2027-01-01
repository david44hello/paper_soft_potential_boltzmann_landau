-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n}

def direction (x : Gas n) (i j : Idx n) := ‖x i-x j‖⁻¹ • (x i-x j)

theorem direction_unit (x : Gas n) (hne : x i ≠ x j) : ‖direction x i j‖ = 1 := by
  have hn : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [direction, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

theorem refreshed (x : Gas n) (hij : i ≠ j) (u : V) (hu : ‖u‖ = 1) :
    let y := changePair i j x u
    ‖y i - y j‖ = ‖x i - x j‖ ∧
      (x i ≠ x j → direction y i j = u) ∧
      (∀ v, changePair i j y v = changePair i j x v) ∧
      changePair i j y (direction x i j) = x := by
  intro y
  have hyi : y i = post (x i) (x j) u := by
    simp only [y, changePair, Function.update_of_ne hij, Function.update_self]
  have hyj : y j = post (x i) (x j) (-u) := by
    simp only [y, changePair, Function.update_self]
  have hsum : y i + y j = x i + x j := by
    rw [hyi, hyj]
    unfold post
    module
  have hdiff : y i - y j = ‖x i - x j‖ • u := by
    rw [hyi, hyj]
    unfold post
    module
  have hnorm : ‖y i - y j‖ = ‖x i - x j‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      hu, mul_one]
  have hp (w : V) : post (y i) (y j) w = post (x i) (x j) w := by
    unfold post
    rw [hsum, hnorm]
  have hrefresh : ∀ v, changePair i j y v = changePair i j x v := by
    intro v
    funext k
    by_cases hki : k = i
    · subst k
      simp only [changePair, Function.update_of_ne hij, Function.update_self, hp]
    · by_cases hkj : k = j
      · subst k
        simp only [changePair, Function.update_self, hp]
      · simp only [y, changePair, Function.update_of_ne hkj, Function.update_of_ne hki]
  refine ⟨hnorm, ?_, hrefresh, ?_⟩
  · intro hne
    have hn : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [direction, hnorm, hdiff, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rw [hrefresh]
    have hdir : ‖x i - x j‖ • direction x i j = x i - x j := by
      by_cases heq : x i = x j
      · simp [heq]
      · have hn : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
        rw [direction, smul_smul, mul_inv_cancel₀ hn, one_smul]
    funext k
    by_cases hki : k = i
    · subst k
      simp only [changePair, Function.update_of_ne hij, Function.update_self, post, hdir]
      module
    · by_cases hkj : k = j
      · subst k
        simp only [changePair, Function.update_self, post, smul_neg, hdir]
        module
      · simp only [changePair, Function.update_of_ne hkj, Function.update_of_ne hki]

end KacRelaxation.Soft
