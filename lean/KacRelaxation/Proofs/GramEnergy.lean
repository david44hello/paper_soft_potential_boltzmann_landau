-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Azimuth
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private theorem inner_proj_eq (a p u : V) :
    inner ℝ (‖a‖ ^ 2 • p - inner ℝ a p • a) (‖a‖ ^ 2 • u - inner ℝ a u • a) =
      ‖a‖ ^ 2 * (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  have hcomm : inner ℝ a p = inner ℝ p a := real_inner_comm _ _
  rw [hcomm]
  ring

private theorem norm_sq_proj (a x : V) :
    ‖‖a‖ ^ 2 • x - inner ℝ a x • a‖ ^ 2 =
      ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖x‖ ^ 2 - inner ℝ a x ^ 2) := by
  have hself :
      inner ℝ (‖a‖ ^ 2 • x - inner ℝ a x • a) (‖a‖ ^ 2 • x - inner ℝ a x • a) =
        ‖‖a‖ ^ 2 • x - inner ℝ a x • a‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  rw [← hself]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  have hcomm : inner ℝ x a = inner ℝ a x := real_inner_comm _ _
  rw [hcomm]
  ring

private theorem inner_add_sub (v w : V) :
    inner ℝ (v + w) (v - w) = ‖v‖ ^ 2 - ‖w‖ ^ 2 := by
  simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcomm : inner ℝ w v = inner ℝ v w := real_inner_comm _ _
  rw [hcomm]
  ring

private theorem gram_add_sub (v w : V) :
    ‖v - w‖ ^ 2 * ‖v + w‖ ^ 2 - inner ℝ (v + w) (v - w) ^ 2 =
      4 * ‖v‖ ^ 2 * ‖w‖ ^ 2 - 4 * inner ℝ v w ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_sub]
  ring

theorem transverse_gram (v w u : V) (hu : ‖u‖ = 1) :
    (‖v-w‖ ^ 2 * inner ℝ (v+w) u - inner ℝ (v+w) (v-w) * inner ℝ (v-w) u)^2 ≤
      (4 * ‖v‖ ^ 2 * ‖w‖ ^ 2 - 4 * inner ℝ v w ^ 2) * (‖v-w‖ ^ 2 - (inner ℝ (v-w) u)^2) := by
  set a : V := v - w
  set p : V := v + w
  by_cases ha : a = 0
  · rw [ha]
    simp
  · set P : V := ‖a‖ ^ 2 • p - inner ℝ a p • a
    set U : V := ‖a‖ ^ 2 • u - inner ℝ a u • a
    have hPU : inner ℝ P U = ‖a‖ ^ 2 * (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u) :=
      inner_proj_eq a p u
    have hP : ‖P‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2) := by
      have hcomm : inner ℝ a p = inner ℝ p a := real_inner_comm _ _
      calc
        ‖P‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ a p ^ 2) := norm_sq_proj a p
        _ = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2) := by rw [hcomm]
    have hU : ‖U‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 - inner ℝ a u ^ 2) := by
      have h := norm_sq_proj a u
      rw [hu, one_pow, mul_one] at h
      exact h
    have hcs : ‖inner ℝ P U‖ ≤ ‖P‖ * ‖U‖ := norm_inner_le_norm P U
    have hcs_sq : inner ℝ P U ^ 2 ≤ ‖P‖ ^ 2 * ‖U‖ ^ 2 := by
      have hmul_cs : ‖inner ℝ P U‖ * ‖inner ℝ P U‖ ≤ (‖P‖ * ‖U‖) * (‖P‖ * ‖U‖) :=
        mul_le_mul hcs hcs (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg U))
      calc
        inner ℝ P U ^ 2 = ‖inner ℝ P U‖ * ‖inner ℝ P U‖ := by
          rw [Real.norm_eq_abs, ← sq, sq_abs]
        _ ≤ (‖P‖ * ‖U‖) * (‖P‖ * ‖U‖) := hmul_cs
        _ = ‖P‖ ^ 2 * ‖U‖ ^ 2 := by ring
    rw [hPU, hP, hU] at hcs_sq
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have ha4_pos : 0 < ‖a‖ ^ 4 := pow_pos ha_pos 4
    have hstep :
        (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u) ^ 2 ≤
          (‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2) * (‖a‖ ^ 2 - inner ℝ a u ^ 2) := by
      have hmul :
          ‖a‖ ^ 4 * (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u) ^ 2 ≤
            ‖a‖ ^ 4 * ((‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2) * (‖a‖ ^ 2 - inner ℝ a u ^ 2)) := by
        calc
          ‖a‖ ^ 4 * (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u) ^ 2
              = (‖a‖ ^ 2 * (‖a‖ ^ 2 * inner ℝ p u - inner ℝ p a * inner ℝ a u)) ^ 2 := by ring
          _ ≤ (‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2)) *
                (‖a‖ ^ 2 * (‖a‖ ^ 2 - inner ℝ a u ^ 2)) := hcs_sq
          _ = ‖a‖ ^ 4 * ((‖a‖ ^ 2 * ‖p‖ ^ 2 - inner ℝ p a ^ 2) *
                (‖a‖ ^ 2 - inner ℝ a u ^ 2)) := by ring
      exact le_of_mul_le_mul_left hmul ha4_pos
    dsimp only [a,p] at hstep
    rw [gram_add_sub] at hstep
    exact hstep

theorem transverse_variance (v w u : V) (hu : ‖u‖ = 1) :
    (‖v-w‖ ^ 2 * inner ℝ (v+w) u - inner ℝ (v+w) (v-w) * inner ℝ (v-w) u)^2 ≤
      (4 * ‖v‖ ^ 2 * ‖w‖ ^ 2) * (‖v-w‖ ^ 2 - (inner ℝ (v-w) u)^2) := by
  apply (transverse_gram v w u hu).trans
  apply mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
  have h := norm_inner_le_norm (𝕜:=ℝ) (v-w) u
  rw [hu,mul_one,Real.norm_eq_abs] at h
  exact sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_norm]))

end KacRelaxation
