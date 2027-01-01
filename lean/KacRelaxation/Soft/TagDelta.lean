-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

private lemma count_two (n : ℕ) : (2:ℝ) ≤ Count n := by
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  simp only [Count]
  push_cast
  linarith

private lemma rare_pos (n : ℕ) : 0 < rare n := by
  unfold rare
  exact Real.exp_pos _

private lemma single_nonneg (B : Set V) (i : Idx n) (x : Gas n) : 0 ≤ single B i x := by
  classical
  unfold single
  rw [Set.indicator_apply]
  split_ifs
  · exact zero_le_one
  · exact le_refl _

private lemma changePair_other (i j k : Idx n) (x : Gas n) (ω : V)
    (hi : k ≠ i) (hj : k ≠ j) : changePair i j x ω k = x k := by
  unfold changePair
  rw [Function.update_of_ne hj, Function.update_of_ne hi]

private lemma sum_single_sub (B : Set V) (x : Gas n) (i j : Idx n) (hij : i ≠ j) (ω : V) :
    (∑ k, single B k x) - (∑ k, single B k (changePair i j x ω)) =
      (single B i x - single B i (changePair i j x ω)) +
        (single B j x - single B j (changePair i j x ω)) := by
  rw [← Finset.sum_sub_distrib]
  refine Fintype.sum_eq_add i j hij ?_
  rintro k ⟨hi, hj⟩
  unfold single
  rw [changePair_other i j k x ω hi hj, sub_self]

private lemma tilt_eq (B : Set V) (x : Gas n) :
    tilt n B x = 1/2 + (∑ k, single B k x) / (2 * Count n * rare n) := by
  have hN : Count n ≠ 0 := by linarith [count_two n]
  have hr : rare n ≠ 0 := (rare_pos n).ne'
  unfold tilt mix tagged marked
  rw [div_div, div_div]
  congr 2
  ring

theorem tag_delta (B : Set V) (x : Gas n) (i j : Idx n) (hij : i ≠ j) (ω : V) :
    |tilt n B x - tilt n B (changePair i j x ω)| ≤
      (single B i x + single B j x +
        (single B i (changePair i j x ω) + single B j (changePair i j x ω))) /
        (2 * Count n * rare n) := by
  have hN := count_two n
  have hr := rare_pos n
  have hd : 0 < 2 * Count n * rare n := mul_pos (by linarith) hr
  have h1 := single_nonneg B i x
  have h2 := single_nonneg B j x
  have h3 := single_nonneg B i (changePair i j x ω)
  have h4 := single_nonneg B j (changePair i j x ω)
  have he : tilt n B x - tilt n B (changePair i j x ω) =
      ((single B i x - single B i (changePair i j x ω)) +
        (single B j x - single B j (changePair i j x ω))) / (2 * Count n * rare n) := by
    rw [tilt_eq, tilt_eq, ← sum_single_sub B x i j hij ω, sub_div]
    ring
  rw [he, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [abs_le]
  constructor <;> linarith

private lemma log_bounds {t N : ℝ} (h1 : 1/2 ≤ t) (h2 : t ≤ exp N) :
    -1 ≤ log t ∧ log t ≤ N := by
  have ht : 0 < t := by linarith
  constructor
  · calc (-1:ℝ) = 1 - (1/2 : ℝ)⁻¹ := by norm_num
      _ ≤ log (1/2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
      _ ≤ log t := Real.log_le_log (by norm_num) h1
  · have hb := Real.log_le_log ht h2
    rwa [Real.log_exp] at hb

private lemma diss_bound {u v N : ℝ} (hN : 2 ≤ N) (hu : 1/2 ≤ u ∧ u ≤ exp N)
    (hv : 1/2 ≤ v ∧ v ≤ exp N) : diss u v ≤ ENNReal.ofReal (|u - v| * (2 * N)) := by
  obtain ⟨a1, a2⟩ := log_bounds hu.1 hu.2
  obtain ⟨b1, b2⟩ := log_bounds hv.1 hv.2
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hv0 : v ≠ 0 := by linarith [hv.1]
  unfold diss
  split_ifs with h h'
  · exact bot_le
  · exact absurd h' (not_or.mpr ⟨hu0, hv0⟩)
  · refine ENNReal.ofReal_le_ofReal ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith

theorem tag_jump_scalar (B : Set V)
    (hb : ∀ x : Gas n, 1/2 ≤ tilt n B x ∧ tilt n B x ≤ exp (Count n))
    (x : Gas n) (i j : Idx n) (hij : i ≠ j) (ω : V) :
    diss (tilt n B x) (tilt n B (changePair i j x ω)) ≤
      ENNReal.ofReal ((rare n)⁻¹) *
      (ENNReal.ofReal (single B i x + single B j x) +
        ENNReal.ofReal (single B i (changePair i j x ω) + single B j (changePair i j x ω))) := by
  have hN := count_two n
  have hr := rare_pos n
  have hN0 : Count n ≠ 0 := by linarith
  have hd := tag_delta B x i j hij ω
  rw [← ENNReal.ofReal_add (add_nonneg (single_nonneg B i x) (single_nonneg B j x))
      (add_nonneg (single_nonneg B i _) (single_nonneg B j _)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  refine (diss_bound hN (hb x) (hb (changePair i j x ω))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hd (by linarith : (0:ℝ) ≤ 2 * Count n)).trans
    (le_of_eq ?_)
  have hr0 : rare n ≠ 0 := hr.ne'
  field_simp

end KacRelaxation.Soft
