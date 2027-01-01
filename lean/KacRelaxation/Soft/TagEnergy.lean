-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagBounds
public import KacRelaxation.Soft.TagDelta
public import KacRelaxation.Soft.TagTests
public import KacRelaxation.Soft.TagTV
public import KacRelaxation.Soft.TagKernel
public import KacRelaxation.Soft.Processes

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {B : Set V} {γ D : ℝ} {b : Profile} {i j : Idx n}

def signal (n : ℕ) (B : Set V) (x : Gas n) := √(tagged B (rare n) x)

lemma signal_sq (B : Set V) (x : Gas n) : signal n B x ^ 2 = tagged B (rare n) x := by
  apply Real.sq_sqrt
  exact div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => single_nonneg B i x)
    (by unfold Count; positivity)) (exp_pos _).le

lemma signal_difference (B : Set V) (x y : Gas n) :
    (signal n B x - signal n B y)^2 ≤ 2 * |tilt n B x - tilt n B y| := by
  have a : 0 ≤ signal n B x := Real.sqrt_nonneg _
  have c : 0 ≤ signal n B y := Real.sqrt_nonneg _
  have hx := signal_sq B x
  have hy := signal_sq B y
  unfold tilt mix
  rcases le_total (signal n B x) (signal n B y) with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith [mul_nonneg a (sub_nonneg.mpr h)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
  nlinarith [mul_nonneg c (sub_nonneg.mpr h)]

lemma signal_change (B : Set V) (h : i ≠ j) (x : Gas n) (ω : V) :
    ENNReal.ofReal ((signal n B x - signal n B (changePair i j x ω))^2) ≤
      ENNReal.ofReal (1 / (Count n * rare n)) *
        (touching B i j x + touching B i j (changePair i j x ω)) := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hr : 0 < rare n := exp_pos _
  unfold touching
  rw [← ENNReal.ofReal_add (add_nonneg (single_nonneg ..) (single_nonneg ..))
      (add_nonneg (single_nonneg ..) (single_nonneg ..)),
      ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((signal_difference B x _).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (tag_delta B x i j h ω) (by norm_num)) ?_
  exact le_of_eq (by field_simp)

private lemma escape_cost (hD : 0 ≤ D) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (c / rare n) * (2 * (ENNReal.ofReal (rare n * D) +
      ENNReal.ofReal (rare n * D))) = ENNReal.ofReal (4 * D * c) := by
  have hr : 0 < rare n := exp_pos _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem tilt_production (ex : PairExchange) (hn : 1 ≤ n) (hb : smallSet n B)
    (hk : cutoff b) (hd : slowSet n B γ D) (hD : 0 ≤ D) :
    jumpPair b γ 1 (tilt n B) 0 1 / 2 ≤ ENNReal.ofReal (2 * D) := by
  have key := escape ex hn (show (0 : Idx n) ≠ 1 from Fin.zero_ne_one) hb.1 hk hd
    (K:=ENNReal.ofReal ((rare n)⁻¹)) ENNReal.ofReal_ne_top (f:=tilt n B) (q:=diss)
    (fun x ω => tag_jump_scalar B (tilt_bounds B) x _ _ Fin.zero_ne_one ω)
  rw [← one_div,escape_cost hD n 1 zero_le_one,mul_one] at key
  simp only [jumpPair,one_mul]
  refine le_trans (b:=ENNReal.ofReal (4*D)/2) ?_ ?_
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right key bot_le
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by congr 1; ring)

private lemma signal_pair (ex : PairExchange) (hn : 1 ≤ n) (hb : smallSet n B)
    (hk : cutoff b) (hd : slowSet n B γ D) (hD : 0 ≤ D) (h : i ≠ j) :
    (∫⁻ x, ∫⁻ ω, intensity b γ i j x ω *
      ENNReal.ofReal ((signal n B x - signal n B (changePair i j x ω))^2) ∂angular ∂πN n) ≤
      ENNReal.ofReal (4 * D * (1 / Count n)) := by
  have key := escape ex hn h hb.1 hk hd
    (K:=ENNReal.ofReal (1 / (Count n * rare n))) ENNReal.ofReal_ne_top
    (f:=signal n B) (q:=fun x y => ENNReal.ofReal ((x-y)^2)) (signal_change B h)
  rw [← div_div,escape_cost hD n _ (by unfold Count; positivity)] at key
  exact key

private theorem signal_sum_le (n : ℕ) (T : ℝ≥0∞) :
    (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, T) ≤
      (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) * T := by
  calc (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, T)
      ≤ ∑ _i : Idx n, ∑ _j : Idx n, T :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.Ioi i))
    _ = (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) * T := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_assoc]

theorem signal_form (ex : PairExchange) (hn : 1 ≤ n) (hb : smallSet n B)
    (hk : cutoff b) (hd : slowSet n B γ D) (hD : 0 ≤ D) :
    form (.jump b) γ (signal n B) ≤ ENNReal.ofReal (8 * D) := by
  let T := ENNReal.ofReal (4 * D * (1 / Count n))
  have hN : 2 ≤ Count n := by unfold Count; exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hp : 0 < Count n := by linarith
  have hs : 0 < Count n - 1 := by linarith
  simp only [form]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (signal_sum_le n T)) bot_le) ?_
  · apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum fun j hj => signal_pair ex hn hb hk hd hD
      (Finset.mem_Ioi.mp hj).ne
  have hc : ((n + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (Count n) := by
    rw [Count,ENNReal.ofReal_natCast]
  unfold T
  rw [hc,← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith

end KacRelaxation.Soft
