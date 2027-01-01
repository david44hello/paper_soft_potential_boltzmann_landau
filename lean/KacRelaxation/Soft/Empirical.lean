-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {y : Frame} {δ L K : ℝ}

theorem empirical_lip (hy : y ∈ near δ) (x : Gas n) (hx : energy x = 3*Count n)
    (φ : V → ℝ) (hφ : LipTest φ K) :
    |psi φ (physical y x) - psi φ x| ≤ 5*K*δ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans hy.1
  have hk := hφ.1
  have h1 (i : Idx n) :
      |φ (physical y x i) - φ (x i)| ≤ K*δ * (2+‖x i‖^2) := by
    have he : physical y x i - x i = y.1 + (y.2-1) • x i := by
      rw [physical,sub_smul,one_smul,add_sub_assoc]
    apply (hφ.2.2.1 _ _).trans
    rw [he,mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    have h2 := mul_le_mul_of_nonneg_right hy.2 (norm_nonneg (x i))
    have h3 := mul_nonneg hd (sq_nonneg (‖x i‖-1/2))
    linarith [hy.1]
  have hp : 0 < Count n := by unfold Count; positivity
  unfold psi
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h1 i)).trans_eq ?_
  unfold energy at hx
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hx,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin]
  unfold Count
  ring

theorem empirical_high (hy : y ∈ near δ) (hδ : δ ≤ 1/4) (hL : 16 ≤ L)
    (x : Gas n) (i : Idx n) :
    high L (x i) ≤ 4 * high (L/6) (physical y x i) := by
  unfold high
  by_cases hv : L < ‖x i‖^2
  · have hn : 4 < ‖x i‖ := by nlinarith [norm_nonneg (x i)]
    have hp : 3/4 ≤ y.2 := by linarith [(abs_le.mp hy.2).1]
    have hs : y.2 • x i = physical y x i - y.1 := by simp [physical]
    have hq := norm_sub_le (physical y x i) y.1
    rw [← hs,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ y.2)] at hq
    have hh : ‖x i‖ ≤ 2 * ‖physical y x i‖ := by
      nlinarith [hy.1]
    have h2 : ‖x i‖^2 ≤ 4 * ‖physical y x i‖^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2]
    rw [ite_eq_left hv,ite_eq_left (show L/6 < ‖physical y x i‖^2 by linarith)]
    exact h2
  rw [ite_eq_right hv]
  split <;> positivity

theorem empirical_good (hy : y ∈ near δ) (hδ : δ ≤ 1/4) (hL : 48 ≤ L)
    (x : Gas n) (ht : psi (high (L/6)) (physical y x) < 1/3) :
    x ∉ bad L n := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    empirical_high hy hδ (show 16 ≤ L by linarith) x i)
  rw [← Finset.mul_sum] at hsum
  have hu := div_le_div_of_nonneg_right hsum (show 0 ≤ Count n by unfold Count; positivity)
  rw [mul_div_assoc] at hu
  intro h
  change 3/2 < psi (high L) x at h
  unfold psi at h ht
  linarith

end KacRelaxation.Soft
