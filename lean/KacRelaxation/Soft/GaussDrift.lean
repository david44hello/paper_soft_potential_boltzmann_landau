-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussHot
public import KacRelaxation.Soft.GaussCold
public import KacRelaxation.Soft.GaussSum
public import KacRelaxation.Soft.GaussUnordered

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma wedge_bound (v w : V) : wedge v w ≤ ‖v-w‖^2 * ‖w‖^2 := by
  unfold wedge
  rw [norm_sub_sq_real]
  nlinarith only [sq_nonneg (inner ℝ v w - ‖w‖^2)]

lemma contribution_swap (γ ε : ℝ) (v w : V) :
    contribution γ ε v w = contribution γ ε w v := by
  unfold contribution bracket wedge
  rw [norm_sub_rev v w,real_inner_comm v w]
  ring

lemma charge_pair_le {γ ε : ℝ} (hg : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    (v w : V) (hv : ‖w‖ ≤ ‖v‖) :
    contribution γ ε v w ≤ charge γ (‖v‖^2) (‖w‖^2) +
      charge γ (‖w‖^2) (‖v‖^2) := by
  have ho := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hd : ‖v-w‖^2 ≤ 4 * ‖v‖^2 := by
    calc
      _ ≤ (‖v‖+‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
      _ ≤ (‖v‖+‖v‖)^2 := by gcongr
      _ = _ := by ring
  have hn : ¬(1000 ≤ ‖w‖^2 ∧ ‖v‖^2 ≤ 12) := by rintro ⟨h,h'⟩; linarith
  have hp (x : V) : 0 ≤ drift γ (‖x‖^2) := by unfold drift; positivity
  have hb := mul_nonneg (hp w) (sq_nonneg ‖v‖)
  have ha := mul_nonneg (hp v) (sq_nonneg ‖w‖)
  unfold contribution charge
  rw [ite_eq_right hn]
  split
  · next h =>
      have hz : wedge v w ≤ ‖v‖^2 * ‖w‖^2 := sub_le_self _ (sq_nonneg _)
      linarith only [hot_pair hg he h.1 (sq_nonneg _) h.2 hz (sq_nonneg _) hd,ha,hb]
  · linarith only [pair_upper hg he (sq_nonneg _) ho (wedge_bound v w) (sq_nonneg _) hd,hb]

/-- Pointwise Gaussian drift in the radial pair formula. Every pair
appears once. Energy is 3N and the Gaussian parameter is 1/2000. -/
theorem gaussian_drift {n : ℕ} (hn : 2 ≤ n) {γ ε : ℝ}
    (hg : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    (v : Gas n) (hv : energy v = 3 * Count n) :
    (∑ i, ∑ j ∈ Finset.Ioi i, contribution γ ε (v i) (v j)) / (Count n * (Count n-1)) ≤
      1 - (1/(20000*Count n)) * ∑ i, hot (‖v i‖^2) * drift γ (‖v i‖^2) := by
  let x := fun i => ‖v i‖^2
  have hx : ∀ i, 0 ≤ x i := fun i => sq_nonneg _
  have hN : 4 ≤ Count n := by unfold Count; exact_mod_cast (by omega : 4 ≤ n+2)
  apply le_trans _ (charge_sum hn hg x hx hv)
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (by linarith) (by linarith))
  apply ordered_comparison
  · intro i
    have h : ¬(1000 ≤ x i ∧ x i ≤ 12) := by rintro ⟨h,h'⟩; linarith
    rw [charge,ite_eq_right h,sub_zero]
    have hh := hx i
    unfold drift
    positivity
  · intro i j _
    rcases le_total ‖v j‖ ‖v i‖ with h|h
    · exact charge_pair_le hg he _ _ h
    · rw [contribution_swap,add_comm]
      exact charge_pair_le hg he _ _ h

end KacRelaxation.Soft
