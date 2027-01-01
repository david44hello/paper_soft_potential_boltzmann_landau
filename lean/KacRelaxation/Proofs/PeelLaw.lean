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

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

lemma used_meas (k : ℕ) (A : Finset (Idx n)) : Measurable (used k (A:=A)) := by
  unfold used observed
  fun_prop

lemma ref_meas (k : ℕ) (A : Finset (Idx n)) : Measurable (reference k (A:=A)) := by
  unfold reference logRef
  have h := used_meas k A
  apply Measurable.ite (measurableSet_lt h measurable_const)
  · fun_prop
  exact measurable_const

lemma reference_nonneg (k : ℕ) (a : Data A) : 0 ≤ reference k a := by
  unfold reference
  split <;> positivity

lemma observed_le (k : ℕ) (a : Data A) : observed a ≤ used k a :=
  le_add_of_nonneg_right (by unfold Count; positivity)

lemma ref_upper (r : Frame A k) (a : Data A) :
    reference k a ≤ exp (base (Count n) (Count k) (3 * A.card)) := by
  unfold reference
  split
  next h =>
    rw [Real.exp_le_exp, logRef]
    have hn : 0 < 3 * Count n := by unfold Count; positivity
    have hlow := sub_pos.mpr ((div_lt_one hn).mpr h)
    have hu : 1 - used k a / (3 * Count n) ≤ 1 :=
      sub_le_self _ (div_nonneg ((observed_nonneg a).trans (observed_le k a)) hn.le)
    have hk : 2 ≤ Count k := by unfold Count; norm_cast; omega
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by unfold dim; linarith [r.count]) (Real.log_nonpos hlow.le hu))
  next => positivity

end KacRelaxation.Peel
