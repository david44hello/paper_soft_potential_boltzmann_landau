-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Optimize
public import KacRelaxation.Soft.ScalarTails
public import KacRelaxation.Soft.WeightedSizes
public import KacRelaxation.Soft.MomentTail
public import KacRelaxation.Soft.BadEntropy
public import KacRelaxation.Proofs.EnergyMoment

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

lemma power_cont {k : ℝ} (hk : 1 < k) : Continuous (power k) := by
  have hh : 0 ≤ 2*k := by linarith
  unfold power
  exact continuous_norm.rpow_const (fun _ => Or.inr hh)

lemma expo_cont {β : ℝ} (hb : 0 < β) (a : ℝ) : Continuous (expo β a) :=
  (continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr hb.le))).rexp

lemma h_nonneg (hf : Density (πN n) F) : 0 ≤ h (πN n) F := by
  let _ := gas_probability n
  exact div_nonneg (H_nonneg hf) (by unfold Count; positivity)

lemma avg_nonneg (hf : Density (πN n) F) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ avg F w := by
  apply integral_nonneg_of_ae
  filter_upwards [hf.nonneg] with v hv
  exact mul_nonneg (hw _) hv

lemma high_nonneg (L : ℝ) (v : V) : 0 ≤ high L v := by
  unfold high; split <;> positivity

lemma moment_one (hf : Good F) {k : ℝ} (hk : 1 < k) :
    1 ≤ moment (πN n) F k := by
  exact moment_lower hf.1 hf.2 gas_permute ((gas_shell n).mono fun _ hx => hx.1)
    (by unfold Count; linarith [Nat.cast_nonneg (α := ℝ) (n+2)]) hk

lemma wk_nonneg (hf : Good F) (hi : FiniteH (πN n) F) {k : ℝ} (hk : 1 < k) :
    h (πN n) F ≤ uk F k := by
  exact (weight_majorizes hf.1 hi _ (continuous_const.add (power_cont hk))
    (fun v => le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))).1

lemma we_nonneg (hf : Good F) (hi : FiniteH (πN n) F) {β a : ℝ}
    (hb : 0 < β) (ha : 0 < a) :
    h (πN n) F ≤ weighted F (expo β a) ∧ 1 ≤ avg F (expo β a) :=
  weight_majorizes hf.1 hi _ (expo_cont hb a) (fun v =>
    Real.one_le_exp (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg _) _)))

end KacRelaxation.Soft
