-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Escape
public import KacRelaxation.Soft.ControlIntegral

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
open Peel (average gap fastCharge slowCharge)
variable {n : ℕ} {M L γ a b c : ℝ} {f : Gas n → ℝ} {m : Model} {d : Data} {D : ℝ≥0∞}

lemma fast_total (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hf : Boxed f M)
    (hs : Symmetric (πN n) f) (hm : Matches d m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : Three d a b c) (hL : 48 ≤ L)
    (hw : SliceBound m γ f D) (hD : D ≠ ∞) :
    (∫ v, fastCharge L f v ∂πN n) ≤ a * (12 * D.toReal) +
      (|γ| * a + b + 1) * (9*avg f (high (L/3))) := by
  obtain ⟨hi,he⟩ := escaped_mean ht hn hf hs L
  let K := |γ| * a + b + 1
  have hK : 0 < K := by unfold K; positivity
  refine (charge_upper hw hD (Peel.fast_int ht hn hf L) (hi.const_mul K) ha ?_).trans ?_
  · filter_upwards with v hd
    have hh := (local_charge hf hm ha hb hc h3 v hd).2
    have hp : 0 ≤ average f v := integral_nonneg fun _ => (hf.bound _).1
    change fastCharge L f v ≤ _ + K * (escaped L v * average f v)
    unfold fastCharge escaped
    by_cases hx : L < tripleSq v
    · rw [ite_eq_left hx,ite_eq_left hx]
      have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ tripleSq v by linarith) hp
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      unfold K
      linarith only [h1,h2,hh]
    · rw [ite_eq_right hx,ite_eq_right hx]
      positivity
  · rw [integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hK.le)

lemma slow_total (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hf : Boxed f M)
    (hs : Symmetric (πN n) f) (hm : Matches d m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : Three d a b c) (hL : 48 ≤ L)
    (hw : SliceBound m γ f D) (hD : D ≠ ∞) :
    (∫ v, slowCharge L f v ∂πN n) ≤ c*(7*L)^(|γ|/2)*(12 * D.toReal) +
      9/L * avg f (high (L/3)) := by
  obtain ⟨hi,he⟩ := large_mass ht hn hf hs hL
  have hl : 0 < L := by linarith
  refine (charge_upper hw hD (Peel.slow_int ht hn hf L) hi
    (show 0 < c*(7*L)^(|γ|/2) by positivity) ?_).trans (add_le_add le_rfl he)
  filter_upwards with v hd
  unfold slowCharge
  refine add_le_add ?_ (le_of_eq ?_)
  · split
    · rename_i h
      exact (local_charge hf hm ha hb hc h3 v hd).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (cutoff_loss (by linarith) h) hc.le) ENNReal.toReal_nonneg)
    positivity
  · by_cases h : L < tripleSq v <;> simp [Set.indicator,Peel.large,h]

lemma weighted_total (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hf : Boxed f M)
    (hm : Matches d m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : Three d a b c) (hw : SliceBound m γ f D) (hD : D ≠ ∞) :
    (∫ v, Peel.weight 2 v * gap f v ∂πN n) ≤
      4*Count n * (c * (7*Count n)^(|γ|/2)) * (12 * D.toReal) := by
  have hn' : 1 ≤ Count n := by unfold Count; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hp : 0 < Count n := by linarith
  let _ := gas_probability n
  have hi := Peel.weighted_gap_int ht hn (show 0 ≤ (2:ℝ) by norm_num) hf
  have hr := charge_upper hw hD hi (integrable_const (0:ℝ))
    (show 0 < 4*Count n * (c*(7*Count n)^(|γ|/2)) by positivity)
  rw [integral_zero,add_zero] at hr
  apply hr
  filter_upwards [gas_shell n] with v hv hd
  have hsq := (triple_energy_bound hn v).trans_eq hv.1
  have hwt : Peel.weight 2 v ≤ 4*Count n := by
    rw [Peel.weight, div_self (by norm_num : (2:ℝ) ≠ 0), Real.rpow_one]
    linarith [Peel.raw3 v,sq_nonneg ‖tripleMean v‖]
  rw [add_zero,mul_assoc (4*Count n)]
  exact mul_le_mul hwt ((local_charge hf hm ha hb hc h3 v hd).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cutoff_loss hn' hsq) hc.le) ENNReal.toReal_nonneg))
    (Peel.gap_nonneg hf v) (by positivity)

end KacRelaxation.Soft
