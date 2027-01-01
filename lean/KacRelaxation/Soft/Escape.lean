-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Charge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma triple_energy_bound {n : ℕ} (hn : 2 ≤ n) (g : Gas n) :
    tripleSq g ≤ energy g := by
  have hv1 : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n+2 by omega)
  have hv2 : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n+2 by omega)
  have h0 : (0 : Idx n).val = 0 := rfl
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  have h02 : (0 : Idx n) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h12 : (1 : Idx n) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖g i‖ ^ 2)
    (Finset.subset_univ ({0,1,2} : Finset (Idx n))) (fun _ _ _ => sq_nonneg _)
  simpa [h01, h02, h12, tripleSq, energy, add_assoc] using h

open Sphere (Boxed)
open Peel (average large)
variable {n : ℕ} {B L : ℝ} {f : Gas n → ℝ}

def escaped (L : ℝ) (x : Gas n) := if L < tripleSq x then tripleSq x else 0

lemma escaped_le (v : Gas n) :
    escaped L v ≤ 3 * (Peel.Strict.high L 0 v + Peel.Strict.high L 1 v +
      Peel.Strict.high L 2 v) := by
  unfold escaped tripleSq Peel.Strict.high
  split_ifs <;> linarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖,sq_nonneg ‖v 2‖]

lemma escaped_nonneg (L : ℝ) (v : Gas n) : 0 ≤ escaped L v := by
  unfold escaped tripleSq
  exact ite_nonneg (by positivity) le_rfl

lemma escaped_mean (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B)
    (hs : Symmetric (πN n) f) (L : ℝ) :
    Integrable (fun v => escaped L v * average f v) (πN n) ∧
    (∫ v, escaped L v * average f v ∂πN n) ≤ 9 * avg f (high (L/3)) := by
  let _ := gas_probability n
  have hm : Measurable (escaped L (n:=n)) := Measurable.ite
    (Peel.large_meas n L) (by unfold tripleSq; fun_prop) measurable_const
  have hi : Integrable (fun v => escaped L v * f v) (πN n) := by
    apply Peel.weight_int (B:=3*Count n) hf.integrable hm
    filter_upwards [gas_shell n] with v hv
    rw [abs_of_nonneg (escaped_nonneg ..)]
    unfold escaped
    split
    · exact (triple_energy_bound hn v).trans_eq hv.1
    · unfold Count; positivity
  have he : (fun v => escaped L v * average f v) =
      average (fun v => escaped L v * f v) := by
    funext v
    unfold Peel.average
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Peel.redraw_energy hn v] with y hy
    simp only [escaped,hy.2]
  rw [he]
  obtain ⟨hj,hj'⟩ := Peel.average_int ht hn (f := fun v => escaped L v * f v) (hm.mul hf.meas) hi
  refine ⟨hj,?_⟩
  rw [hj']
  have hu := Peel.Strict.high_int hf L
  have hs' := (hu 0).add (hu 1)
  refine (integral_mono hi ((hs'.add (hu 2)).const_mul 3) ?_).trans_eq ?_
  · intro v
    simpa only [Pi.add_apply,Pi.mul_apply,mul_assoc,add_mul] using
      mul_le_mul_of_nonneg_right (escaped_le (L:=L) v) (hf.bound v).1
  · rw [integral_const_mul, integral_add' hs' (hu 2), integral_add' (hu 0) (hu 1)]
    simp only [Peel.Strict.high_mean hf hs]
    ring

lemma large_mass (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B)
    (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    Integrable ((large n L).indicator (average f)) (πN n) ∧
    (∫ v, (large n L).indicator (average f) v ∂πN n) ≤ 9/L * avg f (high (L/3)) := by
  let _ := gas_probability n
  have hm := Peel.large_meas n L
  have he : (large n L).indicator (average f) = average ((large n L).indicator f) := by
    funext v
    by_cases h : v ∈ large n L
    · rw [indicator_of_mem h]
      apply integral_congr_ae
      filter_upwards [Peel.redraw_energy hn v] with y hy
      exact (indicator_of_mem (show Peel.redraw v y ∈ large n L from
        lt_of_lt_of_eq h hy.2.symm) f).symm
    rw [indicator_of_notMem h]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Peel.redraw_energy hn v] with y hy
    exact indicator_of_notMem (show Peel.redraw v y ∉ large n L from
      fun hh => h (lt_of_lt_of_eq hh hy.2)) f
  rw [he]
  obtain ⟨hi,hi'⟩ := Peel.average_int ht hn (hf.meas.indicator hm) (hf.integrable.indicator hm)
  exact ⟨hi,hi'.trans_le (Peel.Strict.large_mean hf hs hL)⟩

end KacRelaxation.Soft
