-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Fast

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B L : ℝ} {f : Gas n → ℝ}

def slowCharge (L : ℝ) (f : Gas n → ℝ) (v : Gas n) :=
  (if tripleSq v ≤ 3*L then gap f v else 0) +
    (if L < tripleSq v then average f v else 0)

lemma slow_pos (L : ℝ) (hf : Boxed f B) (v : Gas n) : 0 ≤ slowCharge L f v :=
  add_nonneg (ite_nonneg (gap_nonneg hf v) le_rfl)
    (ite_nonneg (integral_nonneg fun y => (hf.bound _).1) le_rfl)

lemma slow_int (ht : TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B) (L : ℝ) :
    Integrable (slowCharge L f) (πN n) := by
  let _ := gas_probability n
  have hg : Integrable (gap f) (πN n) := by
    simpa [weight] using weighted_gap_int ht hn (le_refl (0:ℝ)) hf
  have ha := (average_int ht hn hf.meas hf.integrable).1
  have hS : MeasurableSet {v : Gas n | tripleSq v ≤ 3*L} :=
    measurableSet_le (by unfold tripleSq; fun_prop) measurable_const
  apply ((hg.indicator hS).add (ha.indicator (large_meas n L))).congr
  filter_upwards with v
  by_cases h : L < tripleSq v <;> by_cases h' : tripleSq v ≤ 3*L <;>
    simp [slowCharge,large,Set.indicator,h,h']

lemma sum_low (hn : 2 ≤ n) (hf : Boxed f B)
    (hL : 48 ≤ L) (v : Gas n) :
    (∑ A, if eligible A then gap (piece L A f) v else 0) ≤ slowCharge L f v := by
  rw [Finset.sum_eq_single (away L v)]
  · split
    · rename_i ha
      by_cases hv : tripleSq v ≤ 3*L
      · simpa [slowCharge,hv,charge,weight] using piece_charge hn (le_refl 0) hf ha hL v
      · rw [mask_high hn ha (lt_of_not_ge hv)]
        exact slow_pos L hf v
    · exact slow_pos L hf v
  · intro A _ ha
    split
    · rename_i h
      have hz : gap (piece L A f) v = 0 := by
        apply gap_zero
        exact ae_of_all _ (fun _ => indicator_of_notMem
          (fun hh => ha (selected_away h hh).symm) f)
      rw [hz]
    · rfl
  · simp

theorem slow_sum_bound (ht : TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B) (hL : 48 ≤ L) :
    (∑ A, slow 0 L f A) ≤ ∫ v, slowCharge L f v ∂πN n := by
  let g := fun A (v : Gas n) => if eligible A then gap (piece L A f) v else 0
  have hi (A) : Integrable (g A) (πN n) := by
    by_cases h : eligible A
    · simpa [g,h,weight] using weighted_gap_int ht hn (le_refl 0) (piece_box hf L A)
    · simp [g,h]
  have he (A) : slow 0 L f A = ∫ v, g A v ∂πN n := by
    by_cases h : eligible A <;> simp [slow,g,h,weight]
  simp only [he]
  rw [← integral_finsetSum _ (fun A _ => hi A)]
  exact integral_mono (integrable_finsetSum _ (fun A _ => hi A))
    (slow_int ht hn hf L) (sum_low hn hf hL)

end KacRelaxation.Peel
