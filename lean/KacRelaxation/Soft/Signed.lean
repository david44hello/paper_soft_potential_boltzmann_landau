-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Split

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Peel
open Sphere (Boxed)
variable {n : ℕ} {B L : ℝ} {f : Gas n → ℝ}

lemma mem_bad (v : Gas n) :
    v ∈ Soft.bad L n ↔ 3/2 * Count n < load (fast L v) v := by
  have hp : 0 < Count n := by unfold Count; positivity
  simp only [Soft.bad,Soft.psi,Set.mem_setOf_eq,lt_div_iff₀ hp,load,fast,
    Finset.sum_filter,Soft.high]

lemma bad_meas (L : ℝ) (n : ℕ) : MeasurableSet (Soft.bad L n) := by
  have he : Soft.bad L n = {v : Gas n | 3/2 * Count n < Strict.excess (3*L) v} := by
    ext v
    rw [mem_bad]
    simp only [Strict.excess,Strict.high,mem_setOf_eq,load,fast,
      Finset.sum_filter,show 3*L/3 = L by ring]
  rw [he]
  exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ =>
    Strict.high_meas _ i)

lemma signed_pieces (hf : Boxed f B) (L : ℝ) :
    H (πN n) f ≤ (∑ A, budget L f A) +
      ∫ v in Soft.bad L n, f v * log (f v) ∂πN n := by
  let _ := gas_probability n
  let u := fun (A : Finset (Idx n)) (v : Gas n) => piece L A f v * log (piece L A f v)
  have hu (A) : Integrable (u A) (πN n) := (piece_box hf L A).entropy
  have hm := bad_meas L n
  refine le_trans (le_of_eq ?_) (add_le_add (Finset.sum_le_sum (fun A _ =>
    show (∫ v, u A v ∂πN n) ≤ budget L f A from le_max_right ..)) le_rfl)
  rw [← integral_finsetSum _ (fun A _ => hu A),← integral_indicator hm,
    ← integral_add (integrable_finsetSum _ (fun A _ => hu A)) (hf.entropy.indicator hm)]
  apply integral_congr_ae
  filter_upwards with v
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases hg : load (fast L v) v ≤ 3/2 * Count n
    · have hs : v ∈ selected L (fast L v) := ⟨rfl,hg⟩
      have hb : v ∉ Soft.bad L n := mt (mem_bad v).mp (not_lt.mpr hg)
      simp only [u,piece,indicator_of_mem hs,indicator_of_notMem hb,add_zero]
    have hs : v ∉ selected L (fast L v) := fun h => hg h.2
    have hb : v ∈ Soft.bad L n := (mem_bad v).mpr (lt_of_not_ge hg)
    simp only [u,piece,indicator_of_notMem hs,zero_mul,zero_add,indicator_of_mem hb]
  · intro A _ ha
    have hm : v ∉ selected L A := fun h => ha h.1.symm
    simp [u,piece,indicator_of_notMem hm]
  · simp

theorem signed_sum (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    H (πN n) f ≤ 2 * (∑ A, if eligible A then budget L f A else 0) +
      ∫ v in Soft.bad L n, f v * log (f v) ∂πN n := by
  have hh : (∑ A, budget L f A) ≤
      (∑ A, if eligible A then budget L f A else 0) +
        missed L f 0 + missed L f 1 + missed L f 2 := by
    unfold missed
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    have hp : 0 ≤ budget L f A := le_max_left ..
    unfold eligible
    split_ifs <;> first | linarith | tauto
  refine (signed_pieces hf L).trans (add_le_add ?_ le_rfl)
  have hpos : 0 ≤ ∑ A, budget L f A := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  linarith only [hh,hpos,missed_bound hf hs hL 0,
    missed_bound hf hs hL 1,missed_bound hf hs hL 2]

end KacRelaxation.Peel
