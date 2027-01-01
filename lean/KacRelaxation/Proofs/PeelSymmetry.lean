-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def eligible (A : Finset (Idx n)) := 0 ∉ A ∧ 1 ∉ A ∧ 2 ∉ A

instance (A : Finset (Idx n)) : Decidable (eligible A) := by unfold eligible; infer_instance

lemma selected_perm (e : Equiv.Perm (Idx n)) (A : Finset (Idx n)) (L : ℝ) (v : Gas n) :
    v ∘ e ∈ selected L A ↔ v ∈ selected L (e.finsetCongr A) := by
  have he : e.finsetCongr (fast L (v ∘ e)) = fast L v := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [Equiv.finsetCongr_apply]
  have hl : load (e.finsetCongr A) v = load A (v ∘ e) := by
    simp only [load,Equiv.finsetCongr_apply,Finset.sum_map,Function.comp_apply,
      Equiv.coe_toEmbedding]
  change (fast L (v ∘ e) = A ∧ _) ↔ (fast L v = e.finsetCongr A ∧ _)
  rw [← he,hl,e.finsetCongr.injective.eq_iff]

lemma budget_perm (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ)
    (e : Equiv.Perm (Idx n)) (A : Finset (Idx n)) :
    budget L f (e.finsetCongr A) = budget L f A := by
  unfold budget H
  congr 1
  have hm := (piece_box hf L A).meas
  rw [← perm_int (g := fun v => piece L A f v * log (piece L A f v)) (hm.mul hm.log) e]
  apply integral_congr_ae
  filter_upwards [hs e] with v hv
  have he : piece L (e.finsetCongr A) f v = piece L A f (v ∘ e) := by
    by_cases h : v ∘ e ∈ selected L A
    · simp only [piece,indicator_of_mem h,indicator_of_mem ((selected_perm e A L v).mp h),hv]
    · simp only [piece,indicator_of_notMem h,
        indicator_of_notMem (mt (selected_perm e A L v).mpr h)]
  rw [he]

lemma budget_large (hL : 48 ≤ L) (hA : ¬16 * A.card ≤ n+2) :
    budget L f A = 0 := by
  have hz : H (πN n) (piece L A f) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [gas_shell n] with v hv
    have hm : v ∉ selected L A := fun h => hA (h.1 ▸ few_fast hL hv.1)
    simp [piece,hm]
  simp [budget,hz]

def missed (L : ℝ) (f : Gas n → ℝ) (i : Idx n) :=
  ∑ A : Finset (Idx n), if i ∈ A then budget L f A else 0

lemma missed_eq (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ) (i j : Idx n) :
    missed L f i = missed L f j := by
  let e := Equiv.swap i j
  unfold missed
  conv_rhs => rw [← Equiv.sum_comp e.finsetCongr]
  apply Finset.sum_congr rfl
  intro A _
  rw [budget_perm hf hs]
  have h : j ∈ e.finsetCongr A ↔ i ∈ A := by
    change j ∈ A.map e.toEmbedding ↔ i ∈ A
    simp [e]
  simp only [h]

lemma missed_bound (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) (i : Idx n) :
    16 * missed L f i ≤ ∑ A, budget L f A := by
  have he : (∑ j, missed L f j) = Count n * missed L f i := by
    simp only [fun j => missed_eq hf hs L j i, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Count]
  have hn : 0 < Count n := by unfold Count; positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm,← he]
  unfold missed
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A _
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  by_cases ha : 16 * A.card ≤ n+2
  · apply mul_le_mul_of_nonneg_right _ (le_max_left ..)
    unfold Count
    exact_mod_cast ha
  rw [budget_large hL ha,mul_zero,mul_zero]

end KacRelaxation.Peel
