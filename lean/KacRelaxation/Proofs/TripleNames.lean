-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem triple_names {n : ℕ} (hn : 2 ≤ n) (i j k : Idx n) :
    ∃ (e : Equiv.Perm (Idx n)) (r s : Idx n),
      e 0 = i ∧ e r = j ∧ e s = k ∧
      (r = 0 ∨ r = 1 ∨ r = 2) ∧ (s = 0 ∨ s = 1 ∨ s = 2) := by
  have hv0 : (0 : Idx n).val = 0 := by simp
  have hv1 : (1 : Idx n).val = 1 := by
    have h1 : (1 : Idx n).val = 1 % (n + 2) := rfl
    rw [h1, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
  have hv2 : (2 : Idx n).val = 2 := by
    have h2 : (2 : Idx n).val = 2 % (n + 2) := rfl
    rw [h2, Nat.mod_eq_of_lt (show 2 < n + 2 by omega)]
  have h01 : (0 : Idx n) ≠ 1 := fun h => by
    have hval : (0 : Idx n).val = (1 : Idx n).val := congrArg Fin.val h
    rw [hv0, hv1] at hval
    omega
  have h02 : (0 : Idx n) ≠ 2 := fun h => by
    have hval : (0 : Idx n).val = (2 : Idx n).val := congrArg Fin.val h
    rw [hv0, hv2] at hval
    omega
  have h12 : (1 : Idx n) ≠ 2 := fun h => by
    have hval : (1 : Idx n).val = (2 : Idx n).val := congrArg Fin.val h
    rw [hv1, hv2] at hval
    omega
  have hstep2 : ∃ (e₂ : Equiv.Perm (Idx n)) (r : Idx n),
      e₂ 0 = i ∧ e₂ r = j ∧ (r = 0 ∨ r = 1) := by
    let e₁ : Equiv.Perm (Idx n) := Equiv.swap 0 i
    have he₁0 : e₁ 0 = i := by simp only [e₁, Equiv.swap_apply_left]
    by_cases hji : j = i
    · exact ⟨e₁, 0, he₁0, by rw [he₁0, hji], Or.inl rfl⟩
    · refine ⟨e₁.trans (Equiv.swap (e₁ 1) j), 1, ?_, ?_, Or.inr rfl⟩
      · rw [Equiv.trans_apply, he₁0]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact h01 (e₁.injective (he₁0.trans h))
        · exact Ne.symm hji
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨e₂, r, he₂0, he₂r, hr⟩ := hstep2
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by
    rcases hr with h | h <;> simp [h]
  have hr2 : r ≠ 2 := by
    rcases hr with rfl | rfl
    · exact h02
    · exact h12
  by_cases hki : k = i
  · exact ⟨e₂, r, 0, he₂0, he₂r, by rw [he₂0, hki], hr', Or.inl rfl⟩
  · by_cases hkj : k = j
    · exact ⟨e₂, r, r, he₂0, he₂r, by rw [he₂r, hkj], hr', hr'⟩
    · refine ⟨e₂.trans (Equiv.swap (e₂ 2) k), r, 2, ?_, ?_, ?_, hr', Or.inr (Or.inr rfl)⟩
      · rw [Equiv.trans_apply, he₂0]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact h02 (e₂.injective (he₂0.trans h))
        · exact Ne.symm hki
      · rw [Equiv.trans_apply, he₂r]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact hr2 (e₂.injective (he₂r.trans h))
        · exact Ne.symm hkj
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

end KacRelaxation
