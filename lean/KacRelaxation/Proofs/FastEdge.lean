-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def Cut (n : ℕ) := {I : Finset (Idx n) // I.Nonempty ∧ ∃ i, i ∉ I}

def seed (n : ℕ) : Cut n := ⟨{0},Finset.singleton_nonempty _,1,by simp⟩

def grow (I : Cut n) (e : Label n) : Cut n :=
  if h : ∃ k, k ∉ insert (e 1) I.val then
    ⟨insert (e 1) I.val,Finset.insert_nonempty _ _,h⟩
  else seed n

def choices (I : Cut n) :=
  Finset.univ.filter (fun e : Label n => e 0 ∈ I.val ∧ e 1 ∉ I.val)

private lemma diameter (x : Gas n) (hx : x ∈ shellSet n) : ∃ i j, 1 < ‖x i - x j‖ := by
  by_contra! h
  have hN : 0 < Count n := by unfold Count; positivity
  have hi (i : Idx n) : ‖x i‖ ≤ 1 := by
    have hp : ‖∑ j, (x i - x j)‖ ≤ ∑ _j : Idx n, (1:ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    rw [Finset.sum_sub_distrib, hx.2, sub_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ (n+2) (x i),
      norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), nsmul_eq_mul] at hp
    exact (mul_le_mul_iff_right₀ hN).mp hp
  have hl : energy x ≤ ∑ _i : Idx n, (1:ℝ) :=
    Finset.sum_le_sum (fun i _ => by nlinarith [hi i,norm_nonneg (x i)])
  rw [hx.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hl
  change 3 * Count n ≤ Count n at hl
  linarith

private lemma crossing (x : Gas n) (hx : x ∈ shellSet n) (I : Cut n) :
    ∃ i ∈ I.val, ∃ j ∉ I.val, 1/2 ≤ ‖x i-x j‖ := by
  by_contra! h
  obtain ⟨i,j,hij⟩ := diameter x hx
  obtain ⟨s,hs⟩ := I.property.1
  obtain ⟨t,ht⟩ := I.property.2
  by_cases hi : i ∈ I.val <;> by_cases hj : j ∈ I.val
  · have h1 := h i hi t ht
    have h2 := h j hj t ht
    rw [norm_sub_rev] at h2
    linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (x t) (x j)]
  · linarith [h i hi j hj]
  · rw [norm_sub_rev] at hij
    linarith [h j hj i hi]
  · have h1 := h s hs i hi
    have h2 := h s hs j hj
    rw [norm_sub_rev] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (x s) (x j)]

theorem fast_edge (x : Gas n) (hx : x ∈ shellSet n) (I : Cut n) :
    ∃ e ∈ choices I, x ∈ fastPair e := by
  obtain ⟨i,hi,j,hj,hf⟩ := crossing x hx I
  have hij : i ≠ j := by rintro rfl; contradiction
  let s : Label n := Equiv.swap 0 i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hne : i ≠ s 1 := fun h => Fin.zero_ne_one (s.injective (hs.trans h))
  let e := s.trans (Equiv.swap (s 1) j)
  have he0 : e 0 = i := by
    change Equiv.swap (s 1) j (s 0) = i
    rw [hs,Equiv.swap_apply_of_ne_of_ne hne hij]
  have he1 : e 1 = j := Equiv.swap_apply_left _ _
  refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · rw [he0,he1]
    exact ⟨hi,hj⟩
  · change 1/2 ≤ ‖x (e 0) - x (e 1)‖
    rwa [he0,he1]

end Shell

end KacRelaxation
