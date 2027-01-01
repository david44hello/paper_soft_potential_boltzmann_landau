-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TreeWords

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open scoped Classical
open Equiv

def jumpSwap (e : Label n) : Label n := swap (e 0) (e 1)

def nextPerm (S : Finset (Label n)) (e : Label n) :=
  S ∪ S.image (fun p => jumpSwap e * p)

def reached (w : List (Label n)) (S : Finset (Label n)) := w.foldl nextPerm S

private def joins (S : Finset (Label n)) (i j : Idx n) :=
  ∀ p ∈ S, swap i j * p ∈ S

private lemma link {S : Finset (Label n)} {i j k : Idx n}
    (h : joins S i j) (g : joins S j k) : joins S i k := by
  by_cases hij : i = j
  · subst j; exact g
  by_cases hik : i = k
  · subst k; intro p hp; rw [swap_eq_one_iff.mpr rfl,one_mul]; exact hp
  intro p hp
  rw [swap_comm i k,← swap_mul_swap_mul_swap hij hik, mul_assoc, mul_assoc]
  exact g _ (h _ (g _ hp))

private def linked (S : Finset (Label n)) (A : Finset (Idx n)) :=
  ∀ i ∈ A, joins S 0 i

private lemma all_perm {S : Finset (Label n)} (hs : (1 : Label n) ∈ S)
    (h : linked S Finset.univ) : S = Finset.univ := by
  refine Finset.eq_univ_of_forall (fun p => ?_)
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact hs
  | swap_mul p i j _ ih =>
    have hi : joins S i 0 := by
      unfold joins; rw [swap_comm]; exact h _ (Finset.mem_univ i)
    exact link hi (h _ (Finset.mem_univ j)) p ih

private def rest (S : Finset (Label n)) (I : Cut n) :=
  (if linked S I.val then n+2 else 2*(n+2)) - I.val.card

private lemma remaining {S : Finset (Label n)} {I : Cut n} {e : Label n}
    (hs : (1 : Label n) ∈ S) (ht : S ≠ Finset.univ)
    (he : e ∈ choices I) (hne : nextPerm S e = S) :
    rest S (grow I e) < rest S I := by
  obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp he).2
  have hb : I.val.card < n+2 := by
    have hp := Finset.card_le_univ (insert (e 1) I.val)
    rw [Finset.card_insert_of_notMem hj,Fintype.card_fin] at hp
    omega
  have hlink : linked S I.val → linked S (insert (e 1) I.val) := by
    intro h k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · refine link (h _ hi) ?_
      intro p hp
      exact hne ▸ (show jumpSwap e * p ∈ nextPerm S e from
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · exact h _ hk
  unfold grow
  by_cases h : ∃ k, k ∉ insert (e 1) I.val
  · erw [dite_eq_left h]
    unfold rest
    dsimp only
    rw [Finset.card_insert_of_notMem hj]
    by_cases h₁ : linked S I.val
    · rw [ite_eq_left h₁,ite_eq_left (hlink h₁)]; omega
    · rw [ite_eq_right h₁]; split <;> omega
  · erw [dite_eq_right h]
    have hfull : insert (e 1) I.val = Finset.univ :=
      Finset.eq_univ_of_forall fun k => Classical.byContradiction (fun hk => h ⟨k,hk⟩)
    have hu : ¬ linked S I.val := fun h' => ht (all_perm hs (hfull ▸ hlink h'))
    have hseed : linked S (seed n).val := by
      intro i hi
      have hi' : i = 0 := Finset.mem_singleton.mp hi
      subst i; intro p hp; rw [swap_eq_one_iff.mpr rfl,one_mul]; exact hp
    unfold rest
    rw [ite_eq_left hseed,ite_eq_right hu]
    omega

private def budget (S : Finset (Label n)) (I : Cut n) :=
  (Fintype.card (Label n) - S.card) * (2*(n+2)+1) + rest S I

private lemma decrease {S : Finset (Label n)} {I : Cut n} {e : Label n}
    (hs : (1 : Label n) ∈ S) (ht : S ≠ Finset.univ) (he : e ∈ choices I) :
    budget (nextPerm S e) (grow I e) < budget S I := by
  by_cases h : nextPerm S e = S
  · rw [h]
    exact Nat.add_lt_add_left (remaining hs ht he h) _
  have hh : S ⊆ nextPerm S e := Finset.subset_union_left
  have hh' : S.card < (nextPerm S e).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hh,Ne.symm h⟩)
  have hm : Fintype.card (Label n) - (nextPerm S e).card + 1 ≤
      Fintype.card (Label n) - S.card := by
    have := Finset.card_le_univ (nextPerm S e)
    omega
  have hp := Nat.mul_le_mul_right (2*(n+2)+1) hm
  rw [Nat.add_mul,one_mul] at hp
  have hr : rest (nextPerm S e) (grow I e) ≤ 2*(n+2) := by
    unfold rest; split <;> omega
  unfold budget
  omega

lemma reached_mono (w : List (Label n)) (S : Finset (Label n)) : S ⊆ reached w S := by
  induction w generalizing S with
  | nil => exact Finset.Subset.refl _
  | cons e w ih => exact Finset.Subset.trans (Finset.subset_union_left) (ih (nextPerm S e))

private lemma enough {l : ℕ} {S : Finset (Label n)} {I : Cut n} {w : List (Label n)}
    (hw : w ∈ words l I) (hs : (1 : Label n) ∈ S) (hb : budget S I < l) :
    reached w S = Finset.univ := by
  induction l generalizing I S w with
  | zero => omega
  | succ l ih =>
    by_cases ht : S = Finset.univ
    · exact Finset.eq_univ_of_forall fun p => reached_mono w S (ht.symm ▸ Finset.mem_univ p)
    rw [words] at hw
    obtain ⟨e,he,hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hw
    exact ih (S := nextPerm S e) ht' (Finset.mem_union_left _ hs)
      (by have := decrease hs ht he; omega)

def permLength (n : ℕ) := (Fintype.card (Label n)+1) * (2*(n+2)+1)

/-- From any point of a growing tree, an arbitrary sufficiently long
admissible block can realize any permutation by retaining selected swaps. -/
theorem reach_all {I : Cut n} {w : List (Label n)} (hw : w ∈ words (permLength n) I) :
    reached w {1} = Finset.univ := by
  apply enough hw (Finset.mem_singleton_self _)
  have hm := Nat.mul_le_mul_right (2*(n+2)+1)
    (Nat.sub_le (Fintype.card (Label n)) ({(1 : Label n)} : Finset _).card)
  unfold budget permLength rest
  rw [Nat.add_mul, one_mul]
  split <;> omega

theorem split_words {a b : ℕ} {I : Cut n} {w : List (Label n)} (h : w ∈ words (a+b) I) :
    ∃ J s t, s ∈ words a I ∧ t ∈ words b J ∧ w = s ++ t := by
  induction a generalizing I w with
  | zero =>
    rw [zero_add] at h
    exact ⟨I,[],w,by simp [words],h,rfl⟩
  | succ a ih =>
    rw [Nat.succ_add,words] at h
    obtain ⟨e,he,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨J,s,t,hs,ht,rfl⟩ := ih ht'
    refine ⟨J,e::s,t,?_,ht,rfl⟩
    rw [words]
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image.mpr ⟨s,hs,rfl⟩⟩

end Shell

end KacRelaxation
