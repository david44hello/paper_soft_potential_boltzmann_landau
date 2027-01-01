-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LogTestBound
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.ExteriorEnergy
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def fast (L : ℝ) (v : Gas n) := Finset.univ.filter fun i => L < ‖v i‖^2

def partners (L : ℝ) (v : Gas n) := Finset.univ.filter fun i => ‖v i‖^2 ≤ L/4

def load (A : Finset (Idx n)) (v : Gas n) := ∑ i ∈ A, ‖v i‖^2

def selected (L : ℝ) (A : Finset (Idx n)) : Set (Gas n) :=
  {v | fast L v = A ∧ load A v ≤ 3/2 * Count n}

def piece (L : ℝ) (A : Finset (Idx n)) (f : Gas n → ℝ) := (selected L A).indicator f

@[simp] lemma mem_fast {i : Idx n} : i ∈ fast L v ↔ L < ‖v i‖^2 := by simp [fast]

@[simp] lemma mem_partners {i : Idx n} : i ∈ partners L v ↔ ‖v i‖^2 ≤ L/4 := by
  simp [partners]

lemma load_le (A : Finset (Idx n)) (v : Gas n) : load A v ≤ energy v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)

lemma load_nonneg (A : Finset (Idx n)) (v : Gas n) : 0 ≤ load A v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma load_count (L : ℝ) (v : Gas n) :
    (fast L v).card * L ≤ load (fast L v) v := by
  calc
    _ = ∑ _ ∈ fast L v, L := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ hi => (mem_fast.mp hi).le)

lemma few_fast (hL : 48 ≤ L) (hv : energy v = 3*Count n) :
    16 * (fast L v).card ≤ n+2 := by
  have h := (load_count L v).trans ((load_le _ _).trans_eq hv)
  have h' : 16 * ((fast L v).card : ℝ) ≤ Count n := by
    linarith only [h,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (fast L v).card : (0:ℝ) ≤ _)]
  unfold Count at h'
  exact_mod_cast h'

lemma many_partners (hL : 48 ≤ L) (hv : energy v = 3*Count n) :
    3 * (n+2) ≤ 4 * (partners L v).card := by
  have hf : (partners L v)ᶜ = fast (L/4) v := by ext; simp
  have h := (load_count (L/4) v).trans ((load_le _ _).trans_eq hv)
  have h' : 4 * ((fast (L/4) v).card : ℝ) ≤ Count n := by
    linarith only [h,mul_le_mul_of_nonneg_left hL
      (Nat.cast_nonneg (fast (L/4) v).card : (0:ℝ) ≤ _)]
  have hh : 4 * (fast (L/4) v).card ≤ n + 2 := by unfold Count at h'; exact_mod_cast h'
  have hc := Finset.card_compl_add_card (partners L v)
  rw [hf,Fintype.card_fin] at hc
  omega

lemma fast_meas (L : ℝ) (A : Finset (Idx n)) : MeasurableSet {v | fast L v = A} := by
  have he : {v | fast L v = A} = ⋂ i, {v : Gas n | L < ‖v i‖^2 ↔ i ∈ A} := by
    ext v
    simp [Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ A
  · simp only [hi,iff_true]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
  simp only [hi,iff_false,not_lt]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma load_meas (A : Finset (Idx n)) : Measurable (load A) := by unfold load; fun_prop

lemma selected_meas (L : ℝ) (A : Finset (Idx n)) : MeasurableSet (selected L A) :=
  (fast_meas L A).inter (measurableSet_le (load_meas A) measurable_const)

lemma piece_box (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    Boxed (piece L A f) B := by
  refine ⟨hf.meas.indicator (selected_meas L A),?_⟩
  intro v
  by_cases hv : v ∈ selected L A
  · simpa [piece,hv] using hf.bound v
  rw [piece,indicator_of_notMem hv]
  exact ⟨le_rfl,(hf.bound v).1.trans (hf.bound v).2⟩

end KacRelaxation.Peel
