-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelOffer

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

lemma make_frame (hn : 2 ≤ n) (ha : eligible A) (hA : 16 * A.card ≤ n+2) :
    ∃ k, 2 ≤ k ∧ Nonempty (Frame A k) := by
  let k := n - A.card
  have hk : 2 ≤ k := by unfold k; omega
  have hsize : k + 2 + A.card = n+2 := by unfold k; omega
  let S := (Aᶜ : Finset (Idx n))
  have hc : Fintype.card (↥S) = k+2 := by
    have h := Finset.card_compl_add_card A
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    unfold S
    omega
  let e : ↥S ≃ Idx k := Fintype.equivFinOfCardEq hc
  let i : ↥S := ⟨0,Finset.mem_compl.mpr ha.1⟩
  let j : ↥S := ⟨1,Finset.mem_compl.mpr ha.2.1⟩
  let l : ↥S := ⟨2,Finset.mem_compl.mpr ha.2.2⟩
  obtain ⟨h01,h02,h12⟩ := distinct hn
  obtain ⟨p,hi,hj,hl⟩ := place hk (i:=e i) (j:=e j) (k:=e l)
    (e.injective.ne fun h => h01 (congrArg Subtype.val h))
    (e.injective.ne fun h => h02 (congrArg Subtype.val h))
    (e.injective.ne fun h => h12 (congrArg Subtype.val h))
  let t := e.trans p
  let b : Idx n → Idx k := fun x => if hx : x ∈ S then t ⟨x,hx⟩ else 0
  let d : Idx k ↪ Idx n := ⟨fun x => (t.symm x).val,Subtype.val_injective.comp t.symm.injective⟩
  refine ⟨k,hk,⟨⟨d,b,fun x => Finset.mem_compl.mp (t.symm x).property,?_,?_,hsize,?_⟩⟩⟩
  · intro x
    change b (t.symm x).val = x
    simp only [b,dite_eq_left (t.symm x).property,t.apply_symm_apply]
  · intro x hx
    have hx' : x ∈ S := Finset.mem_compl.mpr hx
    simp only [b,dite_eq_left hx']
    exact congrArg Subtype.val (t.symm_apply_apply ⟨x,hx'⟩)
  · exact ⟨congrArg Subtype.val (t.symm_apply_eq.mpr (show (0:Idx k) = t i from hi.symm)),
      congrArg Subtype.val (t.symm_apply_eq.mpr (show (1:Idx k) = t j from hj.symm)),
      congrArg Subtype.val (t.symm_apply_eq.mpr (show (2:Idx k) = t l from hl.symm))⟩

def readout (A : Finset (Idx n)) (v : Gas n) : Data A := fun i => v i.val

lemma readout_meas (A : Finset (Idx n)) : Measurable (readout A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

lemma observed_nonneg (a : Data A) : 0 ≤ observed a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma observed_readout (v : Gas n) (A : Finset (Idx n)) :
    observed (readout A v) = load A v := by
  rw [observed,Finset.univ_eq_attach]
  exact Finset.sum_attach A (fun i => ‖v i‖ ^ 2)

namespace Frame
variable (r : Frame A k)

lemma fill_joint (r : Frame A k) : Measurable (fun z : Data A × Gas k => fill r z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simp only [fill,dite_eq_left hi]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [fill,dite_eq_right hi,variance,used,observed,offset]
    fun_prop

lemma fill_meas (r : Frame A k) (a : Data A) : Measurable (fill r a) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simp only [fill,dite_eq_left hi]
    exact measurable_const
  · simp only [fill,dite_eq_right hi]
    fun_prop

lemma avg_meas (r : Frame A k) {g : Gas n → ℝ} (hg : Measurable g) :
    Measurable (avg r g) := by
  let _ := gas_probability k
  exact ((hg.comp r.fill_joint).stronglyMeasurable.integral_prod_right' (ν := πN k)).measurable

lemma fill_at (a : Data A) (y : Gas k) (i : Idx k) :
    fill r a y (r.inc i) = offset k a + √(variance k a) • y i := by
  simp only [fill, dite_eq_right (r.outside i), r.left]

lemma read_fill (a : Data A) (y : Gas k) : readout A (fill r a y) = a := by
  funext i
  simp only [readout,fill,dite_eq_left i.property]

lemma load_fill (a : Data A) (y : Gas k) : load A (fill r a y) = observed a := by
  rw [← observed_readout,read_fill]

lemma count (r : Frame A k) : Count k + A.card = Count n := by
  unfold Count
  exact_mod_cast r.size

end Frame

end KacRelaxation.Peel
