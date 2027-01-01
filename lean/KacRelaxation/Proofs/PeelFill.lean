-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelFrame

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

namespace Frame

def extend (r : Frame A k) (p : Equiv.Perm (Idx k)) : Idx n → Idx n :=
  fun i => if i ∈ A then i else r.inc (p (r.back i))

lemma extend_inv (r : Frame A k) (p : Equiv.Perm (Idx k)) :
    Function.LeftInverse (r.extend p.symm) (r.extend p) := by
  intro i
  by_cases hi : i ∈ A
  · simp [extend,hi]
  simp only [extend,ite_eq_right hi,ite_eq_right (r.outside _),r.left,p.symm_apply_apply,r.right i hi]

def lift (r : Frame A k) (p : Equiv.Perm (Idx k)) : Equiv.Perm (Idx n) :=
  ⟨r.extend p,r.extend p.symm,r.extend_inv p,r.extend_inv p.symm⟩

lemma fill_perm (r : Frame A k) (p : Equiv.Perm (Idx k)) (a : Data A) (y : Gas k) :
    fill r a (y ∘ p) = fill r a y ∘ r.lift p := by
  funext i
  change fill r a (y ∘ p) i = fill r a y (r.extend p i)
  by_cases h : i ∈ A
  · simp [extend,h,fill]
  simp only [extend,ite_eq_right h,fill,dite_eq_right h,Function.comp_apply,
    dite_eq_right (r.outside _),r.left]

lemma slice_inv (r : Frame A k) (hs : invariant f) (L : ℝ) (a : Data A) :
    invariant (fun y => piece L A f (fill r a y)) := by
  intro p y
  have hA : (r.lift p).finsetCongr A = A := by
    ext x
    rw [Equiv.finsetCongr_apply,Finset.mem_map_equiv]
    change r.extend p.symm x ∈ A ↔ x ∈ A
    by_cases hx : x ∈ A <;> simp [extend,hx,r.outside]
  have hh := selected_perm (r.lift p) A L (fill r a y)
  rw [hA] at hh
  dsimp only
  rw [r.fill_perm]
  unfold piece
  by_cases h : fill r a y ∈ selected L A
  · rw [indicator_of_mem (hh.mpr h),indicator_of_mem h,hs (r.lift p)]
  rw [indicator_of_notMem (mt hh.mp h),indicator_of_notMem h]

lemma at_three (r : Frame A k) (a : Data A) (y : Gas k) :
    fill r a y 0 = offset k a + √(variance k a) • y 0 ∧
    fill r a y 1 = offset k a + √(variance k a) • y 1 ∧
    fill r a y 2 = offset k a + √(variance k a) • y 2 :=
  ⟨r.start.1 ▸ r.fill_at a y 0, r.start.2.1 ▸ r.fill_at a y 1, r.start.2.2 ▸ r.fill_at a y 2⟩

lemma mean_fill (r : Frame A k) (a : Data A) (y : Gas k) :
    tripleMean (fill r a y) = offset k a + √(variance k a) • tripleMean y := by
  obtain ⟨h0,h1,h2⟩ := r.at_three a y
  rw [tripleMean,h0,h1,h2,tripleMean]
  module

lemma energy_fill (r : Frame A k) {a : Data A} (ht : 0 ≤ variance k a) (y : Gas k) :
    tripleEnergy (fill r a y) = variance k a * tripleEnergy y := by
  obtain ⟨h0,h1,h2⟩ := r.at_three a y
  let x := fill r a y
  change ‖x 0 - tripleMean x‖^2 + ‖x 1 - tripleMean x‖^2 + ‖x 2 - tripleMean x‖^2 = _
  dsimp only [x]
  rw [h0,h1,h2,r.mean_fill]
  simp only [add_sub_add_left_eq_sub,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    sq_sqrt ht,← mul_add]
  rfl

lemma scale_fill (r : Frame A k) {a : Data A} (ht : 0 ≤ variance k a) (y : Gas k) :
    scale (fill r a y) = √(variance k a) * scale y := by
  rw [scale,scale,r.energy_fill ht,mul_div_assoc,sqrt_mul ht]

end Frame

lemma Frame.redraw_fill (r : Frame A k) {a : Data A} (ht : 0 ≤ variance k a)
    (y : Gas k) (z : Gas 1) :
    fill r a (redraw y z) = redraw (fill r a y) z := by
  funext i
  by_cases hi : i ∈ A
  · have h0 : i ≠ 0 := fun h => r.outside 0 ((h.trans r.start.1.symm) ▸ hi)
    have h1 : i ≠ 1 := fun h => r.outside 1 ((h.trans r.start.2.1.symm) ▸ hi)
    have h2 : i ≠ 2 := fun h => r.outside 2 ((h.trans r.start.2.2.symm) ▸ hi)
    simp [redraw,h0,h1,h2,fill,hi]
  rw [← r.right i hi,r.fill_at]
  have h0 : r.inc (r.back i) = 0 ↔ r.back i = 0 := by
    rw [← r.start.1,r.inc.injective.eq_iff]
  have h1 : r.inc (r.back i) = 1 ↔ r.back i = 1 := by
    rw [← r.start.2.1,r.inc.injective.eq_iff]
  have h2 : r.inc (r.back i) = 2 ↔ r.back i = 2 := by
    rw [← r.start.2.2,r.inc.injective.eq_iff]
  simp only [redraw,h0,h1,h2,r.mean_fill,r.scale_fill ht,r.fill_at]
  split_ifs <;> simp only [smul_add,smul_smul,add_assoc]

lemma Frame.gap_fill (r : Frame A k) {a : Data A} (ht : 0 ≤ variance k a)
    (y : Gas k) (f : Gas n → ℝ) :
    gap (fun x => f (fill r a x)) y = gap f (fill r a y) := by
  simp only [gap,r.redraw_fill ht]

end KacRelaxation.Peel
