-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.GasHeat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ}

private def center3 (x : Gas n) : Gas n := fun i => x i - tripleMean x

private lemma sum_center (x : Gas n) : center3 x 0 + center3 x 1 + center3 x 2 = 0 := by
  dsimp [center3,tripleMean]
  module

private lemma center_dot (g z : Gas n) (hz : z 0 + z 1 + z 2 = 0) :
    innerThree (center3 g) z = innerThree g z := by
  have h : inner ℝ (tripleMean g) (z 0) + inner ℝ (tripleMean g) (z 1) +
      inner ℝ (tripleMean g) (z 2) = 0 := by
    rw [← inner_add_right,← inner_add_right,hz,inner_zero_right]
  simp only [innerThree,center3,inner_sub_left]
  linarith

private lemma dot_self (g : Gas n) : innerThree g g = tripleSq g := by
  simp only [innerThree,tripleSq,real_inner_self_eq_norm_sq]

private lemma projection_coeff (x g : Gas n) :
    innerThree (center3 x) (center3 g) / tripleEnergy x * tripleEnergy x =
      innerThree (center3 x) (center3 g) := by
  by_cases h : tripleEnergy x = 0
  · have ht : ‖center3 x 0‖^2 + ‖center3 x 1‖^2 + ‖center3 x 2‖^2 = 0 := h
    have h0 : center3 x 0 = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖center3 x 1‖,sq_nonneg ‖center3 x 2‖])
    have h1 : center3 x 1 = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖center3 x 0‖,sq_nonneg ‖center3 x 2‖])
    have h2 : center3 x 2 = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖center3 x 0‖,sq_nonneg ‖center3 x 1‖])
    simp [innerThree,h0,h1,h2]
  exact div_mul_cancel₀ _ h

theorem grad_vertical (x g : Gas n) : vertical x (angularGrad x g) := by
  let d := innerThree (center3 x) (center3 g) / tripleEnergy x
  have he (i : Idx n) : angularGrad x g i = center3 g i - d • center3 x i := rfl
  have hz : angularGrad x g 0 + angularGrad x g 1 + angularGrad x g 2 = 0 := by
    simp only [he]
    rw [sub_add_sub_comm,sub_add_sub_comm,← smul_add,← smul_add,sum_center,sum_center]
    simp
  refine ⟨hz,?_⟩
  rw [← center_dot x _ hz]
  have hle : innerThree (center3 x) (angularGrad x g) =
      innerThree (center3 x) (center3 g) - d * innerThree (center3 x) (center3 x) := by
    simp only [innerThree,he,inner_sub_right,real_inner_smul_right]
    ring
  rw [hle,dot_self,show tripleSq (center3 x) = tripleEnergy x from rfl]
  exact sub_eq_zero.mpr (projection_coeff x g).symm

theorem grad_represent (x g z : Gas n) (hz : vertical x z) :
    innerThree (angularGrad x g) z = innerThree g z := by
  let d := innerThree (center3 x) (center3 g) / tripleEnergy x
  have he (i : Idx n) : angularGrad x g i = center3 g i - d • center3 x i := rfl
  calc
    _ = innerThree (center3 g) z - d*innerThree (center3 x) z := by
      simp only [innerThree,he,inner_sub_left,real_inner_smul_left]
      ring
    _ = _ := by rw [center_dot g z hz.1,center_dot x z hz.1,hz.2,mul_zero,sub_zero]

theorem vertical_eq (x g : Gas n) : verticalSquare x g = orbitSquare x g := by
  let p := angularGrad x g
  have hv := grad_vertical x g
  have he : innerThree g p = tripleSq p :=
    (grad_represent x g p hv).symm.trans (dot_self p)
  have hm : IsGreatest {a : ℝ | ∃ z, vertical x z ∧ a = 2 * innerThree g z - tripleSq z}
      (tripleSq p) := by
    refine ⟨⟨p,hv,by rw [he]; ring⟩,?_⟩
    rintro a ⟨z,hz,rfl⟩
    rw [← grad_represent x g z hz]
    change 2 * innerThree p z - tripleSq z ≤ tripleSq p
    have hnorm (i : Idx n) := norm_sub_sq_real (p i) (z i)
    simp only [innerThree,tripleSq]
    linarith only [hnorm 0, hnorm 1, hnorm 2, sq_nonneg ‖p 0-z 0‖,
      sq_nonneg ‖p 1-z 1‖,sq_nonneg ‖p 2-z 2‖]
  exact hm.csSup_eq

theorem verticalInfo_eq (C : Calculus n) (f : Field n) : verticalInfo C f = orbit C f := by
  funext x
  rw [verticalInfo,orbit,vertical_eq]

theorem HeatPair.invariant {C : Calculus n} {F G : Curve n} (hp : HeatPair C F G)
    (t : ℝ) (ht : 0 < t) : ∀ᵐ x ∂πN n, ∀ i : Idx n,
    (i = 0 ∨ i = 1 ∨ i = 2) → angularGrad x (logGrad C (G t) x) i = 0 := by
  filter_upwards [hp.constant_on_fibers t ht] with x hx
  let g := logGrad C (G t) x
  let p := angularGrad x g
  have hv := grad_vertical x g
  have he : tripleSq p = 0 := (dot_self p).symm.trans
    ((grad_represent x g p hv).trans (hx p hv))
  unfold tripleSq at he
  intro i hi
  change p i = 0
  apply norm_eq_zero.mp
  rcases hi with rfl|rfl|rfl <;>
    nlinarith [sq_nonneg ‖p 0‖,sq_nonneg ‖p 1‖,sq_nonneg ‖p 2‖]

end KacRelaxation.Triples
