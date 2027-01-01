-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

namespace PairDirection
variable {n : ℕ}
def pairVel (i j : Idx n) : V →L[ℝ] Gas n :=
  ContinuousLinearMap.pi fun k : Idx n =>
    if k = j then -(ContinuousLinearMap.id ℝ V)
    else if k = i then ContinuousLinearMap.id ℝ V else 0

lemma pairVel_apply (i j : Idx n) (v : V) (k : Idx n) :
    pairVel i j v k = if k = j then -v else if k = i then v else 0 := by
  change ((if k = j then -(ContinuousLinearMap.id ℝ V)
    else if k = i then ContinuousLinearMap.id ℝ V else 0) : V →L[ℝ] V) v = _
  split_ifs <;> rfl

lemma pairVel_swap (i j : Idx n) (hij : i ≠ j) (v : V) :
    pairVel j i v = -(pairVel i j v) := by
  funext k
  simp only [pairVel_apply, Pi.neg_apply]
  by_cases hi : k = i
  · subst k
    simp [hij]
  by_cases hj : k = j
  · subst k
    simp [hij.symm]
  simp [hi, hj]

def pairLinear (i j : Idx n) (r : ℝ) : V →L[ℝ] Gas n :=
  (1 / 2 : ℝ) • (r • pairVel i j)

lemma pairLinear_apply (i j : Idx n) (r : ℝ) (v : V) :
    pairLinear i j r v = (1 / 2 : ℝ) • (r • pairVel i j v) := rfl

lemma pair_affine (i j : Idx n) (x : Gas n) :
    changePair i j x = fun a =>
      changePair i j x 0 + pairLinear i j ‖x i - x j‖ a := by
  funext a k
  simp only [Pi.add_apply, pairLinear_apply,
    Pi.smul_apply, pairVel_apply]
  by_cases hj : k = j
  · subst k
    simp [changePair, post, smul_add]
  by_cases hi : k = i
  · subst k
    simp [changePair, post, hj, smul_add]
  simp [changePair, hi, hj]

lemma pair_smooth (i j : Idx n) (x : Gas n) :
    ContDiff ℝ (⊤ : ℕ∞) (changePair i j x) := by
  rw [pair_affine i j x]
  exact contDiff_const.add (pairLinear i j ‖x i - x j‖).contDiff

lemma pair_fderiv (u : Gas n → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx n) (x : Gas n) (a v : V) :
    fderiv ℝ (fun b => u (changePair i j x b)) a v =
      fderiv ℝ u (changePair i j x a) (pairLinear i j ‖x i - x j‖ v) := by
  let L := pairLinear i j ‖x i - x j‖
  have hL : HasFDerivAt L L a := L.hasFDerivAt
  have hc : HasFDerivAt (changePair i j x) L a := by
    rw [pair_affine i j x]
    exact hL.const_add (changePair i j x 0)
  have hdu : Differentiable ℝ u := hu.differentiable (by simp)
  have h := (hdu (changePair i j x a)).hasFDerivAt.comp a hc
  exact DFunLike.congr_fun h.fderiv v

lemma radial_cancel (z : V) :
    ‖z‖ • (‖z‖⁻¹ • z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

lemma half_sum_diff (v w : V) :
    (1 / 2 : ℝ) • (v + w + (v - w)) = v := by
  have h : v + w + (v - w) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

lemma pair_self (i j : Idx n) (x : Gas n) :
    changePair i j x (‖x i - x j‖⁻¹ • (x i - x j)) = x := by
  have h₁ : post (x i) (x j) (‖x i - x j‖⁻¹ • (x i - x j)) = x i := by
    unfold post
    rw [radial_cancel, half_sum_diff]
  have h₂ : post (x i) (x j) (-(‖x i - x j‖⁻¹ • (x i - x j))) = x j := by
    unfold post
    rw [smul_neg, radial_cancel, neg_sub, add_comm (x i) (x j), half_sum_diff]
  simp only [changePair, h₁, h₂]
  funext k
  by_cases hj : k = j
  · subst k
    simp
  by_cases hi : k = i
  · subst k
    simp [hj]
  simp [hi, hj]

end PairDirection

end KacRelaxation.Soft
