-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem change_relabel (e : Equiv.Perm (Idx n)) (i j : Idx n) (x : Gas n) (a : V) :
    changePair i j (x ∘ e) a = changePair (e i) (e j) x a ∘ e := by
  funext k
  by_cases hj : k = j
  · subst k
    simp only [changePair, Function.comp_apply, Function.update_self]
  · by_cases hi : k = i
    · subst k
      simp only [changePair, Function.comp_apply, Function.update_of_ne hj,
        Function.update_of_ne (e.injective.ne hj), Function.update_self]
    · simp only [changePair, Function.comp_apply, Function.update_of_ne hj,
        Function.update_of_ne hi, Function.update_of_ne (e.injective.ne hj),
        Function.update_of_ne (e.injective.ne hi)]

theorem change_flip (i j : Idx n) (h : i ≠ j) (x : Gas n) (a : V) :
    changePair j i x a = changePair i j x (-a) := by
  have hp (u : V) : post (x j) (x i) u = post (x i) (x j) u := by
    unfold post
    rw [add_comm (x j) (x i), norm_sub_rev (x j) (x i)]
  funext k
  by_cases hi : k = i
  · subst k
    simp only [changePair, Function.update_self, Function.update_of_ne h, hp]
  · by_cases hj : k = j
    · subst k
      simp only [changePair, Function.update_self, Function.update_of_ne h.symm,
        hp, neg_neg]
    · simp only [changePair, Function.update_of_ne hi, Function.update_of_ne hj]

private lemma pair_neg_fderiv (g : V → ℝ) (a v : V) :
    fderiv ℝ (fun w : V => g (-w)) (-a) v = -(fderiv ℝ g a v) := by
  let N : V →L[ℝ] V := -ContinuousLinearMap.id ℝ V
  have hN (y : V) : N y = -y := rfl
  change fderiv ℝ (g ∘ N) (-a) v = -(fderiv ℝ g a v)
  by_cases hg : DifferentiableAt ℝ g a
  · have he : HasFDerivAt g (fderiv ℝ g a) (N (-a)) := by
      rw [hN, neg_neg]
      exact hg.hasFDerivAt
    have hc : HasFDerivAt (g ∘ N) ((fderiv ℝ g a).comp N) (-a) :=
      he.comp (-a) N.hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hN, map_neg]
  · have hn : ¬ DifferentiableAt ℝ (g ∘ N) (-a) := by
      intro hd
      apply hg
      have hd' : DifferentiableAt ℝ (g ∘ N) (N a) := by
        rw [hN]
        exact hd
      have hc : DifferentiableAt ℝ ((g ∘ N) ∘ N) a :=
        hd'.comp a N.hasFDerivAt.differentiableAt
      simpa only [Function.comp_def, hN, neg_neg] using hc
    rw [fderiv_zero_of_not_differentiableAt hn,
      fderiv_zero_of_not_differentiableAt hg]
    simp

private lemma pair_tangent_neg (a v : V) :
    tangent (-a) v = tangent a v := by
  unfold tangent
  rw [inner_neg_left, neg_smul, smul_neg, neg_neg]

theorem grad_flip (i j : Idx n) (h : i ≠ j) (f : Gas n → ℝ) (x : Gas n) :
    gradSq f j i x = gradSq f i j x := by
  have hd : ‖x j - x i‖⁻¹ • (x j - x i) = -(‖x i - x j‖⁻¹ • (x i - x j)) := by
    rw [norm_sub_rev (x j) (x i), ← smul_neg, neg_sub]
  simp only [gradSq, change_flip i j h, hd, pair_tangent_neg]
  apply Finset.sum_congr rfl
  intro k _
  rw [pair_neg_fderiv (fun w : V => f (changePair i j x w)), neg_sq]

theorem grad_relabel (e : Equiv.Perm (Idx n)) (i j : Idx n) (f : Gas n → ℝ) (x : Gas n) :
    gradSq f i j (x ∘ e) = gradSq (fun y => f (y ∘ e)) (e i) (e j) x := by
  simp only [gradSq, Function.comp_apply, change_relabel]

end KacRelaxation.Soft
