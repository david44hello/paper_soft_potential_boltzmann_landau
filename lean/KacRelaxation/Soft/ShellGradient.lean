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

private def pairLin (i j : Idx n) (r : ℝ) : V →L[ℝ] Gas n :=
  ContinuousLinearMap.pi fun k : Idx n =>
    if k = j then -(r • ContinuousLinearMap.id ℝ V)
    else if k = i then r • ContinuousLinearMap.id ℝ V
    else 0

private lemma pairLin_apply (i j : Idx n) (r : ℝ) (u : V) (k : Idx n) :
    pairLin i j r u k =
      if k = j then -(r • u) else if k = i then r • u else 0 := by
  change (if k = j then -(r • ContinuousLinearMap.id ℝ V)
    else if k = i then r • ContinuousLinearMap.id ℝ V else 0) u = _
  split_ifs <;> rfl

private lemma pairLin_bound (i j : Idx n) {r : ℝ} (hr : 0 ≤ r) (u : V) :
    ‖pairLin i j r u‖ ≤ r * ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg u))).2
  intro k
  rw [pairLin_apply]
  split_ifs <;>
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      mul_nonneg hr (norm_nonneg u)]

private lemma changePair_affine (x : Gas n) (i j : Idx n) :
    changePair i j x = fun u =>
      changePair i j x 0 + pairLin i j (‖x i - x j‖ / 2) u := by
  funext u k
  simp only [Pi.add_apply, pairLin_apply]
  by_cases hj : k = j
  · subst k
    simp [changePair, post] <;> module
  by_cases hi : k = i
  · subst k
    simp [changePair, post, hj] <;> module
  simp [changePair, hj, hi]

private lemma changePair_incoming (x : Gas n) (i j : Idx n) :
    changePair i j x (‖x i - x j‖⁻¹ • (x i - x j)) = x := by
  have hz : ‖x i - x j‖ • (‖x i - x j‖⁻¹ • (x i - x j)) =
      x i - x j := by
    by_cases hx : x i - x j = 0
    · simp [hx]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have h₁ : post (x i) (x j) (‖x i - x j‖⁻¹ • (x i - x j)) = x i := by
    unfold post
    rw [hz]
    module
  have h₂ : post (x i) (x j) (-(‖x i - x j‖⁻¹ • (x i - x j))) = x j := by
    unfold post
    rw [smul_neg, hz]
    module
  unfold changePair
  rw [h₁, h₂]
  funext k
  by_cases hj : k = j
  · subst k
    rw [Function.update_self]
  rw [Function.update_of_ne hj]
  by_cases hi : k = i
  · subst k
    rw [Function.update_self]
  rw [Function.update_of_ne hi]

private lemma incoming_norm_le (z : V) :
    ‖‖z‖⁻¹ • z‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  by_cases hz : z = 0
  · simp [hz]
  · exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz))

private lemma tangent_bound (a e : V) (ha : ‖a‖ ≤ 1) (he : ‖e‖ = 1) :
    ‖tangent a e‖ ≤ 2 := by
  have hi : ‖inner ℝ a e‖ ≤ 1 := by
    calc
      ‖inner ℝ a e‖ ≤ ‖a‖ * ‖e‖ := norm_inner_le_norm a e
      _ ≤ 1 := by rw [he, mul_one]; exact ha
  calc
    ‖tangent a e‖ ≤ ‖e‖ + ‖inner ℝ a e • a‖ := norm_sub_le _ _
    _ = ‖e‖ + ‖inner ℝ a e‖ * ‖a‖ := by rw [norm_smul]
    _ ≤ 1 + 1 * 1 :=
      add_le_add he.le (mul_le_mul hi ha (norm_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private lemma changePair_hasFDerivAt (x : Gas n) (i j : Idx n) (a : V) :
    HasFDerivAt (changePair i j x) (pairLin i j (‖x i - x j‖ / 2)) a := by
  rw [changePair_affine x i j]
  exact (pairLin i j (‖x i - x j‖ / 2)).hasFDerivAt.const_add
    (changePair i j x 0)

theorem directional_bound (f : Gas n → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Gas n) (i j : Idx n) (h : i ≠ j) {K : ℝ} (hk : 0 ≤ K)
    (hb : ‖fderiv ℝ f x‖ ≤ K) :
    gradSq f i j x ≤ 3 * K^2 * ‖x i-x j‖^2 := by
  let z := x i - x j
  let a := ‖z‖⁻¹ • z
  let L := pairLin i j (‖z‖ / 2)
  have hx : changePair i j x a = x := changePair_incoming x i j
  have hp : HasFDerivAt (changePair i j x) L a :=
    changePair_hasFDerivAt x i j a
  have hf' : HasFDerivAt f (fderiv ℝ f x) (changePair i j x a) := by
    rw [hx]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  have hD : fderiv ℝ (fun ω => f (changePair i j x ω)) a =
      (fderiv ℝ f x).comp L :=
    (hf'.comp a hp).fderiv
  have ha : ‖a‖ ≤ 1 := incoming_norm_le z
  change (∑ k : Fin 3, (fderiv ℝ (fun ω => f (changePair i j x ω)) a
    (tangent a (EuclideanSpace.single k 1))) ^ 2) ≤
      3 * K ^ 2 * ‖z‖ ^ 2
  rw [hD]
  calc
    _ ≤ ∑ _k : Fin 3, (K * ‖z‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      let e : V := EuclideanSpace.single k 1
      let v := tangent a e
      have he : ‖e‖ = 1 := by simp [e]
      have hv : ‖v‖ ≤ 2 := tangent_bound a e ha he
      have hLv : ‖L v‖ ≤ ‖z‖ := by
        calc
          ‖L v‖ ≤ ‖z‖ / 2 * ‖v‖ :=
            pairLin_bound i j (by positivity : 0 ≤ ‖z‖ / 2) v
          _ ≤ ‖z‖ / 2 * 2 :=
            mul_le_mul_of_nonneg_left hv (by positivity)
          _ = ‖z‖ := by ring
      have ht : ‖(fderiv ℝ f x) (L v)‖ ≤ K * ‖z‖ :=
        ((fderiv ℝ f x).le_opNorm (L v)).trans
          (mul_le_mul hb hLv (norm_nonneg _) hk)
      rw [Real.norm_eq_abs] at ht
      change ((fderiv ℝ f x) (L v)) ^ 2 ≤ (K * ‖z‖) ^ 2
      exact sq_le_sq.mpr (ht.trans (le_abs_self _))
    _ = 3 * K ^ 2 * ‖z‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc]

end KacRelaxation.Soft
