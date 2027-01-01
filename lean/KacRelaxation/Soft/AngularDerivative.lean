-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PairDirection
public import KacRelaxation.Soft.Euclid

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open PairDirection
variable {n : ℕ} {i j : Idx n}

theorem tangent_dual (a v z : V) :
    inner ℝ z (tangent a v) = inner ℝ (tangent a z) v := by
  rw [tangent,tangent,inner_sub_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_comm z a,mul_comm]

theorem tangent_scaling (a v : V) (t : ℝ) : tangent a (t • v) = t • tangent a v := by
  rw [tangent,tangent,real_inner_smul_right,smul_sub,smul_smul]

theorem proj_bounded (i j : Idx n) : boundedLinear (projDiff i j) := by
  refine ⟨?_,?_,4,?_⟩
  · unfold Function.uncurry projDiff tangent
    fun_prop
  · intro x
    constructor
    · intro z w
      simp only [projDiff,Pi.add_apply,add_sub_add_comm,tangent,inner_add_right,add_smul]
    · intro t z
      simp only [projDiff,Pi.smul_apply,← smul_sub,tangent_scaling]
  intro x z
  let a := ‖x i - x j‖⁻¹ • (x i - x j)
  have ha : ‖a‖ ≤ 1 := by
    by_cases h : x i - x j = 0
    · simp [a,h]
    simp [a,norm_smul,Real.norm_eq_abs,abs_of_nonneg,norm_ne_zero_iff.mpr h]
  have hv : ‖z i - z j‖ ≤ 2 * ‖z‖ := by
    linarith [norm_sub_le (z i) (z j),norm_le_pi_norm z i,norm_le_pi_norm z j]
  change ‖(z i - z j) - inner ℝ a (z i - z j) • a‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  have h1 := norm_inner_le_norm (𝕜:=ℝ) a (z i - z j)
  have h2 := h1.trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have h3 := (mul_le_of_le_one_right (norm_nonneg (inner ℝ a (z i-z j))) ha).trans h2
  linarith

lemma fderiv_pair {u : Gas n → ℝ} {G : Gas n → Gas n}
    (hg : represents u G) (h : i ≠ j) (x : Gas n) (z : V) :
    fderiv ℝ u x (pairLinear i j ‖x i-x j‖ z) =
      ‖x i-x j‖ / 2 * inner ℝ (G x i - G x j) z := by
  rw [hg]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Idx n)))]
  · rw [Finset.sum_pair h]
    simp only [pairLinear_apply,Pi.smul_apply,pairVel_apply,ite_eq_right h,
      ite_true,real_inner_smul_right,inner_neg_right,inner_sub_left]
    ring
  · intro k _ hk
    have h1 : k ≠ i := fun e => hk (by simp [e])
    have h2 : k ≠ j := fun e => hk (by simp [e])
    simp [pairLinear_apply,Pi.smul_apply,pairVel_apply,h1,h2]

lemma angular_gradient {u : Gas n → ℝ} {G : Gas n → Gas n} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hg : represents u G) (h : i ≠ j) (x : Gas n) :
    gradSq u i j x = (‖x i-x j‖/2)^2 * ‖projDiff i j x (G x)‖^2 := by
  have he (v : V) (k : Fin 3) :
      inner ℝ v (EuclideanSpace.single k 1) = v k := by
    simp [EuclideanSpace.inner_single_right]
  simp only [gradSq,pair_fderiv u hu,pair_self,fderiv_pair hg h,tangent_dual,he,mul_pow,
    ← Finset.mul_sum,projDiff]
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma smooth_observation {u : Gas n → ℝ} {G : Gas n → Gas n} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hg : represents u G) (γ ε : ℝ) :
    angularForm γ 1 ε u =
      ∑ i, ∑ j ∈ Finset.Ioi i, observation (projDiff i j) (radialCoeff γ ε i j) G := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_Ioi.mp hj).ne
  unfold observation
  simp only [angular_gradient hu hg h,one_mul,radialCoeff,mul_assoc]

end KacRelaxation.Soft
