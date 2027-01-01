-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordRank

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 900000

def tangent (x : Gas n) : Submodule ℝ (Gas n) where
  carrier := {z | centeredTangent x z}
  zero_mem' := by simp [centeredTangent]
  add_mem' := by
    intro p q hp hq
    change centeredTangent x p at hp
    change centeredTangent x q at hq
    change centeredTangent x (p+q)
    simp only [centeredTangent,Pi.add_apply,inner_add_right,Finset.sum_add_distrib,
      hp.1,hp.2,hq.1,hq.2,add_zero,and_self]
  smul_mem' := by
    intro c p hp
    change centeredTangent x p at hp
    change centeredTangent x (c • p)
    simp only [centeredTangent,Pi.smul_apply,real_inner_smul_right,← Finset.smul_sum,
      ← Finset.mul_sum,hp.1,hp.2,smul_zero,mul_zero,and_self]

lemma right_slice_of_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : Gas n} (D : E →L[ℝ] Gas n)
    (hd : ∀ z, centeredTangent x z → ∃ a, D a = z) :
    ∃ (Q : Gas n →L[ℝ] tangent x) (L : tangent x →L[ℝ] E),
      (∀ z : tangent x, Q z = z) ∧ (∀ z, Q (D (L z)) = z) := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl (tangent x)
  let Q := (tangent x).projectionOnto W hW
  have hQ (z : tangent x) : Q z = z := Submodule.projectionOnto_apply_left hW z
  let T := Q.comp D.toLinearMap
  have ht : Function.Surjective T := by
    intro z
    obtain ⟨a,ha⟩ := hd z z.property
    refine ⟨a,?_⟩
    change Q (D a) = z
    rw [ha,hQ]
  obtain ⟨L,hl⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  exact ⟨Q.toContinuousLinearMap,L.toContinuousLinearMap,hQ,
    fun z => DFunLike.congr_fun hl z⟩

def squareJac {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (Q : F →L[ℝ] H) (L : H →L[ℝ] E) (D : E →L[ℝ] F) : ℝ :=
  LinearMap.det ((Q.comp (D.comp L)).toLinearMap)

theorem unit_minor {x : Gas n} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →L[ℝ] Gas n)
    (hd : ∀ z, centeredTangent x z → ∃ a, D a = z) :
    ∃ (Q : Gas n →L[ℝ] tangent x) (L : tangent x →L[ℝ] E),
      (∀ z : tangent x, Q z = z) ∧ squareJac Q L D = 1 := by
  obtain ⟨Q,L,hq,hl⟩ := right_slice_of_rank D hd
  refine ⟨Q,L,hq,?_⟩
  unfold squareJac
  rw [show (Q.comp (D.comp L)).toLinearMap = LinearMap.id from LinearMap.ext hl,
    LinearMap.det_id]

end Shell

end KacRelaxation
