-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TreeMix

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

abbrev Frame := V ≃ₗᵢ[ℝ] V

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000
local instance complete_op : CompleteSpace Op := by
  unfold Op
  infer_instance
local instance : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op

lemma one_op (v : V) : (1 : Op) v = v := rfl

def angleOp (A : Op) := NormedSpace.exp (A - star A)

lemma angle_zero : angleOp 0 = 1 := by
  unfold angleOp
  erw [star_zero Op,sub_zero,NormedSpace.exp_zero]

theorem angleOp_norm (A : Op) (v : V) : ‖angleOp A v‖ = ‖v‖ := by
  have h : A - star A ∈ skewAdjoint Op := by
    rw [skewAdjoint.mem_iff,star_sub,star_star,neg_sub]
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h) v

def deltaMap (e : Label n) : Gas n →L[ℝ] V :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx n => V) (e 0) -
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx n => V) (e 1)

def halfDip (e : Label n) : V →L[ℝ] Gas n :=
  (1/2 : ℝ) • (dip (e 0) (e 1)).toContinuousLinearMap

def edgeChart (e : Label n) (B : Frame) (A : Op) (x : Gas n) :=
  x + halfDip e (angleOp A (B (deltaMap e x)) - deltaMap e x)

lemma chart_zero (e : Label n) (x : Gas n) :
    edgeChart e (LinearIsometryEquiv.refl ℝ V) 0 x = x := by
  rw [edgeChart,angle_zero,one_op]
  simp

def planeFlip (u : V) : Frame := (Submodule.span ℝ ({u} : Set V))ᗮ.reflection

lemma plane_eq (u v : V) :
    planeFlip u v = v - 2 • ((inner ℝ u v / inner ℝ u u) • u) := by
  rw [planeFlip,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    neg_sub,real_inner_self_eq_norm_sq]
  rfl

lemma chart_flip (e : Label n) (u : V) (x : Gas n) :
    edgeChart e (planeFlip u) 0 x = route u (jumpSwap e) x := by
  have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  have hv (v : V) : (1/2 : ℝ) • (planeFlip u v - v) =
      -(inner ℝ u v / inner ℝ u u) • u := by
    rw [plane_eq,two_smul,neg_smul]
    module
  have hs : edgeChart e (planeFlip u) 0 x =
      x + dip (e 0) (e 1) (-(inner ℝ u (deltaMap e x) / inner ℝ u u) • u) := by
    rw [edgeChart,angle_zero,one_op,← hv]
    rw [map_smul]
    rfl
  rw [hs]
  have hd : deltaMap e x = x (e 0) - x (e 1) := rfl
  funext i
  by_cases hi : i = e 0
  · subst i
    simp [hd,dip,route,jumpSwap,he,inner_sub_right,← neg_div]
  by_cases hj : i = e 1
  · subst i
    simp [hd,dip,route,jumpSwap,he.symm]
  simp [dip,route,jumpSwap,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

open InnerProductSpace

def generator (u v : V) (c : ℝ) : Op := (2*c) • rankOne ℝ v u

lemma generated (e : Label n) (x : Gas n) (u v : V) (c : ℝ) :
    halfDip e ((generator u v c - star (generator u v c)) (deltaMap e x)) =
      c • mixed x (e 0) (e 1) (e 0) (e 1) u v := by
  have hd : deltaMap e x = x (e 0) - x (e 1) := rfl
  rw [generator,star_smul,star_trivial,ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne,hd]
  let d := x (e 0) - x (e 1)
  change (1/2:ℝ) • dip (e 0) (e 1) ((2*c) • (inner ℝ u d • v) - (2*c) • (inner ℝ v d • u)) = _
  simp only [map_sub,map_smul,mixed,d]
  module

lemma angle_derivative (A : Op) :
    HasDerivAt (fun t : ℝ => angleOp (t • A)) (A - star A) 0 := by
  simpa only [angleOp,star_smul,star_trivial,smul_sub,zero_smul,sub_zero,
    NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (A - star A) (0 : ℝ)

lemma chart_derivative (e : Label n) (u v : V) (c : ℝ) (f : ℝ → Gas n)
    (z : Gas n) (h : HasDerivAt f z 0) :
    HasDerivAt (fun t : ℝ => edgeChart e (LinearIsometryEquiv.refl ℝ V)
      (t • generator u v c) (f t))
      (z + c • mixed (f 0) (e 0) (e 1) (e 0) (e 1) u v) 0 := by
  have hd := (deltaMap e).hasFDerivAt.comp_hasDerivAt 0 h
  have ha := (angle_derivative (generator u v c)).clm_apply hd
  have hr := h.add ((halfDip e).hasFDerivAt.comp_hasDerivAt 0 (ha.sub hd))
  erw [zero_smul ℝ (generator u v c),angle_zero,one_op,add_sub_cancel_right] at hr
  rw [← generated]
  exact hr

end Shell

end KacRelaxation
