-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SkewRank

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- Permute one spatial component. On a transposition this acts on the
relative velocity by reflection in the plane perpendicular to u. -/
def route (u : V) (p : Label n) : Gas n →ₗ[ℝ] Gas n where
  toFun x i := x i + (inner ℝ u (x (p⁻¹ i) - x i) / inner ℝ u u) • u
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,inner_sub_right,inner_add_right]
    rw [add_sub_add_comm,add_div,add_smul]
    abel
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,inner_sub_right,real_inner_smul_right]
    rw [← mul_sub,mul_div_assoc,smul_add,smul_smul]

theorem route_dot (u : V) (p : Label n) (x : Gas n) (i : Idx n) :
    inner ℝ u (route u p x i) = inner ℝ u (x (p⁻¹ i)) := by
  by_cases h : u = 0
  · simp [h]
  have h0 : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr h
  simp only [route,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,real_inner_smul_right,
    div_mul_cancel₀ _ h0,inner_sub_right]
  ring

theorem route_perp {u v : V} (h : inner ℝ u v = 0) (p : Label n) (x : Gas n) (i : Idx n) :
    inner ℝ u (route v p x i) = inner ℝ u (x i) := by
  simp [route,inner_add_right,real_inner_smul_right,h]

theorem route_comp (u : V) (p q : Label n) (x : Gas n) :
    route u p (route u q x) = route u (p*q) x := by
  funext i
  change route u q x i + (inner ℝ u (route u q x (p⁻¹ i) - route u q x i) / inner ℝ u u) • u =
    x i + (inner ℝ u (x ((p*q)⁻¹ i) - x i) / inner ℝ u u) • u
  rw [inner_sub_right,route_dot,route_dot,mul_inv_rev,Equiv.Perm.mul_apply]
  simp only [route,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_right]
  rw [add_assoc,← add_smul,← add_div]
  congr 3
  ring

theorem route_one (u : V) (x : Gas n) : route u 1 x = x := by
  funext i
  simp [route]

theorem route_cancel (u : V) (p : Label n) (x : Gas n) :
    route u p⁻¹ (route u p x) = x := by
  rw [route_comp,inv_mul_cancel,route_one]

theorem route_dip (u : V) (p : Label n) (i j : Idx n) :
    route u p (dip i j u) = dip (p i) (p j) u := by
  by_cases h : u = 0
  · simp [h]
  have hsingle (k : Idx n) :
      route u p (Pi.single k u) = Pi.single (p k) u := by
    funext r
    simp only [route,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,
      show p⁻¹ r = k ↔ r = p k from p.symm_apply_eq]
    split_ifs <;> simp [h]
  simp only [dip,LinearMap.sub_apply,LinearMap.single_apply,map_sub,hsingle]

theorem route_dip_perp {u v : V} (h : inner ℝ u v = 0) (p : Label n) (i j : Idx n) :
    route u p (dip i j v) = dip i j v := by
  have hsingle (k : Idx n) : route u p (Pi.single k v) = Pi.single k v := by
    funext r
    simp only [route,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,inner_sub_right]
    split_ifs <;> simp [h]
  simp only [dip,LinearMap.sub_apply,LinearMap.single_apply,map_sub,hsingle]

end Shell

end KacRelaxation
