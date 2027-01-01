-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastEdge
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- A centered displacement supported on two particles. -/
def dip (i j : Idx n) : V →ₗ[ℝ] Gas n :=
  LinearMap.single ℝ (fun _ : Idx n => V) i - LinearMap.single ℝ (fun _ : Idx n => V) j

def mixed (x : Gas n) (i j k l : Idx n) (u v : V) : Gas n :=
  inner ℝ u (x i - x j) • dip k l v - inner ℝ v (x k - x l) • dip i j u

def axis (r : Fin 3) : V := EuclideanSpace.single r 1

lemma axis_dot (r : Fin 3) (v : V) : inner ℝ (axis r) v = v r := by
  simp [axis,EuclideanSpace.inner_single_left]

lemma axis_perp (r s : Fin 3) (h : r ≠ s) : inner ℝ (axis r) (axis s) = 0 := by
  rw [axis_dot]
  simp [axis,h]

lemma diag_perp (r s : Fin 3) :
    inner ℝ (axis r + axis s) (axis r - axis s) = 0 := by
  rw [inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_comm (axis s) (axis r)]
  simp [axis,EuclideanSpace.inner_single_left]

private lemma anchor {x : Gas n} (hx : x ∈ shellSet n) :
    ∃ i j : Idx n, ∃ r : Fin 3, (x i - x j) r ≠ 0 := by
  obtain ⟨e,_,he⟩ := fast_edge x hx (seed n)
  refine ⟨e 0,e 1,?_⟩
  by_contra! h
  have hz : x (e 0) - x (e 1) = 0 := by ext r; exact h r
  change 1/2 ≤ ‖x (e 0) - x (e 1)‖ at he
  rw [hz,norm_zero] at he
  norm_num at he

/-- Arbitrary perpendicular tests on two independently chosen pairs force
a common multiplier, even at configurations supported on a single axis. -/
lemma axis_multiplier {x : Gas n} (hx : x ∈ shellSet n) (D : Module.Dual ℝ (Gas n))
    (hd : ∀ i j k l u v, inner ℝ u v = 0 → D (mixed x i j k l u v) = 0) :
    ∃ c : ℝ, ∀ k l r, D (dip k l (axis r)) = c * (x k - x l) r := by
  obtain ⟨i,j,r,hr⟩ := anchor hx
  let c := D (dip i j (axis r)) / (x i - x j) r
  have he : D (dip i j (axis r)) = c * (x i - x j) r := (div_mul_cancel₀ _ hr).symm
  have off (s : Fin 3) (hs : r ≠ s) (k l : Idx n) :
      D (dip k l (axis s)) = c * (x k - x l) s := by
    have ht := hd i j k l _ _ (axis_perp r s hs)
    simp only [mixed,axis_dot,map_sub,map_smul,smul_eq_mul,he] at ht
    apply mul_left_cancel₀ hr
    linarith only [ht]
  refine ⟨c,fun k l t => ?_⟩
  by_cases ht : r = t
  · subst t
    obtain ⟨s,hs⟩ := exists_ne r
    have h := hd i j k l _ _ (diag_perp r s)
    have h' := hd i j k l _ _ (axis_perp s r hs)
    simp only [mixed,inner_add_left,inner_sub_left,axis_dot,map_sub,map_add,map_smul,
      smul_eq_mul,he,off s hs.symm] at h h'
    apply mul_left_cancel₀ hr
    linarith only [h,h']
  · exact off t ht k l

lemma dip_multiplier {x : Gas n} (hx : x ∈ shellSet n) (D : Module.Dual ℝ (Gas n))
    (hd : ∀ i j k l u v, inner ℝ u v = 0 → D (mixed x i j k l u v) = 0) :
    ∃ c : ℝ, ∀ i j v, D (dip i j v) = c * inner ℝ v (x i - x j) := by
  obtain ⟨c,hc⟩ := axis_multiplier hx D hd
  refine ⟨c,fun i j v => ?_⟩
  have he : ∑ r, v r • axis r = v := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,axis] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [← he,map_sum,map_sum,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,hc,real_inner_smul_left,axis_dot]
  ring

lemma dip_expand (z : Gas n) (hz : ∑ i, z i = 0) :
    ∑ i, dip i 0 (z i) = z := by
  simp only [dip,LinearMap.sub_apply,Finset.sum_sub_distrib]
  rw [← map_sum,hz,map_zero,sub_zero]
  exact LinearMap.sum_single_apply _ _

/-- If a subspace contains every mixed velocity, it contains the entire
tangent space of the energy and momentum shell, without a genericity condition. -/
theorem tangent_le {x z : Gas n} (hx : x ∈ shellSet n) (hz : centeredTangent x z)
    (W : Submodule ℝ (Gas n))
    (hw : ∀ i j k l u v, inner ℝ u v = 0 → mixed x i j k l u v ∈ W) : z ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W z).mp
  intro D hd
  obtain ⟨c,hc⟩ := dip_multiplier hx D (fun i j k l u v huv =>
    (Submodule.mem_dualAnnihilator D).mp hd _ (hw i j k l u v huv))
  rw [← dip_expand z hz.1,map_sum]
  simp_rw [hc,real_inner_comm (_ - _) (z _),inner_sub_left]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hz.2,← inner_sum,hz.1,inner_zero_right]
  ring

end Shell

end KacRelaxation
