-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.GasHeat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n}

private def distanceSq (i j : Idx n) : Field n := fun x => ‖x i - x j‖^2

private lemma lap_distance (h : Diffusion C) (i j : Idx n) (hij : i ≠ j) :
    C.regular (stationary (distanceSq i j)) ∧
      ∀ᵐ x ∂πN n, C.lap (distanceSq i j) x =
        12 - 2*(1-1/Count n)*distanceSq i j x := by
  let a := fun k : Idx n => (if i = k then 1 else 0 : ℝ) - (if j = k then 1 else 0 : ℝ)
  have h0 : (∑ k, a k) = 0 := by simp [a,Finset.sum_sub_distrib]
  have h2 : (∑ k, (a k)^2) = 2 := by
    have ht (k : Idx n) : (a k)^2 =
        (if i = k then 1 else 0 : ℝ) + (if j = k then 1 else 0 : ℝ) := by
      by_cases hi : i = k
      · subst k; simp [a,hij.symm]
      by_cases hj : j = k <;> simp [a,hi,hj]
    simp [ht,Finset.sum_add_distrib]
    <;> norm_num
  have he : (fun x : Gas n => ‖∑ k, a k • x k‖^2) = distanceSq i j := by
    funext x
    simp [distanceSq,a,sub_smul,Finset.sum_sub_distrib,ite_smul]
  have hq := h.squares a h0
  dsimp only at hq
  rw [he,h2] at hq
  refine ⟨hq.1,?_⟩
  filter_upwards [hq.2] with x hx
  have hn : 0 < Count n := by unfold Count; positivity
  have hex : ‖∑ k, a k • x k‖^2 = distanceSq i j x := congrFun he x
  rw [hx,hex]
  field_simp
  <;> ring

private lemma triple_distances (x : Gas n) :
    tripleEnergy x = (1/3:ℝ) * (distanceSq 0 1 x + distanceSq 0 2 x + distanceSq 1 2 x) := by
  let m := tripleMean x
  let a := x 0 - m
  let b := x 1 - m
  let c := x 2 - m
  have hc : c = -(a+b) := by dsimp [a,b,c,m,tripleMean]; module
  have he : tripleEnergy x = ‖a‖^2 + ‖b‖^2 + ‖c‖^2 := rfl
  have h01 : x 0 - x 1 = a - b := by dsimp [a,b]; abel
  have h02 : x 0 - x 2 = a - c := by dsimp [a,c]; abel
  have h12 : x 1 - x 2 = b - c := by dsimp [b,c]; abel
  unfold distanceSq
  have halg (u v : V) : ‖u‖^2 + ‖v‖^2 + ‖-(u+v)‖^2 =
      (1/3:ℝ) * (‖u-v‖^2 + ‖u - -(u+v)‖^2 + ‖v - -(u+v)‖^2) := by
    simp only [norm_sub_sq_real, norm_neg, norm_add_sq_real, inner_neg_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  rw [he,h01,h02,h12,hc]
  exact halg a b

theorem Diffusion.projection (h : Diffusion C) :
    C.regular (stationary weight) ∧ C.lap weight =ᵐ[πN n] drift := by
  have hn := h.size
  have hv2 : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n+2 by omega)
  have hv1 : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n+2 by omega)
  have hv0 : (0 : Idx n).val = 0 := rfl
  have h02 : (0 : Idx n) ≠ 2 := fun e => by have := congrArg Fin.val e; omega
  have h12 : (1 : Idx n) ≠ 2 := fun e => by have := congrArg Fin.val e; omega
  obtain ⟨ha,ha'⟩ := lap_distance h 0 1 Fin.zero_ne_one
  obtain ⟨hb,hb'⟩ := lap_distance h 0 2 h02
  obtain ⟨hc,hc'⟩ := lap_distance h 1 2 h12
  obtain ⟨hd,hd'⟩ := h.affine _ _ ha hb 1 1
  obtain ⟨he,he'⟩ := h.affine _ _ hd hc 1 1
  obtain ⟨hf,hf'⟩ := h.affine _ _ h.one.1 he 13 (1/3)
  simp only [one_mul,mul_one] at hd' he' hf hf'
  have hw : (weight : Field n) = fun x => 13 + 1/3 *
      (distanceSq 0 1 x + distanceSq 0 2 x + distanceSq 1 2 x) := by
    funext x
    rw [weight,triple_distances]
  rw [hw]
  refine ⟨hf,?_⟩
  filter_upwards [h.one.2,ha',hb',hc',hd',he',hf'] with x h0 hx hy hz hd he hf
  rw [hf,he,hd,hx,hy,hz,h0,drift,triple_distances]
  ring

end KacRelaxation.Triples
