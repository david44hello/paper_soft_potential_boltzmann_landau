-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TreeControl

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

private lemma toPair (e : Label n) (i j : Idx n) (h : i ≠ j) :
    ∃ p : Label n, p⁻¹ (e 0) = i ∧ p⁻¹ (e 1) = j := by
  let s : Label n := Equiv.swap (e 0) i
  have hs : s (e 0) = i := Equiv.swap_apply_left _ _
  have hne : i ≠ s (e 1) := fun he => Fin.zero_ne_one (e.injective (s.injective (hs.trans he)))
  let t := s.trans (Equiv.swap (s (e 1)) j)
  refine ⟨t⁻¹,?_⟩
  rw [inv_inv]
  refine ⟨?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (s (e 1)) j (s (e 0)) = i
  rw [hs,Equiv.swap_apply_of_ne_of_ne hne h]

lemma conjugate_mixed (x : Gas n) (p q e : Label n) (u v : V) (h : inner ℝ u v = 0) :
    route u p⁻¹ (route v q⁻¹ (mixed (route v q (route u p x)) (e 0) (e 1) (e 0) (e 1) u v)) =
      mixed x (p⁻¹ (e 0)) (p⁻¹ (e 1)) (q⁻¹ (e 0)) (q⁻¹ (e 1)) u v := by
  have h' : inner ℝ v u = 0 := (real_inner_comm u v).trans h
  simp only [mixed,inner_sub_right,route_perp h,route_dot,route_perp h',
    map_sub,map_smul,route_dip,route_dip_perp h,route_dip_perp h']

def roundLength (n : ℕ) :=
  permLength n + (permLength n + (permLength n + permLength n).succ)

theorem control_mixed {I : Cut n} {w : List (Label n)}
    (hw : w ∈ words (roundLength n) I) (x : Gas n) (W : Submodule ℝ (Gas n))
    (i j k l : Idx n) (u v : V) (huv : inner ℝ u v = 0) :
    ∃ Z, Control w x W x Z ∧ W ≤ Z ∧ mixed x i j k l u v ∈ Z := by
  by_cases h : i = j ∨ k = l
  · refine ⟨W,control_skip w x W,le_rfl,?_⟩
    rcases h with rfl|rfl <;> simp [mixed,dip]
  push Not at h
  unfold roundLength at hw
  obtain ⟨J,s,w₁,hs,hw₁,rfl⟩ := split_words hw
  obtain ⟨K,t,w₂,ht,hw₂,rfl⟩ := split_words hw₁
  rw [words] at hw₂
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hw₂
  obtain ⟨w₃,hw₃,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨_,r,z,hr,hz,rfl⟩ := split_words hw₃
  obtain ⟨p,hp,hp'⟩ := toPair e i j h.1
  obtain ⟨q,hq,hq'⟩ := toPair e k l h.2
  let y := route v q (route u p x)
  let U := (W.map (route u p)).map (route v q)
  let V₁ := mixed y (e 0) (e 1) (e 0) (e 1) u v
  let M := U ⊔ Submodule.span ℝ {V₁}
  let Z := (M.map (route v q⁻¹)).map (route u p⁻¹)
  refine ⟨Z,?_,?_,?_⟩
  · apply (control_route hs u p x W).append
    apply (control_route ht v q _ _).append
    apply Control.turn u v
    apply (control_route hr v q⁻¹ y M).append
    have hlast := control_route hz u p⁻¹ (route v q⁻¹ y) (M.map (route v q⁻¹))
    unfold y at hlast
    rw [route_cancel,route_cancel] at hlast
    unfold y
    rw [route_cancel]
    exact hlast
  · intro d hd
    have hm : route v q (route u p d) ∈ M :=
      (show U ≤ M from le_sup_left) ⟨_,⟨_,hd,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hm,route_cancel v q (route u p d)⟩,route_cancel u p d⟩
  · have hm : V₁ ∈ M := (show Submodule.span ℝ {V₁} ≤ M from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨_,⟨_,hm,rfl⟩,?_⟩
    simpa only [hp,hp',hq,hq'] using conjugate_mixed x p q e u v huv

private lemma extend_control {x : Gas n} (hx : x ∈ shellSet n)
    {I : Cut n} {w : List (Label n)} {k : ℕ}
    (hw : w ∈ words (k * roundLength n) I) (W : Submodule ℝ (Gas n))
    (hd : Module.finrank ℝ (Gas n) < Module.finrank ℝ W + k) :
    ∃ Z, Control w x W x Z ∧ ∀ z, centeredTangent x z → z ∈ Z := by
  induction k generalizing w I W with
  | zero =>
    have := Submodule.finrank_le W
    omega
  | succ k ih =>
    by_cases h : ∀ i j l r u v, inner ℝ u v = 0 → mixed x i j l r u v ∈ W
    · exact ⟨W,control_skip w x W,fun _ hz => tangent_le hx hz W h⟩
    push Not at h
    obtain ⟨i,j,l,r,u,v,huv,hnot⟩ := h
    rw [Nat.succ_mul, Nat.add_comm] at hw
    obtain ⟨J,s,t,hs,ht,rfl⟩ := split_words hw
    obtain ⟨U,hu,hle,hmem⟩ := control_mixed hs x W i j l r u v huv
    have hlt : W < U := lt_of_le_not_ge hle (fun h => hnot (h hmem))
    have hf := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨Z,hz,hfull⟩ := ih ht U (by omega)
    exact ⟨Z,hu.append hz,hfull⟩

def rankLength (n : ℕ) := (Module.finrank ℝ (Gas n) + 1) * roundLength n

lemma rank_pos (n : ℕ) : 0 < rankLength n := by
  unfold rankLength roundLength
  positivity

/-- One choice of maps along the word spans every centered tangent direction
at the starting point. The control returns to that same point. -/
theorem control_rank {x : Gas n} (hx : x ∈ shellSet n)
    {I : Cut n} {w : List (Label n)} (hw : w ∈ words (rankLength n) I) :
    ∃ Z, Control w x ⊥ x Z ∧ ∀ z, centeredTangent x z → z ∈ Z :=
  extend_control hx hw ⊥ (by omega)

end Shell

end KacRelaxation
