-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PairOrder
public import KacRelaxation.Soft.PairPermute
public import KacRelaxation.Soft.NegAngle
public import KacRelaxation.Soft.ClosurePermute
public import KacRelaxation.Soft.JumpMeasure
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f : Gas n → ℝ} {b : Profile} {i j : Idx n} {γ ε : ℝ}

def directedJump (b : Profile) (γ : ℝ) (f : Gas n → ℝ) (i j : Idx n) :=
  ∫⁻ x, ∫⁻ u, weight γ ‖x i-x j‖ * b (cosine (x i-x j) u) *
      ENNReal.ofReal ((f x - f (changePair i j x u))^2) ∂angular ∂πN n

lemma directed_meas (l : RefreshLaw) (hb : Measurable b) (hf : Measurable f)
    (h : i ≠ j) (γ : ℝ) : Measurable (joint b γ i j f squared) := by
  apply joint_meas l h γ hb hf
  unfold Function.uncurry squared
  fun_prop

lemma reverse_jump (l : RefreshLaw) (hb : Measurable b) (hf : Measurable f)
    (γ : ℝ) (i j : Idx n) (h : i ≠ j) :
    directedJump b γ f i j = directedJump b γ f j i := by
  apply lintegral_congr
  intro x
  have hm : Measurable (fun u => joint b γ j i f squared (x,u)) :=
    (directed_meas l hb hf h.symm γ).comp (measurable_const.prodMk measurable_id)
  have he := lintegral_map (μ:=angular) hm negative_angle.measurable
  rw [negative_angle.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro u
  have he' : cosine (x j-x i) (-u) = cosine (x i-x j) u := by
    rw [cosine,cosine,norm_sub_rev (x j),← neg_sub (x i),smul_neg,inner_neg_left,inner_neg_right,neg_neg]
  simp only [joint,squared,change_flip i j h,neg_neg,he',norm_sub_rev (x j) (x i)]

lemma relabel_jump (l : RefreshLaw) (hb : Measurable b) (hf : Measurable f) (γ : ℝ)
    (e : Equiv.Perm (Idx n)) (h : i ≠ j) :
    directedJump b γ (fun x => f (x ∘ e)) (e i) (e j) = directedJump b γ f i j := by
  let _ := angle_probability
  let W := fun z : Gas n => ∫⁻ u, joint b γ i j f squared (z,u) ∂angular
  have hm : Measurable W := (directed_meas l hb hf h γ).lintegral_prod_right'
  have he := lintegral_map (μ:=πN n) hm (gas_permute e).measurable
  rw [(gas_permute e).map_eq] at he
  refine Eq.trans ?_ he.symm
  simp only [directedJump,W,joint,squared,Function.comp_apply,change_relabel]

theorem jump_invariant (l : RefreshLaw) (hb : Measurable b) (n : ℕ) (γ : ℝ) :
    FormInvariant n (.jump b) γ := by
  intro e f hf
  have hm : Measurable (fun x => f (x ∘ e)) := hf.comp (gas_permute e).measurable
  simp only [form]
  congr 1
  refine (pair_reorder _ (reverse_jump l hb hm γ) e).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    relabel_jump l hb hf γ e (Finset.mem_Ioi.mp hj).ne

def directedDiff (γ ε : ℝ) (f : Gas n → ℝ) (i j : Idx n) :=
  ∫⁻ x, ENNReal.ofReal (((1*‖x i-x j‖)^2+ε)^(γ/2) * gradSq f i j x) ∂πN n

lemma reverse_diff (γ ε : ℝ) (f : Gas n → ℝ) (i j : Idx n) (h : i ≠ j) :
    directedDiff γ ε f i j = directedDiff γ ε f j i := by
  apply lintegral_congr
  intro x
  rw [norm_sub_rev (x j),grad_flip i j h]

lemma relabel_diff (γ ε : ℝ) (e : Equiv.Perm (Idx n))
    (f : Gas n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Idx n) :
    directedDiff γ ε (fun x => f (x ∘ e)) (e i) (e j) = directedDiff γ ε f i j := by
  have hm : Measurable (fun x => ENNReal.ofReal (gradSq f i j x)) := by
    have hh := landau_meas 0 f hf i j
    rwa [show landauLocal 0 f i j = (fun x => ENNReal.ofReal (gradSq f i j x)) by
      ext x; simp [landauLocal]] at hh
  have hp (x : Gas n) : 0 ≤ gradSq f i j x := by
    unfold gradSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : Measurable (fun x => ENNReal.ofReal (((1*‖x i-x j‖)^2+ε)^(γ/2) * gradSq f i j x)) := by
    simp only [ENNReal.ofReal_mul' (hp _)]
    exact Measurable.mul (by fun_prop) hm
  have he := lintegral_map (μ:=πN n) hq (gas_permute e).measurable
  rw [(gas_permute e).map_eq] at he
  simpa only [directedDiff,grad_relabel,Function.comp_apply] using he.symm

lemma angular_relabel (γ ε : ℝ) (e : Equiv.Perm (Idx n))
    (f : Gas n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    angularForm γ 1 ε (fun x => f (x ∘ e)) = angularForm γ 1 ε f := by
  refine (pair_reorder _ (reverse_diff γ ε (fun x => f (x ∘ e))) e).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    relabel_diff γ ε e f hf i j

theorem diff_invariant (n : ℕ) (γ : ℝ) : FormInvariant n .landau γ := by
  intro e f hf
  simp only [form,fun ε => closed_relabel (angular_relabel γ ε) e f hf]

end KacRelaxation.Soft
