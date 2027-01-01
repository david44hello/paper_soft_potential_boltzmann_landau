-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.DirectionLaw
public import KacRelaxation.Soft.TestDomain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ : ℝ}

def WeakTest (W : Gas n → ℝ) (H : Idx n → Idx n → Gas n → ℝ) :=
  ContDiff ℝ 2 W ∧ (∀ i j, Continuous (H i j)) ∧
    ∀ i j, i ≠ j → ∀ x : Gas n, x i ≠ x j →
    ∀ f : Gas n → ℝ, ContDiff ℝ 2 f →
      (∫ a, pairingSphere (W ∘ changePair i j x) (f ∘ changePair i j x) a ∂angular) =
      -(∫ a, H i j (changePair i j x a) * f (changePair i j x a) ∂angular)

lemma change_smooth (i j : Idx n) (x : Gas n) : ContDiff ℝ 2 (changePair i j x) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hj : k = j
  · subst k
    simp only [changePair, Function.update_self,post]
    fun_prop
  by_cases hi : k = i
  · subst k
    simp only [changePair, Function.update_of_ne hj, Function.update_self,post]
    fun_prop
  simp only [changePair, Function.update_of_ne hj, Function.update_of_ne hi]
  fun_prop

lemma green_fiber {L} (l : UnitSphereCalculus L)
    {W : Gas n → ℝ} {H : Idx n → Idx n → Gas n → ℝ} (hw : HeightTest W H) :
    WeakTest W H := by
  refine ⟨hw.1,hw.2.1,?_⟩
  intro i j hij x hx f hf
  have hw' := hw.1.comp (change_smooth i j x)
  rw [l.green _ _ hw' (hf.comp (change_smooth i j x))]
  congr 1
  apply integral_congr_ae
  filter_upwards [angular_unit] with a ha
  let y := changePair i j x a
  obtain ⟨hr,he,hc,_⟩ := refreshed x hij a ha
  have hy : y i ≠ y j := sub_ne_zero.mp (norm_ne_zero_iff.mp
    (hr.trans_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  obtain ⟨φ,u,v,m,c,C,p,hd,hs,hH⟩ := hw.2.2 i j hij y hy
  have hdir : direct (y i) (y j) = a := he hx
  rw [hdir] at hH
  have hh := l.heights _ hw' φ u v m c C p hd (by
    intro w h
    simp only [Function.comp_apply,← hc w]
    exact hs w h) a ha
  rw [hh,← hH]
  rfl

lemma grad_refresh (hij : i ≠ j) (x : Gas n) (hx : x i ≠ x j) (f : Gas n → ℝ)
    (u : V) (hu : ‖u‖ = 1) :
    gradSq f i j (changePair i j x u) =
    pairingSphere (f ∘ changePair i j x) (f ∘ changePair i j x) u := by
  obtain ⟨_,he,hc,_⟩ := refreshed x hij u hu
  have hh := he hx
  unfold direction at hh
  have hf : (fun a => f (changePair i j (changePair i j x u) a)) =
      f ∘ changePair i j x := by ext a; rw [hc]; rfl
  simp only [gradSq,hh,hf,pairingSphere,sq]

theorem fiber_identity (l : RefreshLaw) (hd : Separate n) : FiberIdentity n := by
  intro f hf γ ε
  unfold angularForm
  simp only [one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_Ioi.mp hj).ne
  have hm : Measurable (fun x => ENNReal.ofReal (gradSq f i j x)) := by
    exact (gradSq_meas f hf i j).ennreal_ofReal
  have hw : Measurable (fun x : Gas n => ENNReal.ofReal ((‖x i-x j‖^2 + ε)^(γ/2))) := by
    fun_prop
  have hp (x : Gas n) : 0 ≤ gradSq f i j x := by
    unfold gradSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [ENNReal.ofReal_mul' (hp _)]
  refine (refresh_integral l hij _ (hw.mul hm)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [hd i j hij] with x hx
  rw [fiberEnergy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [angular_unit] with a ha
  simp only [Pi.mul_apply,(refreshed x hij a ha).1,grad_refresh hij x hx _ a ha]

end KacRelaxation.Soft
