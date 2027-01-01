-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Slice

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

private def pairLift (i j : Idx n) (p : (Gas n × ℝ) × V) : Gas n :=
  let x := p.1.1
  let r := p.1.2
  let w := p.2
  Function.update
    (Function.update x i ((1 / 2 : ℝ) • (x i + x j + r • w)))
    j ((1 / 2 : ℝ) • (x i + x j + r • (-w)))

private theorem pairLift_smooth (i j : Idx n) :
    ContDiff ℝ (⊤ : ℕ∞) (pairLift i j) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [pairLift, Function.update_self]
    fun_prop
  · by_cases hki : k = i
    · subst k
      simp only [pairLift, Function.update_of_ne hkj, Function.update_self]
      fun_prop
    · simp only [pairLift, Function.update_of_ne hkj, Function.update_of_ne hki]
      fun_prop

private theorem pair_fderiv (u : Gas n → ℝ) (hu : ContDiff ℝ 2 u)
    (i j : Idx n) (x : Gas n) (a d : V) :
    fderiv ℝ (fun w => u (changePair i j x w)) a d =
      fderiv ℝ (u ∘ pairLift i j) ((x, ‖x i - x j‖), a) (0, d) := by
  let p : Gas n × ℝ := (x, ‖x i - x j‖)
  have hF : Differentiable ℝ (u ∘ pairLift i j) :=
    (hu.comp ((pairLift_smooth i j).of_le (by simp))).differentiable (by norm_num)
  have hp : HasFDerivAt (fun _ : V => p) (0 : V →L[ℝ] (Gas n × ℝ)) a := by
    apply hasFDerivAt_const
  have hid : HasFDerivAt (id : V → V) (ContinuousLinearMap.id ℝ V) a := by
    apply hasFDerivAt_id
  have h := ((hF (p, a)).hasFDerivAt.comp a (hp.prodMk hid)).fderiv
  exact congrArg (fun T : V →L[ℝ] ℝ => T d) h

theorem gradSq_meas (u : Gas n → ℝ) (hu : ContDiff ℝ 2 u)
    (i j : Idx n) : Measurable (gradSq u i j) := by
  let a : Gas n → V := fun x => ‖x i - x j‖⁻¹ • (x i - x j)
  have hz : Measurable (fun x : Gas n => x i - x j) := by
    fun_prop
  have ha : Measurable a := hz.norm.inv.smul hz
  have hF : Continuous (fderiv ℝ (u ∘ pairLift i j)) :=
    (hu.comp ((pairLift_smooth i j).of_le (by simp))).continuous_fderiv (by norm_num)
  have heval : Continuous (fun p : ((Gas n × ℝ) × V) × V =>
      fderiv ℝ (u ∘ pairLift i j) p.1 (0, p.2)) := by
    have hd : Continuous (fun p : ((Gas n × ℝ) × V) × V =>
        ((0 : Gas n × ℝ), p.2)) :=
      continuous_const.prodMk continuous_snd
    exact (hF.comp continuous_fst).clm_apply hd
  have hm (k : Fin 3) : Measurable (fun x : Gas n =>
      (fderiv ℝ (u ∘ pairLift i j) ((x, ‖x i - x j‖), a x)
        (0, tangent (a x) (EuclideanSpace.single k 1))) ^ 2) := by
    have ht : Continuous (fun v : V => tangent v (EuclideanSpace.single k 1)) := by
      unfold tangent
      fun_prop
    have hp : Measurable (fun x : Gas n =>
        (((x, ‖x i - x j‖), a x), tangent (a x) (EuclideanSpace.single k 1))) :=
      ((measurable_id.prodMk hz.norm).prodMk ha).prodMk (ht.measurable.comp ha)
    exact (heval.measurable.comp hp).pow_const (2 : ℕ)
  change Measurable (fun x => gradSq u i j x)
  simp only [gradSq, pair_fderiv u hu i j]
  exact Finset.measurable_fun_sum _ fun k _ => hm k

theorem landau_meas (γ : ℝ) (u : Gas n → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i j : Idx n) :
    Measurable (landauLocal γ u i j) := by
  have hw : Measurable (fun x : Gas n =>
      ((‖x i - x j‖)^2 + 1) ^ (γ / 2)) := by
    fun_prop
  exact ENNReal.measurable_ofReal.comp (hw.mul (gradSq_meas u (hu.of_le (by simp)) i j))

theorem diss_meas {α : Type*} [MeasurableSpace α] {g h : α → ℝ}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => diss (g x) (h x)) := by
  have hz : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold diss
  apply Measurable.ite
  · exact measurableSet_eq_fun hg hh
  · exact measurable_const
  · apply Measurable.ite
    · exact (measurableSet_eq_fun hg hz).union (measurableSet_eq_fun hh hz)
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp
        ((hg.sub hh).mul ((Real.measurable_log.comp hg).sub (Real.measurable_log.comp hh)))

private theorem change_meas (i j : Idx n) :
    Measurable (fun z : Gas n × V => changePair i j z.1 z.2) := by
  apply Measurable.of_eval
  intro k
  by_cases hj : k = j
  · subst k
    simp only [changePair, Function.update_self, post]
    fun_prop
  by_cases hi : k = i
  · subst k
    simp only [changePair, Function.update_of_ne hj, Function.update_self, post]
    fun_prop
  simp only [changePair, Function.update_of_ne hj, Function.update_of_ne hi]
  exact (measurable_pi_apply _).comp measurable_fst

theorem jump_meas (b : Profile) (hb : Measurable b) (γ : ℝ) (f : Gas n → ℝ) (hf : Measurable f)
    (i j : Idx n) : Measurable (jumpLocal b γ f i j) := by
  let _ : IsFiniteMeasure angular := by
    unfold angular
    infer_instance
  have hz : Measurable (fun p : Gas n × V => p.1 i - p.1 j) := by
    fun_prop
  have hc : Measurable (fun p : Gas n × V => changePair i j p.1 p.2) :=
    change_meas i j
  have hcos : Measurable (fun p : Gas n × V =>
      cosine (p.1 i - p.1 j) p.2) :=
    by unfold cosine; fun_prop
  have hw : Measurable (fun p : Gas n × V =>
      weight γ ‖p.1 i - p.1 j‖) := by
    unfold weight
    exact hz.norm.ennreal_ofReal.pow_const γ
  have hi : Measurable (fun p : Gas n × V =>
      weight γ ‖p.1 i - p.1 j‖ * b (cosine (p.1 i - p.1 j) p.2) *
        diss (f p.1) (f (changePair i j p.1 p.2))) :=
    (hw.mul (hb.comp hcos)).mul
      (diss_meas (hf.comp measurable_fst) (hf.comp hc))
  unfold jumpLocal
  exact hi.lintegral_prod_right' (ν:=angular)

end KacRelaxation.Soft
