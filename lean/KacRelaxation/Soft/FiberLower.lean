-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SphereGreen
public import KacRelaxation.Soft.LowerJump
public import KacRelaxation.Soft.FiberError

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {f : Gas n → ℝ} {γ ε : ℝ}

lemma grad_measurable (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Idx n) :
    Measurable (fun x => ENNReal.ofReal (gradSq f i j x)) := by
  have hh := landau_meas 0 f hf i j
  rwa [show landauLocal 0 f i j = (fun x => ENNReal.ofReal (gradSq f i j x)) by
    ext x
    simp [landauLocal]] at hh

lemma fiber_measurable (l : RefreshLaw) (hd : Separate n)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hij : i ≠ j) :
    AEMeasurable (fun x => fiberEnergy (f ∘ changePair i j x)) (πN n) := by
  let _ := angle_probability
  have hm : Measurable (fun x => ∫⁻ a, ENNReal.ofReal (gradSq f i j (changePair i j x a)) ∂angular) :=
    ((grad_measurable hf i j).comp (l n i j hij).measurable).lintegral_prod_right'
  refine hm.aemeasurable.congr ?_
  filter_upwards [hd i j hij] with x hx
  apply lintegral_congr_ae
  filter_upwards [angular_unit] with a ha
  exact congrArg ENNReal.ofReal (grad_refresh hij x hx f a ha)

lemma fiber_lower (l : RefreshLaw) (hd : Separate n) (ls : SphereLower)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℕ → Gas n → ℝ)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (he : ∀ k, squareError f (v k) ≤ (1/2 : ℝ≥0∞)^k) (γ ε : ℝ) :
    angularForm γ 1 ε f ≤ liminf (fun k => angularForm γ 1 ε (v k)) atTop := by
  let _ := angle_probability
  have hp := fiber_identity l hd
  simp only [hp _ (hf.of_le (by simp)) γ ε, fun k => hp _ ((hv k).of_le (by simp)) γ ε]
  refine sum_lower _ (fun i _ => sum_lower _ fun j hj => ?_)
  have hij := (Finset.mem_Ioi.mp hj).ne
  let r := fun x : Gas n => ENNReal.ofReal ((‖x i-x j‖^2 + ε)^(γ/2))
  have hm : Measurable r := by unfold r; fun_prop
  let q := fun k (x : Gas n) => r x * fiberEnergy (v k ∘ changePair i j x)
  have hm' (k : ℕ) : AEMeasurable (q k) (πN n) :=
    hm.aemeasurable.mul (fiber_measurable l hd (hv k) hij)
  refine le_trans ?_ (lintegral_liminf_le' hm')
  apply lintegral_mono_ae
  have ht := section_convergence angular (changePair i j) (l n i j hij)
    f hf.continuous.measurable v (fun k => (hv k).continuous.measurable) he
  filter_upwards [ht] with x hx
  have hh := ls (f ∘ changePair i j x) ((hf.of_le (by simp)).comp (change_smooth ..))
    (fun k => v k ∘ changePair i j x)
    (fun k => ((hv k).of_le (by simp)).comp (change_smooth ..)) hx
  refine le_trans (mul_le_mul_of_nonneg_left hh bot_le) ?_
  exact mul_liminf_le _ _ _ fun _ => le_rfl

theorem core_identity (l : RefreshLaw) (hd : Separate n) (ls : SphereLower) (γ : ℝ) :
    ClosedOnSmooth n γ := by
  intro f hf ε he
  apply le_antisymm
  · refine iSup_le fun δ => iSup_le fun hδ =>
      iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le ?_ le_rfl))
    simpa [squareError] using ENNReal.ofReal_pos.mpr hδ
  by_cases h : closedForm γ 1 ε f = ∞
  · rw [h]; exact le_top
  obtain ⟨v,hv,herr,heng⟩ := relaxed_sequence f γ 1 ε h
  have ht : Tendsto (fun k : ℕ => (1/2:ℝ≥0∞)^k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hh := (tendsto_const_nhds (x:=closedForm γ 1 ε f)).add ht
  rw [add_zero] at hh
  refine (fiber_lower l hd ls hf v hv herr γ ε).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall heng)).trans_eq hh.liminf_eq

end KacRelaxation.Soft
