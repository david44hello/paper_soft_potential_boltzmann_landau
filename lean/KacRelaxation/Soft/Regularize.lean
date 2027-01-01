-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Contract
public import KacRelaxation.Soft.Signed

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
variable {n : ℕ} {f : Gas n → ℝ}

lemma sat_bounds {R x : ℝ} (hr : 0 < R) (hx : 0 ≤ x) :
    saturate R x ∈ Icc 0 (R^2) ∧ saturate R x ≤ x := by
  have hp : 0 < R^2 + x := by positivity
  unfold saturate
  exact ⟨⟨by positivity,(div_le_iff₀ hp).mpr
    (by nlinarith only [sq_nonneg (R^2)])⟩,
    (div_le_iff₀ hp).mpr (by nlinarith only [sq_nonneg x])⟩

lemma sat_limit (x : ℝ) :
    Tendsto (fun k : ℕ => saturate (k+1) x) atTop (𝓝 x) := by
  have ha : Tendsto (fun k : ℕ => (k:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => ((k:ℝ) + 1)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ha
  have hn := (tendsto_const_nhds (x:=x)).div_atTop hs
  have h1 := (tendsto_const_nhds (x:=x)).div ((tendsto_const_nhds (x:=(1:ℝ))).add hn)
    (by norm_num)
  rw [add_zero,div_one] at h1
  apply h1.congr'
  filter_upwards with k
  unfold saturate
  rw [Pi.div_apply,one_add_div (by positivity : ((k:ℝ)+1)^2 ≠ 0),div_div_eq_mul_div,mul_comm x]

theorem invariant_saturation (hf : Good f) (R : ℝ) (hr : 0 < R) :
    ∃ g, Boxed g (R^2) ∧ Peel.invariant g ∧
      ∀ᵐ x ∂πN n, g x = saturate R (f x) := by
  let U := {v | ∀ e : Equiv.Perm (Idx n), f (v ∘ e) = f v}
  have hu : MeasurableSet U := by
    simp only [U,ofPred_forall]
    exact MeasurableSet.iInter fun e => measurableSet_eq_fun
      (hf.1.meas.comp (gas_permute e).measurable) hf.1.meas
  have hu' (v : Gas n) (e : Equiv.Perm (Idx n)) : v ∘ e ∈ U ↔ v ∈ U := by
    constructor
    · intro h r
      have hr := (h (r.trans e.symm)).trans (h e.symm).symm
      simpa [Function.comp_def] using hr
    · intro h r
      exact (h (r.trans e)).trans (h e).symm
  let g := fun x => saturate R (max 0 (f x))
  have hm : Measurable g := by
    have := hf.1.meas
    unfold g saturate
    fun_prop
  refine ⟨U.indicator g,⟨hm.indicator hu,?_⟩,?_,?_⟩
  · intro x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      exact (sat_bounds hr (le_max_left 0 (f x))).1
    rw [indicator_of_notMem h]
    exact ⟨le_rfl,sq_nonneg _⟩
  · intro e v
    by_cases h : v ∈ U
    · simp only [g,indicator_of_mem h,indicator_of_mem ((hu' v e).mpr h),h e]
    simp only [g,indicator_of_notMem h,indicator_of_notMem (mt (hu' v e).mp h)]
  · have ha : ∀ᵐ x ∂πN n, x ∈ U := ae_all_iff.mpr hf.2
    filter_upwards [ha,hf.1.nonneg] with x hx hp
    simp only [indicator_of_mem hx,g,max_eq_right hp]

def Regular (m : Model) (γ : ℝ) (f : Gas n → ℝ) (g : ℕ → Gas n → ℝ) (c : ℕ → ℝ) :=
  (∀ᵐ x ∂πN n, Tendsto (fun k => g k x) atTop (𝓝 (f x))) ∧
  Tendsto c atTop (𝓝 1) ∧
  (∀ L, Tendsto (fun k => avg (g k) (high L)) atTop (𝓝 (avg f (high L)))) ∧
  (∀ᶠ k in atTop, 0 < c k ∧ Density (πN n) (g k) ∧ Peel.invariant (g k) ∧
    (∃ B, Boxed (g k) B) ∧ production m γ (g k) ≤ ENNReal.ofReal (c k) * production m γ f)

theorem regularize (hl : RefreshLaw) (m : Model) (γ : ℝ) (hf : Good f) :
    ∃ g c, Regular m γ f g c := by
  let _ := gas_probability n
  choose u hu hi he using fun k : ℕ => invariant_saturation hf (k+1) (by positivity)
  have hall := ae_all_iff.mpr he
  have ht : ∀ᵐ x ∂πN n, Tendsto (fun k => u k x) atTop (𝓝 (f x)) := by
    filter_upwards [hall] with x hx
    simpa only [hx] using sat_limit (f x)
  have hb (k) : ∀ᵐ x ∂πN n, ‖u k x‖ ≤ f x := by
    filter_upwards [he k,hf.1.nonneg] with x hx hp
    rw [Real.norm_of_nonneg ((hu k).bound x).1,hx]
    exact (sat_bounds (by positivity) hp).2
  let mass := fun k => ∫ x, u k x ∂πN n
  have hmass : Tendsto mass atTop (𝓝 1) := by
    rw [← hf.1.mass]
    exact tendsto_integral_of_dominated_convergence f
      (fun k => (hu k).meas.aestronglyMeasurable) (density_integrable hf.1) hb ht
  let c := fun k => (mass k)⁻¹
  have hc : Tendsto c atTop (𝓝 1) := by simpa [c] using hmass.inv₀ one_ne_zero
  let g := fun k x => c k * u k x
  refine ⟨g,c,?_,hc,?_,?_⟩
  · filter_upwards [ht] with x hx
    simpa [g] using hc.mul hx
  · intro L
    have hw : Measurable (fun x : Gas n => high L (x 0)) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
        measurable_const
    have hl' : Tendsto (fun k => avg (u k) (high L)) atTop (𝓝 (avg f (high L))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 3*Count n*f x)
        (fun k => (hw.mul (hu k).meas).aestronglyMeasurable)
        ((density_integrable hf.1).const_mul _) ?_ ?_
      · intro k
        filter_upwards [gas_shell n,hb k,hf.1.nonneg] with x hx hk hp
        rw [norm_mul]
        have hs := (Peel.load_le {0} x).trans_eq hx.1
        simp only [Peel.load,Finset.sum_singleton] at hs
        apply mul_le_mul _ hk (norm_nonneg _) (by unfold Count; positivity)
        unfold high
        split
        · rwa [Real.norm_of_nonneg (sq_nonneg _)]
        rw [norm_zero]
        exact (sq_nonneg _).trans hs
      · filter_upwards [ht] with x hx
        exact tendsto_const_nhds.mul hx
    have h := hc.mul hl'
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with k
    unfold avg g
    rw [← integral_const_mul]
    simp only [mul_left_comm (c k)]
  · filter_upwards [hmass.eventually (lt_mem_nhds zero_lt_one)] with k hk
    have hp : 0 < c k := inv_pos.mpr hk
    have hg : Boxed (g k) (c k * ((k:ℝ)+1)^2) :=
      ⟨measurable_const.mul (hu k).meas,fun x =>
        ⟨mul_nonneg hp.le ((hu k).bound x).1,
          mul_le_mul_of_nonneg_left ((hu k).bound x).2 hp.le⟩⟩
    refine ⟨hp,⟨hg.meas,(hg.part _).nonneg,?_⟩,?_,⟨_,hg⟩,
      clipped_production hl (by positivity) m γ hf.1 (he k) hp⟩
    · unfold g
      rw [integral_const_mul]
      exact inv_mul_cancel₀ (show 0 < mass k from hk).ne'
    intro e v
    exact congrArg (c k * ·) (hi k e v)

end KacRelaxation.Soft
