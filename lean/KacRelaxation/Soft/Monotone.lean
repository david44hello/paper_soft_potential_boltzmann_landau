-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SecondMoment

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ : ℝ}

lemma step_decreases : Antitone stepSize := by
  intro i j h
  unfold stepSize
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma radial_increasing (hg : γ ≤ 0) (r : ℝ) : Monotone (fun k => radialKernel γ k r) := by
  intro i j h
  have hp := (step_range j).1
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (step_decreases h)) (by linarith : γ/2 ≤ 0)

lemma radial_limit (γ : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k => ENNReal.ofReal (radialKernel γ k r)) atTop (𝓝 (weight γ r)) := by
  have h := (tendsto_const_nhds (x:=r^2)).add
    (show Tendsto stepSize atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [add_zero] at h
  have h' := h.rpow_const (p:=γ/2) (Or.inl (by positivity))
  rw [← Real.rpow_two r,← Real.rpow_mul hr.le,show 2*(γ/2) = γ by ring] at h'
  rw [weight,ENNReal.ofReal_rpow_of_pos hr]
  simpa only [Function.comp_def,radialKernel,Real.rpow_two] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h'

theorem jumps_increase (hg : γ ≤ 0) (b : Profile) : JumpConvergence γ b := by
  intro r hr a
  constructor
  · intro i j h
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (radial_increasing hg r h))
      (min_le_min le_rfl (ENNReal.ofReal_le_ofReal (by gcongr)))
  have hx : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hh := ENNReal.tendsto_ofReal_atTop.comp hx
  have hb : Tendsto (fun k : ℕ => min (b a) (ENNReal.ofReal (k+1))) atTop (𝓝 (b a)) := by
    simpa only [min_eq_left (le_top : b a ≤ ∞),Function.comp_def] using
      (tendsto_const_nhds (x:=b a)).min hh
  have hz : weight γ r ≠ 0 := by
    rw [weight,ENNReal.ofReal_rpow_of_pos hr]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht : weight γ r ≠ ∞ := by
    rw [weight,ENNReal.ofReal_rpow_of_pos hr]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.Tendsto.mul (radial_limit γ hr) (Or.inl hz) hb (Or.inr ht)

theorem diffusion_increases (hg : γ ∈ Icc (-2:ℝ) 0) : DiffConvergence γ := by
  refine ⟨radial_increasing hg.2,?_,?_⟩
  · intro t ht
    have h : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds ht)).exists
    exact ⟨k,le_of_lt hk⟩
  intro R hR
  refine ⟨4*R^(1+γ/2),?_⟩
  intro r hr k
  exact shift_upper hg (step_range k) (by linarith : 0 ≤ R) (by linarith)

end KacRelaxation.Soft
