-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ProjectedVolume

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

variable {E H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

open Module

lemma haar_multiple (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ S, μ S = C * ν S := by
  refine ⟨Measure.addHaarScalarFactor μ ν,ENNReal.coe_ne_top,?_⟩
  intro S
  exact (congrArg (fun η : Measure E => η S) (Measure.isAddLeftInvariant_eq_smul μ ν)).trans
    (by rw [smul_apply, ENNReal.smul_def,smul_eq_mul])

lemma compact_haar_image (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure H) [ν.IsAddHaarMeasure] (hd : finrank ℝ H = finrank ℝ E)
    {K : Set E} (hK : IsCompact K) {f : E → H} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ⊆ K, ν (f '' S) ≤ ENNReal.ofReal C * μ S := by
  have hloc : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨c,U,hU,hc⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨c,U,mem_nhdsWithin_of_mem_nhds hU,hc⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  obtain ⟨A,hA,hA'⟩ := haar_multiple (μH[finrank ℝ E] : Measure E) μ
  obtain ⟨B,hB,hB'⟩ := haar_multiple ν (μH[finrank ℝ H] : Measure H)
  let c := B * (L:ℝ≥0∞)^(finrank ℝ E) * A
  have hc : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hA
  refine ⟨c.toReal + 1,by positivity,?_⟩
  intro S hs
  have h := (hL.mono hs).hausdorffMeasure_image_le
    (Nat.cast_nonneg (finrank ℝ E) : 0 ≤ (finrank ℝ E : ℝ))
  rw [ENNReal.rpow_natCast,hA'] at h
  rw [hB',hd]
  refine (mul_le_mul_right h B).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_left ((ENNReal.ofReal_toReal hc).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _

end Shell

end KacRelaxation
