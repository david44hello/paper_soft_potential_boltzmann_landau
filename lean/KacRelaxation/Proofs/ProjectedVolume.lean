-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FiberVolume

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

def projected (g : F × E → F) (Q : F →L[ℝ] H) (L : H →L[ℝ] E)
    (p : (F × E) × H) : H :=
  Q (g (p.1.1, p.1.2 + L p.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem projected_analytic {g : F × E → F} (hg : ∀ p, AnalyticAt ℝ g p)
    (Q : F →L[ℝ] H) (L : H →L[ℝ] E) (p : (F × E) × H) :
    AnalyticAt ℝ (projected g Q L) p := by
  apply (Q.analyticAt _).comp (f := fun s : (F × E) × H => g (s.1.1,s.1.2 + L s.2))
  exact (hg _).comp (f := fun s : (F × E) × H => (s.1.1,s.1.2 + L s.2))
    ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add
      ((L.analyticAt _).comp analyticAt_snd)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem projected_det {g : F × E → F} (hg : ∀ p, AnalyticAt ℝ g p)
    (Q : F →L[ℝ] H) (L : H →L[ℝ] E) (y : F) (a : E) (t : H) :
    (fderiv ℝ (fun s => projected g Q L ((y,a),s)) t).det =
      sliceJac g Q L (y,a + L t) := by
  have h₁ : DifferentiableAt ℝ (fun A => g (y,A)) (a + L t) :=
    ((hg (y,a + L t)).comp (f := fun A => (y,A))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have h₂ : HasFDerivAt (fun z => a + L z) L t := L.hasFDerivAt.const_add a
  have he := (Q.hasFDerivAt.comp t (h₁.hasFDerivAt.comp t h₂)).fderiv
  exact congrArg ContinuousLinearMap.det he

lemma cancel_threshold {m b : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal r * m ≤ b) : m ≤ (ENNReal.ofReal r)⁻¹ * b := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top, one_mul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace H] [BorelSpace H]

theorem projected_volume (cells : FiberCells) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ν : Measure H) [Measure.IsAddHaarMeasure ν]
    {g : F × E → F} (hg : ∀ p, AnalyticAt ℝ g p)
    (Q : F →L[ℝ] H) (L : H →L[ℝ] E) {P : Set F} {K : Set E}
    (hP : IsCompact P) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ P, ∀ S : Set E, MeasurableSet S → S ⊆ K →
      ∀ r : ℝ, 0 < r → (∀ A ∈ S, r ≤ |sliceJac g Q L (y,A)|) →
      μ S ≤ ENNReal.ofReal (C/r) * ν ((fun A => Q (g (y,A))) '' S) := by
  let T := Metric.closedBall (0:H) 1
  have hT : IsCompact T := isCompact_closedBall _ _
  have ht : 0 < ν T := Metric.measure_closedBall_pos ν _ one_pos
  obtain ⟨B,hB,htr⟩ := translation_constant μ ν hK hT ht L
  obtain ⟨N,hN⟩ := regular_volume cells ν (projected_analytic hg Q L)
    (hP.prod (compact_offsets hK hT L)) hT
  refine ⟨B*(N+1),by positivity,?_⟩
  intro y hy S hS hs r hr hd
  let Z := (fun A => Q (g (y,A))) '' S
  have hvol (a : E) (ha : a ∈ offsets K T L) :
      ν ((fun t => a + L t) ⁻¹' S ∩ T) ≤
        (ENNReal.ofReal r)⁻¹ * ((N:ℝ≥0∞) * ν Z) := by
    let U := (fun t => a + L t) ⁻¹' S ∩ T
    have hm : MeasurableSet U :=
      ((by fun_prop : Measurable (fun t => a + L t)) hS).inter hT.measurableSet
    apply cancel_threshold hr
    refine (hN (y,a) ⟨hy,ha⟩ U hm inter_subset_right r hr ?_).trans ?_
    · intro t ht'
      rw [projected_det hg]
      exact hd _ ht'.1
    · apply mul_le_mul_right
      apply measure_mono
      rintro _ ⟨t,ht',rfl⟩
      exact ⟨a + L t,ht'.1,rfl⟩
  refine (htr S hS hs _ hvol).trans ?_
  rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_mul hB.le, div_eq_mul_inv]
  have hn : (N:ℝ≥0∞) ≤ ENNReal.ofReal ((N:ℝ)+1) := by
    simpa using (ENNReal.ofReal_le_ofReal (show (N:ℝ) ≤ (N:ℝ)+1 by linarith))
  change _ ≤ ENNReal.ofReal B * ENNReal.ofReal ((N:ℝ)+1) * (ENNReal.ofReal r)⁻¹ * ν Z
  rw [mul_left_comm (ENNReal.ofReal r)⁻¹,← mul_assoc,← mul_assoc]
  gcongr

end Shell

end KacRelaxation
