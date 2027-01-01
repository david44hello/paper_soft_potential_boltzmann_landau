-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SliceVolume

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

lemma injOn_regular_fiber {f : H → H} {U S : Set H}
    (hf : ∀ x, AnalyticAt ℝ f x)
    (hu : ∀ z, IsPreconnected (U ∩ {t | f t = z}))
    (hs : ∀ x ∈ S, (fderiv ℝ f x).det ≠ 0) : InjOn f (S ∩ U) := by
  rintro x ⟨hx,hxu⟩ y ⟨_,hyu⟩ hxy
  have hdet : IsUnit (LinearMap.det (fderiv ℝ f x).toLinearMap) :=
    isUnit_iff_ne_zero.mpr (hs x hx)
  let e := (LinearMap.equivOfIsUnitDet hdet).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = fderiv ℝ f x :=
    ContinuousLinearMap.ext (fun z => LinearMap.equivOfIsUnitDet_apply hdet z)
  have h' : HasStrictFDerivAt f (e : H →L[ℝ] H) x := he.symm ▸ (hf x).hasStrictFDerivAt
  let A := h'.toOpenPartialHomeomorph f
  have hxa : x ∈ A.source := h'.mem_toOpenPartialHomeomorph_source
  by_contra hne
  have hc : U ∩ {t | f t = f x} ⊆ A.source ∪ {x}ᶜ := by
    intro z _
    by_cases hz : z = x
    · exact Or.inl (hz.symm ▸ hxa)
    · exact Or.inr hz
  obtain ⟨z,⟨_,hz⟩,hza,hzx⟩ := hu (f x) _ _ A.open_source isClosed_singleton.isOpen_compl
    hc ⟨x,⟨hxu,rfl⟩,hxa⟩ ⟨y,⟨hyu,hxy.symm⟩,Ne.symm hne⟩
  exact hzx (A.injOn hza hxa hz)

variable [MeasurableSpace H] [BorelSpace H]

lemma cell_volume (ν : Measure H) [Measure.IsAddHaarMeasure ν]
    {f : H → H} (hf : ∀ x, AnalyticAt ℝ f x)
    {S : Set H} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ S, r ≤ |(fderiv ℝ f x).det|)
    {U : Set H} (hm : MeasurableSet U)
    (hu : ∀ z, IsPreconnected (U ∩ {t | f t = z})) :
    ENNReal.ofReal r * ν (S ∩ U) ≤ ν (f '' S) := by
  have hi := injOn_regular_fiber hf hu (S := S)
    (fun x hx => abs_pos.mp (hr.trans_le (hd x hx)))
  refine le_trans ?_ (measure_mono (image_mono (inter_subset_left (t := U))))
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image ν (hS.inter hm)
    (f' := fderiv ℝ f) (fun x _ => (hf x).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hi,
    ← setLIntegral_const]
  exact setLIntegral_mono' (hS.inter hm) (fun x hx => ENNReal.ofReal_le_ofReal (hd x hx.1))

/-- Bound the regular part by the measure of the image, counting one
contribution per cell. The constant works for every parameter in K. -/
theorem regular_volume (cells : FiberCells) (ν : Measure H) [Measure.IsAddHaarMeasure ν]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {g : P × H → H} (hg : ∀ p, AnalyticAt ℝ g p)
    {K : Set P} {T : Set H} (hK : IsCompact K) (hT : IsCompact T) :
    ∃ N : ℕ, ∀ p ∈ K, ∀ S : Set H, MeasurableSet S → S ⊆ T → ∀ r : ℝ, 0 < r →
      (∀ x ∈ S, r ≤ |(fderiv ℝ (fun t => g (p,t)) x).det|) →
      ENNReal.ofReal r * ν S ≤ N * ν ((fun t => g (p,t)) '' S) := by
  obtain ⟨N,hN⟩ := cells g hg K hK T hT
  refine ⟨N,?_⟩
  intro p hp S hS hs r hr hd
  obtain ⟨U,hm,hu,hc⟩ := hN p hp
  let f := fun t => g (p,t)
  have hf (t : H) : AnalyticAt ℝ f t :=
    (hg (p,t)).comp (f := fun s => (p,s)) (analyticAt_const.prod analyticAt_id)
  have hsum : ν S ≤ ∑ i, ν (S ∩ U i) := by
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ (fun i => S ∩ U i))
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (hs hz))
    exact mem_iUnion.mpr ⟨i,hz,hi⟩
  calc
    ENNReal.ofReal r * ν S ≤ ENNReal.ofReal r * ∑ i, ν (S ∩ U i) := by gcongr
    _ = ∑ i, ENNReal.ofReal r * ν (S ∩ U i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Fin N, ν (f '' S) :=
      Finset.sum_le_sum (fun i _ => cell_volume ν hf hS hr hd (hm i) (hc i))
    _ = _ := by simp [nsmul_eq_mul,f]

end Shell

end KacRelaxation
