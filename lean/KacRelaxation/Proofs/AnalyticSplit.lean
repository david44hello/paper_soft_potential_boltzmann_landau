-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LineSublevel
public import KacRelaxation.Proofs.ProjectedVolume
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def CompactDensity (ρ : Measure E) : Prop :=
  ∃ μ : Measure E, μ.IsAddHaarMeasure ∧ ∃ (K : Set E) (C : ℝ), IsCompact K ∧ 0 < C ∧
    ∀ S : Set E, MeasurableSet S → ρ S ≤ ENNReal.ofReal C * μ (S ∩ K)

def ProjectionBound (n : ℕ) : Prop :=
  ∀ x ∈ shellSet n, ∀ Q : Gas n →L[ℝ] tangent x,
    ∃ ν : Measure (tangent x), ν.IsAddHaarMeasure ∧ ∃ C : ℝ, 0 < C ∧
      ∀ S : Set (Gas n), MeasurableSet S →
        ν (Q '' (S ∩ shellSet n)) ≤ ENNReal.ofReal C * πN n S

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma split_by_set (ρ : Measure E) {g : E → Gas n} (hg : Measurable g)
    {k : ℕ} {r : ℝ} {U : Set E} (hu : MeasurableSet U)
    (hb : ρ U ≤ ENNReal.ofReal (k*r))
    (hgd : ∀ S : Set (Gas n), MeasurableSet S →
      ρ ((g ⁻¹' S) ∩ Uᶜ) ≤ ENNReal.ofReal (k/r^k) * πN n S) :
    ∃ bad good : Measure (Gas n), bad Set.univ ≤ ENNReal.ofReal (k*r) ∧
      (∀ S : Set (Gas n), MeasurableSet S →
        good S ≤ ENNReal.ofReal (k/r^k) * πN n S) ∧
      ∀ S : Set (Gas n), MeasurableSet S → ρ (g ⁻¹' S) = bad S + good S := by
  refine ⟨(ρ.restrict U).map g,(ρ.restrict Uᶜ).map g,?_,?_,?_⟩
  · simpa [Measure.map_apply hg] using hb
  · intro S hS
    rw [Measure.map_apply hg hS,Measure.restrict_apply (hg hS)]
    exact hgd S hS
  · intro S hS
    rw [Measure.map_apply hg hS,Measure.map_apply hg hS,
      Measure.restrict_apply (hg hS),Measure.restrict_apply (hg hS)]
    exact (measure_inter_add_sdiff _ hu).symm

theorem analytic_split (interval : IntervalSublevel) (cells : FiberCells)
    (surf : ProjectionBound n) {ρ : Measure E} (hρ : CompactDensity ρ)
    {g : Gas n × E → Gas n} (hg : ∀ p, AnalyticAt ℝ g p)
    (hshell : ∀ y ∈ shellSet n, ∀ A, g (y,A) ∈ shellSet n)
    {x : Gas n} (hx : x ∈ shellSet n)
    (Q : Gas n →L[ℝ] tangent x) (L : tangent x →L[ℝ] E)
    (hunit : sliceJac g Q L (x,0) = 1) :
    ∃ m : ℕ, ∀ᶠ y in 𝓝 x, y ∈ shellSet n → ∀ k ≥ m,
      SplitBound k (fun S => ρ ((fun A => g (y,A)) ⁻¹' S)) := by
  obtain ⟨μ,hμ,K,B,hK,hB,hbox⟩ := hρ
  obtain ⟨ν,hν,D,hD,hproj⟩ := surf x hx Q
  obtain ⟨j,A,hj,hA,hsub⟩ := compact_sublevel interval μ (sliceJac_analytic hg Q L)
    (show sliceJac g Q L (x,0) ≠ 0 by rw [hunit]; norm_num) hK
  obtain ⟨C,hC,hvol⟩ := projected_volume cells μ ν hg Q L (compact_shell n) hK
  obtain ⟨m,hm⟩ := exists_nat_ge (max (B*A) (B*C*D))
  refine ⟨max j m,?_⟩
  filter_upwards [hsub] with y hy
  intro hys k hk r hr hr1
  have hjk := (le_max_left _ _).trans hk
  have hmk : (m:ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  obtain ⟨hb,hc⟩ := max_le_iff.mp (hm.trans hmk)
  let U := {z | |sliceJac g Q L (y,z)| < r^j}
  let G := fun a => g (y,a)
  have hcG : Continuous g := continuous_iff_continuousAt.mpr (fun p => (hg p).continuousAt)
  have hG : Measurable G := (hcG.comp (continuous_const.prodMk continuous_id)).measurable
  have hjac : Continuous (sliceJac g Q L) :=
    continuous_iff_continuousAt.mpr (fun p => (sliceJac_analytic hg Q L p).continuousAt)
  have hu : MeasurableSet U := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  apply split_by_set ρ hG hu
  · refine (hbox U hu).trans ((mul_le_mul_right (hy r hr hr1) _).trans ?_)
    rw [← ENNReal.ofReal_mul hB.le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb hr.le)
  intro S hS
  let W := (G ⁻¹' S) ∩ Uᶜ
  have hw : MeasurableSet W := (hG hS).inter hu.compl
  have hv := hvol y hys (W ∩ K) (hw.inter hK.measurableSet) inter_subset_right
    (r^j) (pow_pos hr j) (fun z hz => le_of_not_gt hz.1.2)
  have hi : (fun a => Q (g (y,a))) '' (W ∩ K) ⊆ Q '' (S ∩ shellSet n) := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,⟨ha.1.1,hshell y hys a⟩,rfl⟩
  have ha := (measure_mono hi).trans (hproj S hS)
  refine (hbox W hw).trans ((mul_le_mul_right
    (hv.trans (mul_le_mul_right ha _)) _).trans ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hc (by positivity) (pow_le_pow_of_le_one hr.le hr1 hjk)

def RotationLaw : Prop :=
  ∃ ρ : Measure Op, IsProbabilityMeasure ρ ∧ UniformAction (averageOp ρ) ∧
    ∀ l : ℕ, CompactDensity (parameters ρ l)

theorem local_of_projections (interval : IntervalSublevel) (cells : FiberCells)
    (surf : ProjectionBound n) (rot : RotationLaw) : LocalSmoothing n := by
  obtain ⟨ρ,hρ,hact,hbox⟩ := rot
  refine ⟨averageOp ρ,hact,?_⟩
  intro w _ x hx B _ hd
  obtain ⟨Q,L,_,hunit⟩ := unit_minor _ hd
  obtain ⟨m,hm⟩ := analytic_split interval cells surf (hbox w.length) (endpoint_analytic w B)
    (fun _ hy => endpoint_on_shell hy w B) hx Q L hunit
  refine ⟨m,?_⟩
  filter_upwards [hm] with y hy
  intro hys k hk r hr hr1
  obtain ⟨bad,good,hb,hg,he⟩ := hy hys k hk r hr hr1
  exact ⟨bad,good,hb,hg,fun S hS => (word_law hact hS w B y).trans
    ((arrival_eq ρ hact hS w B y).trans (he S hS))⟩

end Shell

end KacRelaxation
