-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SliceVolume
public import KacRelaxation.Proofs.LineOrder

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open Metric

/-- K. Rogers, Sharp van der Corput estimates and minimal divided differences,
Lemma 1. Analytic functions on a bounded interval, threshold r^k.
The endpoints have Lebesgue measure zero. The constant absorbs d^(-1/k). -/
def IntervalSublevel : Prop :=
  ∀ k : ℕ, 0 < k → ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → ∀ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) →
    (∀ t ∈ closedBall (0:ℝ) δ, d ≤ |iteratedDeriv k g t|) →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    volume ({t | |g t| < r^k} ∩ closedBall (0:ℝ) δ) ≤ ENNReal.ofReal (C*r)

lemma interval_all_orders (h : IntervalSublevel) (k : ℕ)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∃ (j : ℕ) (C : ℝ), 0 < j ∧ 0 < C ∧
    ∀ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) →
    (∀ t ∈ closedBall (0:ℝ) δ, d ≤ |iteratedDeriv k g t|) →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    volume ({t | |g t| < r^j} ∩ closedBall (0:ℝ) δ) ≤ ENNReal.ofReal (C*r) := by
  rcases k.eq_zero_or_pos with hk|hk
  · subst k
    let T := closedBall (0:ℝ) δ
    refine ⟨1,(volume.real T + 1)/d,one_pos,by positivity,?_⟩
    intro g _ hg r hr _
    by_cases hrd : r ≤ d
    · have hem : {t | |g t| < r ^ (1:ℕ)} ∩ T = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro t ⟨ht,ht'⟩
        change |g t| < r ^ (1:ℕ) at ht
        rw [pow_one] at ht
        exact (ht.trans_le hrd).not_ge (by simpa using hg t ht')
      rw [hem,measure_empty]
      exact bot_le
    · refine (measure_mono (inter_subset_right (s := {t | |g t| < r ^ (1:ℕ)}) (t := T))).trans ?_
      have hT : volume T ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
      refine (ENNReal.ofReal_toReal hT).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hrd) (by positivity))
  obtain ⟨C,hC,he⟩ := h k hk d hd
  exact ⟨k,C,hk,hC,he δ hδ⟩

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_sublevel (h : IntervalSublevel) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {g : F × E → ℝ} {x : F} (hg : ∀ p, AnalyticAt ℝ g p) (hx : g (x,0) ≠ 0) (a : E) :
    ∃ (U : Set E) (j : ℕ) (C : ℝ), U ∈ 𝓝 a ∧ 0 < j ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ ({z | |g (y,z)| < r^j} ∩ U) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨v,k,d,δ,hd,hδ,hk⟩ := line_control hg hx a
  obtain ⟨j,C,hj,hC,hjC⟩ := interval_all_orders h k hd hδ
  obtain ⟨B,hB,htr⟩ := translation_constant μ volume (isCompact_closedBall a δ)
    (isCompact_closedBall (0:ℝ) δ) (measure_closedBall_pos _ _ hδ) v
  refine ⟨closedBall a δ,j,B*C,closedBall_mem_nhds a hδ,hj,by positivity,?_⟩
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun p => (hg p).continuousAt)
  filter_upwards [hk] with y hy
  intro r hr hr1
  have hs : MeasurableSet {z | |g (y,z)| < r^j} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [mul_assoc,ENNReal.ofReal_mul hB.le]
  apply htr _ (hs.inter measurableSet_closedBall) inter_subset_right
  rintro _ ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
  let f := fun t : ℝ => g (y,z - v u + v t)
  have hf (t : ℝ) : AnalyticAt ℝ f t :=
    (analytic_lineFamily hg v ((y,z-v u),t)).comp (f := fun s => ((y,z-v u),s))
      (analyticAt_const.prod analyticAt_id)
  refine (measure_mono ?_).trans (hjC f hf (hy z hz u hu) r hr hr1)
  exact fun _ ht => ⟨ht.1.1,ht.2⟩

/-- A fixed nonzero value supplies one exponent on an entire compact set,
locally uniform in the other variables. No nonvanishing assumption elsewhere. -/
theorem compact_sublevel (h : IntervalSublevel) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {g : F × E → ℝ} {x : F} (hg : ∀ p, AnalyticAt ℝ g p) (hx : g (x,0) ≠ 0)
    {K : Set E} (hK : IsCompact K) :
    ∃ (j : ℕ) (C : ℝ), 0 < j ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ ({z | |g (y,z)| < r^j} ∩ K) ≤ ENNReal.ofReal (C*r) := by
  classical
  choose U k B hU _ hB hloc using local_sublevel h μ hg hx
  obtain ⟨I,_,hI⟩ := hK.elim_nhds_subcover U (fun a _ => hU a)
  let j := I.sup k + 1
  have hb : 0 ≤ ∑ a ∈ I, B a := Finset.sum_nonneg (fun a _ => (hB a).le)
  refine ⟨j,(∑ a ∈ I, B a) + 1, Nat.succ_pos _, by positivity, ?_⟩
  have ht : ∀ᶠ y in 𝓝 x, ∀ a ∈ I, ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ ({z | |g (y,z)| < r^(k a)} ∩ U a) ≤ ENNReal.ofReal (B a*r) :=
    (eventually_all_finset I).mpr (fun a _ => hloc a)
  filter_upwards [ht] with y hy
  intro r hr hr1
  let A := fun a => {z | |g (y,z)| < r^(k a)} ∩ U a
  have hsub : {z | |g (y,z)| < r^j} ∩ K ⊆ ⋃ a ∈ I, A a := by
    rintro z ⟨hz,hzK⟩
    obtain ⟨a,ha,hzu⟩ := mem_iUnion₂.mp (hI hzK)
    have hkj : k a ≤ j := (Finset.le_sup ha).trans (Nat.le_succ _)
    exact mem_iUnion₂.mpr ⟨a,ha,lt_of_lt_of_le hz (pow_le_pow_of_le_one hr.le hr1 hkj),hzu⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I A).trans ?_)
  refine (Finset.sum_le_sum (fun a ha => hy a ha r hr hr1)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hB a).le hr.le),
    ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hr.le)

end Shell

end KacRelaxation
