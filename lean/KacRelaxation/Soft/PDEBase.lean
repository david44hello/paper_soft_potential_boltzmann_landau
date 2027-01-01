-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Soft.Evolve

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem curve_control {m : Model} {γ : ℝ} {f : ℝ → V → ℝ} (hf : Curve m γ f)
    (nonneg : ∀ g, normed g → finiteRelative g → 0 ≤ relative g)
    {w : V → ℝ} {B p : ℝ} (hw : Growth f w B p)
    (h1 : ∀ t, 0 ≤ t → 1 ≤ mean (f t) w) :
    (∀ t, 0 ≤ t → finiteRelative (f t)) ∧
    Dissipates (fun t => relative (f t)) (fun t => nl m γ (f t)) ∧
    ProfileBound (fun t => relative (f t)) (fun t => min 1 (relative (f t)))
      (fun t => mean (f t) w) (1 + relative (f 0)) B p := by
  classical
  have hfin : ∀ t : ℝ, 0 ≤ t → finiteRelative (f t) := by
    intro t ht
    by_contra hnot
    have h := hf.2.2.2 0 t le_rfl ht
    simp [extended, hnot, hf.2.2.1] at h
  have hd : Dissipates (fun t => relative (f t)) (fun t => nl m γ (f t)) := by
    intro s t hs hst
    simpa only [extended, if_pos (hfin t (hs.trans hst)), if_pos (hfin s hs)]
      using hf.2.2.2 s t hs hst
  have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ relative (f t) :=
    fun t ht => nonneg (f t) (hf.2.1 t ht) (hfin t ht)
  have hZ : 1 ≤ 1 + relative (f 0) :=
    le_add_of_nonneg_right (hn 0 le_rfl)
  have hpos : 0 < 1 + relative (f 0) :=
    lt_of_lt_of_le zero_lt_one hZ
  have hbase : relative (f 0) ≤ 1 + relative (f 0) :=
    le_add_of_nonneg_left zero_le_one
  refine ⟨hfin, hd, ?_⟩
  refine ⟨hpos, hbase, ?_, hn, ?_, ?_, ?_, ?_⟩
  · simpa only [add_zero, Real.one_rpow, mul_one] using
      (h1 0 le_rfl).trans (hw 0 le_rfl).2
  · intro t ht
    apply le_min
    · rw [div_le_iff₀ hpos, one_mul]
      exact (diss_monotone hd hn 0 t le_rfl ht).trans hbase
    · exact div_le_self (hn t ht) hZ
  · intro t ht
    exact (min_le_left _ _).trans (h1 t ht)
  · intro t ht
    exact lt_of_lt_of_le zero_lt_one (h1 t ht)
  · intro t ht
    exact (hw t ht).2

end KacRelaxation.Soft
