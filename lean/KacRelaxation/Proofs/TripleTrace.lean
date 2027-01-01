-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.GasHeat
public import KacRelaxation.Proofs.TripleHeat
public import KacRelaxation.Proofs.EntropyContinuity
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n} {F G : Curve n}

theorem triple_nonneg (x : Gas n) : 0 ≤ tripleEnergy x := by
  unfold tripleEnergy
  dsimp only
  positivity

private theorem weight_bound (n : ℕ) : Measurable (weight (n:=n)) ∧
    ∃ M : ℝ, ∀ᵐ x ∂πN n, |weight x| ≤ M := by
  have h : Continuous (weight (n:=n)) := by unfold weight tripleEnergy; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Gas n) (√(3 * Count n))).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨h.measurable, M, ?_⟩
  filter_upwards [gas_shell n] with x hx
  rw [← Real.norm_eq_abs]
  apply hM
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt (norm_nonneg _) (by unfold Count; positivity) |>.mpr
  rw [← hx.1]
  exact Finset.single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem Trace.bdd (h : Trace F) (t : ℝ) (ht : 0 ≤ t) : Bdd (πN n) (F t) := by
  obtain ⟨B,_,hc⟩ := h.cap
  exact ⟨B,hc t ht⟩

private theorem trace_entropy (h : Trace F) (w : Field n) (hw : Measurable w)
    (hw' : ∃ M : ℝ, ∀ᵐ x ∂πN n, |w x| ≤ M) :
    Tendsto (fun t => ∫ x, w x * massLog (F t) x ∂πN n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, w x * massLog (F 0) x ∂πN n)) := by
  let _ := gas_probability n
  obtain ⟨B,hB,hc⟩ := h.cap
  exact entropy_continuity hB (h.dens 0 le_rfl).meas (fun t ht => (h.dens t ht.le).meas)
    ((h.dens _ le_rfl).nonneg.and (hc _ le_rfl))
    (fun t ht => (h.dens t ht.le).nonneg.and (hc _ ht.le)) h.init hw hw'

theorem heat_continuous (h : Diffusion C) (hp : HeatPair C F G) :
    ContinuousOn (fun t => H (πN n) (F t)) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with h0|ht'
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have hl := trace_entropy hp.trace (fun _ => 1) measurable_const
      ⟨1,ae_of_all _ fun _ => (abs_one (α := ℝ)).le⟩
    simp only [one_mul, massLog] at hl
    exact hl
  exact (heat_entropy_deriv h hp.path ht').continuousAt.continuousWithinAt

theorem cost_continuous (h : Diffusion C) (hq : Projection n) (hp : HeatPair C F G) :
    ContinuousOn (fun t => cost (F t) (G t) weight) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with h0|ht'
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    obtain ⟨hm,hb⟩ := weight_bound n
    have he (s : ℝ) (hs : 0 ≤ s) :
        cost (F s) (G s) weight = (∫ x, weight x * massLog (F s) x ∂πN n) -
                                  ∫ x, weight x * massLog (G s) x ∂πN n :=
      (hq _ _ (hp.trace.dens s hs) (hp.trace.bdd s hs) (hp.cond s hs) (fun e => 13+e)
        (by fun_prop)).2.1
    change Tendsto _ _ (𝓝 (cost (F 0) (G 0) weight))
    rw [he 0 le_rfl]
    refine ((trace_entropy hp.trace weight hm hb).sub
      (trace_entropy hp.traceQ weight hm hb)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s (le_of_lt hs)).symm
  exact (cost_deriv h hp.path hp.projected ht').continuousAt.continuousWithinAt

end KacRelaxation.Triples
