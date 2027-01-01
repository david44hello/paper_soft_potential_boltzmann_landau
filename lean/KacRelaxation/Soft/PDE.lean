-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Soft.NLTail
public import KacRelaxation.Soft.RatePower
public import KacRelaxation.Soft.RateExp
public import KacRelaxation.Soft.PDEBase
public import KacRelaxation.Soft.RelativePos
public import KacRelaxation.Soft.Optimize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- Both rates for measurable curves, using just the static inequalities
and the all-interval entropy dissipation assumption of the corollary. -/
theorem pde_of_nonlinear (mass : (∫ v, gaussian v) = 1) (hn : NonlinearGoal) :
    PDEGoal := by
  intro d γ hr
  obtain ⟨C,c,ck,B,hc,hs⟩ := hn d γ hr
  obtain ⟨_,hc,hck,hB⟩ := hc
  constructor
  · intro k p hk hp hpk
    have hδ := delta_pos γ hk
    have hα := alpha_pos γ
    have he : 1 / δ γ k = (k-1) / α γ := by
      rw [δ,one_div,inv_div]
    obtain ⟨K,hK,hu⟩ := normalized_poly (hck k hk) hδ hp (he.symm ▸ hpk : p < 1 / δ γ k)
    refine ⟨K,hK,?_⟩
    intro m hm f M hf hw t ht
    obtain ⟨hfin,hD,hprof⟩ := curve_control hf (relative_nonneg mass) hw
      (fun r h => mean_power_one _ (hf.2.1 r h) hk (hw r h).1)
    have hpower : PowerD (fun r => relative (f r)) (fun r => min 1 (relative (f r)))
        (fun r => mean (f r) (power k)) (fun r => nl m γ (f r)) (ck k) (δ γ k) := by
      intro r h hd _
      exact (hs m hm _ (hf.2.1 r h) (hfin r h) hd).2.1 k hk (hw r h).1
    refine ⟨hfin t ht,?_⟩
    rw [show -(k-1-p*α γ)/α γ = -(1/δ γ k-p) by rw [he]; field_simp <;> ring]
    exact hu _ _ _ _ _ _ hprof hD hpower t ht
  · intro β a p hb ha hp
    have hd : 0 < (2+|γ|)/β := div_pos (by positivity) hb.1
    obtain ⟨K,r,hK,hR,hu⟩ := normalized_exp hc hd hp ha (hB β a hb ha)
    refine ⟨K,r,hK,hR,?_⟩
    intro m hm f M hf hw t ht
    obtain ⟨hfin,hD,hprof⟩ := curve_control hf (relative_nonneg mass) hw
      (fun s h => mean_exp_one _ (hf.2.1 s h) ha (hw s h).1)
    have hexp : ExpD (fun s => relative (f s)) (fun s => min 1 (relative (f s)))
        (fun s => mean (f s) (expo β a)) (fun s => nl m γ (f s)) c ((2+|γ|)/β) a (B β a) := by
      intro s h hs' hpos
      exact (hs m hm _ (hf.2.1 s h) (hfin s h) hs').2.2 β a hb ha (hw s h).1 hpos
    refine ⟨hfin t ht,?_⟩
    have hb' := hb.1
    rw [show β/(β+2+|γ|) = 1/(1+(2+|γ|)/β) by field_simp <;> ring]
    apply (hu _ _ _ _ _ _ hprof hD hexp t ht).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le)
        (mul_nonneg hK.le hprof.pos.le)) (Real.exp_pos _).le

end KacRelaxation.Soft
