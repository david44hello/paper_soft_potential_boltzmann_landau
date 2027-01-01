-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Soft.Conclusion
public import KacRelaxation.Soft.Spectrum
public import KacRelaxation.Soft.SublevelProof

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Shell

/-- Three-particle estimates for every admissible lower profile. -/
theorem three_particle (cells : FiberCells) (axis : AxisAngleFormula)
    (law : PairLaw) (hd : UnitDirections) (hs : SphereModes)
    (hm : LegendreMarkov) (hg : UniformGap) : ThreeGoal := by
  intro d hv
  obtain ⟨a,b,c,ha,hb,hc,h,_⟩ :=
    triple (sublevel divided_differences) cells axis law (spectral_gap law hd hs hm hg)
      (spectral_smooth law hd hs hm) d hv
  exact ⟨a,b,c,ha,hb,hc,h⟩

theorem any_triple : RescaledGoal :=
  fun _ _ _ _ _ ha _ hc h => rescale ha hc h

/-- For N=3, the particle normalization gives one third of the triple
production. Taking the internal energy to be nine leaves the shell unchanged. -/
theorem three_linear {d : Data} {γ A B C : ℝ} (hg : γ ≤ 0)
    (ha : 0 < A) (hc : 0 < C) (hh : Three d A B C) :
    ∀ m, Matches d m → ∀ F : Gas 1 → ℝ, Good F → production m γ F ≠ ∞ →
      FiniteH (πN 1) F ∧
      h (πN 1) F ≤ C * (18:ℝ)^(|γ|/2) * (production m γ F).toReal := by
  intro m hm F hf hd
  have hD : raw m γ 1 F ≠ ∞ := by
    intro htop
    apply hd
    rw [production,htop,ENNReal.mul_top]
    norm_num [Count, ENNReal.ofReal_eq_zero]
  have ht := rescale ha hc hh m hm γ 9 hg (by norm_num) F hf.1
  norm_num at ht
  obtain ⟨hi,hl,_⟩ := ht hD
  refine ⟨hi,?_⟩
  rw [h,production,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num [Count])]
  norm_num [Count]
  linarith only [hl]

end KacRelaxation.Soft
