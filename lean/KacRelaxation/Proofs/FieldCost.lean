-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FieldBound
public import KacRelaxation.Proofs.TripleZero

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {f : Gas n → ℝ}

open Triples

theorem field_cost (hex : AEStronglyMeasurable[outsideTriple n] (fun x : Gas n => tripleEnergy x)
    (πN n)) (hq : Triples.Projection n) (hf : Density (πN n) f) (hb : Bdd (πN n) f)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    tripleCost γ f = ∫ x, (1 + tripleEnergy x)^(γ/2) * entropyField f x ∂πN n := by
  letI := gas_probability n
  let g := (πN n)[f | outsideTriple n]
  let r := fun u : ℝ => (1+u)^(γ/2)
  let w := fun x : Gas n => r (tripleEnergy x)
  have hr : Continuous r := (continuous_const.add continuous_id).rpow_const
    (fun _ => Or.inr (show 0 ≤ γ/2 by linarith))
  have he : AEStronglyMeasurable[outsideTriple n] w (πN n) := hr.comp_aestronglyMeasurable hex
  have hw : AEStronglyMeasurable w (πN n) := he.mono (outside_le n)
  have hwB : ∀ᵐ x ∂πN n, ‖w x‖ ≤ (1+36*Count n)^(γ/2) := by
    filter_upwards [gas_shell n] with x hx
    obtain ⟨ha,hb',_⟩ := four_shell x hx.1 hx.2
    have h0 : 0 ≤ 1 + tripleEnergy x := by linarith
    dsimp only [w,r]
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg h0 _)]
    exact rpow_le_rpow h0 (by linarith) (by linarith)
  have hη : Integrable (massLog f) (πN n) := finite_of_bdd hf hb
  have hηw : Integrable (w * massLog f) (πN n) := hη.bdd_mul hw hwB
  have hp := condExp_mul_of_aestronglyMeasurable_left he hηw hη
  have hi : Integrable (w * (πN n)[massLog f | outsideTriple n]) (πN n) :=
    integrable_condExp.congr hp
  have hj : Integrable (w * massLog g) (πN n) := by
    have hf' : Density (πN n) g := ⟨stronglyMeasurable_condExp.measurable.mono
      (outside_le n) le_rfl, condExp_nonneg hf.nonneg, (integral_condExp (outside_le n)).trans hf.mass⟩
    obtain ⟨B,hB⟩ := hb
    have hg : Bdd (πN n) g := ⟨max 0 B,condExp_le_nonneg_const (le_max_left _ _)
      (hB.mono fun x hx => hx.trans (le_max_right _ _))⟩
    exact (show Integrable (massLog g) (πN n) from finite_of_bdd hf' hg).bdd_mul hw hwB
  have hcost : tripleCost γ f = cost f g w := by
    refine integral_congr_ae ?_
    filter_upwards [cond_zero (outside_le n) hf] with x hz
    by_cases h0 : f x = 0
    · simp [h0]
    have h1 : (πN n)[f | outsideTriple n] x ≠ 0 := mt hz h0
    rw [Real.log_div h0 h1, mul_assoc]
  rw [hcost, (hq f g hf hb EventuallyEq.rfl r hr).2.1]
  have hid : ∫ x, w x * massLog f x ∂πN n =
      ∫ x, (w * (πN n)[massLog f | outsideTriple n]) x ∂πN n := by
    exact (integral_condExp (outside_le n) (f:=w * massLog f) (μ:=πN n)).symm.trans
      (integral_congr_ae hp)
  change (∫ x, w x * massLog f x ∂πN n) - (∫ x, (w * massLog g) x ∂πN n) = _
  rw [hid, ← integral_sub hi hj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, entropyField, g, w, r, mul_sub]
  rfl

end KacRelaxation
