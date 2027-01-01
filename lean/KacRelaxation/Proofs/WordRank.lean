-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordChart

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000

private lemma angle_diff : DifferentiableAt ℝ angleOp 0 := by
  have h : DifferentiableAt ℝ (NormedSpace.exp : Op → Op) (0 - star (0 : Op)) := by
    erw [star_zero Op,sub_zero]
    exact (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Op)).differentiableAt
  have hi : DifferentiableAt ℝ (fun a : Op => a) 0 := differentiableAt_id
  exact h.comp (0 : Op) (hi.sub hi.star)

private lemma end_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Label n)) (B : Fin w.length → Frame)
    (A : E → Fin w.length → Op) (f : E → Gas n) (ha : A 0 = 0)
    (hA : DifferentiableAt ℝ A 0) (hf : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (fun t => endpoint w B (A t) (f t)) 0 := by
  induction w generalizing f with
  | nil => exact hf
  | cons e w ih =>
    simp only [endpoint]
    apply ih _ (fun t i => A t i.succ) _
    · rw [ha]; rfl
    · exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mp hA i.succ
    have h0 : DifferentiableAt ℝ (fun t => angleOp (A t 0)) 0 := by
      have hangle : DifferentiableAt ℝ angleOp (A 0 0) := by rw [ha]; exact angle_diff
      exact hangle.comp (f := fun t => A t 0) 0 (differentiableAt_pi.mp hA 0)
    unfold edgeChart
    have hd := (deltaMap e).differentiableAt.comp 0 hf
    exact hf.add ((halfDip e).differentiableAt.comp 0
      ((h0.clm_apply ((B 0).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp 0 hd)).sub hd))

theorem endpoint_rank {x : Gas n} (hx : x ∈ shellSet n)
    {I : Cut n} {w : List (Label n)} (hw : w ∈ words (rankLength n) I) :
    ∃ B : Fin w.length → Frame, endpoint w B 0 x = x ∧
      ∀ z, centeredTangent x z →
        ∃ A, fderiv ℝ (fun C => endpoint w B C x) 0 A = z := by
  obtain ⟨Z,hZ,hfull⟩ := control_rank hx hw
  obtain ⟨B,hB,h⟩ := hZ.travels
  refine ⟨B,hB,fun z hz => ?_⟩
  obtain ⟨d,hd,A,hA⟩ := h z (hfull z hz)
  rw [Submodule.mem_bot] at hd
  subst d
  have hf : DifferentiableAt ℝ (fun C => endpoint w B C x) 0 :=
    end_diff w B id (fun _ => x) rfl differentiableAt_id (differentiableAt_const x)
  have ht : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const A
  refine ⟨A,?_⟩
  have hg := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (zero_smul ℝ A).symm
  exact hg.unique (hA (fun _ => x) rfl (hasDerivAt_const _ _))

end Shell

end KacRelaxation
