-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc
public import KacRelaxation.Soft.ArcClose
public import KacRelaxation.Soft.FormLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem diffusion_small (law : PairLaw) (hs : SmoothCap) :
    Small .diffusion 2 1 1 := by
  intro m hm G hf e z r hr hu
  cases m with
  | jump b => exact False.elim hm
  | landau =>
    let u := root G 0
    let B := (3 : ℝ≥0∞) * ENNReal.ofReal (r^4)
    have hm : Measurable u := hf.meas.sqrt.sub measurable_const
    have hJ : jumpSq e (root G z) r = jumpSq e u r := by
      simp only [jumpSq, root, u, sub_sub_sub_cancel_right]
    rw [hJ]
    have hb : B ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have hp : B ≠ 0 := mul_ne_zero (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine (pass_to_form u hb hp ?_).trans ?_
    · intro v hv
      refine (approx_jump law e r u v hm hv.continuous.measurable).trans ?_
      rw [show B = 3 * ENNReal.ofReal (r^4) from rfl, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right (hs e r hr hu v hv) _)
    · have hw : r^((2:ℝ)+2) = r^4 := by norm_num
      rw [one_mul, hw, raw, ← mul_assoc]
      apply mul_le_mul'
      · unfold B
        rw [mul_comm]
        exact mul_le_mul_right (by norm_num : (3 : ℝ≥0∞) ≤ 8) _
      · apply le_iSup_of_le (1:ℝ)
        apply le_iSup_of_le (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨one_pos,le_rfl⟩)
        rw [show u = (fun x => √(G x)) by ext; simp [u,root]]

end KacRelaxation.Soft
