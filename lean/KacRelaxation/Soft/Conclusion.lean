-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Three
public import KacRelaxation.Soft.Transfer
public import KacRelaxation.Soft.Exchange
public import KacRelaxation.Soft.CapJump
public import KacRelaxation.Soft.CapAlgebra
public import KacRelaxation.Soft.Passage
public import KacRelaxation.Soft.ArcCompare

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Shell

theorem control_of_small (law : PairLaw) (gap : MaxwellGap) {d : Data} {ν θ K : ℝ}
    (small : Small d ν θ K) (hk : 0 < K) (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < ν) :
    ∃ A P : ℝ, 0 < A ∧ 0 < P ∧ Control d ν A P := by
  obtain ⟨P,hP,hvar⟩ := variance_control gap small hk ht ht'
  obtain ⟨A,hA,hstep⟩ := cap_uniform hk ht ht' hn
  refine ⟨A,P,hA,hP,?_⟩
  intro m hm G hf hd
  refine ⟨?_,hvar m hm G hf hd⟩
  intro z e g hg t ht0 ht1
  have hr : 0 < θ*t := by positivity
  have hu : θ*t ≤ θ := mul_le_of_le_one_right ht.le ht1
  refine hstep t _ _ _ ht0 ht1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ?_
  exact real_cap hf z e hg (by positivity) hd (small m hm G hf e z (θ*t) hr hu)
    (cap_step law e (hf.meas.sqrt.sub measurable_const) hg hr (hu.trans ht'))

/-- Theorem 2.1 and Corollary 2.2. Constants depend only on the lower
profile parameters in the jump case and are absolute in the diffusion case. -/
theorem triple (interval : IntervalSublevel) (cells : FiberCells) (axis : AxisAngleFormula)
    (law : PairLaw) (gap : MaxwellGap) (smooth : SmoothCap)
    (d : Data) (hv : Valid d) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Three d a b c ∧ Rescaled d a b c := by
  have hs : ∃ ν θ K : ℝ, 0 < ν ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < K ∧ Small d ν θ K := by
    cases d with
    | grazing m a ν =>
      obtain ⟨hm,ha,_,hn,_⟩ := hv
      refine ⟨ν,min 1 a,2/m,hn,lt_min one_pos ha,min_le_left _ _,by positivity,?_⟩
      intro M hM G hf e z r hr hu
      exact jump_small law hm hn M hM G hf e z r hr (hu.trans (min_le_right _ _))
    | diffusion =>
      exact ⟨2,1,1,by norm_num,one_pos,le_rfl,one_pos,
        diffusion_small law smooth⟩
  obtain ⟨ν,θ,K,hn,ht,ht',hk,small⟩ := hs
  obtain ⟨A,P,hA,hP,control⟩ := control_of_small law gap small hk ht ht' hn
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := three_from_control hn hA hP interval cells axis control
  exact ⟨a,b,c,ha,hb,hc,h,rescale ha hc h⟩

end KacRelaxation.Soft
