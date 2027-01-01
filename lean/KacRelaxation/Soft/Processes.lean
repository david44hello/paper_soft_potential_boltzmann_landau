-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Canonical
public import KacRelaxation.Soft.TestClosure
public import KacRelaxation.Soft.FiberLower
public import KacRelaxation.Soft.RelabelForm
public import KacRelaxation.Soft.NoTies
public import KacRelaxation.Soft.Closure
public import KacRelaxation.Soft.Uniform
public import KacRelaxation.Soft.EmpiricalLimit
public import KacRelaxation.Soft.PDE

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma separation (n : ℕ) : Separate n := fun _ _ h => no_ties h

lemma profile_meas {d m} (hm : Matches d m) : ProfileMeasurable m := by
  cases d <;> cases m
  · exact hm.1
  · trivial
  · exact False.elim hm
  · trivial

theorem evolution (theory : FormTheory) (green : SphericalCalculus) (iso : Isotropy) (l : RefreshLaw) :
    EvolutionInput ∧ ApproximateFlow := by
  have key (d m γ) (_ : Valid d) (hm : Matches d m) (hw : weakAngle m)
      (hg : γ ∈ Icc (-2:ℝ) 0) (n : ℕ) (hn : 1 ≤ n) :
      ∃ S : Operator n, Canonical m γ S ∧ Approximation m γ S := by
    cases m with
    | jump b =>
      have hb : Measurable b := profile_meas hm
      exact theory.jump n hn l (separation n) (kernel_symmetry l n) γ b hg.2 hb
        (jumps_increase hg.2 b) (jump_domain (fun _ _ h => moment_finite iso hb hw hg h))
        (jump_invariant l hb n γ)
    | landau =>
      obtain ⟨L,hL⟩ := green.1
      obtain ⟨S,hs,ht⟩ := theory.diffusion n hn l (separation n)
        (fiber_identity l (separation n)) γ hg.2 (diffusion_increases hg) (diffusion_domain n hg)
        (core_identity l (separation n) green.2.1 γ) (diff_invariant n γ)
      exact ⟨S,hs,fun W H hw => ht W H
        (generator_test l (separation n) green.2.2 hg (green_fiber hL hw))⟩
  constructor
  · intro d m γ hv hm hw hg
    refine entropy_law l (profile_meas hm) ?_
    intro n hn
    obtain ⟨S,hs,_⟩ := key d m γ hv hm hw hg n hn
    exact ⟨S,hs⟩
  intro d m γ hv hm hw hg n hn F hF hf
  obtain ⟨S,hs,ha⟩ := key d m γ hv hm hw hg n hn
  exact ⟨S,hs.toHeatCalculus.toMarkov,ha,agrees hs hF hf⟩

theorem relaxation (theory : FormTheory) (green : SphericalCalculus) (iso : Isotropy)
    (l : RefreshLaw) (st : StaticGoal) : PolynomialGoal ∧ StretchedGoal :=
  particle_rates iso (evolution theory green iso l).1 (evolution theory green iso l).2 st

open Shell

end KacRelaxation.Soft
