-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.MassGrowth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem moments (iso : Isotropy) (law : EvolutionInput) (limits : ApproximateFlow) :
    MomentInput := by
  intro d γ k Λ hv hg hk hΛ
  have hk' : 2 < k := by linarith [abs_nonneg γ]
  obtain ⟨A,hA,ha⟩ := jump_control iso hg hk' hΛ
  obtain ⟨B,hB,hb⟩ := diff_control hg hk'
  let C := max A B
  have hc := hA.trans_le (le_max_left A B)
  refine ⟨C,hc,?_⟩
  intro m hm hw hs
  have app := limits d m γ hv hm hw hg
  have hE := law d m γ hv hm hw hg
  have both (n : ℕ) (S : Operator n) (hh : Approximation m γ S) :
      Controls S (power k) C 1 ∧ (γ = 0 → Controls S (power k) C 0) := by
    cases m with
    | jump b =>
      obtain ⟨h1,h2⟩ := ha hv hm hs n S hh
      exact ⟨h1.mono (le_max_left ..),fun h => (h2 h).mono (le_max_left ..)⟩
    | landau =>
      obtain ⟨h1,h2⟩ := hb n S hh
      exact ⟨h1.mono (le_max_right ..),fun h => (h2 h).mono (le_max_right ..)⟩
  have h0 := growth_of_control m γ (w:=power k) (A:=C) (hw:=power_cont (by linarith))
    (hw0:=fun _ => by unfold power; positivity) (hE:=hE) (hF:=app)
  exact ⟨(h0 1 fun n _ S _ hh => (both n S hh).1).2,
    fun h => (h0 0 fun n _ S _ hh => (both n S hh).2 h).2⟩

theorem gaussian_moments (law : EvolutionInput) (limits : ApproximateFlow) : GaussianInput := by
  intro γ hg
  have hA : 0 < exp 1 := exp_pos _
  refine ⟨exp 1,hA,?_⟩
  have hE := law .diffusion .landau γ trivial trivial trivial hg
  have hF := limits .diffusion .landau γ trivial trivial trivial hg
  refine (growth_of_control _ _ 1 (exp 1) (expo 2 starA)
    (expo_cont (by norm_num) starA) (fun _ => (exp_pos _).le) hE hF ?_).1
  intro n hn S hS h
  by_cases h2 : 2 ≤ n
  · exact (gaussian_control hg h2 S h).mono (one_le_exp_iff.mpr zero_le_one)
  exact small_gaussian hS (by omega)

theorem particle_rates (iso : Isotropy) (law : EvolutionInput) (limits : ApproximateFlow)
    (st : StaticGoal) : PolynomialGoal ∧ StretchedGoal :=
  ⟨polynomial_of_inputs st law (moments iso law limits),
    stretched_of_inputs st law (gaussian_moments law limits)⟩

end KacRelaxation.Soft
