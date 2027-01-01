-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cutoff
public import KacRelaxation.Soft.NonlinearExample

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Shell

/-- Theorem 2.1. Given FiberCells, AxisAngleFormula, PairLaw, UnitDirections,
SphereModes, LegendreMarkov and UniformGap. -/
theorem angular_entropy (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap) : ThreeGoal := by
  exact three_particle cells axis law hd hs hm hg

/-- Corollary 2.2. An implication from the three-particle estimates with any valid positive constants. -/
theorem rescaling : RescaledGoal := by
  exact any_triple

/-- Proposition 3.2. Given the seven inputs of Theorem 2.1 and SurfaceInputs. -/
theorem master_inequality (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs) : MasterGoal := by
  exact master_static inputs (angular_entropy cells axis law hd hs hm hg)

/-- Theorem 3.3. Given the seven inputs of Theorem 2.1 and SurfaceInputs. -/
theorem equilibrium_estimates (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs) : StaticGoal := by
  exact uniform_of_master (angular_entropy cells axis law hd hs hm hg) (master_inequality cells axis law hd hs hm hg inputs)

/-- Corollary 3.4. Given the seven inputs of Theorem 2.1 and SurfaceInputs. -/
theorem rousset_villani (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs) : UnconditionalGoal := by
  exact unconditional inputs (angular_entropy cells axis law hd hs hm hg)

/-- Theorem 3.5. Given the inputs of Theorem 3.3 and ProductInputs. -/
theorem nonlinear_equilibrium (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs) (u : ProductInputs) : NonlinearGoal := by
  exact nonlinear u (master_inequality cells axis law hd hs hm hg inputs) (rousset_villani cells axis law hd hs hm hg inputs)

/-- Theorem 4.5. Given the inputs of Theorem 3.3 and
FormTheory, SphericalCalculus and Isotropy. -/
theorem polynomial_relaxation (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs)
    (theory : FormTheory) (green : SphericalCalculus) (iso : Isotropy) : PolynomialGoal := by
  exact (relaxation theory green iso inputs.refresh (equilibrium_estimates cells axis law hd hs hm hg inputs)).1

/-- Theorem 4.6. Given the inputs of Theorem 3.3 and
FormTheory, SphericalCalculus and Isotropy. -/
theorem stretched_relaxation (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs)
    (theory : FormTheory) (green : SphericalCalculus) (iso : Isotropy) : StretchedGoal := by
  exact (relaxation theory green iso inputs.refresh (equilibrium_estimates cells axis law hd hs hm hg inputs)).2

/-- Corollary 4.7. Given the inputs of Theorem 3.3 and ProductInputs. -/
theorem equation_relaxation (cells : FiberCells) (axis : AxisAngleFormula) (law : PairLaw)
    (hd : UnitDirections) (hs : SphereModes) (hm : LegendreMarkov) (hg : UniformGap)
    (inputs : SurfaceInputs) (u : ProductInputs) : PDEGoal := by
  exact pde_of_nonlinear u.mass (nonlinear_equilibrium cells axis law hd hs hm hg inputs u)

/-- Theorem 5.1. Given GaussianIntegrals, ProjectionFormula, DifferenceProjection,
RefreshLaw and FiniteJumpTheory. -/
theorem particle_counterexample (h : GaussianIntegrals) (pf : ProjectionFormula)
    (d : DifferenceProjection) (l : RefreshLaw) (ft : FiniteJumpTheory) : FailureGoal := by
  exact cutoff_failure h pf d l ft

/-- Proposition 5.2. Given BellLaw, PolarRefresh and GaussianIntegrals. -/
theorem equation_counterexample (l : BellLaw) (pr : PolarRefresh) (g : GaussianIntegrals) : NonlinearFailure := by
  exact nonlinear_cutoff l pr g

end KacRelaxation.Soft
