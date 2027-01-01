-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def hot (x : ℝ) : ℝ := if 1000 ≤ x then 1 else 0
def drift (γ x : ℝ) := x ^ (1 + γ/2) * exp (x/2000)
def wedge (v w : V) := ‖v‖^2 * ‖w‖^2 - inner ℝ v w ^ 2
def bracket (x y z : ℝ) :=
  (exp (x/2000) + exp (y/2000)) * z / 2000^2 -
    (exp (x/2000) - exp (y/2000)) * (x-y) / 2000

def contribution (γ ε : ℝ) (v w : V) :=
  4 * (‖v-w‖^2+ε)^(γ/2) * bracket (‖v‖^2) (‖w‖^2) (wedge v w)

/-- A separable pair estimate with a signed term for energetic particles
and a nonnegative term controlled by the partner's kinetic energy. -/
def charge (γ x y : ℝ) :=
  32 / 2000^2 * drift γ x * y -
    (if 1000 ≤ x ∧ y ≤ 12 then drift γ x / 10000 else 0)

end KacRelaxation.Soft
