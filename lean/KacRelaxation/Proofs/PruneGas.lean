-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedJumps
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.FieldBound
public import KacRelaxation.Proofs.CutBound
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Regularized
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.ExteriorEnergy
public import KacRelaxation.Static
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.TripleResult
public import KacRelaxation.Fourth
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.FourShell
public import KacRelaxation.Proofs.FieldCost
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

abbrev Label (n : ℕ) := Equiv.Perm (Idx n)

def resample (i j : Idx n) (x : Gas n) := angular.map (changePair i j x)

def resampling (e : Label n) := resample (e 0) (e 1)

def fastPair (e : Label n) : Set (Gas n) :=
  {x | (1:ℝ)/2 ≤ ‖x (e 0) - x (e 1)‖}

end Shell

end KacRelaxation
