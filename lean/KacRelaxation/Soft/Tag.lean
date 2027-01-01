-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def single (B : Set V) (i : Idx n) (x : Gas n) := B.indicator (fun _ => (1:ℝ)) (x i)
def marked (B : Set V) (x : Gas n) := (∑ i, single B i x) / Count n
def tagged (B : Set V) (p : ℝ) (x : Gas n) := marked B x / p
def mix (B : Set V) (p : ℝ) (x : Gas n) := 1/2 + tagged B p x / 2
def someMark (n : ℕ) (B : Set V) : Set (Gas n) := {x | ∃ i, x i ∈ B}
def rare (n : ℕ) := exp (-Count n)

def smallSet (n : ℕ) (B : Set V) :=
  MeasurableSet B ∧ ∀ i : Idx n, (πN n).real (hit B i) = rare n

def tagMoment (n : ℕ) (B : Set V) (w : V → ℝ) :=
  avg (tagged (n:=n) B (rare n)) w

def pairRate (γ : ℝ) (B : Set V) (i j : Idx n) :=
  ∫⁻ x in hit B i, weight γ ‖x i-x j‖ ∂πN n

def slowSet (n : ℕ) (B : Set V) (γ D : ℝ) :=
  ∀ i j : Idx n, i ≠ j → pairRate γ B i j ≤ ENNReal.ofReal (rare n * D)

def tilt (n : ℕ) (B : Set V) := mix (n:=n) B (rare n)

end KacRelaxation.Soft
