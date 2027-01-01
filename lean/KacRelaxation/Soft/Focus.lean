-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def refresh (e : Edge) (x : X) := angular.map (changePair (e 0) (e 1) x)

def root (G : X → ℝ) (z : ℝ) := fun x => √(G x) - z

def W (u : X → ℝ) (g : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (u x ^ 2) * g x ∂μ

def Q (e : Edge) (g : X → ℝ≥0∞) (x : X) := ∫⁻ y, g y ∂refresh e x

def Test (g : X → ℝ≥0∞) : Prop := Measurable g ∧ ∀ x, g x ≤ 1

/-- A family of single-step bounds at scales t ≤ 1. The actual cap may
have radius θ t with fixed θ ≤ 1. The factor θ is absorbed in A. -/
def Step (u : X → ℝ) (ν A D : ℝ) : Prop :=
  ∀ e : Edge, ∀ g, Test g → ∀ t : ℝ, 0 < t → t ≤ 1 →
    (W u g).toReal ≤ A * t^ν * D + A * t^(-2:ℝ) * (W u (Q e g)).toReal

def Control (d : Data) (ν A P : ℝ) :=
  ∀ m, Matches d m → ∀ G : X → ℝ, Density μ G → raw m 0 1 G ≠ ∞ →
    let D := (raw m 0 1 G).toReal
    (∀ z : ℝ, Step (root G z) ν A D) ∧
    (∫ x, (root G 1 x)^2 ∂μ) ≤ P * D

def Tail (G : X → ℝ) (z s : ℝ) :=
  ∫⁻ x in {x | exp s < G x}, ENNReal.ofReal (root G z x ^ 2) ∂μ

end KacRelaxation.Soft
