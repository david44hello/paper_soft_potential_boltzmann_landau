-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open scoped RealInnerProductSpace
open InnerProductGeometry

/-- Half-turn about the incoming relative velocity. -/
def mirror (a u : V) : V := (2 * inner ℝ a u / ‖a‖ ^ 2) • a - u

def fraction (θ : ℝ) : ℝ := (1 - |cos θ|)/2

def energyChange (k : ℝ) (v w u : V) :=
  (‖post v w u‖ ^ (2*k) + ‖post v w (-u)‖ ^ (2*k)) - (‖v‖ ^ (2*k) + ‖w‖ ^ (2*k))

def energyDrift (k C x y : ℝ) :=
  -(x^k+y^k) + C * (x^(k-1)*y + y^(k-1)*x)

def CenteredPower (k C : ℝ) : Prop :=
  ∀ x y d z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ d → d ≤ 1/2 → z^2 ≤ 4*d*x*y →
    let a := (1-d)*x + d*y
    let b := d*x + (1-d)*y
    0 ≤ a+z → 0 ≤ a-z → 0 ≤ b+z → 0 ≤ b-z →
    ((a+z)^k+(a-z)^k+(b+z)^k+(b-z)^k)/2 - (x^k+y^k) ≤
      -d*(x^k+y^k) + C*d*(x^(k-1)*y+y^(k-1)*x)

def MirrorLaw : Prop :=
  ∀ a : V, a ≠ 0 → MeasurePreserving (mirror a) angular angular

end KacRelaxation
