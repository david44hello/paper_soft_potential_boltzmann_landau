-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The finite and nonlinear proofs both optimize a choice of threshold.
These scalar inequalities keep the dependence of all constants explicit. -/
def PolyAt (C γ k H D m W : ℝ) :=
  0 < m ∧ m ≤ H ∧ m ≤ W ∧
  ∀ L : ℝ, 48 ≤ L → (18/L)^(k-1) * W ≤ m / (4*C) →
    H ≤ C * L^(α γ) * D + C * ((18/L)^(k-1) * W)

def ExpAt (C γ β a H D m W : ℝ) :=
  0 < m ∧ m ≤ H ∧ m ≤ W ∧
  ∀ L : ℝ, 48 ≤ L → expFactor β a * exp (-(a/2)*(L/18)^(β/2)) * W ≤ m / (4*C) →
    H ≤ C * L^(α γ) * D + C * (expFactor β a * exp (-(a/2)*(L/18)^(β/2)) * W)

def Basic (d : Data) (γ C : ℝ) :=
  ∀ m, Matches d m → ∀ n, 1 ≤ n → ∀ F : Gas n → ℝ, Good F → FiniteH (πN n) F →
    production m γ F ≠ ∞ →
    let H₀ := h (πN n) F
    let D := (production m γ F).toReal
    (∀ K : ℝ, 0 ≤ K → Capped (πN n) F K →
      (∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D + C * (1+K) * avg F (high (L/3))) ∧
      (∀ k : ℝ, 1 < k → H₀ ≤ (1+K) * moment (πN n) F k) ∧
      (∀ β a : ℝ, β ∈ Ioc (0 : ℝ) 2 → 0 < a → H₀ ≤ (1+K)*avg F (expo β a))) ∧
    (∀ k : ℝ, 1 < k → H₀ ≤ polySize F k ∧
      ∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D +
        C * 3^(k-1) * L^(-(k-1)) * polySize F k) ∧
    (∀ β a : ℝ, β ∈ Ioc (0 : ℝ) 2 → 0 < a → H₀ ≤ expSize F β a ∧
      ∀ L : ℝ, 48 ≤ L → H₀ ≤ C * L^(α γ) * D +
        C * expFactor β a * exp (-(a/2)*(L/3)^(β/2)) * expSize F β a)

end KacRelaxation.Soft
