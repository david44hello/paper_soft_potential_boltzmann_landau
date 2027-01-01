-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def tensorField (f : V → ℝ) (g : V → V) (v : Gas n) : Gas n :=
  fun i => (∏ k ∈ Finset.univ.erase i, √(f (v k))) • g (v i)

def represents (u : Gas n → ℝ) (G : Gas n → Gas n) : Prop :=
  ∀ x z : Gas n, fderiv ℝ u x z = ∑ i, inner ℝ (G x i) (z i)

def boundedLinear (T : Gas n → Gas n → V) : Prop :=
  Measurable (Function.uncurry T) ∧
  (∀ x, IsLinearMap ℝ (T x)) ∧ ∃ b : ℝ, ∀ x z, ‖T x z‖ ≤ b * ‖z‖

def observation (T : Gas n → Gas n → V) (a : Gas n → ℝ)
    (G : Gas n → Gas n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (a x * ‖T x (G x)‖^2) ∂πN n

/-- Local Sobolev approximation of tensor products in polar coordinates.
The gradient convergence is tested through arbitrary bounded linear
observations, with continuous weights on the compact shell. -/
def SobolevSlices (ρ : ℕ → Measure Frame) : Prop :=
  ∀ n, 2 ≤ n → ∀ f : V → ℝ, Density volume f → ∀ g, weakRoot f g →
    ∀ᵐ y ∂ρ n, ∃ u : ℕ → Gas n → ℝ, ∃ G : ℕ → Gas n → Gas n,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) ∧ represents (u k) (G k)) ∧
      Tendsto (fun k => squareError (fun x => √(sectionF f y x)) (u k)) atTop (𝓝 0) ∧
      ∀ T, boundedLinear (n:=n) T → ∀ a, Continuous a → (∀ x, 0 ≤ a x) →
        Tendsto (fun k => observation T a (G k)) atTop
          (𝓝 (observation T a (fun x => y.2 • tensorField f g (physical y x))))

def projDiff (i j : Idx n) (x z : Gas n) : V :=
  tangent (‖x i - x j‖⁻¹ • (x i - x j)) (z i - z j)

def radialCoeff (γ ε : ℝ) (i j : Idx n) (x : Gas n) :=
  ((‖x i - x j‖)^2 + ε)^(γ/2) * (‖x i - x j‖/2)^2

def boltz (γ : ℝ) (b : Profile) (f : V → ℝ) (v w : V) :=
  (∫⁻ ω, weight γ ‖v-w‖ * b (cosine (v-w) ω) *
    diss (f v * f w) (f (post v w ω) * f (post v w (-ω))) ∂angular) / 2

def coulomb (γ : ℝ) (f : V → ℝ) (g : V → V) (v w : V) :=
  2 * (weight (γ+2) ‖v-w‖ * ENNReal.ofReal
    (‖tangent (‖v-w‖⁻¹ • (v-w)) (√(f w) • g v - √(f v) • g w)‖^2))

def costLift (n : ℕ) (f : V → ℝ) (q : V → V → ℝ≥0∞) (y : Frame) :=
  ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
    (∑ i : Idx n, ∑ j ∈ Finset.Ioi i, ∫⁻ x, two f q i j (physical y x) ∂πN n)

end KacRelaxation.Soft
