-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Soft.Evolve

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def entropy (F : ℝ → Gas n → ℝ) (t : ℝ) := h (πN n) (F t)

def EntropyLaw (m : Model) (γ : ℝ) :=
  ExistsFlow m γ ∧ ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ,
    Solution m γ F → Good (F 0) → FiniteH (πN n) (F 0) →
    (∀ t, 0 ≤ t → Good (F t) ∧ FiniteH (πN n) (F t) ∧
      ∀ K, 0 ≤ K → Capped (πN n) (F 0) K → Capped (πN n) (F t) K) ∧
    Dissipates (entropy F) (fun t => production m γ (F t))

def CostGrowth (m : Model) (γ : ℝ) (w : V → ℝ)
    (U : ∀ {n}, (Gas n → ℝ) → ℝ) (p A : ℝ) :=
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution m γ F →
    Good (F 0) → FiniteH (πN n) (F 0) → ∀ t, 0 ≤ t →
    avg (F t) w ≤ avg (F 0) w + A * (1+t)^p ∧
    U (F t) ≤ U (F 0) + A * (1+t)^p * entropy F 0

def PolyGrowth (m : Model) (γ k p A : ℝ) :=
  CostGrowth m γ (power k) (fun F => uk F k) p A

def GaussianGrowth (γ A : ℝ) :=
  CostGrowth .landau γ (expo 2 starA) (fun F => weighted F (expo 2 starA)) 1 A

def PolySizeControl (m : Model) (γ k p B : ℝ) :=
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution m γ F →
    Good (F 0) → FiniteH (πN n) (F 0) →
    ProfileBound (entropy F) (fun t => entropy F t / polySize (F 0) k)
      (fun t => polySize (F t) k / polySize (F 0) k) (polySize (F 0) k) B p ∧
    ∀ K : ℝ, 0 ≤ K → Capped (πN n) (F 0) K →
    let size := (1+K) * moment (πN n) (F 0) k
    ProfileBound (entropy F) (fun t => entropy F t / size)
      (fun t => (1+K)*moment (πN n) (F t) k / size) size B p

def GaussianSizeControl (γ B : ℝ) :=
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution .landau γ F →
    Good (F 0) → FiniteH (πN n) (F 0) →
    ProfileBound (entropy F) (fun t => entropy F t / expSize (F 0) 2 starA)
      (fun t => expSize (F t) 2 starA / expSize (F 0) 2 starA) (expSize (F 0) 2 starA) B 1 ∧
    ∀ K : ℝ, 0 ≤ K → Capped (πN n) (F 0) K →
    let size := (1+K) * avg (F 0) (expo 2 starA)
    ProfileBound (entropy F) (fun t => entropy F t / size)
      (fun t => (1+K)*avg (F t) (expo 2 starA) / size) size B 1

end KacRelaxation.Soft
