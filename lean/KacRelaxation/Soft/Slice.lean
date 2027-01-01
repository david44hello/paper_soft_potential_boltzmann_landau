-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def embed (hn : 2 ≤ n) (i : Idx 1) : Idx n := ⟨i.val,by omega⟩

def index (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (i : Idx 1) :=
  e.symm (embed hn i)

def slice (e : Equiv.Perm (Idx n)) (v : Gas n) (y : Gas 1) : Gas n :=
  let T := fun i => tripleMean v + √(tripleEnergy v/9) • y i
  (fun i => if i = 0 then T 0 else if i = 1 then T 1 else if i = 2 then T 2 else v i) ∘ e

def jumpLocal (b : Profile) (γ : ℝ) (f : Gas n → ℝ) (i j : Idx n) (x : Gas n) :=
  ∫⁻ w, weight γ ‖x i - x j‖ * b (cosine (x i - x j) w) *
    diss (f x) (f (changePair i j x w)) ∂angular

def landauLocal (γ : ℝ) (u : Gas n → ℝ) (i j : Idx n) (x : Gas n) :=
  ENNReal.ofReal (((‖x i - x j‖)^2 + 1)^(γ/2) * gradSq u i j x)

def threeSum (w : Idx n → Idx n → ℝ≥0∞) :=
  ∑ i, ∑ j ∈ Finset.Ioi i, w i j

def draw (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (w : Idx n → Idx n → Gas n → ℝ≥0∞)
    (v : Gas n) :=
  threeSum (n := 1) (fun i j =>
    ∫⁻ y, w (index hn e i) (index hn e j) (slice e v y) ∂πN 1)

def loss (γ : ℝ) (v : Gas n) := (2 * tripleEnergy v + 1)^(|γ|/2)

def partCost (m : Model) (γ : ℝ) (f : Gas n → ℝ) (v : Gas n) :=
  let g := fun y => f (slice (Equiv.refl _) v y)
  let a := ∫ y, g y ∂πN 1
  ENNReal.ofReal (a / loss γ v) * raw m 0 1 (fun y => a⁻¹ * g y)

def SliceBound (m : Model) (γ : ℝ) (f : Gas n → ℝ) (D : ℝ≥0∞) : Prop :=
  (∫⁻ v, partCost m γ f v ∂πN n) ≤ 12 * D

end KacRelaxation.Soft
