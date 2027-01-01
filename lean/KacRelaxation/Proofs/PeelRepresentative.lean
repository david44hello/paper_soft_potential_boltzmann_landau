-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelTotal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def invariant (f : Gas n → ℝ) := ∀ (e : Equiv.Perm (Idx n)) (v : Gas n), f (v ∘ e) = f v

end KacRelaxation.Peel
