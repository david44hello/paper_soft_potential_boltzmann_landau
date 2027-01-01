-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelPartner

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {p : Family n} {i j k : Idx n} {e : Equiv.Perm (Idx n)}

def scoreCost (L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) (q : Idx n → Gas n → ℝ) :=
  ∫ v, total A q v * piece L A f v ∂πN n

end KacRelaxation.Peel
