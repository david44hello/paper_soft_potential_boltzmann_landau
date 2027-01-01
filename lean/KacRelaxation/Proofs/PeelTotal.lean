-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelCharge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def loadCost (L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  ∫ v, load A v * piece L A f v ∂πN n

lemma load_cost_nonneg (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    0 ≤ loadCost L f A :=
  integral_nonneg (fun v => mul_nonneg (load_nonneg A v) ((piece_box hf L A).bound v).1)

end KacRelaxation.Peel
