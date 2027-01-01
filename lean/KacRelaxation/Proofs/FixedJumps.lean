-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.RootGap
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.Axial
public import KacRelaxation.Proofs.CutBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

private lemma slice_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (g : X → Y → Z) (hg : Measurable (Function.uncurry g)) (x : X) :
    Measurable (g x) := by
  have hx : Measurable (fun u : Y => (x,u)) := measurable_const.prodMk measurable_id
  exact hg.comp hx

lemma change_meas (i j : Idx n) (x : Gas n) : Measurable (changePair i j x) :=
  slice_left (changePair i j) (gas_change_meas i j) x

end Shell

end KacRelaxation
