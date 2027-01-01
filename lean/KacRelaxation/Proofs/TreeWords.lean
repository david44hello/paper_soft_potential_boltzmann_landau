-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastEdge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open scoped Classical

def words : ℕ → Cut n → Finset (List (Label n))
  | 0, _ => {[]}
  | l+1, I => (choices I).biUnion fun e =>
      (words l (grow I e)).image (List.cons e)

def arrival (S : Set (Gas n)) : List (Label n) → Gas n → ℝ≥0∞
  | [] => S.indicator (fun _ => 1)
  | e :: w => fun x => ∫⁻ y, arrival S w y ∂resampling e x

lemma arrival_meas {S : Set (Gas n)} (hs : MeasurableSet S) (w : List (Label n)) :
    Measurable (arrival S w) := by
  let _ := angle_probability
  induction w with
  | nil => exact measurable_const.indicator hs
  | cons e w ih =>
    rw [arrival]
    simp_rw [resampling,resample,lintegral_map ih (change_meas _ _ _)]
    exact (ih.comp (gas_change_meas (e 0) (e 1))).lintegral_prod_right'

/-- A finite list of fixed collision sequences suffices. The constants and
exponent may depend on the size. Starting state and target set are arbitrary. -/
def WordEstimate (n : ℕ) :=
  ∃ (l : ℕ) (C δ : ℝ), 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
    ∀ S : Set (Gas n), MeasurableSet S → S ⊆ shellSet n → ∀ x ∈ shellSet n,
      ∀ w ∈ words l (seed n), arrival S w x ≤ ENNReal.ofReal ((C*(πN n).real S ^ δ)^l)

end Shell

end KacRelaxation
