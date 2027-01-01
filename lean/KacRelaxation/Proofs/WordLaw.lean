-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordRank

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- The averaging functional of any random parameter whose exponential
rotates each fixed vector to a uniform point of its sphere. -/
def UniformAction (R : (Op → ℝ≥0∞) → ℝ≥0∞) :=
  ∀ v : V, ∀ g : V → ℝ≥0∞, Measurable g →
    R (fun A => g (angleOp A v)) = ∫⁻ u, g (‖v‖ • u) ∂angular

def replaceDelta (e : Label n) (x : Gas n) (v : V) :=
  x + halfDip e (v - deltaMap e x)

lemma replace_eq (e : Label n) (x : Gas n) (u : V) :
    replaceDelta e x (‖deltaMap e x‖ • u) = changePair (e 0) (e 1) x u := by
  have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  let i := e 0
  let j := e 1
  change x + (1/2 : ℝ) • dip i j (‖x i - x j‖ • u - (x i - x j)) = _
  dsimp only [i,j]
  funext k
  by_cases hi : k = e 0
  · subst k
    simp [dip,changePair,post,he]
    module
  by_cases hj : k = e 1
  · subst k
    simp [dip,changePair,post,he.symm]
    module
  simp [dip,changePair,hi,hj]

lemma replace_meas (e : Label n) (x : Gas n) : Measurable (replaceDelta e x) := by
  unfold replaceDelta
  fun_prop

def accumulate (R : (Op → ℝ≥0∞) → ℝ≥0∞) :
    (w : List (Label n)) → ((Fin w.length → Op) → ℝ≥0∞) → ℝ≥0∞
  | [], g => g Fin.elim0
  | _::t, g => R fun a => accumulate R t (fun A => g (Fin.cons a A))

theorem word_law {R : (Op → ℝ≥0∞) → ℝ≥0∞} (hR : UniformAction R)
    {S : Set (Gas n)} (hS : MeasurableSet S) (w : List (Label n))
    (B : Fin w.length → Frame) (x : Gas n) :
    accumulate R w (fun A => S.indicator (fun _ => 1) (endpoint w B A x)) =
      arrival S w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [accumulate,endpoint,Fin.cons_succ,Fin.cons_zero,ih]
    simp only [arrival,resampling,resample]
    rw [lintegral_map (arrival_meas hS w) (change_meas _ _ _)]
    have hp := hR (B 0 (deltaMap e x)) (arrival S w ∘ replaceDelta e x)
      ((arrival_meas hS w).comp (replace_meas _ _))
    simp only [Function.comp_apply,LinearIsometryEquiv.norm_map,replace_eq] at hp
    exact hp

end Shell

end KacRelaxation
