-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def blend (p : ℝ) (f g : V → ℝ) (v : V) := (1-p) * f v + p * g v

def cross (f g : V → ℝ) (v w : V) := f v * g w + g v * f w

def narrow (p : ℝ) := exp (-2/p)

structure Balanced (u w : V) (t p : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/100
  close : ‖u‖^2 ≤ 1/100
  cost : p * ‖w‖^2 ≤ 1/100
  broad : t ∈ Icc (9/10:ℝ) (11/10)
  thin : narrow p ≤ 1/10
  center : (1-p) • u + p • w = 0
  energy : (1-p)*(‖u‖^2+3*t) + p*(‖w‖^2+3*narrow p) = 3

lemma bell_pos (u : V) {t : ℝ} (ht : 0 < t) (v : V) : 0 < bell u t v := by
  unfold bell
  positivity

lemma bell_smooth (u : V) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bell u t) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun v : V => v-u) := by fun_prop
  unfold bell
  exact contDiff_const.mul (((h.norm_sq ℝ).neg.div_const _).exp)

end KacRelaxation.Soft
