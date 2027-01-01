-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelSet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

lemma weight_int {g w : Gas n → ℝ} (hi : Integrable g (πN n)) (hm : Measurable w)
    (hb : ∀ᵐ x ∂πN n, |w x| ≤ B) : Integrable (fun x => w x * g x) (πN n) := by
  refine (hi.norm.const_mul B).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul,Real.norm_eq_abs (w x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma load_piece_int (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    Integrable (fun v => load A v * piece L A f v) (πN n) := by
  let _ := gas_probability n
  refine weight_int (B:=3*Count n) (piece_box hf L A).integrable (load_meas A) ?_
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_nonneg (load_nonneg A v)]
  exact (load_le A v).trans_eq hv.1

lemma perm_int {g : Gas n → ℝ} (hg : Measurable g) (e : Equiv.Perm (Idx n)) :
    (∫ v, g (v ∘ e) ∂πN n) = ∫ v, g v ∂πN n := by
  have hp := gas_permute e
  have he := integral_map (μ := πN n) hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm

def budget (L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  max 0 (H (πN n) (piece L A f))

end KacRelaxation.Peel
