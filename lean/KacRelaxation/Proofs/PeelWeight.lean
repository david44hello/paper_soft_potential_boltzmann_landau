-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelFill
public import KacRelaxation.Proofs.PeelScore
public import KacRelaxation.Proofs.PeelHomogeneous

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

lemma weight_local (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 48 ≤ L)
    (hv : tripleSq v ≤ 3 * L) :
    1 + tripleEnergy v ≤ 4 * L^(1-γ/2) * weight γ v := by
  have hl : 0 < L := by linarith
  have he := Triples.triple_nonneg v
  have hp : 0 < 1 + tripleEnergy v := by linarith
  have h : 1 + tripleEnergy v ≤ 4*L := by
    rw [raw3] at hv
    linarith [sq_nonneg ‖tripleMean v‖]
  have hq : (4:ℝ)^(1-γ/2) ≤ 4 := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
      (show 1-γ/2 ≤ (1:ℝ) by linarith)
  calc
    _ = (1 + tripleEnergy v)^(1-γ/2) * weight γ v := by
      rw [weight,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    _ ≤ (4*L)^(1-γ/2) * weight γ v :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le h (by linarith)) (weight_pos _ _).le
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hl.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
        (weight_pos _ _).le

lemma Frame.weight_fill (r : Frame A k) {a : Data A} (hv : 1/4 ≤ variance k a)
    (hn : 2 ≤ n) (hf : Boxed f B) (ha : eligible A)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 48 ≤ L) (y : Gas k) :
    weight 2 y * gap (fun x => piece L A f (fill r a x)) y ≤
      16 * L^(1-γ/2) * (weight γ (fill r a y) * gap (piece L A f) (fill r a y)) := by
  have ht : 0 ≤ variance k a := by linarith
  rw [r.gap_fill ht,← mul_assoc]
  by_cases h : 3*L < tripleSq (fill r a y)
  · rw [mask_high hn ha h,mul_zero,mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (gap_nonneg (piece_box hf L A) _)
  have hh := weight_local hγ hg hL (le_of_not_gt h)
  have hc : 1 + tripleEnergy y ≤ 4 * (1 + tripleEnergy (fill r a y)) := by
    rw [r.energy_fill ht]
    linarith [mul_le_mul_of_nonneg_right hv (Triples.triple_nonneg y)]
  rw [weight,show (2:ℝ)/2=1 by norm_num,Real.rpow_one]
  linarith only [hh,hc]

lemma Frame.int_fill (r : Frame A k) {a : Data A} (hv : 0 ≤ variance k a)
    (ht : TripleLaw) (hk : 2 ≤ k) (hf : Boxed f B) (hγ : 0 ≤ γ) :
    Integrable (fun y => weight γ (fill r a y) * gap f (fill r a y)) (πN k) := by
  let g := fun x => f (fill r a x)
  have hg : Boxed g B := hf.precomp (r.fill_meas a)
  have hi : Integrable (gap g) (πN k) := by
    simpa [weight] using weighted_gap_int ht hk (le_refl (0:ℝ)) hg
  simp only [← r.gap_fill hv]
  refine weight_int (B:=(1 + variance k a * (36*Count k))^(γ/2)) hi ?_ ?_
  · exact (show Measurable (weight γ (n:=n)) by unfold weight tripleEnergy; fun_prop).comp
      (r.fill_meas a)
  filter_upwards [gas_shell k] with y hy
  rw [abs_of_pos (weight_pos _ _),weight,r.energy_fill hv]
  have hb := (four_shell y hy.1 hy.2).2.1
  exact rpow_le_rpow (add_nonneg zero_le_one (mul_nonneg hv (Triples.triple_nonneg _)))
    (by linarith only [mul_le_mul_of_nonneg_left hb hv]) (by linarith)

end KacRelaxation.Peel
