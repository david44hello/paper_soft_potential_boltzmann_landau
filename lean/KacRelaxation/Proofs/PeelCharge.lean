-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelMask

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

lemma average_int (ht : TripleLaw) (hn : 2 ≤ n) (hm : Measurable f)
    (hi : Integrable f (πN n)) :
    Integrable (average f) (πN n) ∧ (∫ v, average f v ∂πN n) = ∫ v, f v ∂πN n := by
  let _ := gas_probability n
  have h := ht n hn f hm hi
  exact ⟨integrable_condExp.congr h, (integral_congr_ae h.symm).trans
    (integral_condExp (outside_le n))⟩

lemma weighted_gap_int (ht : TripleLaw) (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hf : Boxed f B) :
    Integrable (fun v => weight γ v * gap f v) (πN n) := by
  let _ := gas_probability n
  obtain ⟨hi,_⟩ := average_int ht hn hf.meas hf.integrable
  have hm : Measurable (average f) := by
    let _ := gas_probability 1
    exact ((hf.meas.comp (redraw_meas n)).stronglyMeasurable.integral_prod_right'
      (ν := πN 1)).measurable
  have ha : Boxed (average f) B :=
    ⟨hm,fun v => by let _ := gas_probability 1; exact (orbit_box hf v).mean⟩
  have he := (average_int ht hn (f:=fun z => f z * log (f z))
    (hf.meas.mul hf.meas.log) hf.entropy).1
  have hi' : Integrable (gap f) (πN n) := he.sub ha.entropy
  refine weight_int (B:=(1 + 36 * Count n)^(γ/2)) hi' ?_ ?_
  · unfold weight tripleEnergy
    fun_prop
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_pos (weight_pos _ _)]
  obtain ⟨hp,hb,_⟩ := four_shell v hv.1 hv.2
  exact rpow_le_rpow (by linarith) (by linarith) (by linarith)

lemma gap_cost (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f B) (hd : Density (πN n) f) (hγ : 0 ≤ γ) :
    (∫ v, weight γ v * gap f v ∂πN n) = tripleCost γ f := by
  rw [field_cost (exterior_energy hn) hq hd ⟨B,ae_of_all _ (fun z => (hf.bound z).2)⟩ hγ]
  apply integral_congr_ae
  filter_upwards [gap_eq ht hn hf] with v hv
  rw [hv]
  rfl

def large (n : ℕ) (L : ℝ) : Set (Gas n) := {v | L < tripleSq v}

lemma large_meas (n : ℕ) (L : ℝ) : MeasurableSet (large n L) :=
  (isOpen_lt continuous_const (show Continuous (tripleSq (n:=n)) by unfold tripleSq; fun_prop)).measurableSet

def slow (γ L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  if eligible A then ∫ v, weight γ v * gap (piece L A f) v ∂πN n else 0

lemma slow_nonneg (hf : Boxed f B) (γ L : ℝ) (A : Finset (Idx n)) :
    0 ≤ slow γ L f A :=
  ite_nonneg (integral_nonneg fun v => mul_nonneg (weight_pos _ _).le
    (gap_nonneg (piece_box hf L A) v)) le_rfl

end KacRelaxation.Peel
