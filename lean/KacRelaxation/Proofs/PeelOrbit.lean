-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelTail
public import KacRelaxation.Proofs.FieldCost
public import KacRelaxation.Proofs.TripleResult
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.CutBound
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Regularized
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.ExteriorEnergy
public import KacRelaxation.Proofs.FieldBound
public import KacRelaxation.Static
public import KacRelaxation.Steps
public import KacRelaxation.Fourth
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.FourShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

set_option maxHeartbeats 700000

def gap (f : Gas n → ℝ) (v : Gas n) := rawEntropy (πN 1) (fun y => f (redraw v y))

lemma distinct (hn : 2 ≤ n) : (0:Idx n) ≠ 1 ∧ (0:Idx n) ≠ 2 ∧ (1:Idx n) ≠ 2 := by
  have h0 : (0 : Idx n).val = 0 := by simp
  have h1 : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n+2 by omega)
  have h2 : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n+2 by omega)
  simp only [Ne,Fin.ext_iff,h0,h1,h2]
  decide

lemma redraw_meas (n : ℕ) : Measurable (fun p : Gas n × Gas 1 => redraw p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  unfold redraw scale tripleEnergy tripleMean
  dsimp
  split_ifs <;> fun_prop

lemma redraw_fixed (v : Gas n) : Measurable (redraw v) := by
  apply Measurable.of_eval
  intro i
  unfold redraw
  dsimp only
  split_ifs <;> fun_prop

lemma orbit_box (hf : Boxed f B) (v : Gas n) : Boxed (fun y => f (redraw v y)) B :=
  hf.precomp (redraw_fixed v)

lemma gap_nonneg (hf : Boxed f B) (v : Gas n) : 0 ≤ gap f v := by
  let _ := gas_probability 1
  have hg := orbit_box hf v
  exact sub_nonneg.mpr (convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn
    isClosed_Ici (hg.part (πN 1)).nonneg hg.integrable hg.entropy)

lemma gap_eq (ht : TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B) :
    entropyField f =ᵐ[πN n] gap f := by
  let _ := gas_probability n
  filter_upwards [ht n hn f hf.meas hf.integrable,
    ht n hn (fun z => f z * log (f z)) (hf.meas.mul hf.meas.log) hf.entropy] with v hv hv'
  unfold entropyField
  dsimp only
  rw [hv,hv']
  rfl

lemma raw3 (v : Gas n) :
    tripleSq v = tripleEnergy v + 3 * ‖tripleMean v‖^2 := by
  have he : v 0 + v 1 + v 2 = (3:ℝ) • tripleMean v := by
    rw [tripleMean,smul_smul,show (3:ℝ)*(1/3:ℝ) = 1 by norm_num,one_smul]
  have hi : inner ℝ (v 0) (tripleMean v) + inner ℝ (v 1) (tripleMean v) +
      inner ℝ (v 2) (tripleMean v) = 3 * ‖tripleMean v‖^2 := by
    rw [← inner_add_left,← inner_add_left,he,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 =
    ‖v 0 - tripleMean v‖^2 + ‖v 1 - tripleMean v‖^2 +
    ‖v 2 - tripleMean v‖^2 + 3 * ‖tripleMean v‖^2
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real]
  linarith

lemma redraw_energy (hn : 2 ≤ n) (v : Gas n) :
    ∀ᵐ y ∂πN 1, tripleEnergy (redraw v y) = tripleEnergy v ∧
      tripleSq (redraw v y) = tripleSq v := by
  filter_upwards [gas_shell 1] with y hy
  obtain ⟨h01,h02,h12⟩ := distinct hn
  have hs : y 0 + y 1 + y 2 = 0 := by simpa [Idx,Fin.sum_univ_three,add_assoc] using hy.2
  have he : ‖y 0‖^2 + ‖y 1‖^2 + ‖y 2‖^2 = 9 := by
    have h := hy.1
    change (∑ i : Fin 3, ‖y i‖^2) = 3 * Count 1 at h
    rw [Fin.sum_univ_three] at h
    norm_num [Count,add_assoc] at h
    simpa [add_assoc] using h
  have hm : tripleMean (redraw v y) = tripleMean v := by
    change (1/3:ℝ) • (redraw v y 0 + redraw v y 1 + redraw v y 2) = _
    simp only [redraw,ite_true,ite_eq_right h01.symm,ite_eq_right h02.symm,ite_eq_right h12.symm]
    rw [show y 2 = -(y 0 + y 1) from eq_neg_of_add_eq_zero_right hs]
    module
  have hc : tripleEnergy (redraw v y) = tripleEnergy v := by
    let z := redraw v y
    change ‖z 0 - tripleMean z‖^2 + ‖z 1 - tripleMean z‖^2 + ‖z 2 - tripleMean z‖^2 = _
    dsimp only [z]
    rw [hm]
    simp only [redraw,ite_true,ite_eq_right h01.symm,ite_eq_right h02.symm,ite_eq_right h12.symm,
      add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_add,he]
    rw [scale,Real.sq_sqrt (div_nonneg (Triples.triple_nonneg _) (by norm_num))]
    ring
  exact ⟨hc,by rw [raw3,hm,hc,← raw3]⟩

end KacRelaxation.Peel
