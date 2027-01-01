-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelProject
public import KacRelaxation.Proofs.PeelVariance

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

theorem avg_empty (hp : Polar r ν) (hf : Boxed f B) (hd : Density (πN n) f)
    (hA : A = ∅) (a : Data A) (L : ℝ) : avg r (piece L A f) a ≤ 1 := by
  let _ := hp.probability
  let _ := gas_probability n
  have hb := piece_box hf L A
  have hh := (hp.formula _ hb.meas hb.integrable).2
  have he : (∫ b, avg r (piece L A f) b ∂ν) = avg r (piece L A f) a := by
    have hc (b : Data A) : b = a := by
      funext i
      exact False.elim ((Finset.ne_empty_iff_nonempty.mpr ⟨i.val,i.property⟩) hA)
    have hconst : avg r (piece L A f) = fun _ => avg r (piece L A f) a :=
      funext fun b => congrArg _ (hc b)
    conv_lhs => rw [hconst]
    simp
  rw [← he, ← hh, ← hd.mass]
  apply integral_mono hb.integrable hf.integrable
  intro x
  by_cases hx : x ∈ selected L A
  · rw [piece, Set.indicator_of_mem hx]
  · rw [piece, Set.indicator_of_notMem hx]
    exact (hf.bound x).1

theorem projected_score (hc : ChainRule) (hp : Polar r ν)
    (hf : Boxed f B) (hd : Density (πN n) f) (hA : 16 * A.card ≤ n+2) (hL : 48 ≤ L) :
    ∃ p, Factor A p ∧ ∀ᵐ a ∂ν, ∀ v : Gas n, readout A v = a →
      0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 5 * observed a + total A p v := by
  obtain ⟨⟨C,hb⟩,hi,hm,hs⟩ := hp.project hf hd L
  obtain ⟨p,hp',hu⟩ := chain_upper hc hb hi hm hs
  refine ⟨p,hp',?_⟩
  filter_upwards [hu.filter_mono hp.absolute.ae_le] with a ha
  intro v hv hpos
  by_cases hz : A = ∅
  · obtain ⟨_, ht⟩ := hp'.total_box
    exact (Real.log_nonpos hpos.le (avg_empty hp hf hd hz a L)).trans
      (add_nonneg (mul_nonneg (by norm_num) (observed_nonneg a)) (ht.bound v).1)
  have hc' : (1:ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hz)
  obtain ⟨he,he'⟩ := avg_support hL a hpos
  have hr := reference_bound r hA hc' a he he'
  have hlt : used k a < 3 * Count n := by linarith [used_upper r hA a]
  have hrf : 0 < reference k a := by rw [reference,ite_eq_left hlt]; positivity
  have hs' := ha v hv (mul_pos hrf hpos)
  change log (reference k a * avg r (piece L A f) a) ≤ 1 + total A p v at hs'
  rw [Real.log_mul hrf.ne' hpos.ne', reference, ite_eq_left hlt, Real.log_exp] at hs'
  linarith

end KacRelaxation.Peel
