-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelOrbit
public import KacRelaxation.Proofs.PeelSymmetry

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- Entropy cost of suppressing a part of a conditional law. -/
lemma mask_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {u : X → ℝ} (hu : Boxed u B) {S : Set X} (hS : MeasurableSet S) :
    rawEntropy μ (S.indicator u) ≤ rawEntropy μ u + ∫ x, u x ∂μ := by
  let g := S.indicator u
  let z := Sᶜ.indicator u
  have boxed (A : Set X) (hA : MeasurableSet A) : Boxed (A.indicator u) B := by
    refine ⟨hu.meas.indicator hA, fun x => ?_⟩
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact hu.bound _
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, (hu.bound x).1.trans (hu.bound x).2⟩
  have hg : Boxed g B := boxed S hS
  have hz : Boxed z B := boxed _ hS.compl
  let m := ∫ x, u x ∂μ
  let a := ∫ x, g x ∂μ
  let c := ∫ x, z x ∂μ
  have ha : 0 ≤ a := hg.mean.1
  have hc : 0 ≤ c := hz.mean.1
  have hm : m = a + c := by
    unfold m a c
    rw [← integral_add hg.integrable hz.integrable]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [g,z,hx])
  have he : H μ u = H μ g + H μ z := by
    unfold H
    rw [← integral_add hg.entropy hz.entropy]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [g,z,hx])
  have hj : c * log c ≤ H μ z :=
    convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
      (hz.part μ).nonneg hz.integrable hz.entropy
  change H μ g - a * log a ≤ H μ u - m * log m + m
  have h0 : 0 ≤ m := hu.mean.1
  rcases h0.eq_or_lt with h|h
  · have h₁ : a = 0 := by linarith
    have h₂ : c = 0 := by linarith
    rw [h₂, zero_mul] at hj
    rw [h₁, ← h, he]
    linarith
  have h₁ := Tightening.eta_tangent ha (log m)
  have h₂ := Tightening.eta_tangent hc (log m)
  rw [exp_log h, Tightening.eta] at h₁ h₂
  linarith only [he, hm, hj, h₁,h₂, congrArg (· * log m) hm]

lemma gap_zero (h : ∀ᵐ y ∂πN 1, f (redraw v y) = 0) : gap f v = 0 := by
  have hi : (∫ y, f (redraw v y) ∂πN 1) = 0 := integral_eq_zero_of_ae h
  have he : H (πN 1) (fun y => f (redraw v y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with y hy
    rw [hy,zero_mul,Pi.zero_apply]
  rw [gap,rawEntropy,hi,he,zero_mul,sub_zero]

lemma gap_congr {g : Gas n → ℝ}
    (h : ∀ᵐ y ∂πN 1, f (redraw v y) = g (redraw v y)) : gap f v = gap g v := by
  rw [gap,gap,rawEntropy,rawEntropy,integral_congr_ae h]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

def away (L : ℝ) (v : Gas n) := ((fast L v).erase 0 |>.erase 1).erase 2

lemma selected_away {y : Gas 1} (ha : eligible A) (h : redraw v y ∈ selected L A) : away L v = A := by
  rw [← h.1] at ha ⊢
  ext i
  by_cases h0 : i = 0
  · subst i; simp only [away,Finset.mem_erase,ha.1]; tauto
  by_cases h1 : i = 1
  · subst i; simp only [away,Finset.mem_erase,ha.2.1]; tauto
  by_cases h2 : i = 2
  · subst i; simp only [away,Finset.mem_erase,ha.2.2]; tauto
  simp [away,redraw,h0,h1,h2]

lemma fast_eq_away (h : tripleSq v ≤ L) : fast L v = away L v := by
  have h0 : (0:Idx n) ∉ fast L v := mt mem_fast.mp
    (by unfold tripleSq at h; nlinarith [sq_nonneg ‖v 1‖,sq_nonneg ‖v 2‖])
  have h1 : (1:Idx n) ∉ fast L v := mt mem_fast.mp
    (by unfold tripleSq at h; nlinarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 2‖])
  have h2 : (2:Idx n) ∉ fast L v := mt mem_fast.mp
    (by unfold tripleSq at h; nlinarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖])
  rw [away,Finset.erase_eq_of_notMem h0,Finset.erase_eq_of_notMem h1,Finset.erase_eq_of_notMem h2]

lemma away_redraw (L : ℝ) (v : Gas n) (y : Gas 1) : away L (redraw v y) = away L v := by
  ext i
  by_cases h0 : i = 0
  · simp [away,h0]
  by_cases h1 : i = 1
  · simp [away,h1]
  by_cases h2 : i = 2
  · simp [away,h2]
  simp [away,redraw,h0,h1,h2]

lemma load_redraw (ha : eligible A) (v : Gas n) (y : Gas 1) :
    load A (redraw v y) = load A v := by
  apply Finset.sum_congr rfl
  intro i hi
  have h0 : i ≠ 0 := fun e => ha.1 (e ▸ hi)
  have h1 : i ≠ 1 := fun e => ha.2.1 (e ▸ hi)
  have h2 : i ≠ 2 := fun e => ha.2.2 (e ▸ hi)
  simp [redraw,h0,h1,h2]

lemma mask_gap (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) (v : Gas n) :
    gap (piece L A f) v ≤ gap f v + average f v := by
  let _ := gas_probability 1
  have hm := (redraw_fixed v) (selected_meas L A)
  have he : (fun y => piece L A f (redraw v y)) =
      (redraw v ⁻¹' selected L A).indicator (fun y => f (redraw v y)) := by
    ext y
    by_cases h : redraw v y ∈ selected L A
    · exact (indicator_of_mem h f).trans (indicator_of_mem (show y ∈ redraw v ⁻¹' selected L A
        from h) (fun t => f (redraw v t))).symm
    exact (indicator_of_notMem h f).trans (indicator_of_notMem (show y ∉ redraw v ⁻¹' selected L A
      from h) (fun t => f (redraw v t))).symm
  rw [gap,he]
  exact mask_bound (orbit_box hf v) hm

lemma mask_low (hn : 2 ≤ n) (hf : Boxed f B) (ha : eligible A) (h : tripleSq v ≤ L) :
    gap (piece L A f) v ≤ gap f v := by
  by_cases hv : v ∈ selected L A
  · apply le_of_eq
    apply gap_congr
    filter_upwards [redraw_energy hn v] with y hy
    have hh : redraw v y ∈ selected L A :=
      ⟨(fast_eq_away (hy.2.trans_le h)).trans ((away_redraw L v y).trans
        ((fast_eq_away h).symm.trans hv.1)), (load_redraw ha v y).trans_le hv.2⟩
    exact Set.indicator_of_mem hh _
  · refine le_trans (le_of_eq (gap_zero ?_)) (gap_nonneg hf v)
    filter_upwards [redraw_energy hn v] with y hy
    apply Set.indicator_of_notMem
    intro hh
    exact hv ⟨(fast_eq_away h).trans (selected_away ha hh), (load_redraw ha v y).symm.trans_le hh.2⟩

lemma mask_high (hn : 2 ≤ n) (ha : eligible A) (hh : 3*L < tripleSq v) :
    gap (piece L A f) v = 0 := by
  apply gap_zero
  filter_upwards [redraw_energy hn v] with y hy
  apply Set.indicator_of_notMem
  intro hm
  have h : eligible (fast L (redraw v y)) := hm.1.symm ▸ ha
  simp only [eligible,mem_fast,not_lt] at h
  rw [← hy.2,tripleSq] at hh
  linarith [h.1,h.2.1,h.2.2]

def weight (γ : ℝ) (v : Gas n) := (1 + tripleEnergy v)^(γ/2)

def charge (γ L : ℝ) (f : Gas n → ℝ) (v : Gas n) :=
  weight γ v * gap f v + (4*L)^(γ/2) * (if L < tripleSq v then average f v else 0)

lemma weight_pos (γ : ℝ) (v : Gas n) : 0 < weight γ v :=
  rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (Triples.triple_nonneg _)) _

lemma charge_nonneg (hf : Boxed f B) (hL : 48 ≤ L) (γ : ℝ) (v : Gas n) :
    0 ≤ charge γ L f v :=
  add_nonneg (mul_nonneg (weight_pos _ _).le (gap_nonneg hf _))
    (mul_nonneg (rpow_nonneg (by linarith) _)
      (ite_nonneg (integral_nonneg (fun y => (hf.bound _).1)) le_rfl))

lemma piece_charge (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hf : Boxed f B)
    (ha : eligible A) (hL : 48 ≤ L) (v : Gas n) :
    weight γ v * gap (piece L A f) v ≤ charge γ L f v := by
  have hw := (weight_pos γ v).le
  by_cases h : 3*L < tripleSq v
  · rw [mask_high hn ha h, mul_zero]
    exact charge_nonneg hf hL γ v
  unfold charge
  split
  · have he : 1 + tripleEnergy v ≤ 4 * L := by
      rw [raw3] at h
      linarith [sq_nonneg ‖tripleMean v‖]
    have h' : weight γ v ≤ (4*L)^(γ/2) := rpow_le_rpow
      (add_nonneg zero_le_one (Triples.triple_nonneg _)) he (by linarith)
    calc
      _ ≤ weight γ v * (gap f v + average f v) :=
        mul_le_mul_of_nonneg_left (mask_gap hf L A v) hw
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h'
          (integral_nonneg (fun _ => (hf.bound _).1)))
  · rename_i h'
    rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (mask_low hn hf ha (le_of_not_gt h')) hw

end KacRelaxation.Peel
