-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelFrame

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

private lemma cube_compact {I : Type} [Fintype I] {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (cube (I := I) R) := by
  have he : cube (I := I) R = Metric.closedBall 0 R := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
    rfl
  rw [he]
  exact isCompact_closedBall _ _

theorem add_floor {I : Type} [Fintype I] {R B : ℝ} {u : (I → V) → ℝ}
    (hR : 0 ≤ R) (hu : Boxed u B) (hi : Integrable u volume) (hm : (∫ x, u x) ≤ 1)
    (hs : ∀ x ∉ cube R, u x = 0) :
    ∃ w : (I → V) → ℝ, Measurable w ∧ Integrable w volume ∧
      (∃ b C : ℝ, 0 < b ∧ ∀ x ∈ cube R, w x ∈ Icc b C) ∧
      (∀ x ∉ cube R, w x = 0) ∧ (∫ x, w x) ≤ 2 ∧ ∀ x, u x ≤ w x := by
  let S := cube (I := I) R
  have hS : IsCompact S := cube_compact hR
  have hsm := hS.measurableSet
  let a := volume.real S
  have ha : 0 ≤ a := measureReal_nonneg
  let b := 1 / (1 + a)
  have hb : 0 < b := by unfold b; positivity
  let w := fun x => u x + S.indicator (fun _ => b) x
  have hbi : Integrable (S.indicator (fun _ => b)) volume :=
    (integrable_indicator_iff hsm).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine ⟨w, hu.meas.add (measurable_const.indicator hsm), hi.add hbi,
    ⟨b, B+b, hb, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ S at hx
    rw [show w x = u x + b by simp only [w, Set.indicator_of_mem hx]]
    exact ⟨le_add_of_nonneg_left (hu.bound x).1, add_le_add_left (hu.bound x).2 _⟩
  · intro x hx
    change x ∉ S at hx
    simp only [w, hs x hx, Set.indicator_of_notMem hx, zero_add]
  · unfold w
    rw [integral_add hi hbi, integral_indicator_const _ hsm, smul_eq_mul]
    have he : a * b ≤ 1 := by
      rw [show b = 1 / (1+a) from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    change (∫ x, u x) + a * b ≤ 2
    linarith
  · intro x
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hb.le) x)

theorem read_update (i : ↥A) (v : Gas n) (t : V) :
    readout A (Function.update v i.val t) = Function.update (readout A v) i t := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [readout]
  · have hj' : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    simp only [readout, Function.update_of_ne hj, Function.update_of_ne hj']

def liftQ (A : Finset (Idx n)) (q : ↥A → Data A → ℝ) (i : Idx n) (v : Gas n) :=
  if h : i ∈ A then q ⟨i,h⟩ (readout A v) else 0

theorem lift_factor (q : ↥A → Data A → ℝ) (hm : ∀ i, Measurable (q i))
    (hn : ∀ i x, 0 ≤ q i x) (hb : ∃ M, ∀ i x, q i x ≤ M)
    (hi : ∀ i x, Integrable (fun t : V => q i (Function.update x i t)) volume ∧
        (∫ t : V, q i (Function.update x i t)) ≤ 1) : Factor A (liftQ A q) := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨?_,?_,⟨max M 0,?_⟩,?_,?_⟩
  · intro i
    change Measurable (fun v => liftQ A q i v)
    by_cases h : i ∈ A
    · simp only [liftQ, dite_eq_left h]
      exact (hm _).comp (readout_meas A)
    · simp only [liftQ, dite_eq_right h]
      exact measurable_const
  · intro i v
    unfold liftQ
    split
    · exact hn _ _
    · exact le_rfl
  · intro i v
    unfold liftQ
    split
    · exact (hM _ _).trans (le_max_left ..)
    · exact le_max_right ..
  · intro i v w h
    have he : readout A v = readout A w := funext fun j => h _ j.property
    simp only [liftQ, he]
  · intro i h v
    let j : ↥A := ⟨i,h⟩
    have he : ∀ t, readout A (Function.update v i t) =
        Function.update (readout A v) j t := read_update j v
    simp only [liftQ, dite_eq_left h, he]
    exact hi j _

theorem lift_score (q : ↥A → Data A → ℝ) (v : Gas n) :
    total A (liftQ A q) v = ∑ i, log (max 1 (q i (readout A v))) := by
  rw [total, ← Finset.sum_attach A (fun i => score (liftQ A q) i v), Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun i _ => by simp only [score, liftQ, dite_eq_left i.property]

theorem chain_upper (hc : ChainRule) {u : Data A → ℝ} (hu : Boxed u B)
    (hi : Integrable u volume) (hm : (∫ a, u a) ≤ 1)
    (hs : ∀ a ∉ cube (√(3 * Count n)), u a = 0) :
    ∃ p, Factor A p ∧ ∀ᵐ a ∂volume, ∀ v : Gas n, readout A v = a → 0 < u a →
      log (u a) ≤ 1 + total A p v := by
  obtain ⟨w,hw,hwi,hwpos,hwzero,hwm,hwu⟩ := add_floor (by positivity) hu hi hm hs
  obtain ⟨q,hq,hn,hb,hi',hprod⟩ :=
    hc (↥A) _ (by unfold Count; positivity) w hw hwi hwpos hwzero
  refine ⟨liftQ A q, lift_factor q hq hn hb hi', ?_⟩
  filter_upwards [hprod] with a ha
  intro v hv hp
  rw [lift_score, hv, Real.log_le_iff_le_exp hp, Real.exp_add, Real.exp_sum]
  refine (hwu a).trans ?_
  rw [ha]
  have hex (i : ↥A) : exp (log (max 1 (q i a))) = max 1 (q i a) :=
    exp_log (zero_lt_one.trans_le (le_max_left ..))
  simp only [hex]
  exact mul_le_mul (hwm.trans (by linarith [Real.add_one_le_exp 1]))
    (Finset.prod_le_prod₀ (fun i _ => hn i a) (fun i _ => le_max_right ..))
    (Finset.prod_nonneg fun i _ => hn i a) (exp_pos _).le

end KacRelaxation.Peel
