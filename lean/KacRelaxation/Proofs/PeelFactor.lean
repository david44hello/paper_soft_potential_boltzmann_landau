-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelRepresentative

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- One-coordinate conditional densities. A history belongs to the indicated
set of coordinates. Changing the other coordinates has no effect. -/
abbrev Family (n : ℕ) := Finset (Idx n) → Idx n → (Gas n → ℝ)

structure Factor (A : Finset (Idx n)) (p : Idx n → (Gas n → ℝ)) : Prop where
  meas : ∀ i, Measurable (p i)
  nonneg : ∀ i v, 0 ≤ p i v
  bounded : ∃ M : ℝ, ∀ i v, p i v ≤ M
  localize : ∀ i v w, (∀ j ∈ A, v j = w j) → p i v = p i w
  unit : ∀ i ∈ A, ∀ v, Integrable (fun t : V => p i (Function.update v i t)) volume ∧
    (∫ t : V, p i (Function.update v i t)) ≤ 1

def score (p : Idx n → (Gas n → ℝ)) (i : Idx n) (v : Gas n) := log (max 1 (p i v))
def total (A : Finset (Idx n)) (p : Idx n → (Gas n → ℝ)) (v : Gas n) := ∑ i ∈ A, score p i v

def offer (L : ℝ) (p : Family n) (i j k : Idx n) (v : Gas n) :=
  if i ∈ fast L v ∧ j ∈ partners L v ∧ k ∈ (partners L v).erase j
    then score (p (fast L v)) i v else 0

variable {p : Family n} {i j k : Idx n} {e : Equiv.Perm (Idx n)}

theorem Factor.score_box {A : Finset (Idx n)} {q : Idx n → (Gas n → ℝ)} (hq : Factor A q) :
    ∃ M, ∀ i, Boxed (score q i) M := by
  obtain ⟨M,hM⟩ := hq.bounded
  refine ⟨log (max 1 M), fun i => ⟨(measurable_const.max (hq.meas i)).log, fun v => ?_⟩⟩
  have hh := le_max_left (1:ℝ) (q i v)
  exact ⟨Real.log_nonneg hh, Real.log_le_log (zero_lt_one.trans_le hh)
    (max_le_max le_rfl (hM i v))⟩

theorem offer_box (hp : ∀ A, Factor A (p A)) (L : ℝ) (i j k : Idx n) :
    ∃ M, Boxed (offer L p i j k) M := by
  choose b hb using fun A => (hp A).score_box
  let g := fun v : Gas n => score (p (fast L v)) i v
  have hg : Measurable g := by
    have he : g = fun v => ∑ A : Finset (Idx n), (if fast L v = A then score (p A) i v else 0) := by
      funext v
      simp [g]
    rw [he]
    exact Finset.measurable_fun_sum _ fun A _ =>
      Measurable.ite (fast_meas L A) (hb A i).meas measurable_const
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  have hpart (r : Idx n) : MeasurableSet {v : Gas n | r ∈ partners L v} := by
    simp only [mem_partners]
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have he : MeasurableSet {v : Gas n | k ∈ (partners L v).erase j} := by
    simp only [Finset.mem_erase]
    exact (MeasurableSet.const _).inter (hpart k)
  have hi : MeasurableSet {v : Gas n | i ∈ fast L v} := by
    simp only [mem_fast]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
  refine ⟨max 0 M, ⟨Measurable.ite (hi.inter ((hpart j).inter he))
    hg measurable_const, fun v => ?_⟩⟩
  unfold offer
  split
  · have hv := (hb (fast L v) i).bound v
    exact ⟨hv.1, hv.2.trans ((hM (Set.mem_range_self _)).trans (le_max_right _ _))⟩
  · exact ⟨le_rfl, le_max_left _ _⟩

theorem Factor.total_box {A : Finset (Idx n)} {q : Idx n → (Gas n → ℝ)} (hq : Factor A q) :
    ∃ M, Boxed (total A q) M := by
  obtain ⟨M,hM⟩ := hq.score_box
  refine ⟨∑ _i ∈ A, M, Finset.measurable_fun_sum _ fun i _ => (hM i).meas, fun v =>
    ⟨Finset.sum_nonneg fun i _ => ((hM i).bound v).1, ?_⟩⟩
  exact Finset.sum_le_sum fun i _ => ((hM i).bound v).2

lemma offer_sum (L : ℝ) (p : Family n) (v : Gas n) :
    (∑ i, ∑ j, ∑ k, offer L p i j k v) =
      ((partners L v).card : ℝ) * ↑((partners L v).card - 1) *
        total (fast L v) (p (fast L v)) v := by
  let P := partners L v
  have h (i : Idx n) : (∑ j, ∑ k, offer L p i j k v) =
      if i ∈ fast L v then (P.card : ℝ) * ↑(P.card - 1) * score (p (fast L v)) i v
      else 0 := by
    by_cases hi : i ∈ fast L v
    · have hh (j : Idx n) : (∑ k, offer L p i j k v) =
          if j ∈ P then ↑(P.card - 1) * score (p (fast L v)) i v else 0 := by
        by_cases hj : j ∈ P
        · simp only [offer,hi,hj,true_and,ite_true,← Finset.sum_filter,
            Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
            Finset.card_erase_of_mem hj,P]
        · simp [offer,hi,show j ∉ partners L v from hj,hj]
      simp only [hh,hi,ite_true,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_assoc]
    · simp [offer,hi]
  simp only [h,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    total, Finset.mul_sum,P]

lemma offer_point (hp : ∀ A, Factor A (p A)) (hf : Boxed f B)
    (hn : 2 ≤ n) (hL : 48 ≤ L) (hv : energy v = 3 * Count n) :
    (∑ A : Finset (Idx n), total A (p A) v * piece L A f v) ≤
      4 / Count n ^ 2 * ∑ i, ∑ j, ∑ k, offer L p i j k v * f v := by
  let P := partners L v
  have hN : 0 < Count n := by unfold Count; positivity
  have hc := many_partners hL hv
  have hp₁ : Count n ≤ 2 * (P.card : ℝ) := by
    unfold Count P
    exact_mod_cast (show n+2 ≤ 2 * (partners L v).card by omega)
  have hp₂ : Count n ≤ 2 * ((P.card - 1 : ℕ) : ℝ) := by
    unfold Count P
    exact_mod_cast (show n+2 ≤ 2 * ((partners L v).card - 1) by omega)
  have h0 := (hf.bound v).1
  obtain ⟨_, ht⟩ := (hp (fast L v)).total_box
  have ht0 := (ht.bound v).1
  simp only [← Finset.sum_mul, offer_sum]
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases hm : v ∈ selected L (fast L v)
    · rw [piece, indicator_of_mem hm, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h0
      apply le_mul_of_one_le_left ht0
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hN), one_mul]
      linarith only [mul_le_mul hp₁ hp₂ hN.le (hN.le.trans hp₁)]
    · rw [piece, indicator_of_notMem hm, mul_zero]
      positivity
  · intro A _ ha
    have hx : v ∉ selected L A := fun h => ha h.1.symm
    rw [piece, indicator_of_notMem hx, mul_zero]
  · simp

end KacRelaxation.Peel
