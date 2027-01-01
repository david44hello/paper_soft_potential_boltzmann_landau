-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Strict

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel
open Sphere (Boxed)

/-- Separate estimates for fast and slow contributions. An extra L is
charged only on slow triples. -/
theorem pattern_cost (hl : VelocityLaw) (ht : TripleLaw)
    (hc : ChainRule) (hr : ProjectionLaw)
    {C : ℝ} (hC : 1 ≤ C) (hw : Homogeneous C)
    {n : ℕ} (hn : 2 ≤ n) {g : Gas n → ℝ} {B L : ℝ} (hL : 48 ≤ L)
    (hf : Boxed g B) (hd : Density (πN n) g) (hs : invariant g) :
    (∑ A, if eligible A then budget L g A else 0) ≤
      16*C * (Count n * Soft.avg g (Soft.high (L/3))) +
      4 * Count n * (∫ v, fastCharge L g v ∂πN n) +
      16*C * Count n * L * (∫ v, slowCharge L g v ∂πN n) := by
  let γ : ℝ := 0
  have hγ : 0 ≤ γ := le_rfl
  have hg : γ ≤ 1 := zero_le_one
  have hone (A : Finset (Idx n)) : ∃ p, Factor A p ∧
      (if eligible A then budget L g A else 0) ≤ 16*C * loadCost L g A +
        scoreCost L g A p + 16*C * Count n * L^(1-γ/2) * slow γ L g A := by
    have hpos {p : Idx n → Gas n → ℝ} (hp : Factor A p) : 0 ≤ 16*C * loadCost L g A +
        scoreCost L g A p + 16*C * Count n * L^(1-γ/2) * slow γ L g A := by
      have h1 := load_cost_nonneg hf L A
      have h2 := score_cost_nonneg hp hf L
      have h3 := slow_nonneg hf γ L A
      have h4 : 0 ≤ L^(1-γ/2) := rpow_nonneg (by linarith) _
      have h5 : 0 ≤ Count n := by unfold Count; positivity
      have h6 : 0 ≤ C := by linarith
      positivity
    by_cases h : eligible A ∧ 16 * A.card ≤ n+2
    · obtain ⟨k,hk,⟨r⟩⟩ := make_frame hn h.1 h.2
      obtain ⟨ν,hν⟩ := hr hk r
      obtain ⟨p,hp,hu⟩ := projected_score hc hν hf hd h.2 hL
      refine ⟨p,hp,?_⟩
      rw [ite_eq_left h.1,budget]
      exact max_le (hpos hp)
        (hν.estimate ht hC hw hn hk hf hs h.1 h.2 hγ hg hL hp hu)
    refine ⟨_,zero_factor A,le_trans (le_of_eq ?_) (hpos (zero_factor A))⟩
    by_cases he : eligible A
    · rw [ite_eq_left he,budget_large hL fun hh => h ⟨he,hh⟩]
    exact ite_eq_right he
  choose p hp hu using hone
  have hsym : Symmetric (πN n) g := fun e => ae_of_all _ (hs e)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun A _ => hu A)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum] at h
  simp only [γ, zero_div,sub_zero,Real.rpow_one] at h
  have hp' : 0 < C := by linarith
  have hn' : 0 < Count n := by unfold Count; positivity
  have hL' : 0 < L := by linarith
  exact h.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (Strict.sum_load hf hsym hL) (by positivity))
      (fast_sum_bound hl ht hn hp hf hsym hL))
    (mul_le_mul_of_nonneg_left (slow_sum_bound ht hn hf hL) (by positivity)))

end KacRelaxation.Peel
