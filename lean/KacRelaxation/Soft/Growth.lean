-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem master_constants (c a b d γ : ℝ) (hc : 1 ≤ c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N L D T U F S H : ℝ, 1 ≤ N → 48 ≤ L → 0 ≤ D → 0 ≤ T →
      F ≤ a * (12 * D) + (|γ| * a + b + 1) * (9*T) →
      S ≤ d * (7*L)^(|γ|/2) * (12 * D) + 9/L*T →
      H ≤ 2*(16*c*(N*T) + 4*N*F + 16*c*N*L*S) + U →
      H/N ≤ U/N + K * L^(α γ) * D + K*T := by
  let A := 96*a + 384*c*d*7^(|γ|/2)
  let B := 320*c + 72*(|γ| * a + b + 1)
  have hc0 : 0 < c := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1+A+B, by linarith, ?_⟩
  intro N L D T U F S H hN hL hD hT hF hS hH
  have hn : 0 < N := by linarith
  have hl : 0 < L := by linarith
  have hu : 1 ≤ L^(α γ) := Real.one_le_rpow (by linarith) (by unfold α; positivity)
  have hj : a * D ≤ a * L^(α γ) * D := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hu) hD
  have he : L^(α γ) = L * L^(|γ|/2) := by
    rw [α, Real.rpow_add hl, Real.rpow_one]
  have hf := mul_le_mul_of_nonneg_left hF (show 0 ≤ 4*N by positivity)
  have hs := mul_le_mul_of_nonneg_left hS (show 0 ≤ 16*c*N*L by positivity)
  rw [Real.mul_rpow (by norm_num) hl.le] at hs
  have hz : 16*c*N*L*(9/L*T) = 144*c*N*T := by field_simp; ring
  rw [mul_add (16*c*N*L),hz] at hs
  calc
    _ ≤ U/N + A * L^(α γ) * D + B*T := by
      have h1 := mul_le_mul_of_nonneg_left hj hn.le
      rw [he] at h1 ⊢
      field_simp
      unfold A B
      linarith only [hf,hs,hH,h1]
    _ ≤ _ := by gcongr <;> linarith

theorem unconditional_constants (c d γ : ℝ) (hc : 1 ≤ c) (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N D H : ℝ, 1 ≤ N → 0 ≤ D →
      H ≤ c * ((4*N * (d * (7*N)^(|γ|/2))) * (12 * D)) →
      H ≤ K * N^(α γ) * D := by
  have hc0 : 0 < c := by linarith
  let A := 48*c*d*7^(|γ|/2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨1+A,by linarith,?_⟩
  intro N D H hN hD h
  have hn : 0 < N := by linarith
  rw [Real.mul_rpow (by norm_num) hn.le] at h
  apply h.trans
  calc
    _ = A * N^(α γ) * D := by
      rw [α,Real.rpow_add hn,Real.rpow_one]
      unfold A
      ring
    _ ≤ _ := by gcongr <;> linarith

end KacRelaxation.Soft
