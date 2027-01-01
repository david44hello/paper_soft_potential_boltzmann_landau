-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem relaxed_sequence (u : Gas n → ℝ) (γ s ε : ℝ) (h : closedForm γ s ε u ≠ ∞) :
    ∃ v : ℕ → Gas n → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k)) ∧
    (∀ k, squareError u (v k) ≤ (1/2 : ℝ≥0∞) ^ k) ∧
    (∀ k, angularForm γ s ε (v k) ≤ closedForm γ s ε u + (1/2 : ℝ≥0∞) ^ k) := by
  have happrox (k : ℕ) :
      ∃ w : Gas n → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
        squareError u w ≤ (1/2 : ℝ≥0∞) ^ k ∧
        angularForm γ s ε w ≤ closedForm γ s ε u + (1/2 : ℝ≥0∞) ^ k := by
    let δ : ℝ := (1/2 : ℝ) ^ k
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hδeq : ENNReal.ofReal δ = (1/2 : ℝ≥0∞) ^ k := by
      dsimp [δ]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [← hδeq]
    have hstrict : closedForm γ s ε u <
        closedForm γ s ε u + ENNReal.ofReal δ := by
      by_contra! hle
      have hr := ENNReal.toReal_mono h hle
      rw [ENNReal.toReal_add h ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] at hr
      exact (lt_add_of_pos_right _ hδ).not_ge hr
    have hinf :
        (⨅ w : Gas n → ℝ, ⨅ (_ : ContDiff ℝ (⊤ : ℕ∞) w),
          ⨅ (_ : squareError u w < ENNReal.ofReal δ), angularForm γ s ε w) <
          closedForm γ s ε u + ENNReal.ofReal δ := by
      refine lt_of_le_of_lt ?_ hstrict
      unfold closedForm
      exact le_iSup_of_le δ (le_iSup_of_le hδ le_rfl)
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hinf
    obtain ⟨hwcont, hw'⟩ := iInf_lt_iff.mp hw
    obtain ⟨hwerr, hwform⟩ := iInf_lt_iff.mp hw'
    exact ⟨w, hwcont, hwerr.le, hwform.le⟩
  choose v hv using happrox
  exact ⟨v, fun k => (hv k).1, fun k => (hv k).2.1, fun k => (hv k).2.2⟩

theorem relaxed_lower (u : Gas n → ℝ) (γ s ε : ℝ)
    (v : ℕ → Gas n → ℝ) (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (h : Tendsto (fun k => squareError u (v k)) atTop (𝓝 0)) :
    closedForm γ s ε u ≤ liminf (fun k => angularForm γ s ε (v k)) atTop := by
  unfold closedForm
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  have hev : ∀ᶠ k in atTop, squareError u (v k) < ENNReal.ofReal δ :=
    h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with k hk
  exact iInf_le_of_le (v k) (iInf_le_of_le (hv k) (iInf_le_of_le hk le_rfl))

end KacRelaxation.Soft
