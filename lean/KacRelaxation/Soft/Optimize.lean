-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.StaticParts
public import KacRelaxation.Soft.PolyOpt
public import KacRelaxation.Soft.LogOpt

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma alpha_pos (γ : ℝ) : 0 < α γ := by unfold α; positivity
lemma delta_pos (γ : ℝ) {k : ℝ} (hk : 1 < k) : 0 < δ γ k :=
  div_pos (alpha_pos γ) (by linarith)

def Optimized (γ C c : ℝ) (ck : ℝ → ℝ) (B : ℝ → ℝ → ℝ) :=
  (∀ k : ℝ, 1 < k → ∀ H D m W : ℝ, 0 ≤ D → PolyAt C γ k H D m W →
    ck k * H * m^(δ γ k) / W^(δ γ k) ≤ D) ∧
  ∀ β a : ℝ, β ∈ Ioc 0 2 → 0 < a → ∀ H D m W : ℝ, 0 ≤ D → ExpAt C γ β a H D m W →
    c * H / logLoss γ β a (B β a) W m ≤ D

lemma expFactor_pos {β a : ℝ} (hb : 0 < β) (ha : 0 < a) : 0 < expFactor β a := by
  unfold expFactor
  positivity

theorem optimize (γ : ℝ) {C : ℝ} (hc : 1 ≤ C) :
    ∃ c ck B, Constants C c ck B ∧ Optimized γ C c ck B := by
  have hp := alpha_pos γ
  have hpoly : ∀ k : ℝ, ∃ c : ℝ, 0 < c ∧
      (1 < k → ∀ H D m W : ℝ, 0 ≤ D → PolyAt C γ k H D m W →
        c * H * m^(δ γ k) / W^(δ γ k) ≤ D) := by
    intro k
    by_cases hk : 1 < k
    · obtain ⟨c,hc',h⟩ := poly_optimize hc hp (sub_pos.mpr hk)
      refine ⟨c,hc',?_⟩
      rintro _ H D m W hD ⟨hm,hH,hw,hf⟩
      exact h H m W D (hm.trans_le hH) hm hH hw hD hf
    · exact ⟨1,one_pos,fun h => (hk h).elim⟩
  choose ck hck ht using hpoly
  obtain ⟨c,hc',hexp⟩ := log_optimize hc hp
  have hB : ∀ β a : ℝ, ∃ K : ℝ, 1 ≤ K ∧
      (β ∈ Ioc 0 2 → 0 < a → ∀ H D m W : ℝ, 0 ≤ D → ExpAt C γ β a H D m W →
        c * H / logLoss γ β a K W m ≤ D) := by
    intro β a
    by_cases h : β ∈ Ioc (0 : ℝ) 2 ∧ 0 < a
    · obtain ⟨K,hK,hs⟩ := hexp a β _ h.2 h.1.1 (expFactor_pos h.1.1 h.2)
      refine ⟨K,hK,?_⟩
      rintro _ _ H D m W hD ⟨hm,hH,hw,hf⟩
      rw [logLoss,show 2+|γ| = 2*α γ by unfold α; ring]
      exact hs H m W D (hm.trans_le hH) hm hH hw hD hf
    · exact ⟨1,le_rfl,fun hb ha => (h ⟨hb,ha⟩).elim⟩
  choose B hB₁ hB₂ using hB
  exact ⟨c,ck,B,⟨hc,hc',fun k _ => hck k,fun β a _ _ => hB₁ β a⟩,ht,hB₂⟩

end KacRelaxation.Soft
