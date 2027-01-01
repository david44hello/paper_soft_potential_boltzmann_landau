-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SmoothLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma smoothD_comm (ε a b : ℝ) : smoothD ε a b = smoothD ε b a := by
  simp only [smoothD]
  ring

private lemma smoothD_anti_eps_of_le {a b ε₁ ε₂ : ℝ}
    (hb : 0 ≤ b) (hab : b ≤ a) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    smoothD ε₂ a b ≤ smoothD ε₁ a b := by
  have ha1 : 0 < a + ε₁ := by linarith
  have hb1 : 0 < b + ε₁ := by linarith
  have ha2 : 0 < a + ε₂ := by linarith
  have hb2 : 0 < b + ε₂ := by linarith
  have hdiff : 0 ≤ (a + ε₁) * (b + ε₂) - (a + ε₂) * (b + ε₁) := by
    have hfac : (a + ε₁) * (b + ε₂) - (a + ε₂) * (b + ε₁) = (a - b) * (ε₂ - ε₁) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hε)
  have hmul : (a + ε₂) * (b + ε₁) ≤ (a + ε₁) * (b + ε₂) := sub_nonneg.mp hdiff
  have hlog_mul : log ((a + ε₂) * (b + ε₁)) ≤ log ((a + ε₁) * (b + ε₂)) :=
    log_le_log (mul_pos ha2 hb1) hmul
  rw [log_mul ha2.ne' hb1.ne', log_mul ha1.ne' hb2.ne'] at hlog_mul
  have hlog : log (a + ε₂) - log (b + ε₂) ≤ log (a + ε₁) - log (b + ε₁) := by linarith
  simp only [smoothD]
  exact mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hab)

private lemma smoothD_anti_eps {a b ε₁ ε₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    smoothD ε₂ a b ≤ smoothD ε₁ a b := by
  rcases le_total b a with hab | hba
  · exact smoothD_anti_eps_of_le hb hab hε₁ hε
  · rw [smoothD_comm ε₂ a b, smoothD_comm ε₁ a b]
    exact smoothD_anti_eps_of_le ha hba hε₁ hε

private lemma tendsto_smoothD_fixed {x y δ : ℝ} {X Y : ℕ → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => ENNReal.ofReal (smoothD δ (X j) (Y j))) atTop
      (𝓝 (ENNReal.ofReal (smoothD δ x y))) := by
  have h1 : Tendsto (fun j => X j - Y j) atTop (𝓝 (x - y)) := hX.sub hY
  have hXδ : Tendsto (fun j => X j + δ) atTop (𝓝 (x + δ)) := hX.add tendsto_const_nhds
  have hYδ : Tendsto (fun j => Y j + δ) atTop (𝓝 (y + δ)) := hY.add tendsto_const_nhds
  have hxδ : x + δ ≠ 0 := (add_pos_of_nonneg_of_pos hx hδ).ne'
  have hyδ : y + δ ≠ 0 := (add_pos_of_nonneg_of_pos hy hδ).ne'
  have hlogX : Tendsto (fun j => log (X j + δ)) atTop (𝓝 (log (x + δ))) :=
    (continuousAt_log hxδ).tendsto.comp hXδ
  have hlogY : Tendsto (fun j => log (Y j + δ)) atTop (𝓝 (log (y + δ))) :=
    (continuousAt_log hyδ).tendsto.comp hYδ
  have hD : Tendsto (fun j => smoothD δ (X j) (Y j)) atTop (𝓝 (smoothD δ x y)) :=
    h1.mul (hlogX.sub hlogY)
  exact (ENNReal.continuous_ofReal.tendsto _).comp hD

theorem moving_diss {x y : ℝ} {X Y ε : ℕ → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hX' : ∀ j, 0 ≤ X j) (hY' : ∀ j, 0 ≤ Y j)
    (he : Tendsto ε atTop (𝓝 0)) (he' : ∀ j, 0 < ε j) :
    diss x y ≤ liminf (fun j => ENNReal.ofReal (smoothD (ε j) (X j) (Y j))) atTop := by
  apply le_of_tendsto (smoothD_limit hx hy)
  refine Eventually.of_forall fun m => ?_
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
  have ht : Tendsto (fun j => ENNReal.ofReal (smoothD δ (X j) (Y j))) atTop
      (𝓝 (ENNReal.ofReal (smoothD δ x y))) :=
    tendsto_smoothD_fixed hx hy hδ hX hY
  have hle : (fun j => ENNReal.ofReal (smoothD δ (X j) (Y j))) ≤ᶠ[atTop]
      (fun j => ENNReal.ofReal (smoothD (ε j) (X j) (Y j))) := by
    filter_upwards [he.eventually (Iio_mem_nhds hδ)] with j hj
    exact ENNReal.ofReal_le_ofReal (smoothD_anti_eps (hX' j) (hY' j) (he' j) (mem_Iio.mp hj).le)
  calc ENNReal.ofReal (smoothD δ x y)
      = liminf (fun j => ENNReal.ofReal (smoothD δ (X j) (Y j))) atTop := ht.liminf_eq.symm
    _ ≤ liminf (fun j => ENNReal.ofReal (smoothD (ε j) (X j) (Y j))) atTop :=
        liminf_le_liminf hle

end KacRelaxation
