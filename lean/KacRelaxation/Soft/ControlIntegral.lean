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

theorem charge_upper {w : Gas n → ℝ≥0∞} {D : ℝ≥0∞}
    (hw : (∫⁻ x, w x ∂πN n) ≤ 12 * D) (hd : D ≠ ∞)
    {g t : Gas n → ℝ} (hg : Integrable g (πN n)) (ht : Integrable t (πN n))
    {A : ℝ} (ha : 0 < A)
    (h : ∀ᵐ x ∂πN n, w x ≠ ∞ → g x ≤ A * (w x).toReal + t x) :
    (∫ x, g x ∂πN n) ≤ A * (12 * D.toReal) + ∫ x, t x ∂πN n := by
  let _ := gas_probability n
  let u := fun x => max (g x - t x) 0
  have hi : Integrable u (πN n) := (hg.sub ht).pos_part
  have hp : 0 ≤ᵐ[πN n] u := ae_of_all _ fun _ => le_max_right ..
  have hh : ENNReal.ofReal (∫ x, u x ∂πN n) ≤ ENNReal.ofReal (A * (12 * D.toReal)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_mul ha.le,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12), ENNReal.ofReal_toReal hd,
      show ENNReal.ofReal (12:ℝ) = 12 by norm_num]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw bot_le)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    by_cases hx' : w x = ∞
    · rw [hx',ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
      exact le_top
    conv_rhs => rw [← ENNReal.ofReal_toReal hx', ← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (max_le (by linarith only [hx hx']) (by positivity))
  have hu := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  rw [← sub_le_iff_le_add,← integral_sub hg ht]
  exact le_trans (integral_mono (hg.sub ht) hi (fun x => le_max_left _ _)) hu

end KacRelaxation.Soft
