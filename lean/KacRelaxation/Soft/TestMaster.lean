-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Closure
public import KacRelaxation.Soft.Binary

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {d : Data} {C r L γ : ℝ} {A : Set (Gas n)}

def bill (L : ℝ) (F : Gas n → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (high (L/3) (x 0) * F x) ∂πN n

lemma test_mass (h : Master d γ C) (lin : Unconditional d γ r)
    (hc : 1 ≤ C) (hm : Matches d m) (hn : 2 ≤ n) (hL : 48 ≤ L)
    (F : Gas n → ℝ) (hf : Good F) (ha : MeasurableSet A) (hu : A ⊆ (bad L n)ᶜ)
    (t : ℝ) (ht : 0 ≤ t) (hs : ENNReal.ofReal (exp (t * Count n)) * πN n A ≤ 2) :
    ENNReal.ofReal t * (∫⁻ x in A, ENNReal.ofReal (F x) ∂πN n) ≤
      ENNReal.ofReal (C * L^(α γ)) * production m γ F +
      ENNReal.ofReal C * bill L F + ENNReal.ofReal (3 / Count n) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hp : 0 < C := by linarith
  have hl : 0 < L := by linarith
  have hq : 0 < C * L^(α γ) := by positivity
  by_cases hd : production m γ F = ∞
  · rw [hd,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne',top_add,top_add]
    exact le_top
  have hi := (lin m hm n (by omega) F hf hd).1
  have hm' := h m hm n hn F hf hi hd L hL
  rw [complement L hi,add_assoc] at hm'
  have h1 := binary_local hf.1 hi (Peel.bad_meas L n).compl ha hu t hs
  have he : t * (∫ x in A, F x ∂πN n) ≤
      C * L^(α γ) * (production m γ F).toReal + C * avg F (high (L/3)) + 3/Count n :=
    h1.trans (add_le_add (le_of_add_le_add_left hm') le_rfl)
  have hb : ENNReal.ofReal (avg F (high (L/3))) ≤ bill L F := by
    unfold avg bill
    by_cases hI : Integrable (fun x => high (L/3) (x 0) * F x) (πN n)
    · rw [ofReal_integral_eq_lintegral_ofReal hI
        (hf.1.nonneg.mono fun x hx => mul_nonneg (Peel.Strict.high_nonneg L 0 x) hx)]
    rw [integral_undef hI,ENNReal.ofReal_zero]
    exact bot_le
  have hpos : 0 ≤ avg F (high (L/3)) := integral_nonneg_of_ae
    (hf.1.nonneg.mono fun x hx => mul_nonneg (Peel.Strict.high_nonneg L 0 x) hx)
  have h2 := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul ht,ofReal_integral_eq_lintegral_ofReal
    (density_integrable hf.1).integrableOn (ae_restrict_of_ae hf.1.nonneg),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hq.le,ENNReal.ofReal_toReal hd,ENNReal.ofReal_mul (q:=avg F (high (L/3))) hp.le] at h2
  exact h2.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb bot_le)) le_rfl)

lemma test_unnormalized (h : Master d γ C) (lin : Unconditional d γ r)
    (hc : 1 ≤ C) (hm : Matches d m) (hn : 2 ≤ n) (hL : 48 ≤ L)
    (F : Gas n → ℝ) (hf : 0 ≤ᵐ[πN n] F) (hi : Integrable F (πN n))
    (good : 0 < (∫ x, F x ∂πN n) →
      Good (fun x => (∫ y, F y ∂πN n)⁻¹ * F x))
    (ha : MeasurableSet A) (hu : A ⊆ (bad L n)ᶜ)
    (t : ℝ) (ht : 0 ≤ t) (hs : ENNReal.ofReal (exp (t * Count n)) * πN n A ≤ 2) :
    ENNReal.ofReal t * (∫⁻ x in A, ENNReal.ofReal (F x) ∂πN n) ≤
      ENNReal.ofReal (C * L^(α γ)) * production m γ F +
      ENNReal.ofReal C * bill L F +
      ENNReal.ofReal (3 / Count n) * (∫⁻ x, ENNReal.ofReal (F x) ∂πN n) := by
  let z := ∫ x, F x ∂πN n
  have hz : 0 ≤ z := integral_nonneg_of_ae hf
  have hmass : (∫⁻ x, ENNReal.ofReal (F x) ∂πN n) = ENNReal.ofReal z :=
    (ofReal_integral_eq_lintegral_ofReal hi hf).symm
  rcases hz.eq_or_lt with hzero | hp
  · have hle := setLIntegral_le_lintegral A (fun x => ENNReal.ofReal (F x)) (μ:=πN n)
    rw [hmass,← hzero,ENNReal.ofReal_zero] at hle
    rw [nonpos_iff_eq_zero.mp hle,mul_zero]
    exact bot_le
  let g := fun x => z⁻¹ * F x
  have h0 := test_mass h lin hc hm hn hL g (good hp) ha hu t ht hs
  have h1 : ENNReal.ofReal z * production m γ g ≤ production m γ F := by
    have hh := raw_scale_le m (inv_pos.mpr hp) γ 1 F
    rw [production,production,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh bot_le).trans_eq ?_) bot_le
    rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',
      ENNReal.ofReal_one,one_mul]
  have he (x : Gas n) : F x = z * g x := (mul_inv_cancel_left₀ hp.ne' _).symm
  have h2 : bill L F = ENNReal.ofReal z * bill L g := by
    unfold bill
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    rw [he,mul_left_comm, ENNReal.ofReal_mul hp.le]
  have h3 : (∫⁻ x in A, ENNReal.ofReal (F x) ∂πN n) =
      ENNReal.ofReal z * (∫⁻ x in A, ENNReal.ofReal (g x) ∂πN n) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    rw [he,ENNReal.ofReal_mul hp.le]
  rw [hmass,h2,h3,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h0 bot_le).trans
  rw [mul_add,mul_add,mul_left_comm (ENNReal.ofReal z) (ENNReal.ofReal (C*L^(α γ))),
    mul_left_comm (ENNReal.ofReal z) (ENNReal.ofReal C),mul_comm (ENNReal.ofReal z)
      (ENNReal.ofReal (3/Count n))]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 bot_le) le_rfl) le_rfl

end KacRelaxation.Soft
