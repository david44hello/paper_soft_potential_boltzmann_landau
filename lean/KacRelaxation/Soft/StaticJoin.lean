-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.StaticPrep

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma capped_tail_le {C X T K : ℝ} (hc : 1 ≤ C) (hk : 0 ≤ K)
    (ht : 0 ≤ T) (hx : X ≤ K * T) :
    X + C * T ≤ (C + 1) * ((1 + K) * T) := by
  have hck : K + C ≤ (C + 1) * (1 + K) := by
    linarith only [mul_nonneg (zero_le_one.trans hc) hk]
  calc
    X + C * T ≤ K * T + C * T := add_le_add hx le_rfl
    _ = (K + C) * T := by ring
    _ ≤ ((C + 1) * (1 + K)) * T := mul_le_mul_of_nonneg_right hck ht
    _ = (C + 1) * ((1 + K) * T) := by ring

private lemma weighted_tail_le {C X T B U W : ℝ} (hc : 1 ≤ C)
    (hb : 0 ≤ B) (hu : 0 ≤ U) (hx : X ≤ B * U + T) (ht : T ≤ B * W) :
    X + C * T ≤ (C + 1) * (B * (U + W)) := by
  have hc1 : 1 ≤ C + 1 := by linarith only [hc]
  have hc0 : 0 ≤ C + 1 := zero_le_one.trans hc1
  calc
    X + C * T ≤ B * U + T + C * T := add_le_add hx le_rfl
    _ = B * U + (C + 1) * T := by ring
    _ ≤ (C + 1) * (B * U) + (C + 1) * (B * W) :=
      add_le_add (le_mul_of_one_le_left (mul_nonneg hb hu) hc1)
        (mul_le_mul_of_nonneg_left ht hc0)
    _ = (C + 1) * (B * (U + W)) := by ring

private lemma power_tail_factor {L : ℝ} (hL : 0 < L) (k : ℝ) :
    (L / 3) ^ (-(k - 1)) = (3 : ℝ) ^ (k - 1) * L ^ (-(k - 1)) := by
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  rw [Real.div_rpow hL.le hthree, Real.rpow_neg hthree,
    div_eq_mul_inv, inv_inv, mul_comm]

theorem basic_of_master {d : Data} {γ C : ℝ} (hc : 1 ≤ C)
    (hm : Master d γ C)
    (h3 : ∀ m, Matches d m → ∀ F : Gas 1 → ℝ, Good F → production m γ F ≠ ∞ →
      h (πN 1) F ≤ C * (production m γ F).toReal) :
    Basic d γ (C+1) := by
  intro m hmatch n hn F hf hi hd
  have hc0 : 0 ≤ C + 1 := by linarith only [hc]
  have hstep : C ≤ C + 1 := by linarith
  have hh : 0 ≤ h (πN n) F := h_nonneg hf.1
  have estimate (L : ℝ) (hL : 48 ≤ L) (R : ℝ) (hR : 0 ≤ R)
      (hout : outsideH L F + C * avg F (high (L / 3)) ≤ (C + 1) * R) :
      h (πN n) F ≤ (C + 1) * L ^ (α γ) * (production m γ F).toReal +
        (C + 1) * R := by
    have hLa : 1 ≤ L ^ (α γ) :=
      Real.one_le_rpow (by linarith only [hL]) (alpha_pos γ).le
    have hD : 0 ≤ (production m γ F).toReal := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hn with heq | hn2
    · subst n
      have hcoeff : C ≤ (C + 1) * L ^ (α γ) :=
        hstep.trans (le_mul_of_one_le_right hc0 hLa)
      exact (h3 m hmatch F hf hd).trans
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hcoeff hD)
          (mul_nonneg hc0 hR))
    · have hterm : C * L ^ (α γ) * (production m γ F).toReal ≤
          (C + 1) * L ^ (α γ) * (production m γ F).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep (zero_le_one.trans hLa)) hD
      refine (hm m hmatch n hn2 F hf hi hd L hL).trans ?_
      rw [add_comm (outsideH L F), add_assoc]
      exact add_le_add hterm hout
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hcap
    letI : IsProbabilityMeasure (πN n) := gas_probability n
    have hbound : h (πN n) F ≤ K := entropy_cap hf.1 hcap
    have hK1 : 0 ≤ 1 + K := by linarith only [hK]
    have hmajor (M : ℝ) (hM : 1 ≤ M) :
        h (πN n) F ≤ (1 + K) * M := by
      calc
        h (πN n) F ≤ K := hbound
        _ ≤ 1 + K := by linarith
        _ ≤ (1 + K) * M := le_mul_of_one_le_right hK1 hM
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      have ht : 0 ≤ avg F (high (L / 3)) :=
        avg_nonneg hf.1 (high_nonneg (L / 3))
      have hout := outside_cap hf hi hK hcap hL
      rw [mul_assoc (C + 1) (1 + K) (avg F (high (L / 3)))]
      exact estimate L hL ((1 + K) * avg F (high (L / 3)))
        (mul_nonneg hK1 ht) (capped_tail_le hc hK ht hout)
    · intro k hk
      exact hmajor _ (moment_one hf hk)
    · intro β a hb ha
      exact hmajor _ (we_nonneg hf hi hb.1 ha).2
  · intro k hk
    have hu : h (πN n) F ≤ uk F k := wk_nonneg hf hi hk
    have hu0 : 0 ≤ uk F k := hh.trans hu
    have hs : h (πN n) F ≤ polySize F k :=
      hu.trans (le_add_of_nonneg_right (moment_nonnegative hf.1 k))
    refine ⟨hs, ?_⟩
    intro L hL
    have hL0 : 0 < L := by linarith only [hL]
    have hL3 : 0 < L / 3 := by positivity
    let B : ℝ := (L / 3) ^ (-(k - 1))
    have hB : 0 ≤ B := Real.rpow_nonneg hL3.le _
    have hp (v : V) : high (L / 3) v ≤ B * power k v :=
      high_power k (L / 3) hk hL3 v
    have hp0 (v : V) : 0 ≤ power k v :=
      Real.rpow_nonneg (norm_nonneg v) (2 * k)
    have hw : Continuous (fun v => 1 + power k v) :=
      continuous_const.add (power_cont hk)
    have hw0 (v : V) : 0 ≤ 1 + power k v :=
      add_nonneg zero_le_one (hp0 v)
    have hp' (v : V) : high (L / 3) v ≤ B * (1 + power k v) :=
      (hp v).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB)
    have havg : avg F (high (L / 3)) ≤ B * moment (πN n) F k :=
      avg_high hf.1 (power k) (power_cont hk) (B := B) (L := L / 3) hp
    have hout : outsideH L F ≤ B * uk F k + avg F (high (L / 3)) :=
      outside_weight hf hi (fun v => 1 + power k v) hw hw0 hB hL hp'
    have hnew := estimate L hL (B * polySize F k)
      (mul_nonneg hB (hh.trans hs))
      (weighted_tail_le hc hB hu0 hout havg)
    have hBeq : B = (3 : ℝ) ^ (k - 1) * L ^ (-(k - 1)) :=
      power_tail_factor hL0 k
    rw [hBeq] at hnew
    simpa only [mul_assoc] using hnew
  · intro β a hb ha
    obtain ⟨hu, havg1⟩ := we_nonneg hf hi hb.1 ha
    have hu0 : 0 ≤ weighted F (expo β a) := hh.trans hu
    have hs : h (πN n) F ≤ expSize F β a :=
      hu.trans (le_add_of_nonneg_right (zero_le_one.trans havg1))
    refine ⟨hs, ?_⟩
    intro L hL
    have hL3 : 0 < L / 3 := by linarith only [hL]
    let B : ℝ := expFactor β a * exp (-(a / 2) * (L / 3) ^ (β / 2))
    have hB : 0 ≤ B :=
      mul_nonneg (expFactor_pos hb.1 ha).le (Real.exp_pos _).le
    have hw : Continuous (expo β a) := expo_cont hb.1 a
    have hw0 (v : V) : 0 ≤ expo β a v :=
      (Real.exp_pos (a * ‖v‖ ^ β)).le
    have hp (v : V) : high (L / 3) v ≤ B * expo β a v :=
      high_exp β a (L / 3) hb.1 ha hL3 v
    have havg : avg F (high (L / 3)) ≤ B * avg F (expo β a) :=
      avg_high hf.1 (expo β a) hw (B := B) (L := L / 3) hp
    have hout : outsideH L F ≤ B * weighted F (expo β a) +
        avg F (high (L / 3)) :=
      outside_weight hf hi (expo β a) hw hw0 hB hL hp
    have hnew := estimate L hL (B * expSize F β a)
      (mul_nonneg hB (hh.trans hs))
      (weighted_tail_le hc hB hu0 hout havg)
    simpa only [B, mul_assoc] using hnew

end KacRelaxation.Soft
