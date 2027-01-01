-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.HalfLife

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma polynomial_barrier {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      (1 + x ^ (1 + d)) ^ p * exp (-x) ≤ K * exp (-(1 / 2) * x) := by
  let a : ℝ := (1 + d) * p
  have ha : 0 ≤ a := mul_nonneg (by linarith) hp
  let k : ℝ := 2 * (a + 1)
  have hk : 0 < k := by
    dsimp [k]
    linarith
  refine ⟨exp (log 2 * p + log k * a), Real.exp_pos _, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hxq : 1 ≤ x ^ (1 + d) :=
    Real.one_le_rpow hx (by linarith)
  have hxq0 : 0 < x ^ (1 + d) := by linarith
  have hlog : log (1 + x ^ (1 + d)) ≤ log 2 + log x * (1 + d) := by
    calc
      log (1 + x ^ (1 + d)) ≤ log (2 * x ^ (1 + d)) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = log 2 + log x * (1 + d) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxq0.ne',
          Real.rpow_def_of_pos hx0, Real.log_exp]
  have hl : log x - log k ≤ x / k := by
    rw [← Real.log_div hx0.ne' hk.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hx0 hk)).trans (by linarith)
  have hscaled : (x / k) * a ≤ x / 2 := by
    calc
      (x / k) * a ≤ (x / k) * (k / 2) :=
        mul_le_mul_of_nonneg_left (by dsimp [k]; linarith)
          (div_nonneg hx0.le hk.le)
      _ = x / 2 := by
        field_simp <;> ring
  have hh : (log x - log k) * a ≤ x / 2 :=
    (mul_le_mul_of_nonneg_right hl ha).trans hscaled
  rw [Real.rpow_def_of_pos (show 0 < 1 + x ^ (1 + d) by linarith),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    log (1 + x ^ (1 + d)) * p + -x
        ≤ (log 2 + log x * (1 + d)) * p + -x :=
      add_le_add (mul_le_mul_of_nonneg_right hlog hp) le_rfl
    _ = log 2 * p + log k * a + ((log x - log k) * a - x) := by
      dsimp [a]
      ring
    _ ≤ log 2 * p + log k * a + -(1 / 2) * x :=
      add_le_add le_rfl (by linarith only [hh])

private lemma halving_on_window {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (h : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → h t ≤ h s)
    (half : ∀ s : ℝ, 0 ≤ s → s + L ≤ T → h (s + L) ≤ h s / 2) :
    h T ≤ 2 * exp (-(log 2 / L) * T) * h 0 := by
  let g : ℝ → ℝ := fun t => if t ≤ T then h t else 0
  have g0 : g 0 = h 0 := by
    simp only [g, if_pos hT]
  have gT : g T = h T := by
    simp only [g, if_pos le_rfl]
  have gn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s := by
    intro s hs
    by_cases hst : s ≤ T
    · simp only [g, if_pos hst]
      exact hn s hs
    · simp only [g, if_neg hst, le_refl]
  have gm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    by_cases ht : t ≤ T
    · simp only [g, if_pos ht, if_pos (hst.trans ht)]
      exact hm s t hs hst
    · have gt : g t = 0 := by simp only [g, if_neg ht]
      rw [gt]
      exact gn s hs
  have gh : ∀ s : ℝ, 0 ≤ s → g (s + L) ≤ g s / 2 := by
    intro s hs
    by_cases ht : s + L ≤ T
    · have hsT : s ≤ T := by linarith
      simp only [g, if_pos ht, if_pos hsT]
      exact half s hs ht
    · have gt : g (s + L) = 0 := by simp only [g, if_neg ht]
      rw [gt]
      exact div_nonneg (gn s hs) (by norm_num)
  have hu := KacRelaxation.entropy_halving_decay hL g (gn 0 le_rfl) gm gh T hT
  rw [gT, g0] at hu
  exact hu

/-- Compare the entropy to a constant barrier M exp(-x) on [0,T].
The step is only needed when the final value is above the barrier. -/
theorem exp_window {c d p : ℝ} (hc : 0 < c) (hd : 0 < d) (hp : 0 ≤ p) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ B : ℝ, 1 ≤ B → ∀ h : ℝ → ℝ, h 0 ≤ 1 →
      (∀ t, 0 ≤ t → 0 ≤ h t) → (∀ s t, 0 ≤ s → s ≤ t → h t ≤ h s) →
      (∀ s t x : ℝ, 0 ≤ s → s ≤ t → 1 ≤ x → B * (1+t)^p * exp (-x) < h t →
        h t + (t-s) * (c / x^d) * h t ≤ h s) →
      ∀ T : ℝ, 0 ≤ T → h T ≤ C * B * exp (-r*T^(1/(1+d))) := by
  obtain ⟨K, hK, hpoly⟩ := polynomial_barrier hd hp
  let r : ℝ := min (1 / 2) (c * log 2)
  have hr : 0 < r :=
    lt_min (by norm_num) (mul_pos hc (Real.log_pos (by norm_num)))
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ c * log 2 := min_le_right _ _
  let C : ℝ := max K (max 2 (exp r))
  have hKC : K ≤ C := le_max_left _ _
  have h2C : 2 ≤ C :=
    (le_max_left (2 : ℝ) (exp r)).trans (le_max_right K _)
  have heC : exp r ≤ C :=
    (le_max_right (2 : ℝ) (exp r)).trans (le_max_right K _)
  have hC : 0 < C := hK.trans_le hKC
  refine ⟨C, r, hC, hr, ?_⟩
  intro B hB h h0 hn hm step T hT
  have hB0 : 0 ≤ B := by linarith
  have hCB : C ≤ C * B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hC.le
  have hCB0 : 0 ≤ C * B := hC.le.trans hCB
  have hd1 : 0 < 1 + d := by linarith
  have hq : 0 ≤ 1 / (1 + d) := by positivity
  let x : ℝ := T ^ (1 / (1 + d))
  change h T ≤ C * B * exp (-r * x)
  by_cases hT1 : 1 ≤ T
  · have hx1 : 1 ≤ x := Real.one_le_rpow hT1 hq
    have hx : 0 < x := by linarith
    have hpow : x ^ (1 + d) = T := by
      dsimp [x]
      rw [← Real.rpow_mul hT, div_mul_cancel₀ _ hd1.ne', Real.rpow_one]
    by_cases hb : B * (1 + T) ^ p * exp (-x) < h T
    · let L : ℝ := x ^ d / c
      have hxd : 0 < x ^ d := Real.rpow_pos_of_pos hx _
      have hL : 0 < L := div_pos hxd hc
      have hcancel : L * (c / x ^ d) = 1 := by
        dsimp [L]
        field_simp <;> ring
      have half : ∀ s : ℝ, 0 ≤ s → s + L ≤ T → h (s + L) ≤ h s / 2 := by
        intro s hs hsT
        have hsL : s ≤ s + L := by linarith
        have hsL0 : 0 ≤ s + L := hs.trans hsL
        have hbar : B * (1 + (s + L)) ^ p * exp (-x) < h (s + L) := by
          calc
            B * (1 + (s + L)) ^ p * exp (-x)
                ≤ B * (1 + T) ^ p * exp (-x) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              apply mul_le_mul_of_nonneg_left _ hB0
              exact Real.rpow_le_rpow (by linarith) (by linarith) hp
            _ < h T := hb
            _ ≤ h (s + L) := hm (s + L) T hsL0 hsT
        have hstep := step s (s + L) x hs hsL hx1 hbar
        have hdiff : s + L - s = L := by ring
        rw [hdiff, hcancel, one_mul] at hstep
        linarith only [hstep]
      have htx : T = x * x ^ d := by
        calc
          T = x ^ (1 + d) := hpow.symm
          _ = x * x ^ d := by
            rw [Real.rpow_add hx, Real.rpow_one]
      have hrate : -(log 2 / L) * T = -(c * log 2) * x := by
        rw [htx]
        dsimp [L]
        field_simp <;> ring
      calc
        h T ≤ 2 * exp (-(log 2 / L) * T) * h 0 :=
          halving_on_window hT hL h hn hm half
        _ ≤ 2 * exp (-(log 2 / L) * T) :=
          mul_le_of_le_one_right (by positivity) h0
        _ = 2 * exp (-(c * log 2) * x) := by rw [hrate]
        _ ≤ C * B * exp (-r * x) := by
          apply mul_le_mul (h2C.trans hCB) _ (Real.exp_pos _).le hCB0
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hr2) hx.le)
    · have hbar := hpoly x hx1
      rw [hpow] at hbar
      calc
        h T ≤ B * (1 + T) ^ p * exp (-x) := le_of_not_gt hb
        _ = ((1 + T) ^ p * exp (-x)) * B := by ring
        _ ≤ (K * exp (-(1 / 2) * x)) * B :=
          mul_le_mul_of_nonneg_right hbar hB0
        _ = K * B * exp (-(1 / 2) * x) := by ring
        _ ≤ C * B * exp (-r * x) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hKC hB0) _
            (Real.exp_pos _).le hCB0
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hr1) hx.le)
  · have hx : x ≤ 1 := by
      calc
        x ≤ (1 : ℝ) ^ (1 / (1 + d)) :=
          Real.rpow_le_rpow hT (lt_of_not_ge hT1).le hq
        _ = 1 := Real.one_rpow _
    calc
      h T ≤ h 0 := hm 0 T le_rfl hT
      _ ≤ 1 := h0
      _ = exp r * exp (-r * 1) := by
        rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ C * B * exp (-r * x) := by
        apply mul_le_mul (heC.trans hCB) _ (Real.exp_pos _).le hCB0
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hr.le))

end KacRelaxation.Soft
