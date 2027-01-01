-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma balance_small_weight (a b : ℝ) (ha : 0 ≤ a) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/100 ∧ p * a ≤ 1/100 ∧ p * b ≤ 1 := by
  let d : ℝ := 1 + a + |b|
  have hd : 0 < d := by
    dsimp [d]
    positivity
  let p : ℝ := (1/100) / d
  have hp : 0 < p := div_pos (by norm_num) hd
  have he : p * d = 1/100 := div_mul_cancel₀ _ hd.ne'
  have hbound : ∀ x : ℝ, x ≤ d → p * x ≤ 1/100 := by
    intro x hx
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans he.le
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ d := by
      dsimp [d]
      linarith [abs_nonneg b]
    simpa only [mul_one] using hbound 1 h1
  · apply hbound
    dsimp [d]
    linarith [abs_nonneg b]
  · have hb : b ≤ d := by
      dsimp [d]
      linarith [le_abs_self b]
    exact (hbound b hb).trans (by norm_num)

private lemma balance_thin {p : ℝ} (hp : 0 < p) (hs : p ≤ 1/100) :
    narrow p ≤ 1/10 := by
  have h : (9 : ℝ) ≤ 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  have he : (10 : ℝ) ≤ Real.exp (2 / p) := by
    linarith only [h, Real.add_one_le_exp (2 / p)]
  unfold narrow
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

private lemma balance_close (w : V) {p : ℝ} (hp : 0 < p)
    (hs : p ≤ 1/100) (hc : p * ‖w‖^2 ≤ 1/100) :
    ‖(-p / (1-p)) • w‖^2 ≤ 1/100 := by
  have hq : 0 < 1-p := by linarith
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    div_mul_eq_mul_div, div_le_iff₀ (pow_pos hq 2)]
  calc
    (-p)^2 * ‖w‖^2 = p * (p * ‖w‖^2) := by ring
    _ ≤ p * (1/100) := mul_le_mul_of_nonneg_left hc hp.le
    _ ≤ 1/100 * (1-p)^2 := by
      nlinarith only [hs, sq_nonneg p]

private lemma balance_temperature (u w : V) {p : ℝ}
    (hp : 0 < p) (hs : p ≤ 1/100)
    (hu : ‖u‖^2 ≤ 1/100) (hc : p * ‖w‖^2 ≤ 1/100)
    (hn : narrow p ≤ 1/10) :
    ∃ t : ℝ, t ∈ Icc (9/10 : ℝ) (11/10) ∧
      (1-p)*(‖u‖^2+3*t) + p*(‖w‖^2+3*narrow p) = 3 := by
  have hq : 0 < 1-p := by linarith
  have hd : 0 < 3*(1-p) := by positivity
  have hn0 : 0 ≤ narrow p := (Real.exp_pos (-2/p)).le
  have hu' : (1-p) * ‖u‖^2 ≤ 1/100 := by
    calc
      (1-p) * ‖u‖^2 ≤ 1 * ‖u‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)
      _ ≤ 1/100 := by simpa only [one_mul] using hu
  have hn' : p * narrow p ≤ 1/100 := by
    calc
      p * narrow p ≤ p * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hn]) hp.le
      _ ≤ 1/100 := by simpa only [mul_one] using hs
  let e : ℝ := (1-p)*‖u‖^2 + p*(‖w‖^2+3*narrow p)
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have he1 : e ≤ 5/100 := by
    dsimp [e]
    linarith only [hu', hc, hn']
  let t : ℝ := (3-e)/(3*(1-p))
  have ht : t * (3*(1-p)) = 3-e := div_mul_cancel₀ _ hd.ne'
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [t]
    rw [le_div_iff₀ hd]
    linarith only [hp, he1]
  · dsimp only [t]
    rw [div_le_iff₀ hd]
    linarith only [hs, he0]
  · dsimp only [e] at ht
    linarith only [ht]

theorem balanced_choice (w : V) (k : ℝ) :
    ∃ u t p, Balanced u w t p ∧ p * ‖w‖^(2*k) ≤ 1 := by
  obtain ⟨p, hp, hs, hc, hk⟩ :=
    balance_small_weight (‖w‖^2) (‖w‖^(2*k)) (sq_nonneg _)
  let u : V := (-p / (1-p)) • w
  have hu : ‖u‖^2 ≤ 1/100 := balance_close w hp hs hc
  have hn : narrow p ≤ 1/10 := balance_thin hp hs
  obtain ⟨t, ht, he⟩ := balance_temperature u w hp hs hu hc hn
  have hq : 0 < 1-p := by linarith
  have hcenter : (1-p) • u + p • w = 0 := by
    have h : (1-p) * (-p / (1-p)) = -p := by
      rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    dsimp only [u]
    rw [smul_smul, h, neg_smul, neg_add_cancel]
  exact ⟨u, t, p, ⟨hp, hs, hu, hc, ht, hn, hcenter, he⟩, hk⟩

end KacRelaxation.Soft
