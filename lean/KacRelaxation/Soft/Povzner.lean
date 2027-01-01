-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussDrift

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {k γ A R ε p b : ℝ} {v w : V}

/-- One estimate for all pairs and an extra negative term for pairs
whose two energies differ by a large factor. -/
def PairBounds (k A R b : ℝ) (q : V → V → ℝ) :=
  ∀ v w, ‖w‖ ≤ ‖v‖ →
    q v w ≤ b * (A * (‖v‖^2)^(k-2) * ‖v-w‖^2 * ‖w‖^2) ∧
    (R * ‖w‖^2 ≤ ‖v‖^2 → q v w ≤ b * (-(‖v‖^2)^k / 2))

def soften (γ ε : ℝ) (q : V → V → ℝ) (v w : V) :=
  (‖v-w‖^2 + ε)^(γ/2) * q v w

def offset (A R : ℝ) := 4*A + R + 1

def pairCharge (p A x y : ℝ) := 1 + A * x^(p-1) * y - x^p/20

lemma shift_lower (hg : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    {x r : ℝ} (hx : 1 ≤ x) (hr : r^2 ≤ 4*x) :
    x^(γ/2)/5 ≤ (r^2+ε)^(γ/2) := by
  have hx' : 0 < x := by linarith
  have he' := he.1
  have h : (5:ℝ)^(-1:ℝ) ≤ 5^(γ/2) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hg.1])
  norm_num at h
  apply le_trans _ (rpow_le_rpow_of_nonpos
    (show 0 < r^2+ε by positivity) (show r^2+ε ≤ 5*x by linarith [he.2])
    (by linarith [hg.2] : γ/2 ≤ 0))
  rw [Real.mul_rpow (by norm_num) hx'.le]
  linarith only [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx'.le (γ/2))]

lemma shift_upper (hg : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    {x r : ℝ} (hx : 0 ≤ x) (hr : r^2 ≤ 4*x) :
    (r^2+ε)^(γ/2) * r^2 ≤ 4*x^(1+γ/2) := by
  by_cases hz : r = 0
  · rw [hz,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    positivity
  have hp : 0 < r^2 := sq_pos_of_ne_zero hz
  have hj : 0 ≤ 1+γ/2 := by linarith [hg.1]
  calc
    _ ≤ (r^2)^(γ/2) * r^2 := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos hp (le_add_of_nonneg_right he.1.le) (by linarith [hg.2])) hp.le
    _ = (r^2)^(1+γ/2) := by rw [Real.rpow_add hp,Real.rpow_one,mul_comm]
    _ ≤ (4*x)^(1+γ/2) := Real.rpow_le_rpow hp.le hr hj
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (show 1+γ/2 ≤ 1 by linarith [hg.2])).trans_eq (Real.rpow_one _)

lemma shift_charge (hg : γ ∈ Icc (-2:ℝ) 0) (he : ε ∈ Ioc (0:ℝ) 1)
    (hk : 2 < k) (ha : 0 < A) (hR : 1 ≤ R) (hb : 0 ≤ b)
    {q : V → V → ℝ} (hu : PairBounds k A R b q) (ho : ‖w‖ ≤ ‖v‖) :
    let p := k + γ/2
    soften γ ε q v w ≤ b * (pairCharge p (offset A R) (‖v‖^2) (‖w‖^2) +
      pairCharge p (offset A R) (‖w‖^2) (‖v‖^2)) := by
  intro p
  let x := ‖v‖^2
  let y := ‖w‖^2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hyx : y ≤ x := pow_le_pow_left₀ (norm_nonneg _) ho _
  have hR' : 0 < R := by linarith
  have hε := he.1
  have hp : 1 < p := by unfold p; linarith [hg.1]
  have hpow := Real.rpow_le_rpow hy hyx (by linarith : 0 ≤ p)
  have hr : ‖v-w‖^2 ≤ 4*x := by
    unfold x
    nlinarith [norm_sub_le v w,norm_nonneg (v-w),norm_nonneg v]
  have ha' : 0 ≤ offset A R * y^(p-1) * x := by unfold offset; positivity
  have hle : 4*A*x^(p-1)*y ≤ offset A R*x^(p-1)*y := by
    have h1 : 4*A ≤ offset A R := by unfold offset; linarith
    gcongr
  have hs : 0 ≤ (‖v-w‖^2 + ε)^(γ/2) := by positivity
  obtain ⟨h,h'⟩ := hu v w ho
  have hpos : soften γ ε q v w ≤ b * (4*A*x^(p-1)*y) := by
    apply (mul_le_mul_of_nonneg_left h hs).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hb
    have hmul := mul_le_mul_of_nonneg_left (shift_upper hg he hx hr)
      (show 0 ≤ A*x^(k-2)*y by positivity)
    have hx1 : x^(k-2)*x^(1+γ/2) = x^(p-1) := by
      rw [← Real.rpow_add_of_nonneg hx (by linarith : 0 ≤ k-2) (by linarith [hg.1] : 0 ≤ 1+γ/2)]
      congr 1
      unfold p
      ring
    rw [← hx1]
    change _ * (A*x^(k-2)* _ * y) ≤ _
    linarith only [hmul]
  change _ ≤ b * (pairCharge p (offset A R) x y + pairCharge p (offset A R) y x)
  by_cases ht : 1 ≤ x
  · have hx' : 0 < x := by linarith
    have hxp : x^(p-1)*x = x^p := by rw [← Real.rpow_add_one hx'.ne',sub_add_cancel]
    by_cases H : R*y ≤ x
    · have hm := mul_le_mul_of_nonneg_left (h' H) hs
      apply hm.trans
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hb
      have hlow := mul_le_mul_of_nonneg_right (shift_lower hg he ht hr)
        (show 0 ≤ x^k by positivity)
      have hxk : x^(γ/2)*x^k = x^p := by rw [← Real.rpow_add hx',add_comm]
      change _ * (-x^k/2) ≤ _
      unfold pairCharge
      linarith only [hlow,hxk,hpow,ha',show 0 ≤ offset A R * x^(p-1)*y by unfold offset; positivity]
    apply hpos.trans
    apply mul_le_mul_of_nonneg_left _ hb
    have hh := mul_le_mul_of_nonneg_left (le_of_not_ge H) (show 0 ≤ x^(p-1) by positivity)
    unfold pairCharge
    unfold offset at ha' ⊢
    linarith only [hh,hxp,hpow,ha',show 0 ≤ x^p by positivity,show 0 ≤ x^(p-1)*y by positivity]
  apply hpos.trans
  apply mul_le_mul_of_nonneg_left _ hb
  have hsmall := Real.rpow_le_one hx (le_of_not_ge ht) (by linarith : 0 ≤ p)
  unfold pairCharge
  linarith only [hsmall,hpow,ha',hle]

end KacRelaxation.Soft
