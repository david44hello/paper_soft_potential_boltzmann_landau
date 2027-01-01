-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PovznerSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {k x y : ℝ}

def diffPoly (k : ℝ) (v w : V) :=
  let x := ‖v‖^2
  let y := ‖w‖^2
  4 * (k*(k-1)*(x^(k-2) + y^(k-2))*wedge v w -
    k * (x^(k-1)-y^(k-1)) * (x-y))

lemma diff_swap (k : ℝ) (v w : V) : diffPoly k v w = diffPoly k w v := by
  simp only [diffPoly,wedge,real_inner_comm v w]
  ring

lemma linear_power (hk : 2 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) (ho : y ≤ x) :
    y^(k-1) ≤ x^(k-2)*y ∧ x^(k-2)*x = x^(k-1) ∧ x^(k-1)*x = x^k := by
  have hz {p x : ℝ} (ha : 0 ≤ x) (hp : 0 ≤ p) : x^p*x = x^(p+1) := by
    rw [Real.rpow_add_of_nonneg ha hp zero_le_one,Real.rpow_one]
  have h1 : 0 ≤ k-2 := by linarith
  have h2 : 0 ≤ k-1 := by linarith
  refine ⟨?_,by rw [hz hx h1,show k-2+1=k-1 by ring], by rw [hz hx h2,sub_add_cancel]⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy ho h1) hy)
  rw [hz hy h1,show k-2+1=k-1 by ring]

lemma gain_loss (hk : 2 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) (ho : y ≤ x)
    (h : 4*y ≤ x) :
    x^k ≤ k*(x^(k-1) - y^(k-1))*(x-y) := by
  obtain ⟨h1,h2,h3⟩ := linear_power hk hx hy ho
  have h4 : 3/4 * x^(k-1) ≤ x^(k-1)-y^(k-1) := by
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx (k-2))]
  have h5 : 3/4*x ≤ x-y := by linarith
  apply le_trans _ (mul_le_mul (mul_le_mul hk.le h4 (by positivity) (by linarith))
    h5 (by positivity) (mul_nonneg (by linarith) ((by positivity : 0 ≤ 3/4*x^(k-1)).trans h4)))
  rw [← h3]
  nlinarith [mul_nonneg (Real.rpow_nonneg hx (k-1)) hx]

theorem diff_bounds (hk : 2 < k) :
    PairBounds k (2*k*(k-1)) (4+4*k*(k-1)) 4 (diffPoly k) := by
  intro v w h
  let x := ‖v‖^2
  let y := ‖w‖^2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have ho : y ≤ x := pow_le_pow_left₀ (norm_nonneg _) h _
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hs : k*(k-1)*(x^(k-2)+y^(k-2)) ≤ k*(k-1)*(2*x^(k-2)) :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.rpow_le_rpow hy ho (show 0 ≤ k-2 by linarith)]) (by positivity)
  have hz : 0 ≤ wedge v w := by
    have hl := norm_inner_le_norm (𝕜:=ℝ) v w
    rw [Real.norm_eq_abs] at hl
    unfold wedge
    rw [← mul_pow]
    exact sub_nonneg.mpr (sq_le_sq.mpr (hl.trans (le_abs_self _)))
  have hs1 := mul_le_mul_of_nonneg_right hs hz
  change 4 * (k*(k-1)*(x^(k-2)+y^(k-2)) * wedge v w - k*(x^(k-1)-y^(k-1))*(x-y))
    ≤ 4 * (2*k*(k-1)*x^(k-2)*‖v-w‖^2*y) ∧
    ((4+4*k*(k-1))*y ≤ x → 4 * (k*(k-1)*(x^(k-2)+y^(k-2)) * wedge v w -
      k*(x^(k-1)-y^(k-1))*(x-y)) ≤ 4 * (-x^k/2))
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (show wedge v w ≤ ‖v-w‖^2*y from wedge_bound v w)
      (show 0 ≤ k*(k-1)*(2*x^(k-2)) by positivity)
    have h2 := mul_nonneg (mul_nonneg hk0.le (sub_nonneg.mpr
      (Real.rpow_le_rpow hy ho hk1.le))) (sub_nonneg.mpr ho)
    linarith only [hs1,h1,h2]
  · intro hR
    have h4 : 4*y ≤ x := by nlinarith [show 0 ≤ k*(k-1)*y by positivity]
    have h5 : 4*k*(k-1)*y ≤ x := by linarith
    have h1 := mul_le_mul_of_nonneg_left (show wedge v w ≤ x*y from sub_le_self _ (sq_nonneg _))
      (show 0 ≤ k*(k-1)*(2*x^(k-2)) by positivity)
    have h2 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ x^(k-2)*x by positivity)
    have heq : x^(k-2)*x*x=x^k := by
      obtain ⟨_,h',h''⟩ := linear_power hk hx hy ho
      rw [h',h'']
    linarith only [hs1,h1,h2,heq,gain_loss hk hx hy ho h4]

end KacRelaxation.Soft
