-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PowerLoss
public import KacRelaxation.Soft.AngularPower

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry
variable {k C : ℝ} {b : Kernel}

def fractionMass (b : Kernel) (u : V) :=
  ∫ ω, b (angle u ω) * fraction (angle u ω) ∂angular

lemma loss_far (hk : 2 < k) (hC : 0 < C)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (4*C+1)*y ≤ x) :
    energyDrift k C x y ≤ -x^k/2 := by
  have hxy : y ≤ x := by nlinarith
  obtain ⟨hy',he,he'⟩ := linear_power hk hx hy hxy
  have h1 : y^(k-1)*x ≤ x^(k-1)*y := by
    rw [← he,mul_right_comm (x^(k-2)) x]
    exact mul_le_mul_of_nonneg_right hy' hx
  have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx (k-1))
  have h3 := mul_le_mul_of_nonneg_left h1 hC.le
  unfold energyDrift
  linarith only [h2,h3,he',Real.rpow_nonneg hy k,
    mul_nonneg (Real.rpow_nonneg hx (k-1)) hy]

theorem jump_bounds (hk : 2 < k) (hC : 0 < C) (ht : CenteredPower k C)
    (hb : Cutoff b) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ a, a ≠ 0 → fractionMass b a = r) :
    PairBounds k (8*k*(k-1)*2^(k-2)) (4*C+1) r (maxwellPair b k) := by
  intro v w hv
  let x := ‖v‖^2
  let y := ‖w‖^2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hxy : y ≤ x := pow_le_pow_left₀ (norm_nonneg _) hv _
  by_cases h : v-w = 0
  · have hp (u : V) : post w w u = w := by
      simp only [post,sub_self,norm_zero,zero_smul,add_zero]
      module
    rw [sub_eq_zero.mp h]
    have hz : maxwellPair b k w w = 0 := by simp [maxwellPair,hp]
    rw [hz]
    refine ⟨by simp,?_⟩
    intro h1
    have hw : ‖w‖^2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    simp [hw,Real.zero_rpow (by linarith : k ≠ 0)]
  constructor
  · have h1 := reflected_mean hk.le hb h (fun u hu => mirror_quad hk.le h hu)
    unfold fractionMass at he
    rw [he _ h] at h1
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ hr
    have hp : (x+y)^(k-2) ≤ (2:ℝ)^(k-2) * x^(k-2) := by
      rw [← Real.mul_rpow (by norm_num) hx]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hk0 : 0 < k := by linarith
    have hk1 : 0 < k-1 := by linarith
    have hle := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 8*k*(k-1)*‖v-w‖^2*y by positivity)
    unfold x y at hle
    linarith only [hle]
  · intro h2
    have h1 := mirror_mean hk.le hb h (C:=C) fun u hu =>
      reflected_change ht h hu (transverse_variance v w u hu)
    unfold fractionMass at he
    rw [he _ h] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (loss_far hk hC hx hy h2) hr)

lemma jump_swap (b : Kernel) (k : ℝ) (v w : V) :
    maxwellPair b k v w = maxwellPair b k w v := by
  let T := LinearIsometryEquiv.neg ℝ (E:=V)
  let g := fun u => rate 0 b w v u *
    ((‖post w v u‖^(2*k)+‖post w v (-u)‖^(2*k))-(‖w‖^(2*k)+‖v‖^(2*k)))
  have hm : MeasurableEmbedding T := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine Eq.trans ?_ ((angular_isometry T).integral_comp hm g)
  apply integral_congr_ae
  filter_upwards with u
  have he : angle (w-v) (-u) = angle (v-w) u := by
    rw [← neg_sub v w]
    simp only [InnerProductGeometry.angle,inner_neg_left,inner_neg_right,neg_neg,norm_neg]
  have hpost (z : V) : post w v z = post v w z := by rw [post,post,add_comm w,norm_sub_rev]
  change _ = rate 0 b w v (-u) * _
  simp only [rate,he,Real.rpow_zero,
    show T u = -u by rfl,hpost,neg_neg]
  ring

end KacRelaxation.Soft
