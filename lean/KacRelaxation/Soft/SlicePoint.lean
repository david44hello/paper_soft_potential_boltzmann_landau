-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SliceGeom
public import KacRelaxation.Soft.ScaleJump
public import KacRelaxation.Soft.ScaleDiff
public import KacRelaxation.Soft.Scale
public import KacRelaxation.Proofs.PeelOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ : ℝ}
lemma loss_pos (γ : ℝ) (v : Gas n) : 0 < loss γ v :=
  Real.rpow_pos_of_pos (by have := Triples.triple_nonneg v; positivity) _

lemma dir_mul {s : ℝ} (hs : 0 < s) (z : V) :
    ‖s • z‖⁻¹ • (s • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul,Real.norm_of_nonneg hs.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hs.ne',mul_one]

lemma slice_radius (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n) (y : Gas 1)
    (hy : energy y = 3 * Count 1) (i j : Idx 1) (h : i ≠ j) :
    ‖slice e v y (index hn e i) - slice e v y (index hn e j)‖^2 ≤ 2 * tripleEnergy v := by
  rw [slice_difference,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  rcases (Triples.triple_nonneg v).eq_or_lt with hz | hp
  · simp [← hz]
  exact shell_radius hy i j h hp

lemma slice_zero (e : Equiv.Perm (Idx n)) (v : Gas n) (hz : tripleEnergy v = 0)
    (y z : Gas 1) : slice e v y = slice e v z := by
  simp [slice,hz]

theorem slice_jump (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n)
    (hg : γ ≤ 0) (b : Profile) (f : Gas n → ℝ) :
    raw (.jump b) 0 1 (f ∘ slice e v) ≤
      ENNReal.ofReal (loss γ v) * (draw hn e (jumpLocal b γ f) v / 2) := by
  simp only [raw,draw,threeSum,div_eq_mul_inv,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hij := (Finset.mem_Ioi.mp hj).ne
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gas_shell 1] with y hy
  unfold jumpLocal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  simp only [Function.comp_apply]
  rcases (Triples.triple_nonneg v).eq_or_lt with hz | he
  · rw [slice_zero e v hz.symm (changePair i j y w) y]
    simp [diss]
  have hdist := slice_radius hn e v y hy.1 i j hij
  have hw := weight_lower hg (e:=tripleEnergy v+1/2) (by positivity)
    (norm_nonneg _) (by linarith only [hdist] :
      ‖slice e v y (index hn e i) - slice e v y (index hn e j)‖^2 ≤ 2 * (tripleEnergy v+1/2))
  rw [show 2*(tripleEnergy v+1/2) = 2 * tripleEnergy v + 1 by ring] at hw
  have hc : cosine (slice e v y (index hn e i) - slice e v y (index hn e j)) w =
      cosine (y i - y j) w := by
    rw [slice_difference,cosine,dir_mul (by positivity),cosine]
  have hz (r : ℝ) : weight 0 r = 1 := by simp [weight]
  rw [hz,hc,slice_collision hn e v y i j hij,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw bot_le) bot_le

lemma slice_grad (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n)
    (he : 0 < tripleEnergy v) (u : Gas n → ℝ) (i j : Idx 1) (h : i ≠ j) (y : Gas 1) :
    gradSq (u ∘ slice e v) i j y =
      gradSq u (index hn e i) (index hn e j) (slice e v y) := by
  have hfun : (fun w => (u ∘ slice e v) (changePair i j y w)) =
      (fun w => u (changePair (index hn e i) (index hn e j) (slice e v y) w)) :=
    funext fun w => congrArg u (slice_collision hn e v y i j h w)
  simp only [gradSq,hfun,slice_difference,dir_mul (show 0 < √(tripleEnergy v/9) by positivity)]

theorem slice_smooth_energy (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n)
    (hg : γ ≤ 0) (u : Gas n → ℝ) :
    angularForm 0 1 1 (u ∘ slice e v) ≤
      ENNReal.ofReal (loss γ v) * draw hn e (landauLocal γ u) v := by
  unfold angularForm draw threeSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hij := (Finset.mem_Ioi.mp hj).ne
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gas_shell 1] with y hy
  simp only [zero_div,rpow_zero,one_mul]
  rcases (Triples.triple_nonneg v).eq_or_lt with hz | he
  · have heq : (u ∘ slice e v) = (fun _ => u (slice e v y)) :=
      funext fun z => congrArg u (slice_zero e v hz.symm z y)
    rw [heq]
    simp [gradSq]
  rw [slice_grad hn e v he u i j hij]
  exact coefficient_scaled hg (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos)
    (add_le_add (slice_radius hn e v y hy.1 i j hij) le_rfl)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end KacRelaxation.Soft
