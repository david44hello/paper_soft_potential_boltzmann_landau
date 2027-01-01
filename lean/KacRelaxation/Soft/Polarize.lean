-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.JumpMeasure
public import KacRelaxation.Soft.Chain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {b : Profile} {f : Gas n → ℝ} {i j : Idx n} {ε γ : ℝ}

def liftFloor (ε : ℝ) (f : Gas n → ℝ) (x : Gas n) := f x + ε

lemma diss_shift (he : 0 < ε) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    diss (a+ε) (d+ε) = ENNReal.ofReal (smoothD ε a d) := by
  have h0 := add_pos_of_nonneg_of_pos ha he
  have h1 := add_pos_of_nonneg_of_pos hd he
  by_cases h : a+ε = d+ε
  · have := add_right_cancel h
    subst d
    simp [diss,smoothD]
  simp [diss,h,h0.ne',h1.ne',smoothD]

lemma polarization (he : 0 < ε) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    squared (a - log (a+ε)) (d - log (d+ε)) + 4 * diss (a+ε) (d+ε) =
      squared (a + log (a+ε)) (d + log (d+ε)) := by
  have h : 0 ≤ smoothD ε a d := by
    unfold smoothD
    rcases le_total a d with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log (by positivity) (by linarith)))
    exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
  rw [diss_shift he ha hd, squared, squared,
    show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  unfold smoothD
  congr 1
  ring

def squarePair (b : Profile) (γ : ℝ) (f : Gas n → ℝ) (i j : Idx n) :=
  ∫⁻ x, ∫⁻ w, weight γ ‖x i - x j‖ * b (cosine (x i-x j) w) *
    squared (f x) (f (changePair i j x w)) ∂angular ∂πN n

lemma sq_joint (l : RefreshLaw) (h : i ≠ j) (γ : ℝ) (hb : Measurable b)
    (hf : Measurable f) :
    squarePair b γ f i j = ∫⁻ p, joint b γ i j f squared p ∂(πN n).prod angular := by
  let _ := angle_probability
  have hq : Measurable (Function.uncurry squared) := by
    unfold Function.uncurry squared; fun_prop
  rw [lintegral_prod _ (joint_meas l h γ hb hf hq).aemeasurable]
  rfl

lemma pair_polarization (l : RefreshLaw) (h : i ≠ j) (γ : ℝ) (hb : Measurable b)
    (hf : Positive f) (he : 0 < ε) :
    squarePair b γ (minus ε f) i j + 4 * jumpPair b γ 1 (liftFloor ε f) i j =
      squarePair b γ (plus ε f) i j := by
  have hm : Measurable (liftFloor ε f) := hf.1.add measurable_const
  have h1 : Measurable (minus ε f) := hf.1.sub hm.log
  have h2 : Measurable (plus ε f) := hf.1.add hm.log
  have h3 : Measurable (fun p => 4 * joint b γ i j (liftFloor ε f) diss p) :=
    measurable_const.mul (diss_joint l h γ hb hm)
  rw [sq_joint l h γ hb h1,sq_joint l h γ hb h2,jump_joint l h γ hb hm,
    ← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞),← lintegral_add_right _ h3]
  apply lintegral_congr_ae
  filter_upwards [both_nonneg l h hf.2.1] with p hp
  simp only [joint,minus,plus,liftFloor]
  rw [mul_left_comm (4:ℝ≥0∞),← mul_add,polarization he hp.1 hp.2]

theorem jump_polarization (l : RefreshLaw) (γ : ℝ) (hb : Measurable b)
    (hf : Positive f) (he : 0 < ε) :
    form (.jump b) γ (minus ε f) +
      4 * (ENNReal.ofReal (Count n) * production (.jump b) γ (liftFloor ε f)) =
        form (.jump b) γ (plus ε f) := by
  have hn : 1 < Count n := by unfold Count; exact_mod_cast (show 1 < n+2 by omega)
  have hp : 0 < Count n := by linarith
  have hu : 0 < Count n - 1 := by linarith
  have hconst : ENNReal.ofReal (Count n) * ENNReal.ofReal (2/(Count n * (Count n-1))) *
      (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/(Count n - 1)) := by
    rw [← ENNReal.ofReal_mul hp.le,show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2:ℝ)⁻¹) by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  change ENNReal.ofReal (1/(Count n-1)) * threeSum (squarePair b γ (minus ε f)) +
    4 * (ENNReal.ofReal (Count n) * production (.jump b) γ (liftFloor ε f)) =
      ENNReal.ofReal (1/(Count n-1)) * threeSum (squarePair b γ (plus ε f))
  rw [production,raw,div_eq_mul_inv _ (2:ℝ≥0∞),mul_comm _ (2:ℝ≥0∞)⁻¹,← mul_assoc (ENNReal.ofReal (Count n)),
    ← mul_assoc _ (2:ℝ≥0∞)⁻¹,hconst,mul_left_comm 4,← mul_add]
  unfold threeSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => pair_polarization l (Finset.mem_Ioi.mp hj).ne γ hb hf he

end KacRelaxation.Soft
