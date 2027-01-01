-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.FrameScale
public import KacRelaxation.Soft.Comove

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ : ℝ} {f : V → ℝ} {y : Frame}

lemma jump_point (b : Profile) (x : Gas n) (h : i ≠ j)
    (hn : ∀ k, 0 ≤ f (physical y x k)) (hy : 0 < y.2) (hu : y.2 ≤ 2) (hg : γ ≤ 0) :
    jumpLocal b γ (sectionF f y) i j x / 2 ≤ ENNReal.ofReal ((2:ℝ)^|γ|) *
      two f (boltz γ b f) i j (physical y x) := by
  let v := physical y x
  have ho : 0 ≤ other f i j v := Finset.prod_nonneg fun k _ => hn k
  have hnorm := dilation_weight hg (norm_nonneg (x i-x j)) hy hu
  have hnrm : ‖physical y x i-physical y x j‖ = y.2 * ‖x i-x j‖ := by
    rw [physical_difference,norm_smul,Real.norm_of_nonneg hy.le]
  rw [← hnrm] at hnorm
  have hcos (ω : V) : cosine (physical y x i - physical y x j) ω = cosine (x i - x j) ω := by
    rw [physical_difference,cosine,dir_mul hy,cosine]
  unfold two boltz jumpLocal
  simp only [div_eq_mul_inv,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro ω
  dsimp only [sectionF]
  rw [physical_change y hy,pair_factor f i j h,pair_factor_out f i j h,
    diss_multiplier _ _ _ ho,hcos]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm
    bot_le) bot_le).trans_eq ?_
  ac_rfl

theorem jump_section (b : Profile) (hn : ∀ᵐ x ∂πN n, ∀ k, 0 ≤ f (physical y x k))
    (hy : 0 < y.2) (hu : y.2 ≤ 2) (hg : γ ≤ 0) :
    production (.jump b) γ (sectionF (n:=n) f y) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * costLift n f (boltz γ b f) y := by
  rw [production,costLift,mul_left_comm (ENNReal.ofReal ((2:ℝ)^|γ|))]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [raw,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [jumpPair,one_mul]
  rw [← lintegral_mul_const' _ _ (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ∞),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hn.mono fun x hx =>
    jump_point b x (Finset.mem_Ioi.mp hj).ne hx hy hu hg)

end KacRelaxation.Soft
