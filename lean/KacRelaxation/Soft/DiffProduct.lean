-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.FrameScale

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ ε : ℝ} {f : V → ℝ} {y : Frame}

lemma tensor_difference (f : V → ℝ) (g : V → V) (v : Gas n) (h : i ≠ j) :
    tensorField f g v i - tensorField f g v j =
      (∏ k ∈ (Finset.univ.erase i).erase j, √(f (v k))) •
        (√(f (v j)) • g (v i) - √(f (v i)) • g (v j)) := by
  let w := fun k => √(f (v k))
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  have h₁ := Finset.prod_erase_mul _ w hi
  have h₂ := Finset.prod_erase_mul _ w hj
  rw [Finset.erase_right_comm] at h₁
  unfold tensorField
  rw [smul_sub,smul_smul,smul_smul]
  exact congrArg₂ (· - ·) (congrArg (· • g (v i)) h₂.symm) (congrArg (· • g (v j)) h₁.symm)

lemma proj_tensor (g : V → V) (x : Gas n) (hy : 0 < y.2) (h : i ≠ j)
    (hn : ∀ k, 0 ≤ f (physical y x k)) :
    let v := physical y x
    ‖projDiff i j x (y.2 • tensorField f g v)‖^2 = y.2^2 * (other f i j v *
      ‖tangent (‖v i-v j‖⁻¹ • (v i-v j)) (√(f (v j)) • g (v i) - √(f (v i)) • g (v j))‖^2) := by
  dsimp only
  rw [projDiff,Pi.smul_apply,Pi.smul_apply,← smul_sub,tensor_difference f g _ h,
    physical_difference, dir_mul hy,tangent_scaling,tangent_scaling]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.prod_pow]
  simp only [Real.sq_sqrt (hn _),other]

theorem diff_point (g : V → V) (x : Gas n) (h : i ≠ j)
    (hn : ∀ k, 0 ≤ f (physical y x k)) (hy : 0 < y.2) (hu : y.2 ≤ 2)
    (hg : γ ≤ 0) (he : 0 < ε) :
    8 * ENNReal.ofReal (radialCoeff γ ε i j x *
      ‖projDiff i j x (y.2 • tensorField f g (physical y x))‖^2) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * two f (coulomb γ f g) i j (physical y x) := by
  let v := physical y x
  let z := tangent (‖v i-v j‖⁻¹ • (v i-v j)) (√(f (v j)) • g (v i) - √(f (v i)) • g (v j))
  have ho : 0 ≤ other f i j v := Finset.prod_nonneg fun k _ => hn k
  have hnrm : ‖v i-v j‖ = y.2 * ‖x i-x j‖ := by
    unfold v
    rw [physical_difference,norm_smul,Real.norm_of_nonneg hy.le]
  rw [proj_tensor g x hy h hn,show (8:ℝ≥0∞) = ENNReal.ofReal (8:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  apply (diffusion_weight hg (norm_nonneg (x i-x j)) hy hu he
    (mul_nonneg ho (sq_nonneg ‖z‖))).trans_eq
  rw [ENNReal.ofReal_mul ho,← hnrm]
  change _ = _ * (ENNReal.ofReal (other f i j v) * (2 *
    (weight (γ+2) ‖v i-v j‖ * ENNReal.ofReal (‖z‖^2))))
  ac_rfl

theorem diff_section (g : V → V)
    (hn : ∀ᵐ x ∂πN n, ∀ k, 0 ≤ f (physical y x k)) (hy : 0 < y.2) (hu : y.2 ≤ 2)
    (hg : γ ≤ 0)
    {u : ℕ → Gas n → ℝ} {G : ℕ → Gas n → Gas n}
    (hs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) ∧ represents (u k) (G k))
    (herr : Tendsto (fun k => squareError (fun x => √(sectionF f y x)) (u k)) atTop (𝓝 0))
    (h : ∀ T, boundedLinear (n:=n) T → ∀ a, Continuous a → (∀ x, 0 ≤ a x) →
        Tendsto (fun k => observation T a (G k)) atTop
          (𝓝 (observation T a (fun x => y.2 • tensorField f g (physical y x))))) :
    production .landau γ (sectionF (n:=n) f y) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * costLift n f (coulomb γ f g) y := by
  rw [production,costLift,mul_left_comm (ENNReal.ofReal ((2:ℝ)^|γ|))]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [raw]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun ε => iSup_le fun hε => ?_
  have hl := frame_energy_limit hs _ h γ hε.1
  have hc := relaxed_lower _ γ 1 ε u (fun k => (hs k).1) herr
  rw [hl.liminf_eq] at hc
  refine (mul_le_mul_of_nonneg_left hc bot_le).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [observation,← lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ∞),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hn.mono fun x hx =>
    diff_point g x (Finset.mem_Ioi.mp hj).ne hx hy hu hg hε.1)

end KacRelaxation.Soft
