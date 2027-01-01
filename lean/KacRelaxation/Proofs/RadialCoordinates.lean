-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.AnalyticSplit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

def liftGas (b : V × ℝ) (y : Gas n) : Gas n :=
  fun i => b.2 • y i + (Count n)⁻¹ • b.1

lemma sum_liftGas (b : V × ℝ) {y : Gas n} (hy : y ∈ shellSet n) :
    ∑ i, liftGas b y i = b.1 := by
  have hn : 0 < Count n := by unfold Count; positivity
  simp only [liftGas, Finset.sum_add_distrib, ← Finset.smul_sum,hy.2, smul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Idx, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change ((Count n)⁻¹ * Count n) • b.1 = b.1
  rw [inv_mul_cancel₀ hn.ne',one_smul]

lemma center_liftGas (b : V × ℝ) {y : Gas n} (hy : y ∈ shellSet n) :
    center (liftGas b y) = b.2 • y := by
  funext i
  rw [center,sum_liftGas b hy,liftGas,add_sub_cancel_right,Pi.smul_apply]

lemma sqrtEnergy_liftGas {b : V × ℝ} (hb : 0 < b.2) {y : Gas n} (hy : y ∈ shellSet n) :
    √(energy (center (liftGas b y))) = b.2 * √(3 * Count n) := by
  rw [center_liftGas b hy,← hy.1]
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb.le]

lemma radial_liftGas {b : V × ℝ} (hb : 0 < b.2) {y : Gas n} (hy : y ∈ shellSet n) :
    gasRadial (liftGas b y) = y := by
  have hn : 0 < Count n := by unfold Count; positivity
  funext i
  rw [gasRadial,sqrtEnergy_liftGas hb hy,center_liftGas b hy,Pi.smul_apply,smul_smul,
    show √(3 * Count n) / (b.2 * √(3 * Count n)) * b.2 = 1 by field_simp,one_smul]

def constraints (x : Gas n) : Gas n →ₗ[ℝ] (V × ℝ) where
  toFun z := (∑ i, z i,∑ i, inner ℝ (x i) (z i))
  map_add' z w := by
    simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
    rfl
  map_smul' c z := by
    simp only [Pi.smul_apply,real_inner_smul_right,← Finset.smul_sum,← Finset.mul_sum]
    rfl

theorem dimension_tangent {x : Gas n} (hx : x ∈ shellSet n) :
    Module.finrank ℝ ((V × ℝ) × tangent x) = Module.finrank ℝ (Gas n) := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hs : Function.Surjective (constraints x) := by
    rintro ⟨v,t⟩
    let b := (v,t/(3*Count n))
    refine ⟨liftGas b x,Prod.ext (sum_liftGas b hx) ?_⟩
    change (∑ i, inner ℝ (x i) (liftGas b x i)) = t
    simp only [liftGas,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      Finset.sum_add_distrib,← Finset.mul_sum,← sum_inner,hx.2,inner_zero_left,mul_zero,
      add_zero]
    change t / (3 * Count n) * energy x = t
    rw [hx.1,div_mul_cancel₀ _ (by positivity)]
  have hk : LinearMap.ker (constraints x) = tangent x := by
    ext z
    exact Prod.ext_iff
  have h := (constraints x).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hs,hk,finrank_top,← Module.finrank_prod] at h

def radialMap {x : Gas n} (Q : Gas n →L[ℝ] tangent x) (z : Gas n) :
    (V × ℝ) × tangent x :=
  ((∑ i, z i,√(energy (center z)) / √(3*Count n)), Q (gasRadial z))

lemma radialMap_liftGas {x : Gas n} (Q : Gas n →L[ℝ] tangent x)
    {b : V × ℝ} (hb : 0 < b.2) {y : Gas n} (hy : y ∈ shellSet n) :
    radialMap Q (liftGas b y) = (b,Q y) := by
  have hn : 0 < Count n := by unfold Count; positivity
  rw [radialMap,sum_liftGas b hy, sqrtEnergy_liftGas hb hy,
    mul_div_cancel_right₀ _ (by positivity),radial_liftGas hb hy]

lemma radialMap_c1 {x : Gas n} (Q : Gas n →L[ℝ] tangent x)
    {b : V × ℝ} (hb : 0 < b.2) {y : Gas n} (hy : y ∈ shellSet n) :
    ContDiffAt ℝ 1 (radialMap Q) (liftGas b y) := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hpos : 0 < √(energy (center (liftGas b y))) := by
    rw [sqrtEnergy_liftGas hb hy]
    positivity
  have he : ContDiffAt ℝ 1 (fun z : Gas n => √(energy (center z))) (liftGas b y) := by
    refine ContDiffAt.sqrt (f := fun z : Gas n => energy (center z)) ?_ (Real.sqrt_pos.mp hpos).ne'
    apply ContDiffAt.sum
    intro i _
    exact (show ContDiffAt ℝ 1 (fun z : Gas n => center z i) (liftGas b y) by
      unfold center; fun_prop).norm_sq ℝ
  have hr : ContDiffAt ℝ 1 gasRadial (liftGas b y) := by
    change ContDiffAt ℝ 1 (fun z : Gas n =>
      (√(3 * Count n) / √(energy (center z))) • center z) _
    exact (contDiffAt_const.div he hpos.ne').smul (by unfold center; fun_prop)
  exact ((show ContDiffAt ℝ 1 (fun z : Gas n => ∑ i, z i) (liftGas b y) by fun_prop).prodMk
    (he.div_const _)).prodMk (Q.contDiff.contDiffAt.comp _ hr)

end Shell

end KacRelaxation
