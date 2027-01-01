-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.HaarImage
public import KacRelaxation.Proofs.RadialCoordinates
public import KacRelaxation.Proofs.DensityProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000
open ProbabilityTheory Metric

/-- Compare the linear image of a shell set with its Gaussian radial
probability. Restore the four missing dimensions using momentum and scale
in a fixed ball. Only an upper bound for images is needed. -/
theorem shell_projection (n : ℕ) : ProjectionBound n := by
  intro x hx Q
  let ν : Measure (tangent x) := Measure.addHaar
  let ξ : Measure (V × ℝ) := Measure.addHaar
  let P := closedBall ((0:V),(2:ℝ)) 1
  have hp : IsCompact P := isCompact_closedBall _ _
  have hp' : 0 < ξ P := measure_closedBall_pos ξ _ one_pos
  have hpos (b : V × ℝ) (hb : b ∈ P) : 0 < b.2 := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hb
    have h := hb.2
    change dist b.2 (2:ℝ) ≤ 1 at h
    rw [Real.dist_eq,abs_le] at h
    linarith
  let K := (fun p : (V × ℝ) × Gas n => liftGas p.1 p.2) '' (P ×ˢ shellSet n)
  have hK : IsCompact K :=
    (hp.prod (compact_shell n)).image (by unfold liftGas; fun_prop)
  have hf : ∀ z ∈ K, ContDiffAt ℝ 1 (radialMap Q) z := by
    rintro _ ⟨⟨b,y⟩,⟨hb,hy⟩,rfl⟩
    exact radialMap_c1 Q (hpos b hb) hy
  obtain ⟨μ,hμ,hbox⟩ := gas_positive_density n
  obtain ⟨A,hA,hA'⟩ := hbox K hK
  obtain ⟨B,hB,hB'⟩ := compact_haar_image μ (ξ.prod ν) (dimension_tangent hx) hK hf
  let d := (ξ P).toReal
  have hd : 0 < d := ENNReal.toReal_pos hp'.ne' hp.measure_lt_top.ne
  refine ⟨ν,inferInstance,d⁻¹*(B*A),by positivity,?_⟩
  intro S hS
  have hrad : Measurable (gasRadial (n:=n)) := by
    unfold gasRadial energy center
    apply Measurable.of_eval
    intro i
    fun_prop
  let W := (gasRadial ⁻¹' S) ∩ K
  have hi : P ×ˢ (Q '' (S ∩ shellSet n)) ⊆ radialMap Q '' W := by
    rintro ⟨b,_⟩ ⟨hb,y,⟨hy,hys⟩,rfl⟩
    have h := hpos b hb
    refine ⟨liftGas b y,⟨?_,⟨(b,y),⟨hb,hys⟩,rfl⟩⟩,radialMap_liftGas Q h hys⟩
    exact show gasRadial (liftGas b y) ∈ S by rwa [radial_liftGas h hys]
  have ha : μ W ≤ ENNReal.ofReal A * πN n S := by
    have h := hA' (gasRadial ⁻¹' S)
    rw [Measure.restrict_apply (hrad hS),smul_apply,smul_eq_mul] at h
    rwa [πN,Measure.map_apply hrad hS]
  have hb := (measure_mono (μ:=ξ.prod ν) hi).trans (hB' W inter_subset_right)
  rw [Measure.prod_prod] at hb
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd,mul_assoc]
  apply cancel_threshold hd
  rw [show ENNReal.ofReal d = ξ P from ENNReal.ofReal_toReal hp.measure_lt_top.ne,
    ENNReal.ofReal_mul hB.le,mul_assoc]
  exact hb.trans (mul_le_mul_right ha _)

end Shell

end KacRelaxation
