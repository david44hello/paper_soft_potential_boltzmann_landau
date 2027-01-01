-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Refresh
public import KacRelaxation.Proofs.Pair
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry ProbabilityTheory
variable {n : ℕ} {i j : Idx n} {b : Kernel} {γ : ℝ}

theorem angular_unit : ∀ᵐ u ∂angular, ‖u‖ = 1 := by
  let _ := normalV_null
  have hm : MeasurableSet {u : V | ‖u‖ = 1} :=
    measurableSet_eq_fun measurable_id.norm measurable_const
  rw [angular, ae_map_iff (by fun_prop) hm]
  have hn : ∀ᵐ u ∂stdGaussian V, u ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with u hu
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem pair_relative (v w u : V) :
    post v w u - post v w (-u) = ‖v-w‖ • u := by
  unfold post
  module

theorem gas_change_meas (i j : Idx n) :
    Measurable (fun z : Gas n × V => changePair i j z.1 z.2) := by
  apply measurable_pi_lambda
  intro k
  by_cases hj : k = j
  · subst k
    simp only [changePair, Function.update_self, post]
    fun_prop
  by_cases hi : k = i
  · subst k
    simp only [changePair, Function.update_of_ne hj, Function.update_self, post]
    fun_prop
  simp only [changePair, Function.update_of_ne hj, Function.update_of_ne hi]
  exact (measurable_pi_apply _).comp measurable_fst

end KacRelaxation
