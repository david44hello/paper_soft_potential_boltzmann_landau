-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Euclid
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

lemma dominated_real_cost (u : ℕ → Gas n → ℝ) (g b : Gas n → ℝ) (c : ℝ)
    (hm : ∀ k, Measurable (u k)) (hi : Integrable (fun x => b x ^ 2) (πN n))
    (hb : ∀ k, ∀ᵐ x ∂πN n, u k x ≤ |c| * b x ^ 2)
    (hl : ∀ᵐ x ∂πN n, Tendsto (fun k => u k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (u k x) ∂πN n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂πN n)) := by
  refine tendsto_lintegral_of_dominated_convergence
    (fun x => ENNReal.ofReal (|c| * b x ^ 2))
    (fun k => (hm k).ennreal_ofReal) (fun k => (hb k).mono fun _ h =>
      ENNReal.ofReal_le_ofReal h) ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul |c|)
      (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  exact hl.mono fun x hx => ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx

lemma dominated_observe (G : ℕ → Gas n → Gas n) (H : Gas n → Gas n)
    (hm : ∀ k, Measurable (G k)) {b : Gas n → ℝ} (hi : Integrable (fun x => b x ^ 2) (πN n))
    (hb : ∀ᵐ x ∂πN n, ∀ k, ‖G k x‖ ≤ b x)
    (hl : ∀ᵐ x ∂πN n, Tendsto (fun k => G k x) atTop (𝓝 (H x)))
    (T : Gas n → Gas n → V) (hT : boundedLinear T)
    (a : Gas n → ℝ) (ha : Continuous a) (ha' : ∀ x, 0 ≤ a x) :
    Tendsto (fun k => observation T a (G k)) atTop (𝓝 (observation T a H)) := by
  obtain ⟨M,hM⟩ := (Shell.compact_shell n).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨hT1,hT2,C,hC⟩ := hT
  apply dominated_real_cost (fun k x => a x * ‖T x (G k x)‖^2)
    (fun x => a x * ‖T x (H x)‖^2) b (M*C^2) _ hi
  · intro k
    filter_upwards [gas_shell n,hb] with x hx h
    have hm1 := (le_abs_self _).trans (hM x hx)
    have hc : ‖T x (G k x)‖ ≤ |C| * b x :=
      (hC _ _).trans (mul_le_mul (le_abs_self _) (h k) (norm_nonneg _) (abs_nonneg _))
    refine (mul_le_mul (hm1.trans (le_abs_self _))
      (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by positivity) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg C),mul_pow,sq_abs,mul_assoc]
  · filter_upwards [hl] with x hx
    have hc : Continuous (T x) := ((hT2 x).mk' (T x)).continuous_of_finiteDimensional
    exact tendsto_const_nhds.mul (((hc.tendsto _).comp hx).norm.pow 2)
  · intro k
    exact ha.measurable.mul ((hT1.comp (measurable_id.prodMk (hm k))).norm.pow_const _)

end KacRelaxation.Soft
