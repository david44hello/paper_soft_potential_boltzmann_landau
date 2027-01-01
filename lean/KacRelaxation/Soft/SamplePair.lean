-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

private theorem sp_real_bound (N : ℝ) (hN : 2 ≤ N) :
    2 / (N * (N - 1)) * (N * N) ≤ 4 := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have hd : 0 < N * (N - 1) := mul_pos h0 h1
  have h2 : 0 ≤ N * (N - 2) := mul_nonneg h0.le (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [h2]

private theorem sp_const (n : ℕ) :
    ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
      (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) ≤ 4 := by
  have hN : (2 : ℝ) ≤ Count n := by
    have h : 2 ≤ n + 2 := Nat.le_add_left 2 n
    show (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)
    exact_mod_cast h
  have h0 : 0 ≤ Count n := by linarith
  have h1 : 0 ≤ Count n - 1 := by linarith
  have hc : 0 ≤ 2 / (Count n * (Count n - 1)) :=
    div_nonneg (by norm_num) (mul_nonneg h0 h1)
  have hcast : ((n + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (Count n) :=
    (ENNReal.ofReal_natCast (n + 2)).symm
  calc ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞))
      = ENNReal.ofReal (2 / (Count n * (Count n - 1)) * (Count n * Count n)) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul h0, hcast]
    _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal (sp_real_bound (Count n) hN)
    _ = 4 := by simp

private theorem sp_sum_le (n : ℕ) (T : ℝ≥0∞) :
    (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, T) ≤
      (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) * T := by
  calc (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, T)
      ≤ ∑ _i : Idx n, ∑ _j : Idx n, T :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.Ioi i))
    _ = (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) * T := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_assoc]

private theorem sp_two_measurable {f : V → ℝ} (hf : Measurable f) (q : V → V → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q)) (i j : Idx n) :
    Measurable (two (n := n) f q i j) := by
  have hev : ∀ k : Idx n, Measurable (fun v : Gas n => v k) :=
    fun k => measurable_pi_apply k
  have h1 : Measurable (fun v : Gas n => other f i j v) := by
    unfold other
    exact Finset.measurable_prod _ (fun k _ => hf.comp (hev k))
  have h2 : Measurable (fun v : Gas n => q (v i) (v j)) :=
    hq.comp ((hev i).prodMk (hev j))
  exact h1.ennreal_ofReal.mul h2

theorem pair_integral_le {ρ : Measure Frame} [SigmaFinite ρ] (hp : PolarVolume n ρ)
    {f : V → ℝ} (hf : Density volume f) (q : V → V → ℝ≥0∞)
    (hq : Measurable (Function.uncurry q))
    (hT : ∀ i j : Idx n, Measurable (fun p : Frame × Gas n =>
      two f q i j (physical p.1 p.2))) (hn : 2 ≤ n) :
    (∫⁻ y, ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x, two f q i j (physical y x) ∂πN n) ∂ρ) ≤
      4 * ∫⁻ v, ∫⁻ w, q v w := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have hG : ∀ i j : Idx n,
      Measurable (fun y : Frame => ∫⁻ x, two f q i j (physical y x) ∂πN n) :=
    fun i j => (hT i j).lintegral_prod_right'
  have hone : ∀ i j : Idx n, i ≠ j →
      (∫⁻ y, ∫⁻ x, two f q i j (physical y x) ∂πN n ∂ρ) = ∫⁻ v, ∫⁻ w, q v w := by
    intro i j hij
    calc (∫⁻ y, ∫⁻ x, two f q i j (physical y x) ∂πN n ∂ρ)
        = ∫⁻ p : Frame × Gas n, two f q i j (physical p.1 p.2) ∂(ρ.prod (πN n)) :=
          (lintegral_prod (fun p : Frame × Gas n => two f q i j (physical p.1 p.2))
            (hT i j).aemeasurable).symm
      _ = ∫⁻ v : Gas n, two f q i j v :=
          hp.coords.lintegral_comp (sp_two_measurable hf.meas q hq i j)
      _ = ∫⁻ v, ∫⁻ w, q v w := hp.pair f hf i j hij q hq
  have hsum : (∫⁻ y, (∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
        ∫⁻ x, two f q i j (physical y x) ∂πN n) ∂ρ) =
      ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ∫⁻ v, ∫⁻ w, q v w := by
    calc (∫⁻ y, (∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
          ∫⁻ x, two f q i j (physical y x) ∂πN n) ∂ρ)
        = ∑ i : Idx n, ∫⁻ y, (∑ j ∈ Finset.Ioi i,
            ∫⁻ x, two f q i j (physical y x) ∂πN n) ∂ρ :=
          lintegral_finsetSum Finset.univ
            (fun i _ => Finset.measurable_sum _ (fun j _ => hG i j))
      _ = ∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
            ∫⁻ y, ∫⁻ x, two f q i j (physical y x) ∂πN n ∂ρ :=
          Finset.sum_congr rfl fun i _ =>
            lintegral_finsetSum (Finset.Ioi i) (fun j _ => hG i j)
      _ = ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ∫⁻ v, ∫⁻ w, q v w :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
            hone i j (ne_of_lt (Finset.mem_Ioi.1 hj))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum]
  generalize (∫⁻ v, ∫⁻ w, q v w) = T
  have hS := sp_sum_le n T
  have hC := sp_const n
  calc ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, T)
      ≤ ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        ((((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)) * T) := by
        first
          | exact mul_le_mul' le_rfl hS
          | gcongr
    _ = (ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞))) * T := by
        simp only [mul_assoc]
    _ ≤ 4 * T := by
        first
          | exact mul_le_mul' hC le_rfl
          | gcongr

end KacRelaxation.Soft
