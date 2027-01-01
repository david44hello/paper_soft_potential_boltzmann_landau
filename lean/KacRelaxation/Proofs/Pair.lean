-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem sum_eq_of_pair {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Idx n) (hne : i ≠ j) (f g : Idx n → M)
    (hpair : f i + f j = g i + g j)
    (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k = ∑ k, g k := by
  have hi : i ∈ (Finset.univ : Finset (Idx n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Idx n)).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ g hi,
    ← Finset.add_sum_erase _ f hj, ← Finset.add_sum_erase _ g hj,
    ← add_assoc, ← add_assoc, hpair]
  apply congrArg (fun x : M => g i + g j + x)
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  exact hrest k (Finset.mem_erase.mp hk').1 hkj

theorem post_energy (v w u : V) (hu : ‖u‖ = 1) :
    ‖post v w u‖ ^ 2 + ‖post v w (-u)‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hnorm : ‖‖v - w‖ • u‖ = ‖v - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hu, mul_one]
  have h₁ := parallelogram_law_with_norm ℝ (v + w) (‖v - w‖ • u)
  have h₂ := parallelogram_law_with_norm ℝ v w
  rw [hnorm] at h₁
  have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    norm_num [Real.norm_eq_abs]
  unfold post
  rw [smul_neg, ← sub_eq_add_neg, norm_smul, norm_smul, hhalf]
  linarith only [h₁, h₂]

theorem post_momentum (v w u : V) :
    post v w u + post v w (-u) = v + w := by
  unfold post
  rw [smul_neg, ← smul_add, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℝ (v + w), smul_smul]
  norm_num

theorem gas_conservation {n : ℕ} (i j : Idx n) (hne : i ≠ j) (v : Gas n) (u : V)
    (hu : ‖u‖ = 1) :
    energy (changePair i j v u) = energy v ∧
      ∑ k, changePair i j v u k = ∑ k, v k := by
  have hi : changePair i j v u i = post (v i) (v j) u := by
    simp only [changePair, Function.update_of_ne hne, Function.update_self]
  have hj : changePair i j v u j = post (v i) (v j) (-u) := by
    simp only [changePair, Function.update_self]
  have hrest : ∀ k, k ≠ i → k ≠ j → changePair i j v u k = v k := by
    intro k hki hkj
    simp only [changePair, Function.update_of_ne hkj, Function.update_of_ne hki]
  constructor
  · unfold energy
    apply sum_eq_of_pair i j hne
    · simp only [hi, hj]
      exact post_energy (v i) (v j) u hu
    · intro k hki hkj
      simp only [hrest k hki hkj]
  · apply sum_eq_of_pair i j hne
    · rw [hi, hj]
      exact post_momentum (v i) (v j) u
    · exact hrest

theorem angle_probability : IsProbabilityMeasure angular := by
  have hm : Measurable (fun v : V => ‖v‖⁻¹ • v) := by
    fun_prop
  unfold angular
  constructor
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

end KacRelaxation
