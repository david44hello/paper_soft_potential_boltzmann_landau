-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma triangle_sum_lower {n : ℕ} (s : Finset (Idx n))
    (c : ℕ) (hc : s.card = c) (b : ℝ≥0∞) (f : Idx n → ℝ≥0∞)
    (h : ∀ i ∈ s, b ≤ f i) :
    (c : ℝ≥0∞) * b ≤ ∑ i, f i := by
  calc
    _ = ∑ _i ∈ s, b := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
    _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun _ _ _ => bot_le)

private lemma triangle_unsort {n : ℕ} (a : Idx n → Idx n → ℝ≥0∞)
    (ha : ∀ i j, a i j = a j i) (m : ℝ≥0∞)
    (h : ∀ i j k, i < j → j < k → m ≤ a i j + a i k + a j k)
    (i j k : Idx n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    m ≤ a i j + a i k + a j k := by
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact h i j k h₁ h₂
    · rcases lt_or_gt_of_ne hik with h₃ | h₃
      · refine (h i k j h₃ h₂).trans_eq ?_
        rw [ha k j] <;> ac_rfl
      · refine (h k i j h₃ h₁).trans_eq ?_
        rw [ha k i, ha k j] <;> ac_rfl
  · rcases lt_or_gt_of_ne hik with h₂ | h₂
    · refine (h j i k h₁ h₂).trans_eq ?_
      rw [ha j i] <;> ac_rfl
    · rcases lt_or_gt_of_ne hjk with h₃ | h₃
      · refine (h j k i h₃ h₂).trans_eq ?_
        rw [ha j i, ha k i] <;> ac_rfl
      · refine (h k j i h₃ h₁).trans_eq ?_
        rw [ha k j, ha k i, ha j i] <;> ac_rfl

private lemma triangle_sum_bound {n : ℕ} (a : Idx n → Idx n → ℝ≥0∞)
    (m : ℝ≥0∞)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      m ≤ a i j + a i k + a j k) :
    ((↑(n + 2) : ℝ≥0∞) * (↑(n + 1) * ↑n)) * m ≤
      3 * ↑(n + 2) * (∑ i, ∑ j, a i j) := by
  let N : ℝ≥0∞ := ↑(n + 2)
  let d : Idx n → ℝ≥0∞ := fun i => ∑ j, a i j
  let D : ℝ≥0∞ := ∑ i, d i
  have hu : (Finset.univ : Finset (Idx n)).card = n + 2 := by
    simp [Idx]
  have hp (i j : Idx n) (hij : i ≠ j) :
      (n : ℝ≥0∞) * m ≤ N * a i j + d i + d j := by
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have hc : ((Finset.univ.erase i).erase j).card = n := by
      rw [Finset.card_erase_of_mem hj,
        Finset.card_erase_of_mem (Finset.mem_univ i), hu] <;> omega
    have ht := triangle_sum_lower ((Finset.univ.erase i).erase j) n hc m
      (fun k => a i j + a i k + a j k) (by
        intro k hk
        obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
        have hki := (Finset.mem_erase.mp hk').1
        exact h i j k hij hki.symm hkj.symm)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hu] at ht
    exact ht
  have hr (i : Idx n) :
      (↑(n + 1) : ℝ≥0∞) * (↑n * m) ≤ N * d i + N * d i + D := by
    have hc : (Finset.univ.erase i).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), hu] <;> omega
    have ht := triangle_sum_lower (Finset.univ.erase i) (n + 1) hc
      ((n : ℝ≥0∞) * m) (fun j => N * a i j + d i + d j) (by
        intro j hj
        exact hp i j (Finset.mem_erase.mp hj).1.symm)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hu] at ht
    exact ht
  have ht := triangle_sum_lower Finset.univ (n + 2) hu
    ((↑(n + 1) : ℝ≥0∞) * (↑n * m))
    (fun i => N * d i + N * d i + D) (fun i _ => hr i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hu] at ht
  change (N * (↑(n + 1) * ↑n)) * m ≤ 3 * N * D
  calc
    _ = N * (↑(n + 1) * (↑n * m)) := by ring
    _ ≤ N * D + N * D + N * D := ht
    _ = _ := by ring

private lemma triangle_scale {n : ℕ} (hn : 2 ≤ n) (m S : ℝ≥0∞)
    (h : ((↑(n + 2) : ℝ≥0∞) * (↑(n + 1) * ↑n)) * m ≤
      3 * ↑(n + 2) * (S + S)) :
    m ≤ 12 * (ENNReal.ofReal (2 / (Count n * (Count n - 1))) * S) := by
  let A : ℝ := Count n * (↑(n + 1) * (n : ℝ))
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : Count n = (n : ℝ) + 2 := by simp [Count]
  have hM : Count n - 1 = (n : ℝ) + 1 := by linarith
  have hA : 0 < A := by
    unfold A
    rw [hN]
    have hnpos : 0 < (n : ℝ) := by linarith
    positivity
  have hA' : ENNReal.ofReal A =
      (↑(n + 2) : ℝ≥0∞) * (↑(n + 1) * ↑n) := by
    have h₁ : 0 ≤ Count n := by rw [hN]; positivity
    have h₂ : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    unfold A
    rw [ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul h₂]
    simp only [Count, ENNReal.ofReal_natCast]
  have hc : 6 * Count n ≤
      A * (12 * (2 / (Count n * (Count n - 1)))) := by
    calc
      _ ≤ 24 * (n : ℝ) := by linarith
      _ = _ := by
        unfold A
        rw [hM, hN]
        push_cast
        field_simp <;> ring
  have hc' : (6 : ℝ≥0∞) * ↑(n + 2) ≤
      ENNReal.ofReal A *
        (12 * ENNReal.ofReal (2 / (Count n * (Count n - 1)))) := by
    have ht := ENNReal.ofReal_le_ofReal hc
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6 by norm_num),
      ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 12 by norm_num)] at ht
    have h₆ : ENNReal.ofReal 6 = 6 := by
      simpa only [Nat.cast_ofNat] using ENNReal.ofReal_natCast 6
    have h₁₂ : ENNReal.ofReal 12 = 12 := by
      simpa only [Nat.cast_ofNat] using ENNReal.ofReal_natCast 12
    simpa only [Count, ENNReal.ofReal_natCast, h₆, h₁₂] using ht
  have hmain : ENNReal.ofReal A * m ≤
      ENNReal.ofReal A *
        (12 * (ENNReal.ofReal (2 / (Count n * (Count n - 1))) * S)) := by
    calc
      _ = ((↑(n + 2) : ℝ≥0∞) * (↑(n + 1) * ↑n)) * m := by rw [hA']
      _ ≤ 3 * ↑(n + 2) * (S + S) := h
      _ = (6 : ℝ≥0∞) * ↑(n + 2) * S := by ring
      _ ≤ (ENNReal.ofReal A *
          (12 * ENNReal.ofReal (2 / (Count n * (Count n - 1))))) * S :=
        mul_le_mul_of_nonneg_right hc' bot_le
      _ = _ := by simp only [mul_assoc]
  have hcancel (x : ℝ≥0∞) :
      ENNReal.ofReal (A⁻¹) * (ENNReal.ofReal A * x) = x := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
      inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one, one_mul]
  have ht := mul_le_mul_of_nonneg_left hmain
    (show 0 ≤ ENNReal.ofReal (A⁻¹) from bot_le)
  simpa only [hcancel] using ht

theorem cheap_triangle {n : ℕ} (hn : 2 ≤ n) (w : Idx n → Idx n → ℝ≥0∞) :
    ∃ i j k, i < j ∧ j < k ∧ w i j + w i k + w j k ≤
      12 * (ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        (∑ a, ∑ b ∈ Finset.Ioi a, w a b)) := by
  let f : Idx n → Idx n → ℝ≥0∞ := fun i j => if i < j then w i j else 0
  let a : Idx n → Idx n → ℝ≥0∞ := fun i j => f i j + f j i
  let S : ℝ≥0∞ := ∑ i, ∑ j ∈ Finset.Ioi i, w i j
  have hsym (i j : Idx n) : a i j = a j i := by
    exact add_comm (f i j) (f j i)
  have hlt (i j : Idx n) (hij : i < j) : a i j = w i j := by
    simp [a, f, hij, not_lt_of_ge hij.le]
  have hf : (∑ i, ∑ j, f i j) = S := by
    unfold S
    apply Finset.sum_congr rfl
    intro i _
    have he : (Finset.univ.filter fun j => i < j) = Finset.Ioi i := by
      ext j
      simp
    simp only [← he, Finset.sum_filter, f]
  have hf' : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]
  have hsum : (∑ i, ∑ j, a i j) = S + S := by
    calc
      _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
        simp only [a, Finset.sum_add_distrib]
      _ = _ := by rw [hf', hf]
  let s := (Finset.univ : Finset (Idx n × Idx n × Idx n)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  let cost : Idx n × Idx n × Idx n → ℝ≥0∞ :=
    fun t => w t.1 t.2.1 + w t.1 t.2.2 + w t.2.1 t.2.2
  have hs : s.Nonempty := by
    let i : Idx n := ⟨0, by omega⟩
    let j : Idx n := ⟨1, by omega⟩
    let k : Idx n := ⟨2, by omega⟩
    refine ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change (0 : ℕ) < 1 ∧ (1 : ℕ) < 2
    decide
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image s cost hs
  have horder := (Finset.mem_filter.mp ht).2
  refine ⟨t.1, t.2.1, t.2.2, horder.1, horder.2, ?_⟩
  change cost t ≤ 12 * (ENNReal.ofReal (2 / (Count n * (Count n - 1))) * S)
  have hsorted (i j k : Idx n) (hij : i < j) (hjk : j < k) :
      cost t ≤ a i j + a i k + a j k := by
    rw [hlt i j hij, hlt i k (lt_trans hij hjk), hlt j k hjk]
    exact hmin (i, j, k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩)
  have hall := triangle_sum_bound a (cost t)
    (triangle_unsort a hsym (cost t) hsorted)
  rw [hsum] at hall
  exact triangle_scale hn (cost t) S hall

end KacRelaxation.Soft
