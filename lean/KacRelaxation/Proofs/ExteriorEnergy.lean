-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FieldBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma tripleEnergy_expand {n : ℕ} (v : Gas n) :
    tripleEnergy v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 - ‖v 0 + v 1 + v 2‖ ^ 2 / 3 := by
  set s : V := v 0 + v 1 + v 2
  set m : V := (1 / 3 : ℝ) • s
  have hdef : tripleEnergy v = ‖v 0 - m‖ ^ 2 + ‖v 1 - m‖ ^ 2 + ‖v 2 - m‖ ^ 2 := rfl
  rw [hdef, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  have hss : inner ℝ s s = ‖s‖ ^ 2 := by
    have h := norm_sub_sq_real s s
    rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    linarith
  have hinner : inner ℝ (v 0) m + inner ℝ (v 1) m + inner ℝ (v 2) m = ‖s‖ ^ 2 / 3 := by
    rw [← inner_add_left, ← inner_add_left]
    change inner ℝ s ((1 / 3 : ℝ) • s) = ‖s‖ ^ 2 / 3
    rw [inner_smul_right, hss]
    simp <;> ring
  have hm_norm : ‖m‖ ^ 2 = ‖s‖ ^ 2 / 9 := by
    change ‖(1 / 3 : ℝ) • s‖ ^ 2 = ‖s‖ ^ 2 / 9
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    ring
  linarith

private lemma sum_split_triple {n : ℕ} (hn : 2 ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Idx n → M) :
    (∑ i : Idx n, f i) =
      f 0 + f 1 + f 2 + ∑ i : {i : Idx n // 3 ≤ i.val}, f i.val := by
  have h0 : (0 : Idx n).val = 0 := by simp
  have h1 : (1 : Idx n).val = 1 := by simp <;> omega
  have h2 : (2 : Idx n).val = 2 := by simp <;> omega
  have h01 : (0 : Idx n) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have h02 : (0 : Idx n) ≠ 2 := fun h => by have := congrArg Fin.val h; omega
  have h12 : (1 : Idx n) ≠ 2 := fun h => by have := congrArg Fin.val h; omega
  let T : Finset (Idx n) := {0, 1, 2}
  have h0_not : (0 : Idx n) ∉ ({1, 2} : Finset (Idx n)) := by simp [h01, h02]
  have h1_not : (1 : Idx n) ∉ ({2} : Finset (Idx n)) := by simp [h12]
  have hT : (∑ i ∈ T, f i) = f 0 + f 1 + f 2 := by
    simp only [T]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton, ← add_assoc]
  have hmem : ∀ i : Idx n, i ∈ Tᶜ ↔ 3 ≤ i.val := by
    intro i
    simp only [T, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      h0, h1, h2]
    omega
  have hTc : (∑ i : {i : Idx n // 3 ≤ i.val}, f i.val) = ∑ i ∈ Tᶜ, f i := by
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · exact fun a _ => (hmem a.val).mpr a.property
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun b hb => ⟨⟨b, (hmem b).mp hb⟩, Finset.mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  rw [← Finset.sum_add_sum_compl T f, hT, hTc]

private lemma tripleEnergy_eq_exterior {n : ℕ} (hn : 2 ≤ n) (x : Gas n)
    (he : energy x = 3 * Count n) (hs : ∑ i, x i = 0) :
    tripleEnergy x =
      3 * Count n - (∑ i : {i : Idx n // 3 ≤ i.val}, ‖x i.val‖ ^ 2) -
        ‖∑ i : {i : Idx n // 3 ≤ i.val}, x i.val‖ ^ 2 / 3 := by
  have he_split : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 +
      ∑ i : {i : Idx n // 3 ≤ i.val}, ‖x i.val‖ ^ 2 = 3 * Count n := by
    rw [← sum_split_triple hn (fun i => ‖x i‖ ^ 2)]
    exact he
  have hs_split : x 0 + x 1 + x 2 = - ∑ i : {i : Idx n // 3 ≤ i.val}, x i.val := by
    have h0 := sum_split_triple hn x
    rw [hs] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  have hnorm : ‖x 0 + x 1 + x 2‖ = ‖∑ i : {i : Idx n // 3 ≤ i.val}, x i.val‖ := by
    rw [hs_split, norm_neg]
  rw [tripleEnergy_expand x, hnorm]
  linarith

private lemma measurable_exterior (n : ℕ) :
    Measurable[outsideTriple n] (fun x : Gas n =>
      3 * Count n - (∑ i : {i : Idx n // 3 ≤ i.val}, ‖x i.val‖ ^ 2) -
        ‖∑ i : {i : Idx n // 3 ≤ i.val}, x i.val‖ ^ 2 / 3) := by
  have hproj : Measurable[outsideTriple n]
      (fun v : Gas n => fun i : {i : Idx n // 3 ≤ i.val} => v i.val) :=
    Measurable.of_comap_le le_rfl
  have hsq : Measurable (fun y : ({i : Idx n // 3 ≤ i.val} → V) => ∑ i, ‖y i‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).norm).pow_const 2
  have hsum : Measurable (fun y : ({i : Idx n // 3 ≤ i.val} → V) => ∑ i, y i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hg : Measurable (fun y : ({i : Idx n // 3 ≤ i.val} → V) =>
      3 * Count n - (∑ i, ‖y i‖ ^ 2) - ‖∑ i, y i‖ ^ 2 / 3) :=
    (measurable_const.sub hsq).sub (((hsum.norm).pow_const 2).div_const 3)
  exact hg.comp hproj

theorem exterior_energy {n : ℕ} (hn : 2 ≤ n) :
    AEStronglyMeasurable[outsideTriple n] (fun x : Gas n => tripleEnergy x) (πN n) :=
  (measurable_exterior n).stronglyMeasurable.aestronglyMeasurable.congr
    ((gas_shell n).mono fun x ⟨he, hs⟩ => (tripleEnergy_eq_exterior hn x he hs).symm)

end KacRelaxation
