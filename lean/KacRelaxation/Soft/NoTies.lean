-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma gaussian_pair_map {n : ℕ} {i j : Idx n} (h : i ≠ j) :
    (Measure.pi (fun _ : Idx n => stdGaussian V)).map
      (fun x : Gas n => (x i, x j)) =
    (stdGaussian V).prod (stdGaussian V) := by
  have hp : Measurable (fun x : Gas n => (x i, x j)) := by
    fun_prop
  have hrect : ∀ s t : Set V, MeasurableSet s → MeasurableSet t →
      ((Measure.pi (fun _ : Idx n => stdGaussian V)).map
        (fun x : Gas n => (x i, x j))) (s ×ˢ t) =
      stdGaussian V s * stdGaussian V t := by
    intro s t hs ht
    let r : Idx n → Set V :=
      fun k => if k = i then s else if k = j then t else univ
    have hset : (fun x : Gas n => (x i, x j)) ⁻¹' (s ×ˢ t) =
        Set.pi univ r := by
      ext x
      change (x i ∈ s ∧ x j ∈ t) ↔
        ∀ k ∈ (univ : Set (Idx n)), x k ∈ r k
      constructor
      · rintro ⟨hi, hj⟩ k _
        by_cases hki : k = i
        · subst k
          simpa [r] using hi
        by_cases hkj : k = j
        · subst k
          simpa [r, h.symm] using hj
        simp [r, hki, hkj]
      · intro hx
        exact ⟨by simpa [r] using hx i (mem_univ i),
          by simpa [r, h.symm] using hx j (mem_univ j)⟩
    rw [Measure.map_apply hp (hs.prod ht), hset, Measure.pi_pi]
    calc
      ∏ k, stdGaussian V (r k) =
          ∏ k ∈ ({i, j} : Finset (Idx n)), stdGaussian V (r k) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro k _ hk
        have hki : k ≠ i := by
          intro he
          exact hk (by simp [he])
        have hkj : k ≠ j := by
          intro he
          exact hk (by simp [he])
        simp [r, hki, hkj]
      _ = stdGaussian V s * stdGaussian V t := by
        simp [r, h, h.symm]
  first
  | apply Measure.prod_eq
    exact hrect
  | symm
    apply Measure.prod_eq
    exact hrect

private lemma distinct_gaussian_pair {n : ℕ} {i j : Idx n} (h : i ≠ j) :
    ∀ᵐ x ∂Measure.pi (fun _ : Idx n => stdGaussian V), x i ≠ x j := by
  letI : NullSingletonClass (stdGaussian V) := normalV_null
  have hp : Measurable (fun x : Gas n => (x i, x j)) := by
    fun_prop
  have hd : MeasurableSet {z : V × V | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  simp only [Ne, not_not]
  change (Measure.pi (fun _ : Idx n => stdGaussian V))
    ((fun x : Gas n => (x i, x j)) ⁻¹' {z : V × V | z.1 = z.2}) = 0
  rw [← Measure.map_apply hp hd, gaussian_pair_map h, Measure.prod_apply hd]
  have hsec (x : V) :
      Prod.mk x ⁻¹' {z : V × V | z.1 = z.2} = {x} := by
    ext y
    change x = y ↔ y = x
    exact eq_comm
  simp [hsec]

private lemma center_distinct {n : ℕ} {i j : Idx n} (x : Gas n)
    (hx : x i ≠ x j) : center x i ≠ center x j := by
  have hsub : center x i - center x j = x i - x j := by
    unfold center
    abel
  intro he
  apply hx
  apply sub_eq_zero.mp
  rw [← hsub, he, sub_self]

private lemma center_energy_pos {n : ℕ} {i j : Idx n} (x : Gas n)
    (hx : x i ≠ x j) : 0 < energy (center x) := by
  have hc := center_distinct x hx
  have hex : ∃ k : Idx n, center x k ≠ 0 := by
    by_cases hi : center x i = 0
    · exact ⟨j, fun hj => hc (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨k, hk⟩ := hex
  unfold energy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hk) 2)
    (Finset.single_le_sum (fun l _ => sq_nonneg ‖center x l‖)
      (Finset.mem_univ k))

private lemma gasRadial_distinct {n : ℕ} {i j : Idx n} (x : Gas n)
    (hx : x i ≠ x j) : gasRadial x i ≠ gasRadial x j := by
  have he := center_energy_pos x hx
  have hr : 0 < √(3 * Count n) / √(energy (center x)) := by
    apply div_pos
    · apply Real.sqrt_pos.mpr
      unfold Count
      positivity
    · exact Real.sqrt_pos.mpr he
  intro heq
  have hz := sub_eq_zero.mpr heq
  unfold gasRadial at hz
  rw [← smul_sub] at hz
  exact center_distinct x hx
    (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hr.ne'))

private lemma measurable_gasRadial (n : ℕ) :
    Measurable (gasRadial (n := n)) := by
  have hc (k : Idx n) : Continuous (fun x : Gas n => center x k) := by
    unfold center
    fun_prop
  have he : Continuous (fun x : Gas n => energy (center x)) := by
    unfold energy center
    fun_prop
  have hs : Measurable (fun x : Gas n =>
      √(3 * Count n) / √(energy (center x))) := by
    exact measurable_const.div (Real.continuous_sqrt.comp he).measurable
  unfold gasRadial
  apply measurable_pi_lambda
  intro k
  exact hs.smul (hc k).measurable

theorem no_ties {n : ℕ} {i j : Idx n} (h : i ≠ j) :
    ∀ᵐ x ∂πN n, x i ≠ x j := by
  have hi : Continuous (fun x : Gas n => x i) := continuous_apply i
  have hj : Continuous (fun x : Gas n => x j) := continuous_apply j
  have hs : MeasurableSet {x : Gas n | x i ≠ x j} :=
    (isClosed_eq hi hj).measurableSet.compl
  unfold πN
  rw [ae_map_iff (measurable_gasRadial n).aemeasurable hs]
  filter_upwards [distinct_gaussian_pair h] with x hx
  exact gasRadial_distinct x hx

end KacRelaxation.Soft
