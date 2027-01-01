-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

private lemma count_ge_one (n : ℕ) : 1 ≤ Count n := by
  unfold Count
  exact_mod_cast (show 1 ≤ n + 2 by omega)

private lemma count_strict_pos (n : ℕ) : 0 < Count n :=
  lt_of_lt_of_le zero_lt_one (count_ge_one n)

private lemma high_nonnegative (t : ℝ) (v : V) : 0 ≤ high t v := by
  unfold high
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma high_antitone {s t : ℝ} (hst : s ≤ t) (v : V) :
    high t v ≤ high s v := by
  by_cases hv : t < ‖v‖ ^ 2
  · simp [high, hv, lt_of_le_of_lt hst hv]
  · rw [show high t v = 0 from if_neg hv]
    exact high_nonnegative _ _

private lemma high_measurable (t : ℝ) : Measurable (high t) := by
  have hm : Measurable (fun v : V => ‖v‖ ^ 2) := by
    fun_prop
  have hs : MeasurableSet {v : V | t < ‖v‖ ^ 2} :=
    measurableSet_lt measurable_const hm
  unfold high
  exact Measurable.ite hs hm measurable_const

private lemma bad_measurable (L : ℝ) (n : ℕ) :
    MeasurableSet (bad L n) := by
  have hm (i : Idx n) : Measurable (fun x : Gas n => high L (x i)) :=
    (high_measurable L).comp (measurable_pi_apply i)
  have hs (s : Finset (Idx n)) :
      Measurable (fun x : Gas n => ∑ i ∈ s, high L (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hm i).add ih
  have hp : Measurable (fun x : Gas n => psi (high L) x) := by
    unfold psi
    exact (hs Finset.univ).div measurable_const
  unfold bad
  exact measurableSet_lt measurable_const hp

private lemma eta_nonnegative {a : ℝ} (ha : 0 ≤ a) : 0 ≤ eta a := by
  have hk : 0 ≤ InformationTheory.klFun a := by
    apply InformationTheory.klFun_nonneg
    exact ha
  unfold InformationTheory.klFun at hk
  unfold eta
  linarith only [hk]

private lemma coordinate_energy_bound (x : Gas n) (i : Idx n)
    (hx : energy x = 3 * Count n) :
    ‖x i‖ ^ 2 ≤ 3 * Count n := by
  calc
    ‖x i‖ ^ 2 ≤ energy x := by
      unfold energy
      exact Finset.single_le_sum
        (f := fun j : Idx n => ‖x j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ = 3 * Count n := hx

private lemma coordinate_product_integrable
    {G : Gas n → ℝ} (hg : Integrable G (πN n))
    {u : V → ℝ} (hu : Measurable u) {C : ℝ}
    (hc : ∀ v : V, ‖v‖ ^ 2 ≤ 3 * Count n → ‖u v‖ ≤ C)
    (i : Idx n) :
    Integrable (fun x : Gas n => u (x i) * G x) (πN n) := by
  have hm : Measurable (fun x : Gas n => u (x i)) :=
    hu.comp (measurable_pi_apply i)
  refine (hg.norm.const_mul C).mono' ?_ ?_
  · exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [gas_shell n] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hc (x i) (coordinate_energy_bound x i hx.1)) (norm_nonneg _)

private lemma sum_integrable_and_integral
    (s : Finset (Idx n)) (f : Idx n → Gas n → ℝ)
    (hf : ∀ i, Integrable (f i) (πN n)) :
    Integrable (fun x => ∑ i ∈ s, f i x) (πN n) ∧
      (∫ x, ∑ i ∈ s, f i x ∂πN n) =
        ∑ i ∈ s, ∫ x, f i x ∂πN n := by
  letI := gas_probability n
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    constructor
    · exact (hf i).add ih.1
    · rw [integral_add (hf i) ih.1, ih.2]

private lemma weighted_integrable
    (hf : Density (πN n) F) (hi : FiniteH (πN n) F)
    {w : V → ℝ} (hw : Continuous w) :
    Integrable (fun x => eta (F x) * psi w x) (πN n) := by
  letI := gas_probability n
  have hi' : Integrable (fun x => F x * log (F x)) (πN n) := hi
  have he : Integrable (fun x => eta (F x)) (πN n) := by
    unfold eta
    exact (hi'.sub (density_integrable hf)).add (integrable_const (1 : ℝ))
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : V) (√(3 * Count n))).exists_bound_of_continuousOn
      hw.continuousOn
  have hc : ∀ v : V, ‖v‖ ^ 2 ≤ 3 * Count n → ‖w v‖ ≤ C := by
    intro v hv
    apply hC v
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hv
  have hs :=
    (sum_integrable_and_integral (n := n) Finset.univ
      (fun (i : Idx n) (x : Gas n) => w (x i) * eta (F x))
      (fun i => coordinate_product_integrable he hw.measurable hc i)).1
  have heq : (fun x : Gas n => eta (F x) * psi w x) =
      (fun x : Gas n => (Count n)⁻¹ * (∑ i, w (x i) * eta (F x))) := by
    funext x
    rw [psi, ← Finset.sum_mul]
    ring
  rw [heq]
  exact hs.const_mul _

private lemma coordinate_integral_eq_avg (hf : Good F)
    (u : V → ℝ) (hu : Measurable u) (i : Idx n) :
    (∫ x, u (x i) * F x ∂πN n) = avg F u := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  let g : Gas n → ℝ := fun x => u (x 0) * F x
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hm₀ : Measurable (fun x : Gas n => u (x 0)) :=
    hu.comp (measurable_pi_apply (0 : Idx n))
  have hm : Measurable g := hm₀.mul hf.1.meas
  calc
    (∫ x, u (x i) * F x ∂πN n) =
        ∫ x : Gas n, g (x ∘ e) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hf.2 e] with x hx
      change u (x i) * F x = u (x (e 0)) * F (x ∘ e)
      rw [he, hx]
    _ = avg F u := by
      have hmap := integral_map (μ := πN n)
        (gas_permute e).measurable.aemeasurable hm.aestronglyMeasurable
      rw [(gas_permute e).map_eq] at hmap
      exact hmap.symm

private lemma high_sum_integral (hf : Good F) (t : ℝ) :
    Integrable (fun x : Gas n => ∑ i, high t (x i) * F x) (πN n) ∧
      (∫ x, ∑ i, high t (x i) * F x ∂πN n) =
        Count n * avg F (high t) := by
  have hc : ∀ v : V, ‖v‖ ^ 2 ≤ 3 * Count n →
      ‖high t v‖ ≤ 3 * Count n := by
    intro v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (high_nonnegative t v)]
    unfold high
    split
    · exact hv
    · exact (sq_nonneg _).trans hv
  have hs := sum_integrable_and_integral (n := n) Finset.univ
    (fun (i : Idx n) (x : Gas n) => high t (x i) * F x)
    (fun i => coordinate_product_integrable
      (density_integrable hf.1) (high_measurable t) hc i)
  refine ⟨hs.1, hs.2.trans ?_⟩
  calc
    (∑ i : Idx n, ∫ x, high t (x i) * F x ∂πN n) =
        ∑ _i : Idx n, avg F (high t) := by
      apply Finset.sum_congr rfl
      intro i _
      exact coordinate_integral_eq_avg hf (high t) (high_measurable t) i
    _ = Count n * avg F (high t) := by
      simp [Idx, Count, nsmul_eq_mul]

private lemma bad_high_lower {L : ℝ} (hL : 48 ≤ L)
    (x : Gas n) (hx : x ∈ bad L n) :
    1 ≤ psi (high (L/3)) x := by
  have hbad : 3 / 2 < psi (high L) x := hx
  have hlt : L / 3 ≤ L := by linarith
  have hp : psi (high L) x ≤ psi (high (L/3)) x := by
    unfold psi
    apply div_le_div_of_nonneg_right _ (count_strict_pos n).le
    exact Finset.sum_le_sum (fun i _ => high_antitone hlt (x i))
  linarith only [hbad, hp]

private lemma outside_pointwise
    (x : Gas n) (hx : 0 ≤ F x) (w : V → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) {B L : ℝ} (hb : 0 ≤ B)
    (hL : 48 ≤ L) (h : ∀ v, high (L/3) v ≤ B * w v) :
    (bad L n).indicator (fun y => F y * log (F y)) x ≤
      B * (eta (F x) * psi w x) + ∑ i, high (L/3) (x i) * F x := by
  have hn := count_strict_pos n
  have he := eta_nonnegative hx
  have hwpsi : 0 ≤ psi w x := by
    unfold psi
    exact div_nonneg (Finset.sum_nonneg (fun i _ => hw0 (x i))) hn.le
  by_cases hbad : x ∈ bad L n
  · rw [Set.indicator_of_mem hbad]
    have ht := bad_high_lower hL x hbad
    have h1 : 1 ≤ B * psi w x := by
      apply ht.trans
      unfold psi
      rw [← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun i _ => h (x i))) hn.le
    have hh : 1 ≤ ∑ i, high (L/3) (x i) := by
      unfold psi at ht
      have hsum := (le_div_iff₀ hn).mp ht
      rw [one_mul] at hsum
      exact (count_ge_one n).trans hsum
    have he' : eta (F x) ≤ B * (eta (F x) * psi w x) := by
      calc
        eta (F x) ≤ eta (F x) * (B * psi w x) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 he
        _ = B * (eta (F x) * psi w x) := by ring
    have hF : F x ≤ ∑ i, high (L/3) (x i) * F x := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hx
    calc
      F x * log (F x) ≤ eta (F x) + F x := by
        unfold eta
        linarith
      _ ≤ B * (eta (F x) * psi w x) +
          ∑ i, high (L/3) (x i) * F x := add_le_add he' hF
  · rw [Set.indicator_of_notMem hbad]
    exact add_nonneg (mul_nonneg hb (mul_nonneg he hwpsi))
      (Finset.sum_nonneg (fun i _ => mul_nonneg (high_nonnegative _ _) hx))

theorem outside_weight (hf : Good F) (hi : FiniteH (πN n) F) (w : V → ℝ)
    (hw : Continuous w) (hw0 : ∀ v, 0 ≤ w v) {B L : ℝ} (hb : 0 ≤ B)
    (hL : 48 ≤ L) (h : ∀ v, high (L/3) v ≤ B * w v) :
    outsideH L F ≤ B * weighted F w + avg F (high (L/3)) := by
  letI := gas_probability n
  have hn := count_strict_pos n
  have hbad := bad_measurable L n
  have hi' : Integrable (fun x => F x * log (F x)) (πN n) := hi
  have hwint := weighted_integrable hf.1 hi hw
  have htail := high_sum_integral hf (L/3)
  have hbound :
      (∫ x, (bad L n).indicator (fun y => F y * log (F y)) x ∂πN n) ≤
        (∫ x, B * (eta (F x) * psi w x) +
          (∑ i, high (L/3) (x i) * F x) ∂πN n) := by
    refine integral_mono_ae (hi'.indicator hbad)
      ((hwint.const_mul B).add htail.1) ?_
    filter_upwards [hf.1.nonneg] with x hx
    exact outside_pointwise (F := F) x hx w hw0 hb hL h
  rw [integral_indicator hbad, integral_add (hwint.const_mul B) htail.1,
    integral_const_mul, htail.2] at hbound
  unfold outsideH weighted
  apply (div_le_iff₀ hn).2
  calc
    (∫ x in bad L n, F x * log (F x) ∂πN n) ≤
        B * (∫ x, eta (F x) * psi w x ∂πN n) +
          Count n * avg F (high (L/3)) := hbound
    _ = (B * ((∫ x, eta (F x) * psi w x ∂πN n) / Count n) +
          avg F (high (L/3))) * Count n := by
      rw [add_mul, mul_assoc B, div_mul_cancel₀ _ hn.ne',
        mul_comm (avg F (high (L/3))) (Count n)]

end KacRelaxation.Soft
