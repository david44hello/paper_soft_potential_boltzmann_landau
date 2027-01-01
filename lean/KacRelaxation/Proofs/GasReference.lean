-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set

namespace KacRelaxation

theorem normalV_null : NullSingletonClass (stdGaussian V) := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  unfold V
  rw [← map_pi_eq_stdGaussian]
  constructor
  intro v
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he : (WithLp.toLp 2) ⁻¹' ({v} : Set (EuclideanSpace ℝ (Fin 3))) =
      {WithLp.ofLp v} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact (WithLp.toLp_injective 2).eq_iff' (by simp)
  rw [he, measure_singleton]

private theorem distinct_gaussian (n : ℕ) :
    ∀ᵐ v ∂Measure.pi (fun _ : Idx n => stdGaussian V), v 0 ≠ v 1 := by
  let μ := stdGaussian V
  let _ : NullSingletonClass μ := normalV_null
  let ν := fun _ : Idx n => μ
  have hind : iIndepFun (fun (i : Idx n) (v : Gas n) => v i) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hind.indepFun (i := (0 : Idx n)) (j := 1) Fin.zero_ne_one).map_prod_eq_prod_map_map
    (measurePreserving_eval ν 0).measurable.aemeasurable
    (measurePreserving_eval ν 1).measurable.aemeasurable
  rw [(measurePreserving_eval ν 0).map_eq, (measurePreserving_eval ν 1).map_eq] at h
  have hpair : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    have hset : MeasurableSet {z : V × V | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact Filter.Eventually.of_forall fun x => by
      change ∀ᵐ y ∂μ, x ≠ y
      rw [ae_iff]
      have he : {y : V | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
      rw [he, measure_singleton]
  rw [← h] at hpair
  exact ae_of_ae_map (f := fun v : Gas n => (v 0, v 1)) (p := fun z : V × V => z.1 ≠ z.2)
    ((measurePreserving_eval ν 0).measurable.prodMk
      (measurePreserving_eval ν 1).measurable).aemeasurable hpair

private theorem center_pos {n : ℕ} (v : Gas n) (h : v 0 ≠ v 1) :
    0 < energy (center v) := by
  have hx : ∃ i, center v i ≠ 0 := by
    by_contra! hzero
    exact h ((sub_eq_zero.mp (hzero 0)).trans (sub_eq_zero.mp (hzero 1)).symm)
  obtain ⟨i, hi⟩ := hx
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖center v j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem radial_shell {n : ℕ} (x : Gas n) (hx : 0 < energy (center x)) :
    energy (gasRadial x) = 3 * Count n ∧ ∑ i, gasRadial x i = 0 := by
  have hn : 0 < Count n := by unfold Count; positivity
  constructor
  · calc
      energy (gasRadial x) =
          (√(3 * Count n) / √(energy (center x))) ^ 2 * energy (center x) := by
        simp only [energy, gasRadial, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, Finset.mul_sum]
      _ = 3 * Count n := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx.le,
          div_mul_cancel₀ _ hx.ne']
  · have hc : ∑ i, center x i = 0 := by
      simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Idx, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      change (∑ i, x i) - (Count n * (Count n)⁻¹) • ∑ i, x i = 0
      rw [mul_inv_cancel₀ hn.ne', one_smul, sub_self]
    simp only [gasRadial, ← Finset.smul_sum, hc, smul_zero]

private theorem radial_measurable (n : ℕ) :
    Measurable (gasRadial (n := n)) := by
  unfold gasRadial energy center
  apply Measurable.of_eval
  intro i
  fun_prop

theorem gas_probability (n : ℕ) : IsProbabilityMeasure (πN n) := by
  refine ⟨?_⟩
  rw [πN, Measure.map_apply (radial_measurable n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem gas_shell (n : ℕ) : ∀ᵐ x ∂πN n, energy x = 3 * Count n ∧ ∑ i, x i = 0 := by
  have he : Continuous (fun x : Gas n => energy x) := by unfold energy; fun_prop
  have hp : Continuous (fun x : Gas n => ∑ i, x i) := by fun_prop
  have hs : MeasurableSet {x : Gas n | energy x = 3 * Count n ∧ ∑ i, x i = 0} :=
    (isClosed_eq he continuous_const).measurableSet.inter
      (isClosed_eq hp continuous_const).measurableSet
  rw [πN, ae_map_iff (radial_measurable n).aemeasurable hs]
  filter_upwards [distinct_gaussian n] with x hx
  exact radial_shell x (center_pos x hx)

theorem gas_permute {n : ℕ} (e : Equiv.Perm (Idx n)) :
    MeasurePreserving (fun v : Gas n => v ∘ e) (πN n) (πN n) := by
  let ν := Measure.pi (fun _ : Idx n => stdGaussian V)
  have hp : MeasurePreserving (fun v : Gas n => v ∘ e) ν ν :=
    (measurePreserving_piCongrLeft (α := fun _ : Idx n => V) (m := fun _ => inferInstance)
      (fun _ : Idx n => stdGaussian V) e).symm
  have comm : (fun v : Gas n => v ∘ e) ∘ gasRadial =
      gasRadial ∘ (fun v : Gas n => v ∘ e) := by
    funext x i
    have hc : center (x ∘ e) = center x ∘ e := by
      funext j
      simp only [center, Function.comp_apply, Equiv.sum_comp e x]
    have he : energy (center (x ∘ e)) = energy (center x) := by
      rw [hc]
      exact Equiv.sum_comp e (fun j => ‖center x j‖ ^ 2)
    simp only [Function.comp_apply, gasRadial, he]
    rw [hc]
    rfl
  refine ⟨hp.measurable, ?_⟩
  change (ν.map gasRadial).map _ = ν.map gasRadial
  rw [Measure.map_map hp.measurable (radial_measurable n), comm,
    ← Measure.map_map (radial_measurable n) hp.measurable, hp.map_eq]

end KacRelaxation
