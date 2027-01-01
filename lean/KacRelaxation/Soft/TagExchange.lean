-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagKernel
public import KacRelaxation.Soft.DirectionLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {b : Profile} {i j : Idx n}

private lemma rate_average (γ : ℝ) (hb : cutoff b)
    (g : Gas n → ℝ≥0∞) (x : Gas n) (hx : x i ≠ x j) :
    (∫⁻ u, intensity b γ i j x u * g x ∂angular) = weight γ ‖x i-x j‖ * g x := by
  have he := hb.2.2 _ (direction_unit x hx)
  have he' : (∫⁻ u, b (cosine (x i-x j) u) ∂angular) = 1 := by
    refine Eq.trans (lintegral_congr (fun u => congrArg b ?_)) he
    exact real_inner_comm _ _
  have hu : Measurable (fun u => b (cosine (x i-x j) u)) :=
    hb.1.comp (by unfold cosine; fun_prop)
  have hm : Measurable (fun u => intensity b γ i j x u) := measurable_const.mul hu
  rw [lintegral_mul_const _ hm]
  unfold intensity
  rw [lintegral_const_mul _ hu,he',mul_one]

lemma exchange_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    (a c : α → β → ℝ≥0∞) (hm : Measurable (Function.uncurry a))
    (hy : (∫⁻ x, ∫⁻ u, a x u ∂ν ∂μ) = ∫⁻ x, ∫⁻ u, c x u ∂ν ∂μ) :
    (∫⁻ x, ∫⁻ u, a x u + c x u ∂ν ∂μ) = 2 * ∫⁻ x, ∫⁻ u, a x u ∂ν ∂μ := by
  have hi (x : α) : Measurable (a x) :=
    hm.comp (show Measurable (fun u : β => (x,u)) from measurable_const.prodMk measurable_id)
  have he (x : α) : (∫⁻ u, a x u + c x u ∂ν) =
      (∫⁻ u, a x u ∂ν) + ∫⁻ u, c x u ∂ν := lintegral_add_left (hi x) _
  have ha : Measurable (fun x => ∫⁻ u, a x u ∂ν) := hm.lintegral_prod_right'
  simp only [he]
  rw [lintegral_add_left ha,← hy,two_mul]

theorem pair_exchange (l : RefreshLaw) (hd : ∀ n, ∀ i j : Idx n, i ≠ j → ∀ᵐ x ∂πN n, x i ≠ x j) :
    PairExchange := by
  let _ := angle_probability
  intro n _ b hb γ i j hij g hg
  let W := fun r a => weight γ r * b a
  have hW : Measurable (Function.uncurry W) :=
    ((measurable_fst (α:=ℝ) (β:=ℝ)).ennreal_ofReal.pow_const γ).mul (hb.1.comp measurable_snd)
  have hg' : Measurable (Function.uncurry (fun x _ : Gas n => g x)) := hg.comp measurable_fst
  have hy := kernel_symmetry l n i j hij W hW (fun x _ => g x) hg'
  let a := fun x u => intensity b γ i j x u * g x
  let c := fun x u => intensity b γ i j x u * g (changePair i j x u)
  have hz : Measurable (fun p : Gas n × V => p.1 i - p.1 j) := by fun_prop
  have hc : Measurable (fun p : Gas n × V => cosine (p.1 i-p.1 j) p.2) := by
    unfold cosine
    fun_prop
  have hm : Measurable (Function.uncurry a) :=
    (hW.comp (hz.norm.prodMk hc)).mul (hg.comp measurable_fst)
  have hv : (∫⁻ x, ∫⁻ u, a x u ∂angular ∂πN n) =
      ∫⁻ x, weight γ ‖x i-x j‖ * g x ∂πN n := by
    apply lintegral_congr_ae
    filter_upwards [hd n i j hij] with x hx
    exact rate_average γ hb g x hx
  simp only [mul_add]
  exact (exchange_sum (πN n) angular a c hm hy).trans (congrArg (fun z => 2 * z) hv)

end KacRelaxation.Soft
