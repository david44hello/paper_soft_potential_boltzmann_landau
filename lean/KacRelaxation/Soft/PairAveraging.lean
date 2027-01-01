-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagExchange
public import KacRelaxation.Proofs.GasBalance

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def pairKernel (b : Profile) (γ : ℝ) (z : PairSpace) (a : V) :=
  weight γ ‖z.1-z.2‖ * b (cosine (z.1-z.2) a)

lemma scatter_twice (z : PairSpace) (a d : V) (ha : ‖a‖ = 1) :
    scatter (scatter z a) d = scatter z d := by
  have he (u : V) : post (post z.1 z.2 a) (post z.1 z.2 (-a)) u = post z.1 z.2 u := by
    rw [post,post_momentum,pair_relative,norm_smul,Real.norm_eq_abs,abs_norm,ha,mul_one]
    rfl
  simp only [scatter,he]

lemma pairKernel_swap (b : Profile) (γ : ℝ) (z : PairSpace) (a d : V)
    (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    pairKernel b γ (scatter z a) d = pairKernel b γ (scatter z d) a := by
  simp only [pairKernel,scatter,pair_relative,cosine,norm_smul,Real.norm_eq_abs,abs_norm,
    ha,hd,mul_one,real_inner_smul_left,real_inner_comm a d]

lemma pairKernel_meas {b : Profile} (hb : cutoff b) (γ : ℝ) :
    Measurable (Function.uncurry (pairKernel b γ)) := by
  have hz : Measurable (fun p : PairSpace × V => p.1.1 - p.1.2) := by fun_prop
  have hc : Measurable (fun p : PairSpace × V => cosine (p.1.1-p.1.2) p.2) := by
    unfold cosine
    fun_prop
  exact (hz.norm.ennreal_ofReal.pow_const γ).mul (hb.1.comp hc)

lemma rate_scatter {b : Profile} (hb : cutoff b) (γ : ℝ)
    (z : PairSpace) (hz : z.1 ≠ z.2) (t : ℝ≥0∞) :
    (∫⁻ a, pairKernel b γ z a * t ∂angular) = weight γ ‖z.1-z.2‖ * t := by
  have he := hb.2.2 (‖z.1-z.2‖⁻¹ • (z.1-z.2)) (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))])
  have he' : (∫⁻ a, b (cosine (z.1-z.2) a) ∂angular) = 1 := by
    refine Eq.trans (lintegral_congr (fun a => congrArg b ?_)) he
    exact real_inner_comm _ _
  have hu : Measurable (fun a => b (cosine (z.1-z.2) a)) :=
    hb.1.comp (by unfold cosine; fun_prop)
  have hm : Measurable (fun a => pairKernel b γ z a) := measurable_const.mul hu
  rw [lintegral_mul_const _ hm]
  unfold pairKernel
  rw [lintegral_const_mul _ hu,he',mul_one]

theorem pair_average (pr : PolarRefresh) {b : Profile} (hb : cutoff b)
    (γ : ℝ) (g : PairSpace → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ a, pairKernel b γ (v,w) a *
      (g (v,w) + g (scatter (v,w) a)) ∂angular) =
    2 * ∫⁻ v : V, ∫⁻ w : V, weight γ ‖v-w‖ * g (v,w) := by
  let _ := angle_probability
  let μ := (volume : Measure V).prod (volume : Measure V)
  let a := fun z u => pairKernel b γ z u * g z
  let c := fun z u => pairKernel b γ z u * g (scatter z u)
  have hK := pairKernel_meas hb γ
  have ha : Measurable (Function.uncurry a) := hK.mul (hg.comp measurable_fst)
  have hc : Measurable (Function.uncurry c) := hK.mul (hg.comp pr.measurable)
  have hs := refresh_swap (μ:=μ) (ν:=angular) (T:=scatter) (W:=pairKernel b γ)
    pr.measurable hK (by
      intro f hf
      have hh := lintegral_map (μ:=μ.prod angular) hf pr.measurable
      change (∫⁻ a, f a ∂Measure.map (Function.uncurry scatter) (((volume : Measure V).prod volume).prod angular)) = _ at hh
      rw [pr.map_eq] at hh
      exact hh.trans (lintegral_prod _ (hf.comp pr.measurable).aemeasurable)) (by
      intro z
      filter_upwards [angular_unit] with u hu
      filter_upwards [angular_unit] with v hv
      exact ⟨scatter_twice z u v hu,scatter_twice z v u hv,pairKernel_swap b γ z u v hu hv⟩)
    (fun x _ => g x) (hg.comp measurable_fst)
  have hh := exchange_sum μ angular a c ha hs
  have hm : Measurable (fun z => ∫⁻ u, a z u + c z u ∂angular) :=
    (ha.add hc).lintegral_prod_right'
  have hn : Measurable (fun z => ∫⁻ u, a z u ∂angular) := ha.lintegral_prod_right'
  unfold μ at hh
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hn.aemeasurable] at hh
  simp only [mul_add]
  refine hh.trans (congrArg (fun t => 2*t) (lintegral_congr fun v => lintegral_congr_ae ?_))
  filter_upwards [show ∀ᵐ w : V ∂volume, v ≠ w by rw [ae_iff]; simp] with w hw
  exact rate_scatter hb γ (v,w) hw _

end KacRelaxation.Soft
