-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.BellLaw
public import KacRelaxation.Soft.BellInvariant
public import KacRelaxation.Soft.BalanceChoice
public import KacRelaxation.Soft.PairAveraging
public import KacRelaxation.Soft.BellOverlap
public import KacRelaxation.Soft.MixScalar
public import KacRelaxation.Soft.RemoteSpeed

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {γ δ L t s : ℝ} {u w : V}

def speedSmall (γ L δ : ℝ) :=
  ∀ x : V, L ≤ ‖x‖ → (∫⁻ z : V, weight γ ‖x-z‖ *
    ENNReal.ofReal (1 * exp (-‖z‖^2/3))) ≤ ENNReal.ofReal δ

lemma bell_speed (l : BellLaw) (h : speedSmall γ L δ) (huw : L ≤ ‖u-w‖)
    (ht : 0 < t) (hs : 0 < s) (hp : t+s ∈ Icc (9/10:ℝ) (3/2)) :
    (∫⁻ v, ∫⁻ z, weight γ ‖v-z‖ * ENNReal.ofReal (bell u t v * bell w s z)) ≤
      ENNReal.ofReal δ := by
  have hm : Measurable (fun v : V => weight γ ‖v‖) :=
    measurable_id.norm.ennreal_ofReal.pow_const _
  have he := l.difference u w _ _ ht hs _ hm
  refine he.trans_le (le_trans (lintegral_mono fun v => ?_) (h (u-w) huw))
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (bell_peak_bound v hp)) bot_le

def bellCost (γ : ℝ) (u w : V) (t s : ℝ) (v z : V) :=
  weight γ ‖v-z‖ * ENNReal.ofReal (bell u t v * bell w s z)

lemma cost_meas (γ : ℝ) (u w : V) (t s : ℝ) :
    Measurable (Function.uncurry (bellCost γ u w t s)) := by
  have hz : Measurable (fun p : PairSpace => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hm : Measurable (fun z : PairSpace => bell u t z.1) := (bell_smooth u t).continuous.measurable.comp measurable_fst
  have hn : Measurable (fun z : PairSpace => bell w s z.2) := (bell_smooth w s).continuous.measurable.comp measurable_snd
  exact (hz.norm.ennreal_ofReal.pow_const γ).mul (hm.mul hn).ennreal_ofReal

private lemma add_cost {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (f g : E → E → ℝ≥0∞)
    (hm : Measurable (Function.uncurry f)) :
    (∫⁻ v, ∫⁻ z, f v z + g v z ∂μ ∂μ) =
      (∫⁻ v, ∫⁻ z, f v z ∂μ ∂μ) + ∫⁻ v, ∫⁻ z, g v z ∂μ ∂μ := by
  have hi (v : E) : Measurable (f v) :=
    hm.comp (show Measurable (fun z : E => (v,z)) from measurable_const.prodMk measurable_id)
  have he (v : E) : (∫⁻ z, f v z + g v z ∂μ) =
      (∫⁻ z, f v z ∂μ) + ∫⁻ z, g v z ∂μ := lintegral_add_left (hi v) _
  have hf : Measurable (fun v => ∫⁻ z, f v z ∂μ) := hm.lintegral_prod_right'
  simp only [he]
  rw [lintegral_add_left hf]

private lemma cross_split (γ : ℝ) (u w : V) (ht : 0 < t) (hs : 0 < s) (v z : V) :
    weight γ ‖v-z‖ * ENNReal.ofReal (cross (bell u t) (bell w s) v z) =
      bellCost γ u w t s v z + bellCost γ w u s t v z := by
  unfold cross bellCost
  rw [ENNReal.ofReal_add
    (mul_nonneg (bell_pos u ht v).le (bell_pos w hs z).le)
    (mul_nonneg (bell_pos w hs v).le (bell_pos u ht z).le),mul_add]

lemma cross_speed (l : BellLaw) (h : speedSmall γ L δ) (huw : L ≤ ‖u-w‖)
    (ht : 0 < t) (hs : 0 < s) (hp : t+s ∈ Icc (9/10:ℝ) (3/2)) :
    (∫⁻ v, ∫⁻ z, weight γ ‖v-z‖ * ENNReal.ofReal (cross (bell u t) (bell w s) v z)) ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ := by
  simp only [cross_split γ u w ht hs]
  rw [add_cost volume _ _ (cost_meas γ u w t s)]
  have hw : L ≤ ‖w-u‖ := by rwa [norm_sub_rev]
  have hwp : s+t ∈ Icc (9/10:ℝ) (3/2) := by rwa [add_comm]
  exact add_le_add (bell_speed l h huw ht hs hp) (bell_speed l h hw hs ht hwp)

end KacRelaxation.Soft
