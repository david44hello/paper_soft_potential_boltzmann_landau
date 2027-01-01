-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cap
public import KacRelaxation.Proofs.PruneGas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma cap_square_le (a b : ℝ) (c : ℝ≥0∞) (hc : c ≤ 1) :
    ENNReal.ofReal (a ^ 2) * c ≤
      2 * (ENNReal.ofReal ((a - b) ^ 2) + ENNReal.ofReal (b ^ 2) * c) := by
  have h : ENNReal.ofReal (a ^ 2) ≤
      2 * (ENNReal.ofReal ((a - b) ^ 2) + ENNReal.ofReal (b ^ 2)) := by
    calc
      _ ≤ ENNReal.ofReal (2 * ((a - b) ^ 2 + b ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a - 2 * b)]
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        norm_num
  calc
    _ ≤ 2 * (ENNReal.ofReal ((a - b) ^ 2) + ENNReal.ofReal (b ^ 2)) * c :=
      mul_le_mul_of_nonneg_right h bot_le
    _ = 2 * (ENNReal.ofReal ((a - b) ^ 2) * c +
        ENNReal.ofReal (b ^ 2) * c) := by
      rw [mul_assoc, add_mul]
    _ ≤ 2 * (ENNReal.ofReal ((a - b) ^ 2) * 1 +
        ENNReal.ofReal (b ^ 2) * c) := by
      gcongr
    _ = _ := by rw [mul_one]

private lemma cap_integral_bound {α : Type*} [MeasurableSpace α]
    {m : Measure α} {a b c : α → ℝ≥0∞} (hc : Measurable c)
    (h : ∀ᵐ x ∂m, a x ≤ 2 * (b x + c x)) :
    (∫⁻ x, a x ∂m) ≤
      2 * ((∫⁻ x, b x ∂m) + ∫⁻ x, c x ∂m) := by
  calc
    _ ≤ ∫⁻ x, 2 * (b x + c x) ∂m := lintegral_mono_ae h
    _ = 2 * ∫⁻ x, b x + c x ∂m := by
      apply lintegral_const_mul'
      norm_num
    _ = _ := by
      rw [lintegral_add_right] <;> exact hc

private lemma cap_scale_integral {α : Type*} [MeasurableSpace α]
    {m : Measure α} (r : ℝ) (f : α → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal r * f x ∂m) =
      ENNReal.ofReal r * ∫⁻ x, f x ∂m := by
  apply lintegral_const_mul'
  exact ENNReal.ofReal_ne_top

private lemma cap_abstract {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure Y) (ν : Measure Z) [IsFiniteMeasure ν]
    (T : Y → Z → Y) (S : Y → Set Z) (a : ℝ)
    (hm : Measurable (Function.uncurry T))
    (harea : ∀ᵐ x ∂m, ν (S x) = ENNReal.ofReal a)
    (u : Y → ℝ) (hu : Measurable u)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (hg' : ∀ y, g y ≤ 1)
    (hex : ∀ f : Y → Y → ℝ≥0∞, Measurable (Function.uncurry f) →
      (∫⁻ x, ∫⁻ z, f x (T x z) ∂ν ∂m) = ∫⁻ x, ∫⁻ z, f (T x z) x ∂ν ∂m) :
    ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (u x^2) * g x ∂m) ≤
      2 * (∫⁻ x, ∫⁻ z in S x, ENNReal.ofReal ((u x-u (T x z))^2) ∂ν ∂m) +
      2 * ∫⁻ x, ENNReal.ofReal (u x^2) * (∫⁻ y, g y ∂ν.map (T x)) ∂m := by
  let F : Y → Y → ℝ≥0∞ := fun x y => ENNReal.ofReal (u y ^ 2) * g x
  have hF : Measurable (Function.uncurry F) :=
    (((hu.comp measurable_snd).pow_const 2).ennreal_ofReal).mul (hg.comp measurable_fst)
  let k : Y → Z → ℝ≥0∞ := fun x z => F x (T x z)
  have hk : Measurable (Function.uncurry k) :=
    hF.comp (measurable_fst.prodMk hm)
  have hkm : Measurable (fun x => ∫⁻ z, k x z ∂ν) := hk.lintegral_prod_right'
  have hchange :
      (∫⁻ x, ∫⁻ z, k x z ∂ν ∂m) =
      ∫⁻ x, ENNReal.ofReal (u x ^ 2) * (∫⁻ y, g y ∂ν.map (T x)) ∂m := by
    refine (hex F hF).trans ?_
    apply lintegral_congr_ae
    filter_upwards with x
    have htx : Measurable (T x) := hm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hg htx, ← cap_scale_integral]
  rw [← hchange, ← mul_add, ← cap_scale_integral]
  apply cap_integral_bound hkm
  filter_upwards [harea] with x hx
  have hkx : Measurable (k x) := hk.comp (measurable_const.prodMk measurable_id)
  have h0 : ENNReal.ofReal a * (ENNReal.ofReal (u x ^ 2) * g x) =
      ∫⁻ _z in S x, ENNReal.ofReal (u x ^ 2) * g x ∂ν := by
    rw [lintegral_const, Measure.restrict_apply_univ, hx, mul_comm]
  rw [h0]
  have hle : (∫⁻ z in S x, k x z ∂ν) ≤ ∫⁻ z, k x z ∂ν :=
    lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) bot_le)
  exact cap_integral_bound hkx (ae_of_all _ fun z =>
    cap_square_le (u x) (u (T x z)) (g x) (hg' x))

theorem cap_step (law : PairLaw) (e : Edge) {u : X → ℝ} (hu : Measurable u)
    {g : X → ℝ≥0∞} (hg : Test g) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal ((1 - cos r)/2) * W u g ≤
      2 * jumpSq e u r + 2 * W u (Q e g) := by
  let _ := angle_probability
  exact cap_abstract μ angular (turn3 e) (fun x => cap e x r) ((1-cos r)/2)
    (gas_change_meas (e 0) (e 1)) (law.area e r hr hr') u hu g hg.1 hg.2 (law.exchange e)

end KacRelaxation.Soft
