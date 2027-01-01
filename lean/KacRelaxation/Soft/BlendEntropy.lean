-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma blend_entropy_pointwise {a b x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    a * (x * log (x / z)) + b * (y * log (y / z)) +
        a * log a * x + b * log b * y ≤
      (a * x + b * y) * log ((a * x + b * y) / z) ∧
    (a * x + b * y) * log ((a * x + b * y) / z) ≤
      a * (x * log (x / z)) + b * (y * log (y / z)) := by
  have hax := mul_pos ha hx
  have hby := mul_pos hb hy
  have hs := add_pos hax hby
  have hlx := Real.log_le_log hax (le_add_of_nonneg_right hby.le)
  have hly := Real.log_le_log hby (le_add_of_nonneg_left hax.le)
  rw [Real.log_mul ha.ne' hx.ne'] at hlx
  rw [Real.log_mul hb.ne' hy.ne'] at hly
  have hc : (a * x + b * y) * log (a * x + b * y) ≤
      a * (x * log x) + b * (y * log y) := by
    simpa only [smul_eq_mul] using
      (convexOn_mul_log.2 (show x ∈ Ici (0 : ℝ) from hx.le)
        (show y ∈ Ici (0 : ℝ) from hy.le) ha.le hb.le hab)
  rw [Real.log_div hx.ne' hz.ne', Real.log_div hy.ne' hz.ne',
    Real.log_div hs.ne' hz.ne']
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hlx hax.le
    have h₂ := mul_le_mul_of_nonneg_left hly hby.le
    linear_combination h₁ + h₂
  · linear_combination hc

private lemma blend_integrable_between {L M U : V → ℝ}
    (hL : Integrable L) (hU : Integrable U) (hM : Measurable M)
    (hb : ∀ v, L v ≤ M v ∧ M v ≤ U v) :
    Integrable M := by
  apply (hL.norm.add hU.norm).mono' hM.aestronglyMeasurable
  filter_upwards [] with v
  change ‖M v‖ ≤ ‖L v‖ + ‖U v‖
  simp only [Real.norm_eq_abs]
  obtain ⟨hl, hu⟩ := hb v
  exact abs_le.mpr ⟨by linarith only [hl, neg_le_abs (L v), abs_nonneg (U v)],
    by linarith only [hu, le_abs_self (U v), abs_nonneg (L v)]⟩

theorem blend_entropy {p : ℝ} (hp : 0 < p) (hu : p < 1) {f g : V → ℝ}
    (hf : Density volume f) (hg : Density volume g)
    (hfp : ∀ v, 0 < f v) (hgp : ∀ v, 0 < g v)
    (h1 : finiteRelative f) (h2 : finiteRelative g) :
    finiteRelative (blend p f g) ∧
    (1-p)*relative f + p*relative g + (1-p)*log (1-p) + p*log p ≤ relative (blend p f g) ∧
    relative (blend p f g) ≤ (1-p)*relative f + p*relative g := by
  let R := fun (u : V → ℝ) (v : V) => u v * log (u v / gaussian v)
  let U := fun v : V => (1-p) * R f v + p * R g v
  let L := fun v : V => U v + (1-p) * log (1-p) * f v + p * log p * g v
  change Integrable (R f) at h1
  change Integrable (R g) at h2
  have hU : Integrable U :=
    (h1.const_mul (1-p)).add (h2.const_mul p)
  have hiF : Integrable (fun v => (1-p) * log (1-p) * f v) :=
    (density_integrable hf).const_mul ((1-p) * log (1-p))
  have hiG : Integrable (fun v => p * log p * g v) :=
    (density_integrable hg).const_mul (p * log p)
  have hT : Integrable (fun v => U v + (1-p) * log (1-p) * f v) :=
    hU.add hiF
  have hL : Integrable L := hT.add hiG
  have hgauss : Measurable gaussian := by
    unfold gaussian
    fun_prop
  have hm : Measurable (blend p f g) := by
    have hfm := hf.meas
    have hgm := hg.meas
    unfold blend
    fun_prop
  have hM : Measurable (R (blend p f g)) := by
    dsimp only [R]
    exact hm.mul (hm.div hgauss).log
  have hb : ∀ v, L v ≤ R (blend p f g) v ∧ R (blend p f g) v ≤ U v := by
    intro v
    have hz : 0 < gaussian v := by
      unfold gaussian
      positivity
    exact blend_entropy_pointwise (sub_pos.mpr hu) hp (by ring)
      (hfp v) (hgp v) hz
  have hI : Integrable (R (blend p f g)) :=
    blend_integrable_between hL hU hM hb
  have hUval : (∫ v, U v) = (1-p) * relative f + p * relative g := by
    change (∫ v, (1-p) * R f v + p * R g v) =
      (1-p) * (∫ v, R f v) + p * (∫ v, R g v)
    rw [integral_add (h1.const_mul (1-p)) (h2.const_mul p),
      integral_const_mul, integral_const_mul]
  have hLval : (∫ v, L v) =
      (1-p) * relative f + p * relative g + (1-p) * log (1-p) + p * log p := by
    dsimp only [L]
    rw [integral_add hT hiG, integral_add hU hiF, hUval,
      integral_const_mul, integral_const_mul, hf.mass, hg.mass] <;>
      simp only [mul_one]
  have hlo : (∫ v, L v) ≤ ∫ v, R (blend p f g) v :=
    integral_mono hL hI (fun v => (hb v).1)
  have hup : (∫ v, R (blend p f g) v) ≤ ∫ v, U v :=
    integral_mono hI hU (fun v => (hb v).2)
  rw [hLval] at hlo
  rw [hUval] at hup
  exact ⟨hI, hlo, hup⟩

end KacRelaxation.Soft
