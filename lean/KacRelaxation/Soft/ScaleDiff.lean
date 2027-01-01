-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma gradSq_nonneg (v : Gas 1 → ℝ) (i j : Idx 1) (x : Gas 1) :
    0 ≤ gradSq v i j x := by
  unfold gradSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coefficient_scaled {γ r R a : ℝ} (hγ : γ ≤ 0)
    (hr : 0 < r) (hle : r ≤ R) (ha : 0 ≤ a) :
    ENNReal.ofReal a ≤
      ENNReal.ofReal (R ^ (|γ| / 2)) * ENNReal.ofReal (r ^ (γ / 2) * a) := by
  have hR : 0 < R := lt_of_lt_of_le hr hle
  have hc : 0 ≤ R ^ (|γ| / 2) := (Real.rpow_pos_of_pos hR _).le
  have hp : R ^ (γ / 2) ≤ r ^ (γ / 2) :=
    Real.rpow_le_rpow_of_nonpos hr hle
      (div_nonpos_of_nonpos_of_nonneg hγ (by norm_num))
  have hsum : |γ| / 2 + γ / 2 = 0 := by
    rw [abs_of_nonpos hγ]
    ring
  have hid : R ^ (|γ| / 2) * R ^ (γ / 2) = 1 := by
    rw [← Real.rpow_add hR, hsum, Real.rpow_zero]
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  calc
    a = (R ^ (|γ| / 2) * R ^ (γ / 2)) * a := by rw [hid, one_mul]
    _ ≤ (R ^ (|γ| / 2) * r ^ (γ / 2)) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) ha

theorem form_scaled {γ e ε : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (hε : 0 < ε) (v : Gas 1 → ℝ)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    angularForm 0 1 ε v ≤ ENNReal.ofReal ((2*e+ε)^(|γ|/2)) * angularForm γ (√(e/9)) ε v := by
  unfold angularForm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [distance] with x hx
  simp only [zero_div, Real.rpow_zero, one_mul]
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact coefficient_scaled hγ
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
    (add_le_add (hx i j hij) le_rfl)
    (gradSq_nonneg v i j x)

private lemma scaled_iInf_mono {ι : Sort*} {f g : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hcTop : c ≠ ∞) (h : ∀ i, f i ≤ c * g i) :
    (⨅ i, f i) ≤ c * (⨅ i, g i) := by
  have hcancel : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc₀ hcTop
  have hl : c⁻¹ * (⨅ i, f i) ≤ ⨅ i, g i := by
    refine le_iInf fun i => ?_
    calc
      c⁻¹ * (⨅ i, f i) ≤ c⁻¹ * (c * g i) :=
        mul_le_mul_of_nonneg_left ((iInf_le f i).trans (h i)) bot_le
      _ = g i := by
        rw [← mul_assoc, mul_comm c⁻¹ c, hcancel, one_mul]
  calc
    (⨅ i, f i) = c * (c⁻¹ * (⨅ i, f i)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ c * (⨅ i, g i) := mul_le_mul_of_nonneg_left hl bot_le

private lemma closed_scaled {γ e ε : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (hε : 0 < ε) (u : Gas 1 → ℝ)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    closedForm 0 1 ε u ≤
      ENNReal.ofReal ((2*e+ε)^(|γ|/2)) * closedForm γ (√(e/9)) ε u := by
  have hc₀ : ENNReal.ofReal ((2*e+ε)^(|γ|/2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  unfold closedForm
  simp only [ENNReal.mul_iSup]
  refine iSup_mono fun δ => iSup_mono fun hδ => ?_
  refine scaled_iInf_mono hc₀ ENNReal.ofReal_ne_top fun v => ?_
  refine scaled_iInf_mono hc₀ ENNReal.ofReal_ne_top fun hv => ?_
  refine scaled_iInf_mono hc₀ ENNReal.ofReal_ne_top fun herr => ?_
  exact form_scaled hγ he hε v distance

private lemma closed_zero_independent (ε t : ℝ) (u : Gas 1 → ℝ) :
    closedForm 0 1 t u = closedForm 0 1 ε u := by
  simp only [closedForm, angularForm, zero_div, Real.rpow_zero]

private lemma diffusion_scaled_eps {γ e ε : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (G : Gas 1 → ℝ)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    raw .landau 0 1 G ≤
      ENNReal.ofReal ((2*e+ε)^(|γ|/2)) * raw .landau γ (√(e/9)) G := by
  simp only [raw]
  rw [mul_left_comm (ENNReal.ofReal _) (8 : ℝ≥0∞)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine iSup_le fun t => iSup_le fun _ => ?_
  rw [closed_zero_independent ε t]
  refine (closed_scaled hγ he hε.1 (fun x => √(G x)) distance).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact le_iSup_of_le ε (le_iSup_of_le hε le_rfl)

private lemma scaled_limit {a b : ℝ≥0∞} {γ e : ℝ} (he : 0 < e)
    (h : ∀ ε ∈ Ioc (0 : ℝ) 1,
      a ≤ ENNReal.ofReal ((2*e+ε)^(|γ|/2)) * b) :
    a ≤ ENNReal.ofReal ((2*e)^(|γ|/2)) * b := by
  have hpos : 0 < 2 * e := by positivity
  by_cases hb : b = ∞
  · have hc : ENNReal.ofReal ((2*e)^(|γ|/2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne'
    rw [hb, ENNReal.mul_top hc]
    exact le_top
  have hreal : ContinuousAt
      (fun t : ℝ => (2 * e + t) ^ (|γ| / 2) * b.toReal) 0 := by
    refine ContinuousAt.mul ?_ continuousAt_const
    apply ContinuousAt.rpow_const
    · fun_prop
    · left
      simpa only [add_zero] using hpos.ne'
  have hlim : Tendsto
      (fun ε : ℝ => ENNReal.ofReal ((2 * e + ε) ^ (|γ| / 2) * b.toReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal ((2 * e) ^ (|γ| / 2) * b.toReal))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hr := hreal.tendsto
    simp only [add_zero] at hr
    exact (ENNReal.continuous_ofReal.tendsto _).comp hr
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      a ≤ ENNReal.ofReal ((2 * e + ε) ^ (|γ| / 2) * b.toReal) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with ε hε
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (add_pos hpos hε.1) _).le,
      ENNReal.ofReal_toReal hb]
    exact h ε hε
  have hle := ge_of_tendsto hlim hbound
  rwa [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hpos _).le,
    ENNReal.ofReal_toReal hb] at hle

theorem diffusion_scaled {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (G : Gas 1 → ℝ)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    raw .landau 0 1 G ≤ ENNReal.ofReal ((2*e)^(|γ|/2)) * raw .landau γ (√(e/9)) G := by
  refine scaled_limit (γ := γ) he ?_
  intro ε hε
  exact diffusion_scaled_eps hγ he hε G distance

end KacRelaxation.Soft
