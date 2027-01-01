-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SliceLimit
public import KacRelaxation.Soft.Compress
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {R γ : ℝ} {f g : Gas n → ℝ}

theorem compressed_form (hr : 0 < R) (γ ε : ℝ) {u g : Gas n → ℝ}
    (he : g =ᵐ[πN n] compress R ∘ u) :
    closedForm γ 1 ε g ≤ closedForm γ 1 ε u := by
  by_cases h : closedForm γ 1 ε u = ∞
  · rw [h]; exact le_top
  obtain ⟨v,hv,herr,heng⟩ := relaxed_sequence u γ 1 ε h
  let w := fun k => compress R ∘ v k
  have hw : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (w k) := fun k => (compress_smooth hr).comp (hv k)
  have hl : Tendsto (fun k : ℕ => (1/2:ℝ≥0∞)^k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have ht : Tendsto (fun k => squareError g (w k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) fun k => ?_
    refine le_trans ?_ (herr k)
    apply lintegral_mono_ae
    filter_upwards [he] with x hx
    rw [hx]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (compress_short hr _ _))
  have hlim := (tendsto_const_nhds (x:=closedForm γ 1 ε u)).add hl
  rw [add_zero] at hlim
  apply (relaxed_lower g γ 1 ε w hw ht).trans
  conv_rhs => rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    (compress_energy hr γ 1 ε (v k) (hv k)).trans (heng k))

theorem compressed_jump (hl : RefreshLaw) (hr : 0 < R) (b : Profile) (γ : ℝ)
    (hf : Density (πN n) f) (he : ∀ᵐ x ∂πN n, g x = saturate R (f x)) :
    raw (.jump b) γ 1 g ≤ raw (.jump b) γ 1 f := by
  let _ := gas_probability n
  let _ := angle_probability
  rw [raw,raw]
  gcongr with i _ j hj
  have hp := hl n i j (Finset.mem_Ioi.mp hj).ne
  have hx := hp.quasiMeasurePreserving.ae (hf.nonneg.and he)
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hx,he,hf.nonneg] with x hx hex hfx
  apply lintegral_mono_ae
  filter_upwards [hx] with w hw
  have hi : 0 ≤ f (changePair i j x w) ∧
      g (changePair i j x w) = saturate R (f (changePair i j x w)) := hw
  rw [hex,hi.2]
  exact mul_le_mul_of_nonneg_left (saturate_diss hr hfx hi.1) bot_le

theorem clipped_production (hl : RefreshLaw) (hr : 0 < R) (m : Model) (γ : ℝ)
    (hf : Density (πN n) f) (he : ∀ᵐ x ∂πN n, g x = saturate R (f x))
    {c : ℝ} (hc : 0 < c) :
    production m γ (fun x => c * g x) ≤ ENNReal.ofReal c * production m γ f := by
  have h : raw m γ 1 g ≤ raw m γ 1 f := by
    cases m with
    | jump b => exact compressed_jump hl hr b γ hf he
    | landau =>
      rw [raw,raw]
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine iSup_mono fun ε => iSup_mono fun _ => compressed_form
        (u:=fun x => √(f x)) hr γ ε ?_
      filter_upwards [he,hf.nonneg] with x hx hx'
      rw [hx,compress_root hr hx']
      rfl
  rw [production,production,mul_left_comm (ENNReal.ofReal c)]
  exact mul_le_mul_of_nonneg_left ((raw_scale_le _ hc _ _ g).trans
    (mul_le_mul_of_nonneg_left h bot_le)) bot_le

end KacRelaxation.Soft
