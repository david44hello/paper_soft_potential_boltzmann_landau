-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Polarize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f : Gas n → ℝ} {F : ℕ → Gas n → ℝ}

lemma sum_lower {ι : Type*} (s : Finset ι) {a : ι → ℝ≥0∞} {b : ℕ → ι → ℝ≥0∞}
    (h : ∀ i ∈ s, a i ≤ liminf (fun k => b k i) atTop) :
    ∑ i ∈ s, a i ≤ liminf (fun k => ∑ i ∈ s, b k i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))).trans
      (ENNReal.le_liminf_add (fun k => b k i) (fun k => ∑ j ∈ s, b k j))

lemma lower_jump (l : RefreshLaw) (γ : ℝ) {b : Profile} (hb : Measurable b)
    (hf : Positive f) (hF : ∀ k, Positive (F k))
    (ha : ∀ᵐ x ∂πN n, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    production (.jump b) γ f ≤ liminf
      (fun k => production (.jump b) γ (liftFloor (stepSize k) (F k))) atTop := by
  let _ := gas_probability n
  let _ := angle_probability
  have he : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [production,raw,div_eq_mul_inv _ (2:ℝ≥0∞),mul_comm _ (2:ℝ≥0∞)⁻¹]
  have hle {c z : ℝ≥0∞} {v : ℕ → ℝ≥0∞} (hu : z ≤ liminf v atTop) :
      c * z ≤ liminf (fun k => c * v k) atTop :=
    (mul_le_mul_of_nonneg_left hu bot_le).trans (mul_liminf_le _ _ _ fun _ => le_rfl)
  apply hle
  apply hle
  refine sum_lower _ (fun i _ => sum_lower _ fun j hj => ?_)
  have hij := (Finset.mem_Ioi.mp hj).ne
  have hmf (k : ℕ) : Measurable (liftFloor (stepSize k) (F k)) :=
    (hF k).1.add measurable_const
  simp only [jump_joint l hij γ hb hf.1,fun k => jump_joint l hij γ hb (hmf k)]
  refine le_trans ?_ (lintegral_liminf_le (fun k => diss_joint l hij γ hb (hmf k)))
  apply lintegral_mono_ae
  have hp := (l n i j hij).quasiMeasurePreserving.ae ha
  filter_upwards [hp,Measure.quasiMeasurePreserving_fst.ae ha, both_nonneg l hij hf.2.1,
    ae_all_iff.mpr (fun k => both_nonneg l hij (hF k).2.1)] with p h1 h2 hx hz
  have hh := moving_diss hx.1 hx.2 h2 h1 (fun k => (hz k).1) (fun k => (hz k).2)
    he (fun k => (step_range k).1)
  unfold joint liftFloor
  apply hle
  simpa only [fun k => diss_shift (step_range k).1 (hz k).1 (hz k).2] using hh

end KacRelaxation.Soft
