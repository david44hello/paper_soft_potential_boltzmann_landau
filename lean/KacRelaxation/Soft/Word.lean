-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Focus
public import KacRelaxation.Soft.Advance
public import KacRelaxation.Proofs.AxisAngle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Shell

lemma has_word (l : ℕ) (I : Cut 1) : (words l I).Nonempty := by
  induction l generalizing I with
  | zero => exact ⟨[], by simp [words]⟩
  | succ l ih =>
    let _ := gas_probability 1
    obtain ⟨x,hx⟩ := (gas_shell 1).exists
    obtain ⟨e,he,_⟩ := fast_edge x hx I
    obtain ⟨w,hw⟩ := ih (grow I e)
    refine ⟨e::w, ?_⟩
    rw [words]
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩

lemma arrival_bounded (S : Set X) (w : List Edge) : ∀ x, arrival S w x ≤ 1 := by
  induction w with
  | nil =>
    intro x
    by_cases hx : x ∈ S <;> simp [arrival, hx]
  | cons e w ih =>
    intro x
    let _ := angle_probability
    have hu : IsProbabilityMeasure (resampling e x) :=
      (Measure.isProbabilityMeasure_map_iff (change_meas _ _ x).aemeasurable).mpr angle_probability
    rw [arrival]
    exact (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ih).trans (by simp)

lemma word_mass (G : X → ℝ) (hf : Density μ G) (s : ℝ) :
    μ.real ({x | exp s < G x} ∩ shellSet 1) ≤ exp (-s) := by
  let _ := gas_probability 1
  let S := {x | exp s < G x} ∩ shellSet 1
  have hc : MeasurableSet S := (measurableSet_lt measurable_const hf.meas).inter
    (compact_shell 1).measurableSet
  have h : ∫ x, S.indicator (fun _ => exp s) x ∂μ ≤ ∫ x, G x ∂μ := by
    apply integral_mono_ae ((integrable_const _).indicator hc) (density_integrable hf)
    filter_upwards [hf.nonneg] with x hx
    by_cases hh : x ∈ S
    · rw [Set.indicator_of_mem hh]; exact hh.1.le
    · rwa [Set.indicator_of_notMem hh]
  rw [integral_indicator hc,setIntegral_const,smul_eq_mul,hf.mass] at h
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (exp_pos _)).mpr h

lemma word_weight {u : X → ℝ} (hu : Integrable (fun x => u x ^ 2) μ)
    {g : X → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x ∈ shellSet 1, g x ≤ ENNReal.ofReal a) :
    W u g ≤ ENNReal.ofReal (a * ∫ x, u x ^ 2 ∂μ) := by
  rw [ENNReal.ofReal_mul ha, ofReal_integral_eq_lintegral_ofReal hu
    (ae_of_all _ fun x => sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [gas_shell 1] with x hx
  rw [mul_comm]
  exact mul_le_mul_left (hg x hx) _

lemma arrival_start (G : X → ℝ) (hf : Density μ G) (s z : ℝ) :
    W (root G z) (arrival ({x | exp s < G x} ∩ shellSet 1) []) = Tail G z s := by
  have hS : MeasurableSet {x | exp s < G x} := measurableSet_lt measurable_const hf.meas
  unfold Tail W
  rw [← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [gas_shell 1] with x hx
  have h : x ∈ shellSet 1 := hx
  by_cases hx' : exp s < G x <;> simp [arrival, Set.indicator, hx', h]

lemma words_length {l : ℕ} {w : List Edge} {I : Cut 1} (hw : w ∈ words l I) :
    w.length = l := by
  induction l generalizing I w with
  | zero =>
    simp [words] at hw
    simp [hw]
  | succ l ih =>
    rw [words] at hw
    obtain ⟨e,_,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    simp [ih hv]

theorem tail_from_word (hw : WordEstimate 1) {A ν : ℝ} (hA : 0 < A) (hν : 0 < ν) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ G, Density μ G → ∀ z D : ℝ, 0 ≤ D →
      Integrable (fun x => root G z x ^ 2) μ → Step (root G z) ν A D →
      ∀ s : ℝ, 0 ≤ s →
        Tail G z s ≤ ENNReal.ofReal (C * (D + ∫ x, root G z x ^ 2 ∂μ) * exp (-b*s)) := by
  obtain ⟨l,K,d,hl,hK,hd,_,hspread⟩ := hw
  obtain ⟨w,hw⟩ := has_word l (seed 1)
  have hlen := words_length hw
  obtain ⟨C,b,hC,hb,hbound⟩ := word_decay hA (pow_pos hK l) hν
    (show 0 < d*(l:ℝ) by positivity) l
  refine ⟨C,b,hC,hb,?_⟩
  intro G hf z D hD hu hstep s hs
  let S := {x | exp s < G x} ∩ shellSet 1
  have hS : MeasurableSet S := (measurableSet_lt measurable_const hf.meas).inter
    (compact_shell 1).measurableSet
  let M := ∫ x, root G z x ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  let y := fun i => (W (root G z) (arrival S (w.reverse.take i).reverse)).toReal
  have hterminal : y l ≤ K^l * M * exp (-(d * (l : ℝ)) * s) := by
    have he : (K * (exp (-s))^d)^l = K^l * exp (-(d * (l:ℝ))*s) := by
      rw [mul_pow, ← Real.exp_mul, ← Real.exp_natCast_mul]
      congr 2
      ring
    have hupp : ∀ x ∈ shellSet 1, arrival S w x ≤
        ENNReal.ofReal (K^l * exp (-(d * (l:ℝ))*s)) := by
      intro x hx
      rw [← he]
      apply (hspread S hS inter_subset_right x hx w hw).trans
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow measureReal_nonneg (word_mass G hf s) hd.le) hK.le) _
    have hh := word_weight hu (by positivity) hupp
    dsimp only [y]
    rw [List.take_of_length_le (by simp [hlen]), List.reverse_reverse, mul_right_comm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh
  have hresult := hbound s D M hs hD hM y hterminal
  have hsuf : ∀ i, i < l → ∀ t : ℝ, 0 < t → t ≤ 1 →
      y i ≤ A * t^ν * D + A * t^(-2:ℝ) * y (i+1) := by
    intro i hi t ht ht'
    have hlt : i < w.reverse.length := by simpa [hlen] using hi
    dsimp only [y]
    rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton]
    exact hstep w.reverse[i] (arrival S (w.reverse.take i).reverse)
      ⟨arrival_meas hS _,arrival_bounded _ _⟩ t ht ht'
  have hfin := word_weight hu (show 0 ≤ (1 : ℝ) by norm_num)
    (g := arrival S []) (by intro x _; simpa using arrival_bounded S [] x)
  rw [← arrival_start G hf s z, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [y,M,List.take_zero,List.reverse_nil] using hresult hsuf)

end KacRelaxation.Soft
