-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagInitial
public import KacRelaxation.Soft.ThinSet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {C ε : ℝ}

def NormalLimit (p : ℕ → V → ℝ) :=
  (∀ v, Tendsto (fun n => p n v) atTop (𝓝 (gaussian v))) ∧
    ∀ᶠ n in atTop, ∀ v, 0 ≤ p n v ∧ p n v ≤ normalCap * exp (-‖v‖^2/3)

lemma normalCap_pos : 0 < normalCap := by unfold normalCap normalConstant; positivity

lemma project_meas (a s c : ℝ) (m : V) : Measurable (project a s c m) := by
  unfold project ballPower
  fun_prop

lemma shape_limit : Tendsto shape atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [size_limit.eventually (eventually_ge_atTop ((2*b+8)/3))] with n hn
  change (2*b+8)/3 ≤ Count n at hn
  unfold shape
  linarith

lemma scale_limit : Tendsto scaleFactor atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n => Count n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [size_limit.eventually (eventually_ge_atTop (b+1))] with n hn
    exact le_sub_iff_add_le.mpr hn
  have h' := (tendsto_const_nhds (x:=(1:ℝ)/2)).sub
    ((tendsto_const_nhds (x:=(5:ℝ)/6)).div_atTop h)
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < Count n - 1 at hn
  dsimp only [scaleFactor,shape]
  field_simp
  ring

theorem uncond_limit {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 normalConstant)) :
    NormalLimit (spherMarginal c) :=
  project_limit shape_limit scale_limit hc tendsto_const_nhds

theorem cond_limit {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 normalConstant))
    (w : ℕ → V) {R : ℝ} (hw : ∀ᶠ n in atTop, ‖w n‖ ≤ R) :
    NormalLimit (fun n => spherConditional c n (w n)) := by
  obtain ⟨hm,ht⟩ := shift_limit w hw
  have htop : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn using by omega
  have hs := (scale_limit.comp htop).div ht one_ne_zero
  rw [div_one] at hs
  have ht' := ht.rpow_const (p:=3/2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at ht'
  have hd := (hc.comp htop).div ht' one_ne_zero
  rw [div_one] at hd
  exact project_limit (shape_limit.comp htop) hs hd hm

def TestControl (C ε : ℝ) (p : V → ℝ) :=
  (∀ v, 0 ≤ p v ∧ p v ≤ normalCap * exp (-‖v‖^2/3)) ∧
    ∀ w, Enveloped C w → mean p w ≤ mean gaussian w + ε

theorem regular_limit (h : GaussianIntegrals) {p : ℕ → V → ℝ}
    (hm : ∀ n, Measurable (p n)) (hp : NormalLimit p)
    (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, TestControl C ε (p n) := by
  obtain ⟨hi,hd⟩ := discrepancy_limit normalCap_pos (h.finite 12 (by norm_num))
    (Eventually.of_forall hm) hp.2 hp.1
  have hl := hd.const_mul C
  rw [mul_zero] at hl
  filter_upwards [hi,hp.2,hl.eventually (ge_mem_nhds he)] with n hn hb hn'
  refine ⟨hb, fun w hw => ?_⟩
  have hh := thermal_error (hm n) (show Measurable gaussian by unfold gaussian; fun_prop)
    hw.1 (fun v => (hw.2 v).1) hc (fun v => (hw.2 v).2) (thermal_finite h) hn
  exact hh.2.2.trans (add_le_add le_rfl hn')

theorem regular_uniform (h : GaussianIntegrals) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 normalConstant)) {R : ℝ} (hR : 0 ≤ R)
    (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : V, ‖w‖ ≤ R → TestControl C ε (spherConditional c n w) := by
  classical
  let P := fun (n : ℕ) (w : V) => ‖w‖ ≤ R ∧ ¬ TestControl C ε (spherConditional c n w)
  let w := fun n => if ha : ∃ z, P n z then ha.choose else 0
  have hw (n) : ‖w n‖ ≤ R := by
    unfold w
    split
    · rename_i hn
      exact hn.choose_spec.1
    simpa using hR
  have hh := regular_limit h (p:=fun n => spherConditional c n (w n)) (fun _ => project_meas ..)
    (cond_limit hc w (Eventually.of_forall hw)) hC he
  filter_upwards [hh] with n hn
  intro v hv
  by_contra hh'
  have hx : ∃ z, P n z := ⟨v,hv,hh'⟩
  exact hx.choose_spec.2 (by simpa only [w,dite_eq_left hx] using hn)

lemma projection_integral (h : GaussianIntegrals) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 normalConstant)) (A : Set V) :
    Tendsto (fun n => ∫ v in A, spherMarginal c n v) atTop (𝓝 (∫ v in A, gaussian v)) := by
  have hl := uncond_limit hc
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => normalCap * exp (-‖v‖^2/3))
    (Eventually.of_forall fun n => (show Measurable (spherMarginal c n) from project_meas ..).aestronglyMeasurable)
    ?_ (((h.finite 3 (by norm_num)).const_mul normalCap).restrict) (ae_of_all _ hl.1)
  filter_upwards [hl.2] with n hn
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (hn v).1]
  exact (hn v).2

lemma normalizer_limit (h : GaussianIntegrals) {c : ℕ → ℝ}
    (hc : ∀ᶠ n in atTop, (∫ v, spherMarginal c n v) = 1) :
    Tendsto c atTop (𝓝 normalConstant) := by
  have h0 := projection_integral h (tendsto_const_nhds (x:=normalConstant)) Set.univ
  simp only [setIntegral_univ,h.mass] at h0
  have hh := (tendsto_const_nhds (x:=normalConstant)).div h0 one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hc,h0.eventually (Ioi_mem_nhds zero_lt_one)] with n hn hu
  apply (div_eq_iff (ne_of_gt hu)).mpr
  simp only [spherMarginal,project,integral_const_mul] at hn ⊢
  rw [mul_left_comm (c n),hn,mul_one]

end KacRelaxation.Soft
