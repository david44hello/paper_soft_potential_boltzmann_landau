-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def compress (R x : ℝ) := R*x / √(R^2 + x^2)
def saturate (R x : ℝ) := R^2 * x / (R^2 + x)

theorem compress_root {R x : ℝ} (hr : 0 < R) (hx : 0 ≤ x) :
    √(saturate R x) = compress R (√x) := by
  unfold saturate compress
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg R),
    Real.sqrt_sq hr.le, Real.sq_sqrt hx]

theorem compress_smooth {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (compress R) := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => R * x) := by
    fun_prop
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => R^2 + x^2) := by
    fun_prop
  have hp : ∀ x : ℝ, 0 < R^2 + x^2 := fun x => by positivity
  exact hn.div (hd.sqrt (fun x => (hp x).ne'))
    (fun x => (Real.sqrt_pos.mpr (hp x)).ne')

private lemma compress_hasDerivAt {R : ℝ} (hr : 0 < R) (x : ℝ) :
    HasDerivAt (compress R) ((R / √(R^2 + x^2))^3) x := by
  have hp : 0 < R^2 + x^2 := by positivity
  have hs : 0 < √(R^2 + x^2) := Real.sqrt_pos.mpr hp
  have hn : HasDerivAt (fun t : ℝ => R * t) R x := by
    simpa using (hasDerivAt_id' x).const_mul R
  have hd : HasDerivAt (fun t : ℝ => R^2 + t^2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (R^2)
  have halg (t : ℝ) (ht : 0 < t) (ht₂ : t^2 = R^2 + x^2) :
      (R / t)^3 = (R * t - R * x * (2 * x / (2 * t))) / t^2 := by
    field_simp
    <;> grind
  rw [halg _ hs (Real.sq_sqrt hp.le)]
  exact hn.div (hd.sqrt hp.ne') hs.ne'

private lemma compress_factor_le {R : ℝ} (hr : 0 < R) (x : ℝ) :
    |(R / √(R^2 + x^2))^3| ≤ 1 := by
  have hs : R ≤ √(R^2 + x^2) := by
    calc
      R = √(R^2) := (Real.sqrt_sq hr.le).symm
      _ ≤ √(R^2 + x^2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg x))
  have hb : R / √(R^2 + x^2) ≤ 1 :=
    (div_le_one (hr.trans_le hs)).mpr hs
  rw [abs_of_nonneg (by positivity)]
  simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hb 3

theorem compress_short {R : ℝ} (hr : 0 < R) (x y : ℝ) :
    |compress R x - compress R y| ≤ |x - y| := by
  have hd : Differentiable ℝ (compress R) :=
    fun t => (compress_hasDerivAt hr t).differentiableAt
  have aux (a b : ℝ) (hab : a < b) :
      |compress R b - compress R a| ≤ |b - a| := by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (compress R) hab
      hd.continuous.continuousOn hd.differentiableOn
    have he : deriv (compress R) c =
        (compress R b - compress R a) / (b - a) := by
      simpa only [slope_def_field] using hc
    rw [(compress_hasDerivAt hr c).deriv] at he
    have hm := (eq_div_iff (sub_pos.mpr hab).ne').mp he
    rw [← hm, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (compress_factor_le hr c)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm (compress R x) (compress R y), abs_sub_comm x y]
    exact aux x y h
  · subst y
    simp
  · exact aux y x h

private lemma changePair_differentiable {n : ℕ} (i j : Idx n) (x : Gas n) :
    Differentiable ℝ (changePair i j x) := by
  apply differentiable_pi.mpr
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [changePair, Function.update_self, post]
    fun_prop
  · by_cases hki : k = i
    · subst k
      simp only [changePair, Function.update_of_ne hkj, Function.update_self, post]
      fun_prop
    · simp only [changePair, Function.update_of_ne hkj, Function.update_of_ne hki]
      fun_prop

private lemma compress_fderiv_sq {R : ℝ} (hr : 0 < R)
    {f : V → ℝ} {a : V} (hf : DifferentiableAt ℝ f a) (v : V) :
    (fderiv ℝ (compress R ∘ f) a v)^2 ≤ (fderiv ℝ f a v)^2 := by
  have h := (compress_hasDerivAt hr (f a)).hasFDerivAt.comp a hf.hasFDerivAt
  rw [h.fderiv]
  change (fderiv ℝ f a v * (R / √(R^2 + (f a)^2))^3)^2 ≤ _
  rw [sq_le_sq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (compress_factor_le hr (f a))

private lemma compress_gradSq {n : ℕ} {R : ℝ} (hr : 0 < R)
    (u : Gas n → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Idx n) (x : Gas n) :
    gradSq (compress R ∘ u) i j x ≤ gradSq u i j x := by
  have hf : Differentiable ℝ (u ∘ changePair i j x) :=
    (hu.differentiable (by simp)).comp (changePair_differentiable i j x)
  let a := ‖x i - x j‖⁻¹ • (x i - x j)
  dsimp only [gradSq]
  refine Finset.sum_le_sum fun k _ => ?_
  exact compress_fderiv_sq hr (hf a) (tangent a (EuclideanSpace.single k 1))

private lemma gradSq_nonneg_aux {n : ℕ} (u : Gas n → ℝ)
    (i j : Idx n) (x : Gas n) :
    0 ≤ gradSq u i j x := by
  dsimp only [gradSq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem compress_energy {n : ℕ} {R : ℝ} (hr : 0 < R) (γ s ε : ℝ)
    (u : Gas n → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    angularForm γ s ε (compress R ∘ u) ≤ angularForm γ s ε u := by
  unfold angularForm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine lintegral_mono fun x => ?_
  by_cases hw : 0 ≤ ((s * ‖x i - x j‖)^2 + ε) ^ (γ/2)
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (compress_gradSq hr u hu i j x) hw)
  · have hz := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hw).le
      (gradSq_nonneg_aux (compress R ∘ u) i j x)
    rw [ENNReal.ofReal_of_nonpos hz]
    exact bot_le

private lemma diss_swap (x y : ℝ) : diss x y = diss y x := by
  by_cases h : x = y
  · subst y
    rfl
  have he : (x - y) * (log x - log y) = (y - x) * (log y - log x) := by
    ring
  unfold diss
  rw [if_neg h, if_neg (Ne.symm h)]
  by_cases hz : x = 0 ∨ y = 0
  · have hz' : y = 0 ∨ x = 0 := or_comm.mp hz
    rw [if_pos hz, if_pos hz']
  · have hz' : ¬ (y = 0 ∨ x = 0) := fun h' => hz (or_comm.mp h')
    rw [if_neg hz, if_neg hz', he]

private lemma saturate_diff {R x y : ℝ} (hr : 0 < R)
    (hx : 0 < x) (hy : 0 < y) :
    saturate R x - saturate R y =
      R^4 * (x - y) / ((R^2 + x) * (R^2 + y)) := by
  unfold saturate
  field_simp
  <;> ring

private lemma saturate_log {R x : ℝ} (hr : 0 < R) (hx : 0 < x) :
    log (saturate R x) = log (R^2) + log x - log (R^2 + x) := by
  unfold saturate
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hx.ne']

private lemma saturate_diss_ordered {R x y : ℝ} (hr : 0 < R)
    (hy : 0 ≤ y) (hyx : y < x) :
    diss (saturate R x) (saturate R y) ≤ diss x y := by
  rcases eq_or_lt_of_le hy with hzero | hypos
  · subst y
    simp [diss, hyx.ne']
  have hx : 0 < x := hypos.trans hyx
  have hsx : 0 < saturate R x := by
    unfold saturate
    positivity
  have hsy : 0 < saturate R y := by
    unfold saturate
    positivity
  have hdiff := saturate_diff hr hx hypos
  have hlt : saturate R y < saturate R x := by
    apply sub_pos.mp
    rw [hdiff]
    have hxy : 0 < x - y := sub_pos.mpr hyx
    positivity
  have hle : saturate R x - saturate R y ≤ x - y := by
    rw [hdiff, div_le_iff₀ (by positivity)]
    calc
      R^4 * (x - y) = (x - y) * (R^2 * R^2) := by ring
      _ ≤ (x - y) * ((R^2 + x) * (R^2 + y)) := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hyx.le)
        exact mul_le_mul (le_add_of_nonneg_right hx.le)
          (le_add_of_nonneg_right hypos.le) (sq_nonneg R) (by positivity)
  have hlog : log (saturate R x) - log (saturate R y) ≤ log x - log y := by
    have hl : log (R^2 + y) ≤ log (R^2 + x) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [saturate_log hr hx, saturate_log hr hypos]
    linarith
  have hlog_nonneg : 0 ≤ log (saturate R x) - log (saturate R y) :=
    sub_nonneg.mpr (Real.log_le_log hsy hlt.le)
  have hsne : ¬ (saturate R x = 0 ∨ saturate R y = 0) :=
    not_or.mpr ⟨hsx.ne', hsy.ne'⟩
  have hne : ¬ (x = 0 ∨ y = 0) := not_or.mpr ⟨hx.ne', hypos.ne'⟩
  unfold diss
  rw [if_neg hlt.ne', if_neg hsne, if_neg hyx.ne', if_neg hne]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul hle hlog hlog_nonneg (sub_nonneg.mpr hyx.le))

theorem saturate_diss {R x y : ℝ} (hr : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diss (saturate R x) (saturate R y) ≤ diss x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [diss_swap (saturate R x) (saturate R y), diss_swap x y]
    exact saturate_diss_ordered hr hx h
  · subst y
    simp [diss]
  · exact saturate_diss_ordered hr hy h

end KacRelaxation.Soft
