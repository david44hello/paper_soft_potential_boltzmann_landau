-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {B : Set V} {w : V → ℝ} {C T ε : ℝ}

lemma constant_good (n : ℕ) : Good (fun _ : Gas n => (1:ℝ)) := by
  let _ := gas_probability n
  exact ⟨⟨measurable_const,ae_of_all _ fun _ => zero_le_one,by simp⟩,
    fun _ => ae_of_all _ fun _ => rfl⟩

lemma tag_weight (hb : smallSet n B) (hw : Continuous w) (h0 : ∀ v, 0 ≤ w v) :
    weighted (tilt n B) w ≤
      (shellMean n w + ((Count n+2)/2) * tagMoment n B w) / Count n := by
  have hp : Continuous (psi (n:=n) w) := by unfold psi; fun_prop
  let g := tagged (n:=n) B (rare n)
  let c := (Count n+2)/2
  have hi := pairing_integrable hp (positive_of_density (tag_good hb).1)
  have hj := pairing_integrable hp (positive_of_density (constant_good n).1)
  have he := pairing_integrable hp (eta_map (tilt_good hb).1.1 (tilt_good hb).2).1
  have hm : (∫ x, psi w x * eta (tilt n B x) ∂πN n) ≤
      ∫ x, psi w x * 1 + c * (psi w x * g x) ∂πN n := by
    apply integral_mono he (hj.add (hi.const_mul c))
    intro x
    have hx : 0 ≤ psi w x :=
      div_nonneg (Finset.sum_nonneg fun i _ => h0 _) (by unfold Count; positivity)
    dsimp only
    refine (mul_le_mul_of_nonneg_left (tilt_eta B x) hx).trans_eq ?_
    simp only [Pi.add_apply,c]
    ring
  rw [integral_add hj (hi.const_mul c), integral_const_mul] at hm
  change pairing (psi w) (eta ∘ tilt n B) ≤
    pairing (psi w) (fun _ => 1) + c * pairing (psi w) g at hm
  rw [pairing_average (constant_good n) hw,pairing_average (tag_good hb) hw] at hm
  simp only [avg,mul_one] at hm
  rw [pairing_weighted]
  exact div_le_div_of_nonneg_right hm (by unfold Count; positivity)

def Enveloped (C : ℝ) (w : V → ℝ) :=
  Measurable w ∧ ∀ v, 0 ≤ w v ∧ w v ≤ C * exp (‖v‖^2/4)

lemma test_integrable {F : Gas n → ℝ} (hf : Good F) (hw : Enveloped C w) :
    Integrable (fun x => w (x 0) * F x) (πN n) := by
  have he : Continuous (fun x : Gas n => C * exp (‖x 0‖^2/4)) := by fun_prop
  apply (pairing_integrable he (positive_of_density hf.1)).mono'
    ((hw.1.comp (measurable_pi_apply (0 : Idx n))).mul hf.1.meas).aestronglyMeasurable
  filter_upwards [hf.1.nonneg] with x hx
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw.2 _).1 hx)]
  exact mul_le_mul_of_nonneg_right (hw.2 _).2 hx

lemma unweighted_test (n : ℕ) (hw : Enveloped C w) :
    Integrable (fun x : Gas n => w (x 0)) (πN n) := by
  simpa only [mul_one] using test_integrable (constant_good n) hw

def TestBounds (n : ℕ) (B : Set V) (C ε : ℝ) :=
  ∀ w, Enveloped C w → shellMean n w ≤ mean gaussian w + ε/4 ∧
    tagMoment n B w ≤ mean gaussian w + ε/4

lemma tilt_test (hb : smallSet n B) (hw : Enveloped C w)
    (hs : TestBounds n B C ε) :
    avg (tilt n B) w ≤ mean gaussian w + ε/4 := by
  rw [tilt_mean hb (unweighted_test n hw) (test_integrable (tag_good hb) hw)]
  linarith [(hs w hw).1,(hs w hw).2]

lemma tilt_weighted_test (hb : smallSet n B) (hw : Enveloped C w)
    (hc : Continuous w) (hs : TestBounds n B C ε) (he : 0 < ε)
    (ht : mean gaussian w + ε/4 ≤ T) (hsz : 2*T/Count n ≤ ε/2) :
    weighted (tilt n B) w ≤ mean gaussian w/2 + ε := by
  have hN : 0 < Count n := by unfold Count; positivity
  obtain ⟨h1,h2⟩ := hs w hw
  refine (tag_weight hb hc (fun v => (hw.2 v).1)).trans ?_
  rw [div_le_iff₀ hN] at hsz ⊢
  nlinarith [mul_le_mul_of_nonneg_left h2 hN.le,mul_pos he hN]

end KacRelaxation.Soft
