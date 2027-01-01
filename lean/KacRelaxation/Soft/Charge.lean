-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SlicePoint
public import KacRelaxation.Soft.Signed

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
open Peel (average gap)
variable {n : ℕ} {M L γ a b c : ℝ} {f : Gas n → ℝ} {m : Model} {d : Data}

lemma loss_one (γ : ℝ) (v : Gas n) : 1 ≤ loss γ v :=
  Real.one_le_rpow (by linarith [Triples.triple_nonneg v]) (by positivity)

lemma loss_log (γ : ℝ) (v : Gas n) : log (loss γ v) ≤ |γ| * tripleSq v := by
  have he := Triples.triple_nonneg v
  have ht : tripleEnergy v ≤ tripleSq v := by
    rw [Peel.raw3]
    exact le_add_of_nonneg_right (by positivity)
  rw [loss,Real.log_rpow (by positivity)]
  have hx := Real.log_le_sub_one_of_pos (show 0 < 2 * tripleEnergy v + 1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg γ),
    mul_le_mul_of_nonneg_left ht (abs_nonneg γ)]

lemma logarithmic_loss {z t : ℝ} (hz : 0 ≤ z) (ht : 1 ≤ t) :
    log (1 + z) ≤ log t + z / t := by
  have hp : 0 < t := by linarith
  rw [← sub_le_iff_le_add',← Real.log_div (by positivity) hp.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith

/-- Use the same Maxwell production in both estimates, divided by the
energy loss. The normalizing mass is restored before integration. -/
theorem local_charge (hf : Boxed f M) (hm : Matches d m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : Three d a b c) (v : Gas n) (hd : partCost m γ f v ≠ ∞) :
    gap f v ≤ c * loss γ v * (partCost m γ f v).toReal ∧
    gap f v ≤ a * (partCost m γ f v).toReal +
      (|γ| * a * tripleSq v + b) * average f v := by
  let _ := gas_probability 1
  let g := fun y => f (Peel.redraw v y)
  have hg : Boxed g M := Peel.orbit_box hf v
  let t := average f v
  have ht : 0 ≤ t := hg.mean.1
  rcases ht.eq_or_lt with hz|ht
  · have hzero : gap f v = 0 := Peel.raw_zero hg hz.symm
    change 0 = average f v at hz
    rw [hzero,← hz,mul_zero,add_zero]
    have := loss_pos γ v
    constructor <;> positivity
  let G := fun y => t⁻¹ * g y
  have hdens : Density (πN 1) G := by
    refine ⟨measurable_const.mul hg.meas, ae_of_all _ (fun y =>
      mul_nonneg (inv_nonneg.mpr ht.le) (hg.bound y).1), ?_⟩
    unfold G
    rw [integral_const_mul]
    exact inv_mul_cancel₀ ht.ne'
  have hgap : gap f v = t * H (πN 1) G := by
    have hzero : H (πN 1) G = rawEntropy (πN 1) G := by
      rw [rawEntropy,hdens.mass,Real.log_one,mul_zero,sub_zero]
    rw [hzero,show G = (fun y => g y / t) by ext; simp [G,div_eq_mul_inv,mul_comm],
      Peel.raw_div hg ht.ne',mul_div_cancel₀ _ ht.ne']
    rfl
  have hp := loss_pos γ v
  change ENNReal.ofReal (t / loss γ v) * raw m 0 1 G ≠ ∞ at hd
  have hD : raw m 0 1 G ≠ ∞ := by
    intro htop
    exact hd (by rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'])
  obtain ⟨_,hl,hu⟩ := h3 m hm G hdens hD
  have he : (partCost m γ f v).toReal = t / loss γ v * (raw m 0 1 G).toReal := by
    change (ENNReal.ofReal (t / loss γ v) * raw m 0 1 G).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg ht.le hp.le)]
  rw [hgap,he]
  constructor
  · apply (mul_le_mul_of_nonneg_left hu ht.le).trans_eq
    field_simp
  · have hr := (logarithmic_loss (z:=(raw m 0 1 G).toReal) ENNReal.toReal_nonneg
      (loss_one γ v)).trans (add_le_add (loss_log γ v) le_rfl)
    have hx := hl.trans (add_le_add (mul_le_mul_of_nonneg_left hr ha.le) le_rfl)
    apply (mul_le_mul_of_nonneg_left hx ht.le).trans_eq
    change _ = _ + _ * t
    ring

lemma cutoff_loss (hL : 1 ≤ L) {v : Gas n} (hv : tripleSq v ≤ 3*L) :
    loss γ v ≤ (7*L)^(|γ|/2) := by
  have he := Triples.triple_nonneg v
  unfold loss
  exact rpow_le_rpow (by positivity)
    (by linarith [Peel.raw3 v, sq_nonneg ‖tripleMean v‖]) (by positivity)

end KacRelaxation.Soft
