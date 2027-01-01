-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.SlicePoint
public import KacRelaxation.Soft.SliceLaw
public import KacRelaxation.Soft.Triangle
public import KacRelaxation.Soft.Quadratic
public import KacRelaxation.Soft.LocalMeas
public import KacRelaxation.Proofs.PeelPartner

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
variable {n : ℕ} {B γ : ℝ} {f : Gas n → ℝ}

theorem slice_uniform (ht : Peel.TripleLaw) (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) :
    MeasurePreserving (Function.uncurry (slice e)) ((πN n).prod (πN 1)) (πN n) := by
  refine slice_preserve e (slice_meas e) ?_
  intro g hg hi
  have hp := gas_permute e
  have h := (Peel.average_int ht hn (hg.comp hp.measurable)
    (hp.integrable_comp_of_integrable hi)).2
  exact h.trans (Peel.perm_int hg e)

theorem low_cost (ht : Peel.TripleLaw) (hn : 2 ≤ n)
    (w : Idx n → Idx n → Gas n → ℝ≥0∞) (hm : ∀ i j, Measurable (w i j)) :
    ∃ e, Measurable (draw hn e w) ∧ (∫⁻ v, draw hn e w v ∂πN n) ≤
      12 * (ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        threeSum (fun i j => ∫⁻ x, w i j x ∂πN n)) := by
  obtain ⟨i,j,k,hij,hjk,hs⟩ := cheap_triangle hn (fun i j => ∫⁻ x, w i j x ∂πN n)
  obtain ⟨e,hi,hj,hk⟩ := Peel.place hn hij.ne (hij.trans hjk).ne hjk.ne
  obtain ⟨hm',he⟩ := draw_total hn e (slice_uniform ht hn e) w hm
  refine ⟨e,hm',?_⟩
  have he₀ : index hn e 0 = i := e.symm_apply_eq.mpr (by rw [hi]; rfl)
  have he₁ : index hn e 1 = j := e.symm_apply_eq.mpr (by
    rw [hj]; apply Fin.ext; exact (Nat.mod_eq_of_lt (by omega : 1 < n+2)).symm)
  have he₂ : index hn e 2 = k := e.symm_apply_eq.mpr (by
    rw [hk]; apply Fin.ext; exact (Nat.mod_eq_of_lt (by omega : 2 < n+2)).symm)
  rw [he,he₀,he₁,he₂]
  exact hs

lemma raw_scale_le (m : Model) {c : ℝ} (hc : 0 < c) (γ s : ℝ) (f : Gas n → ℝ) :
    raw m γ s (fun y => c * f y) ≤ ENNReal.ofReal c * raw m γ s f := by
  cases m with
  | jump b => exact (jump_scale f hc b γ s).le
  | landau =>
    have he : (fun y => √(c * f y)) = (fun y => √c * √(f y)) :=
      funext fun y => Real.sqrt_mul hc.le _
    rw [raw,he,raw,mul_left_comm (ENNReal.ofReal c) 8]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    simp only [ENNReal.mul_iSup]
    refine iSup_mono fun ε => iSup_mono fun _ => ?_
    simpa only [Real.sq_sqrt hc.le] using
      closed_scale (fun y => √(f y)) (Real.sqrt_pos_of_pos hc) γ s ε

lemma part_le (m : Model) (γ : ℝ) (hf : Boxed f B) (v : Gas n) :
    partCost m γ f v ≤ ENNReal.ofReal ((loss γ v)⁻¹) *
      raw m 0 1 (f ∘ slice (Equiv.refl _) v) := by
  let _ := gas_probability 1
  let g := f ∘ slice (Equiv.refl _) v
  let a := ∫ y, g y ∂πN 1
  have ha : 0 ≤ a := integral_nonneg fun _ => (hf.bound _).1
  have hp := loss_pos γ v
  change ENNReal.ofReal (a / loss γ v) * raw m 0 1 (fun y => a⁻¹ * g y) ≤ _
  rcases ha.eq_or_lt with hz | ha
  · simp [← hz]
  refine (mul_le_mul_of_nonneg_left (raw_scale_le m (inv_pos.mpr ha) 0 1 g) bot_le).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),show a / loss γ v * a⁻¹ =
    (loss γ v)⁻¹ by field_simp]

lemma loss_cancel (γ : ℝ) (v : Gas n) (d : ℝ≥0∞) :
    ENNReal.ofReal ((loss γ v)⁻¹) * (ENNReal.ofReal (loss γ v) * d) = d := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (loss_pos γ v).le),
    inv_mul_cancel₀ (loss_pos γ v).ne', ENNReal.ofReal_one,one_mul]

theorem jump_slices (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hg : γ ≤ 0)
    (b : Profile) (hb : Measurable b) (hf : Boxed f B) (hs : Peel.invariant f) :
    SliceBound (.jump b) γ f (production (.jump b) γ f) := by
  obtain ⟨e,_,he⟩ := low_cost ht hn (jumpLocal b γ f) (jump_meas b hb γ f hf.meas)
  let W := draw hn e (jumpLocal b γ f)
  have h1 : (∫⁻ v, partCost (.jump b) γ f v ∂πN n) ≤ ∫⁻ v, W v / 2 ∂πN n := by
    apply lintegral_mono
    intro v
    have heq : f ∘ slice (Equiv.refl _) v = f ∘ slice e v :=
      funext fun y => (hs e (Peel.redraw v y)).symm
    apply (part_le _ _ hf v).trans
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (slice_jump hn e v hg b f) bot_le).trans_eq
      (loss_cancel γ v (W v / 2))
  simp only [div_eq_mul_inv,lintegral_mul_const' _ _ (by simp : (2:ℝ≥0∞)⁻¹ ≠ ∞)] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right he bot_le).trans_eq ?_)
  simp only [production,raw,threeSum,jumpPair,jumpLocal,one_mul,div_eq_mul_inv,mul_assoc]

end KacRelaxation.Soft
