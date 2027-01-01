-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelLaw
public import KacRelaxation.Proofs.PeelChain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

lemma ref_support (k : ℕ) {a : Data A} (ha : a ∉ cube (√(3 * Count n))) : reference k a = 0 := by
  apply ite_eq_right
  intro he
  apply ha
  intro i
  have hh : ‖a i‖ ^ 2 ≤ observed a :=
    Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.le_sqrt (norm_nonneg _) (by unfold Count; positivity)]
  exact hh.trans ((observed_le k a).trans he.le)

theorem Polar.absolute (h : Polar r ν) : ν ≪ volume := by
  rw [h.law]
  exact withDensity_absolutelyContinuous _ _

theorem Polar.density (h : Polar r ν) {u : Data A → ℝ} (hi : Integrable u ν) :
    Integrable (fun a => reference k a * u a) volume ∧
    (∫ a, reference k a * u a) = ∫ a, u a ∂ν := by
  have hm := (ref_meas k A).ennreal_ofReal
  have ht : ∀ᵐ a : Data A ∂volume, ENNReal.ofReal (reference k a) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [h.law] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (reference_nonneg k _), smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem Polar.project (h : Polar r ν) (hf : Boxed f B) (hd : Density (πN n) f) (L : ℝ) :
    let u := fun a => reference k a * avg r (piece L A f) a
    (∃ C, Boxed u C) ∧ Integrable u volume ∧ (∫ a, u a) ≤ 1 ∧
    ∀ a ∉ cube (√(3 * Count n)), u a = 0 := by
  let _ := gas_probability k
  let _ := gas_probability n
  have hb := piece_box hf L A
  obtain ⟨hi,he⟩ := h.formula _ hb.meas hb.integrable
  obtain ⟨hint,heq⟩ := h.density hi
  have hs : (∫ a, reference k a * avg r (piece L A f) a) ≤ 1 := by
    rw [heq, ← he, ← hd.mass]
    apply integral_mono hb.integrable hf.integrable
    intro x
    by_cases hx : x ∈ selected L A
    · rw [piece, Set.indicator_of_mem hx]
    · rw [piece, Set.indicator_of_notMem hx]
      exact (hf.bound x).1
  refine ⟨⟨exp (base (Count n) (Count k) (3 * A.card)) * B,
    (ref_meas k A).mul (r.avg_meas hb.meas), fun a => ?_⟩, hint, hs, fun a ha => ?_⟩
  · have hy : avg r (piece L A f) a ∈ Icc 0 B := (hb.precomp (r.fill_meas a)).mean
    exact ⟨mul_nonneg (reference_nonneg k a) hy.1,
      mul_le_mul (ref_upper r a) hy.2 hy.1 (exp_pos _).le⟩
  · simp only [ref_support k ha, zero_mul]

end KacRelaxation.Peel
