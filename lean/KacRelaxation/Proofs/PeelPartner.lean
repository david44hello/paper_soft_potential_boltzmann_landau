-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelVelocity

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {p : Family n} {i j k : Idx n} {e : Equiv.Perm (Idx n)}

lemma place (hn : 2 ≤ n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm (Idx n), e i = 0 ∧ e j = 1 ∧ e k = 2 := by
  obtain ⟨h01,h02,h12⟩ := distinct hn
  let a := Equiv.swap i (0:Idx n)
  let b := a.trans (Equiv.swap (a j) 1)
  have ha : a i = 0 := Equiv.swap_apply_left ..
  have hb : b i = 0 := by
    rw [show b i = _ from Equiv.trans_apply ..,
      Equiv.swap_apply_of_ne_of_ne (a.injective.ne hij) (ha ▸ h01)]
    exact ha
  have hj : b j = 1 := Equiv.swap_apply_left ..
  refine ⟨b.trans (Equiv.swap (b k) 2),?_,?_,Equiv.swap_apply_left ..⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (b.injective.ne hik)
      (by rw [hb]; exact h02), hb]
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (b.injective.ne hjk)
    (by rw [hj]; exact h12), hj]

def retained (L : ℝ) (e : Equiv.Perm (Idx n)) (i : Idx n) (v : Gas n) :=
  insert i ((away L v).map e.symm.toEmbedding)

lemma fixed_at (hi : e i = 0) (hj : e j = 1) (hk : e k = 2) (hL : 48 ≤ L)
    (v : Gas n) (y : Gas 1)
    (ha : i ∈ fast L (redraw v y ∘ e))
    (hb : j ∈ partners L (redraw v y ∘ e))
    (hc : k ∈ (partners L (redraw v y ∘ e)).erase j) :
    fast L (redraw v y ∘ e) = retained L e i v := by
  have h₁ := mem_partners.mp hb
  have h₂ := mem_partners.mp (Finset.mem_erase.mp hc).2
  simp only [Function.comp_apply,hj,hk] at h₁ h₂
  ext r
  simp only [retained,Finset.mem_insert,Finset.mem_map_equiv,Equiv.symm_symm]
  by_cases hr : r = i
  · exact iff_of_true (hr ▸ ha) (Or.inl hr)
  have h0 : e r ≠ 0 := hi ▸ e.injective.ne hr
  rw [or_iff_right hr]
  by_cases hr₁ : e r = 1
  · simp [away,hr₁]
    linarith
  by_cases hr₂ : e r = 2
  · simp [away,hr₂]
    linarith
  simp [away,redraw,h0,hr₁,hr₂]

lemma partner_value (hp : ∀ A, Factor A (p A)) (hi : e i = 0) (L : ℝ)
    (v : Gas n) (y : Gas 1) :
    p (retained L e i v) i (redraw v y ∘ e) =
      p (retained L e i v) i (Function.update (v ∘ e) i (redraw v y 0)) := by
  apply (hp _).localize
  intro r hr
  by_cases he : r = i
  · simp [he,hi]
  have hx : e r ∈ away L v := by
    simpa [retained,he] using hr
  simp only [away,Finset.mem_erase] at hx
  simp [Function.update_of_ne he,redraw,hx.1,hx.2.1,hx.2.2.1]

lemma exp_offer (hp : ∀ A, Factor A (p A)) (hi : e i = 0) (hj : e j = 1) (hk : e k = 2)
    (hL : 48 ≤ L) (v : Gas n) (y : Gas 1) :
    exp (offer L p i j k (redraw v y ∘ e)) ≤ 1 +
      p (retained L e i v) i (Function.update (v ∘ e) i (redraw v y 0)) := by
  have h := (hp (retained L e i v)).nonneg i (Function.update (v ∘ e) i (redraw v y 0))
  unfold offer
  split
  next hx =>
    rw [score,fixed_at hi hj hk hL v y hx.1 hx.2.1 hx.2.2,
      partner_value hp hi,exp_log (zero_lt_one.trans_le (le_max_left ..))]
    exact max_le (le_add_of_nonneg_right h) (le_add_of_nonneg_left zero_le_one)
  rw [exp_zero]
  exact le_add_of_nonneg_right h

lemma low_offer (hn : 2 ≤ n) (hi : e i = 0) (hj : e j = 1) (hL : 48 ≤ L)
    (h : ¬(L < tripleSq v ∧ 3 ≤ tripleEnergy v)) (p : Family n) (k : Idx n) :
    ∀ᵐ y ∂πN 1, offer L p i j k (redraw v y ∘ e) = 0 := by
  filter_upwards [redraw_energy hn v] with y hy
  unfold offer
  refine ite_eq_right fun hx => h ?_
  have h₀ := mem_fast.mp hx.1
  have h₁ := mem_partners.mp hx.2.1
  simp only [Function.comp_apply,hi,hj] at h₀ h₁
  rw [← hy.1,← hy.2]
  exact separated hL h₀ h₁

end KacRelaxation.Peel
