-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KacRelaxation.Proofs.PeelMarginal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {p : Family n} {i j k : Idx n} {e : Equiv.Perm (Idx n)}

/-- Retain the full conditional entropy only on triples above L. -/
def fastCharge (L : ℝ) (f : Gas n → ℝ) (v : Gas n) :=
  if L < tripleSq v then gap f v + average f v else 0

lemma fast_pos (L : ℝ) (hf : Boxed f B) (v : Gas n) : 0 ≤ fastCharge L f v := by
  unfold fastCharge
  exact ite_nonneg (add_nonneg (gap_nonneg hf v)
    (integral_nonneg fun y => (hf.bound _).1)) le_rfl

lemma fast_int (ht : TripleLaw) (hn : 2 ≤ n) (hf : Boxed f B) (L : ℝ) :
    Integrable (fastCharge L f) (πN n) := by
  let _ := gas_probability n
  have hg : Integrable (gap f) (πN n) := by
    simpa [weight] using weighted_gap_int ht hn (le_refl (0:ℝ)) hf
  have ha := (average_int ht hn hf.meas hf.integrable).1
  exact ((hg.add ha).indicator (large_meas n L)).congr (ae_of_all _ fun v => by
    by_cases h : L < tripleSq v <;> simp [fastCharge,large,Set.indicator,h])

theorem fast_orbit (hl : VelocityLaw) (hn : 2 ≤ n) (hp : ∀ A, Factor A (p A))
    (hi : e i = 0) (hj : e j = 1) (hk : e k = 2)
    (hf : Boxed f B) (hL : 48 ≤ L) (v : Gas n) :
    average (fun x => offer L p i j k (x ∘ e) * f x) v ≤ fastCharge L f v := by
  let _ := gas_probability 1
  by_cases h : L < tripleSq v ∧ 3 ≤ tripleEnergy v
  case neg =>
    refine le_trans (le_of_eq ?_) (fast_pos L hf v)
    apply integral_eq_zero_of_ae
    filter_upwards [low_offer hn hi hj hL h p k] with y hy
    rw [hy,zero_mul,Pi.zero_apply]
  let A := retained L e i v
  let g := fun t : V => p A i (Function.update (v ∘ e) i t)
  have hgm : Measurable g := (hp A).meas i |>.comp (by
    apply Measurable.of_eval
    intro r
    by_cases hr : r = i
    · subst r
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hr]
      exact measurable_const)
  obtain ⟨M,hM⟩ := (hp A).bounded
  have hg : Boxed g M := ⟨hgm,fun t => ⟨(hp A).nonneg _ _,hM _ _⟩⟩
  have hu := (hp A).unit i (Finset.mem_insert_self ..) (v ∘ e)
  let z := fun y => g (redraw v y 0)
  have hz : Boxed z M := hg.precomp ((measurable_pi_apply 0).comp (redraw_fixed v))
  obtain ⟨_,hs⟩ := offer_box hp L i j k
  have ho := orbit_box (hs.precomp (gas_permute e).measurable) v
  have ht := Sphere.test_bound (μ:=πN 1) (orbit_box hf v) ho hz
    (exp_offer hp hi hj hk hL v) (velocity_mean hl h.2 hg hu.1 hu.2)
  refine ht.trans ?_
  change gap f v + average f v ≤ _
  exact le_of_eq (ite_eq_left h.1).symm

theorem fast_each (hl : VelocityLaw) (ht : TripleLaw)
    (hn : 2 ≤ n) (hp : ∀ A, Factor A (p A)) (hf : Boxed f B)
    (hs : Symmetric (πN n) f)
    (hL : 48 ≤ L) (i j k : Idx n) :
    (∫ v, offer L p i j k v * f v ∂πN n) ≤ (∫ v, fastCharge L f v ∂πN n) := by
  let _ := gas_probability n
  by_cases h : ∃ v : Gas n, i ∈ fast L v ∧ j ∈ partners L v ∧ k ∈ (partners L v).erase j
  case neg =>
    have hz (v : Gas n) : offer L p i j k v = 0 := ite_eq_right fun he => h ⟨v,he⟩
    simp only [hz,zero_mul,integral_zero]
    exact integral_nonneg (fast_pos L hf)
  obtain ⟨x,hx,hj,hk⟩ := h
  obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
  have hi (r : Idx n) (hr : r ∈ partners L x) : i ≠ r := by
    rintro rfl
    linarith only [mem_fast.mp hx,mem_partners.mp hr,hL]
  obtain ⟨e,he₀,he₁,he₂⟩ := place hn (hi j hj) (hi k hk) hkj.symm
  obtain ⟨_,ho⟩ := offer_box hp L i j k
  have hb := (ho.precomp (gas_permute e).measurable).product hf
  obtain ⟨ha,he⟩ := average_int ht hn hb.meas hb.integrable
  have hc := fast_int ht hn hf L
  rw [← perm_int (ho.product hf).meas e]
  refine le_trans (le_of_eq ?_) (integral_mono ha hc
    (fast_orbit hl hn hp he₀ he₁ he₂ hf hL))
  rw [he]
  exact integral_congr_ae ((hs e).mono fun v hv => congrArg (offer L p i j k (v ∘ e) * ·) hv)

theorem fast_sum_bound (hl : VelocityLaw) (ht : TripleLaw)
    (hn : 2 ≤ n) (hp : ∀ A, Factor A (p A)) (hf : Boxed f B)
    (hs : Symmetric (πN n) f)
    (hL : 48 ≤ L) :
    (∑ A, scoreCost L f A (p A)) ≤ 4 * Count n * (∫ v, fastCharge L f v ∂πN n) := by
  let _ := gas_probability n
  have hN : 0 < Count n := by unfold Count; positivity
  have htot (A) : Integrable (fun v => total A (p A) v * piece L A f v) (πN n) := by
    obtain ⟨_, h⟩ := (hp A).total_box
    exact (h.product (piece_box hf L A)).integrable
  have ho (i j k) : Integrable (fun v => offer L p i j k v * f v) (πN n) := by
    obtain ⟨_, h⟩ := offer_box hp L i j k
    exact (h.product hf).integrable
  have hj (i j) : Integrable (fun v => ∑ k, offer L p i j k v * f v) (πN n) :=
    integrable_finsetSum _ (fun k _ => ho i j k)
  have hi (i) : Integrable (fun v => ∑ j, ∑ k, offer L p i j k v * f v) (πN n) :=
    integrable_finsetSum _ (fun j _ => hj i j)
  unfold scoreCost
  rw [← integral_finsetSum _ (fun A _ => htot A)]
  calc
    _ ≤ ∫ v, 4 / Count n ^ 2 * ∑ i, ∑ j, ∑ k, offer L p i j k v * f v ∂πN n := by
      exact integral_mono_ae (integrable_finsetSum _ (fun A _ => htot A))
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
        ((gas_shell n).mono fun _ hv => offer_point hp hf hn hL hv.1)
    _ ≤ 4 / Count n ^ 2 * ∑ _i : Idx n, ∑ _j : Idx n, ∑ _k : Idx n, (∫ v, fastCharge L f v ∂πN n) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hj i j)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => ho i j k)]
      exact Finset.sum_le_sum fun k _ => fast_each hl ht hn hp hf hs hL i j k
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change 4 / Count n ^ 2 * (Count n * (Count n * (Count n * (∫ v, fastCharge L f v ∂πN n)))) = _
      field_simp

end KacRelaxation.Peel
