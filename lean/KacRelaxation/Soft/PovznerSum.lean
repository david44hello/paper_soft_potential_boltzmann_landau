-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Povzner

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {p A R k γ b ε : ℝ} {n : ℕ}

lemma absorb_partner (hp : 1 < p) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x →
      1 + 3*A*x^(p-1) - x^p/20 ≤ B - x^p/40 := by
  let T := 120*A
  have ha : 0 < A := by linarith
  have ht : 0 < T := by unfold T; positivity
  refine ⟨1+3*A*T^(p-1),by positivity,?_⟩
  intro x hx
  by_cases h : x ≤ T
  · have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (sub_nonneg.mpr hp.le))
      (show 0 ≤ 3*A by positivity)
    linarith only [hh,Real.rpow_nonneg hx p]
  have h' := le_of_not_ge h
  have hx' := ht.trans_le h'
  have he : x^(p-1)*x = x^p := by rw [← Real.rpow_add_one hx'.ne',sub_add_cancel]
  have hm := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hx (p-1))
  unfold T at hm
  linarith only [he,hm,show 0 ≤ 3*A*T^(p-1) by positivity]

lemma partner_sum (hp : 1 < p) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ n (x : Idx n → ℝ), (∀ i, 0 ≤ x i) → (∑ i, x i) = 3*Count n →
      (∑ i, ∑ j, pairCharge p A (x i) (x j)) ≤
        Count n * (Count n*B - (∑ i, (x i)^p)/40) := by
  obtain ⟨B,hB,h⟩ := absorb_partner hp hA
  refine ⟨B,hB,?_⟩
  intro n x hx he
  have hn : 0 ≤ Count n := by unfold Count; positivity
  have hi (i : Idx n) : (∑ j, pairCharge p A (x i) (x j)) ≤
      Count n * (B - (x i)^p/40) := by
    unfold pairCharge
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,he,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,
      Fintype.card_fin]
    change Count n * 1 + _ - Count n * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (h _ (hx i)) hn]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)).trans_eq
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,← Finset.sum_div]

theorem power_sum (hg : γ ∈ Icc (-2:ℝ) 0) (hk : 2 < k) (ha : 0 < A) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ {b : ℝ}, 0 ≤ b → ∀ q, PairBounds k A R b q →
      (∀ v w, q v w = q w v) → ∀ ε ∈ Ioc (0:ℝ) 1,
      ∀ n (x : Gas n), energy x = 3*Count n →
      (∑ i, ∑ j ∈ Finset.Ioi i, soften γ ε q (x i) (x j)) / (Count n*(Count n-1)) ≤
        b * (B - psi (power (k+γ/2)) x / 40) := by
  let p := k+γ/2
  have hp : 1 < p := by unfold p; linarith [hg.1]
  have hA : 1 ≤ offset A R := by unfold offset; linarith
  obtain ⟨B,hB,h⟩ := partner_sum hp hA
  refine ⟨2*B,by positivity,?_⟩
  intro b hb q hq hsym ε he n x hx
  let a := fun i j => b * pairCharge p (offset A R) (‖x i‖^2) (‖x j‖^2)
  have hdiag (i) : 0 ≤ a i i := by
    apply mul_nonneg hb
    let X := ‖x i‖^2
    have hx' : 0 ≤ X := sq_nonneg _
    have heq : X^(p-1)*X = X^p := by
      calc
        _ = X^(p-1) * X^(1:ℝ) := by rw [Real.rpow_one]
        _ = X^p := by rw [← Real.rpow_add_of_nonneg hx' (by linarith) zero_le_one,sub_add_cancel]
    change 0 ≤ 1 + offset A R * X^(p-1)*X - X^p / 20
    rw [mul_assoc,heq]
    nlinarith [Real.rpow_nonneg hx' p]
  have hpair (i j : Idx n) (_ : i < j) : soften γ ε q (x i) (x j) ≤ a i j + a j i := by
    unfold a
    rw [← mul_add]
    rcases le_total ‖x j‖ ‖x i‖ with ho | ho
    · exact shift_charge hg he hk ha hR hb hq ho
    have heq : soften γ ε q (x i) (x j) = soften γ ε q (x j) (x i) := by
      rw [soften,soften,hsym (x i),norm_sub_rev]
    rw [heq,add_comm]
    exact shift_charge hg he hk ha hR hb hq ho
  have hsum := ordered_comparison _ a hdiag hpair
  unfold a at hsum
  simp only [← Finset.mul_sum] at hsum
  have bound := hsum.trans (mul_le_mul_of_nonneg_left
    (h n (fun i => ‖x i‖^2) (fun _ => sq_nonneg _) hx) hb)
  have hn : 2 ≤ Count n := by unfold Count; exact_mod_cast (show 2 ≤ n+2 by omega)
  have hn' : 0 < Count n := by linarith
  have hn'' : 0 < Count n - 1 := by linarith
  have hpw (i : Idx n) : power p (x i) = (‖x i‖^2)^p := by
    rw [power,Real.rpow_mul (norm_nonneg _),Real.rpow_two]
  change _ ≤ b * (2*B - psi (power p) x / 40)
  unfold psi
  simp only [hpw]
  apply (div_le_iff₀ (mul_pos hn' hn'')).mpr
  apply bound.trans
  rw [mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ hb
  have h0 : 0 ≤ ∑ i, (‖x i‖^2)^p := Finset.sum_nonneg (fun _ _ => by positivity)
  field_simp
  nlinarith only [h0, mul_nonneg (mul_nonneg hB.le hn'.le) (sub_nonneg.mpr hn)]

end KacRelaxation.Soft
