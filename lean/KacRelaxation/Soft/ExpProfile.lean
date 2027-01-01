-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.ParticleData
public import KacRelaxation.Soft.StaticPrep

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma gaussian_profile_of_growth (H W : ℝ → ℝ) {A : ℝ}
    (ha : 0 < A)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ H t)
    (hl : ∀ t : ℝ, 0 ≤ t → 1 + H t ≤ W t)
    (hg : ∀ t : ℝ, 0 ≤ t → W t ≤ W 0 + A * (1+t) * W 0) :
    ProfileBound H (fun t => H t / W 0) (fun t => W t / W 0)
      (W 0) (1+2*A) 1 := by
  have hw : ∀ t : ℝ, 0 ≤ t → 0 < W t := by
    intro t ht
    exact lt_of_lt_of_le
      (add_pos_of_pos_of_nonneg zero_lt_one (hn t ht)) (hl t ht)
  have hw0 : 0 < W 0 := hw 0 le_rfl
  have hdom : ∀ t : ℝ, 0 ≤ t → H t ≤ W t := by
    intro t ht
    linarith only [hl t ht]
  refine ⟨hw0, hdom 0 le_rfl, by linarith only [ha], hn,
    fun _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro t ht
    exact div_le_div_of_nonneg_right (hdom t ht) hw0.le
  · intro t ht
    exact div_pos (hw t ht) hw0
  · intro t ht
    apply (div_le_iff₀ hw0).2
    rw [Real.rpow_one]
    have ht1 : 1 ≤ 1 + t := by linarith only [ht]
    have ht0 : 0 ≤ 1 + t := zero_le_one.trans ht1
    have ha2 : A ≤ 2 * A := by linarith only [ha]
    calc
      W t ≤ W 0 + A * (1+t) * W 0 := hg t ht
      _ ≤ (1+t) * W 0 + (2*A) * (1+t) * W 0 := by
        exact add_le_add (le_mul_of_one_le_left hw0.le ht1)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha2 ht0) hw0.le)
      _ = (1+2*A) * (1+t) * W 0 := by ring

theorem gaussian_profile {γ A : ℝ} (ha : 0 < A)
    (law : EntropyLaw .landau γ) (growth : GaussianGrowth γ A) :
    GaussianSizeControl γ (1+2*A) := by
  intro n hn F hsol hf hi
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hprop := (law.2 n hn F hsol hf hi).1
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ entropy F t := by
    intro t ht
    exact h_nonneg (hprop t ht).1.1
  have hweights : ∀ t : ℝ, 0 ≤ t →
      entropy F t ≤ weighted (F t) (expo 2 starA) ∧
      1 ≤ avg (F t) (expo 2 starA) := by
    intro t ht
    exact we_nonneg (β := 2) (a := starA)
      (hprop t ht).1 (hprop t ht).2.1
      (by norm_num) (by norm_num [starA])
  have hgrowth : ∀ t : ℝ, 0 ≤ t →
      avg (F t) (expo 2 starA) ≤ avg (F 0) (expo 2 starA) + A * (1+t) ∧
      weighted (F t) (expo 2 starA) ≤
        weighted (F 0) (expo 2 starA) + A * (1+t) * entropy F 0 := by
    intro t ht
    simpa only [Real.rpow_one] using growth n hn F hsol hf hi t ht
  have hscale : ∀ t : ℝ, 0 ≤ t → 0 ≤ A * (1+t) := by
    intro t ht
    exact mul_nonneg ha.le (add_nonneg zero_le_one ht)
  constructor
  · have hsize : ∀ t : ℝ, 0 ≤ t → 1 + entropy F t ≤ expSize (F t) 2 starA := by
      intro t ht
      rw [expSize, add_comm (1 : ℝ)]
      exact add_le_add (hweights t ht).1 (hweights t ht).2
    refine gaussian_profile_of_growth (entropy F)
      (fun t => expSize (F t) 2 starA) ha hnonneg hsize ?_
    intro t ht
    obtain ⟨hm, hu⟩ := hgrowth t ht
    calc
      expSize (F t) 2 starA
          ≤ (weighted (F 0) (expo 2 starA) + A * (1+t) * entropy F 0) +
            (avg (F 0) (expo 2 starA) + A * (1+t)) :=
              add_le_add hu hm
      _ = expSize (F 0) 2 starA + A * (1+t) * (1 + entropy F 0) := by
        unfold expSize
        ring
      _ ≤ expSize (F 0) 2 starA + A * (1+t) * expSize (F 0) 2 starA :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hsize 0 le_rfl) (hscale t ht))
  · intro K hK hc
    have hk1 : 0 ≤ 1 + K := add_nonneg zero_le_one hK
    have hmass : ∀ t : ℝ, 0 ≤ t →
        1 + K ≤ (1+K) * avg (F t) (expo 2 starA) := by
      intro t ht
      exact le_mul_of_one_le_right hk1 (hweights t ht).2
    refine gaussian_profile_of_growth (entropy F)
      (fun t => (1+K) * avg (F t) (expo 2 starA)) ha hnonneg ?_ ?_
    · intro t ht
      have hcap : entropy F t ≤ K :=
        entropy_cap (hprop t ht).1.1 ((hprop t ht).2.2 K hK hc)
      exact (add_le_add (le_refl (1 : ℝ)) hcap).trans (hmass t ht)
    · intro t ht
      calc
        (1+K) * avg (F t) (expo 2 starA)
            ≤ (1+K) * (avg (F 0) (expo 2 starA) + A * (1+t)) :=
              mul_le_mul_of_nonneg_left (hgrowth t ht).1 hk1
        _ = (1+K) * avg (F 0) (expo 2 starA) + A * (1+t) * (1+K) := by
          ring
        _ ≤ (1+K) * avg (F 0) (expo 2 starA) +
            A * (1+t) * ((1+K) * avg (F 0) (expo 2 starA)) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hmass 0 le_rfl) (hscale t ht))

end KacRelaxation.Soft
