-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.ParticleData
public import KacRelaxation.Soft.StaticPrep

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma profile_of_size_growth (H S : ℝ → ℝ) (C : ℝ)
    {p A : ℝ} (hp : 0 ≤ p) (ha : 0 < A)
    (hn : ∀ t, 0 ≤ t → 0 ≤ H t)
    (hs : ∀ t, 0 ≤ t → 1 + H t ≤ S t)
    (hc : C ≤ S 0)
    (hg : ∀ t, 0 ≤ t → S t ≤ S 0 + A * (1+t)^p * C) :
    ProfileBound H (fun t => H t / S 0) (fun t => S t / S 0)
      (S 0) (1+2*A) p := by
  have hpos : ∀ t, 0 ≤ t → 0 < S t := by
    intro t ht
    linarith only [hn t ht, hs t ht]
  have hle : ∀ t, 0 ≤ t → H t ≤ S t := by
    intro t ht
    linarith only [hs t ht]
  have hz : 0 < S 0 := hpos 0 le_rfl
  refine ⟨hz, hle 0 le_rfl, ?_, hn, fun _ _ => le_rfl, ?_, ?_, ?_⟩
  · linarith only [ha]
  · intro t ht
    exact div_le_div_of_nonneg_right (hle t ht) hz.le
  · intro t ht
    exact div_pos (hpos t ht) hz
  · intro t ht
    have hr : 1 ≤ (1+t)^p :=
      Real.one_le_rpow (by linarith only [ht]) hp
    have hmul : 0 ≤ A * (1+t)^p :=
      mul_nonneg ha.le (zero_le_one.trans hr)
    apply (div_le_iff₀ hz).2
    calc
      S t ≤ S 0 + A * (1+t)^p * C := hg t ht
      _ ≤ S 0 + A * (1+t)^p * S 0 :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hc hmul)
      _ = (1 + A * (1+t)^p) * S 0 := by ring
      _ ≤ (1+2*A) * (1+t)^p * S 0 := by
        apply mul_le_mul_of_nonneg_right _ hz.le
        linarith only [hr, hmul]

theorem polynomial_profile {m : Model} {γ k p A : ℝ} (hk : 1 < k) (hp : 0 ≤ p) (ha : 0 < A)
    (law : EntropyLaw m γ) (growth : PolyGrowth m γ k p A) :
    PolySizeControl m γ k p (1+2*A) := by
  intro n hn F hsol hf hi
  have hprop := (law.2 n hn F hsol hf hi).1
  have hgr := growth n hn F hsol hf hi
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ entropy F t := by
    intro t ht
    exact h_nonneg (hprop t ht).1.1
  have hM : ∀ t : ℝ, 0 ≤ t →
      moment (πN n) (F t) k ≤ moment (πN n) (F 0) k + A * (1+t)^p := by
    intro t ht
    exact (hgr t ht).1
  constructor
  · have hs : ∀ t : ℝ, 0 ≤ t → 1 + entropy F t ≤ polySize (F t) k := by
      intro t ht
      obtain ⟨hft, hit, _⟩ := hprop t ht
      rw [add_comm, polySize]
      exact add_le_add (wk_nonneg hft hit hk) (moment_one hft hk)
    refine profile_of_size_growth (entropy F) (fun t => polySize (F t) k)
      (1 + entropy F 0) hp ha hnn hs (hs 0 le_rfl) ?_
    intro t ht
    have hu : uk (F t) k ≤ uk (F 0) k + A * (1+t)^p * entropy F 0 :=
      (hgr t ht).2
    calc
      polySize (F t) k ≤
          (uk (F 0) k + A * (1+t)^p * entropy F 0) +
          (moment (πN n) (F 0) k + A * (1+t)^p) :=
        add_le_add hu (hM t ht)
      _ = polySize (F 0) k + A * (1+t)^p * (1 + entropy F 0) := by
        unfold polySize
        ring
  · intro K hK hc
    letI : IsProbabilityMeasure (πN n) := gas_probability n
    have hK1 : 0 ≤ 1 + K := add_nonneg zero_le_one hK
    have hs : ∀ t : ℝ, 0 ≤ t →
        1 + K ≤ (1+K) * moment (πN n) (F t) k := by
      intro t ht
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (moment_one (hprop t ht).1 hk) hK1)
    refine profile_of_size_growth (entropy F)
      (fun t => (1+K) * moment (πN n) (F t) k)
      (1+K) hp ha hnn ?_ (hs 0 le_rfl) ?_
    · intro t ht
      obtain ⟨hft, _, hct⟩ := hprop t ht
      have he : entropy F t ≤ K := entropy_cap hft.1 (hct K hK hc)
      exact (add_le_add (le_refl (1 : ℝ)) he).trans (hs t ht)
    · intro t ht
      calc
        (1+K) * moment (πN n) (F t) k ≤
            (1+K) * (moment (πN n) (F 0) k + A * (1+t)^p) :=
          mul_le_mul_of_nonneg_left (hM t ht) hK1
        _ = (1+K) * moment (πN n) (F 0) k + A * (1+t)^p * (1+K) := by
          ring

end KacRelaxation.Soft
