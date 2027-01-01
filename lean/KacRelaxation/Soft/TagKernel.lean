-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag
public import KacRelaxation.Soft.Polarize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ D : ℝ} {i j : Idx n} {b : Profile} {B : Set V}

def intensity (b : Profile) (γ : ℝ) (i j : Idx n) (x : Gas n) (u : V) :=
  weight γ ‖x i - x j‖ * b (cosine (x i - x j) u)

/-- Exchange of incoming and outgoing directions at fixed pair energy
and momentum. For a normalized profile the rate marginal is the speed
factor alone. -/
def PairExchange : Prop :=
  ∀ n, 1 ≤ n → ∀ b : Profile, cutoff b → ∀ γ : ℝ, ∀ i j : Idx n, i ≠ j →
    ∀ g : Gas n → ℝ≥0∞, Measurable g →
      (∫⁻ x, ∫⁻ u, intensity b γ i j x u * (g x + g (changePair i j x u))
        ∂angular ∂πN n) = 2 * ∫⁻ x, weight γ ‖x i-x j‖ * g x ∂πN n

def touching (B : Set V) (i j : Idx n) (x : Gas n) :=
  ENNReal.ofReal (single B i x + single B j x)

lemma single_ind (B : Set V) (i : Idx n) : single B i =
    (hit B i).indicator (fun _ => 1) := by
  ext x
  by_cases h : x i ∈ B <;> simp [single,hit,Set.indicator,h]

lemma single_nonneg (B : Set V) (i : Idx n) (x : Gas n) : 0 ≤ single B i x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma single_meas (hb : MeasurableSet B) (i : Idx n) : Measurable (single B i) :=
  (measurable_const.indicator hb).comp (measurable_pi_apply i)

lemma hit_meas (hb : MeasurableSet B) (i : Idx n) : MeasurableSet (hit B i) :=
  hb.preimage (measurable_pi_apply i)

lemma marked_rate (hb : MeasurableSet B) (i j : Idx n) (γ : ℝ) :
    (∫⁻ x, weight γ ‖x i-x j‖ * ENNReal.ofReal (single B i x) ∂πN n) =
      pairRate γ B i j := by
  rw [pairRate,← lintegral_indicator (hit_meas hb i)]
  apply lintegral_congr
  intro x
  rw [single_ind]
  by_cases h : x ∈ hit B i <;> simp [h]

lemma touching_rate (hb : MeasurableSet B) (i j : Idx n) (γ : ℝ) :
    (∫⁻ x, weight γ ‖x i-x j‖ * touching B i j x ∂πN n) =
      pairRate γ B i j + pairRate γ B j i := by
  have hm : Measurable (fun x : Gas n => weight γ ‖x i-x j‖) :=
    (show Measurable (fun x : Gas n => x i-x j) by fun_prop).norm.ennreal_ofReal.pow_const _
  have hh : Measurable (fun x => weight γ ‖x i-x j‖ * ENNReal.ofReal (single B i x)) :=
    hm.mul (single_meas hb i).ennreal_ofReal
  simp only [touching,ENNReal.ofReal_add (single_nonneg ..) (single_nonneg ..),mul_add]
  rw [lintegral_add_left hh,marked_rate hb,← marked_rate hb j i]
  congr 1
  apply lintegral_congr
  intro x
  rw [norm_sub_rev]

lemma escape (ex : PairExchange) (hn : 1 ≤ n) (h : i ≠ j) (hb : MeasurableSet B)
    (hk : cutoff b) (hd : slowSet n B γ D) {K : ℝ≥0∞} (hK : K ≠ ∞)
    {f : Gas n → ℝ} {q : ℝ → ℝ → ℝ≥0∞}
    (hu : ∀ (x : Gas n) (ω : V), q (f x) (f (changePair i j x ω)) ≤
      K * (touching B i j x + touching B i j (changePair i j x ω))) :
    (∫⁻ x, ∫⁻ u, intensity b γ i j x u * q (f x) (f (changePair i j x u))
      ∂angular ∂πN n) ≤ K * (2 * (ENNReal.ofReal (rare n * D) + ENNReal.ofReal (rare n * D))) := by
  have hm : Measurable (touching B i j) :=
    ((single_meas hb i).add (single_meas hb j)).ennreal_ofReal
  have hv := ex n hn b hk γ i j h _ hm
  rw [touching_rate hb] at hv
  have hbound := (mul_le_mul_of_nonneg_left (add_le_add (hd i j h) (hd j i h.symm))
      (show (0:ℝ≥0∞) ≤ 2 from bot_le))
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv.trans_le hbound) bot_le)
  rw [← lintegral_const_mul' _ _ hK]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← lintegral_const_mul' _ _ hK]
  apply lintegral_mono
  intro u
  dsimp only
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hu _ _) bot_le

end KacRelaxation.Soft
