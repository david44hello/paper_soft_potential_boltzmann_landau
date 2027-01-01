-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TagEnergy
public import KacRelaxation.Soft.Persistence

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {γ D : ℝ} {B : Set V} {b : Profile} {S : Operator n}

lemma signal_positive (hb : smallSet n B) : Positive (signal n B) := by
  let _ := gas_probability n
  have hm : Measurable (signal n B) := (tag_good hb).1.meas.sqrt
  refine ⟨hm,ae_of_all _ (fun _ => Real.sqrt_nonneg _),?_⟩
  apply ((integrable_const (μ:=πN n) (1:ℝ)).add (density_integrable (tag_good hb).1)).mono'
    hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ signal n B x from Real.sqrt_nonneg _)]
  change signal n B x ≤ 1 + tagged B (rare n) x
  nlinarith [signal_sq B x,sq_nonneg (signal n B x - 1/2)]

lemma mark_absent (x : Gas n) (hx : x ∉ someMark n B) : signal n B x = 0 := by
  have hz (i : Idx n) : single B i x = 0 :=
    Set.indicator_of_notMem (show x i ∉ B from fun h => hx ⟨i,h⟩) _
  simp [signal,tagged,marked,hz]

lemma signal_jensen (hS : Markov S) (hb : smallSet n B) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂πN n, (S t (signal n B) x)^2 ≤ 2 * S t (tilt n B) x := by
  let q := fun s : ℝ => 1/2 + s^2/2
  have he : q ∘ signal n B = tilt n B := by
    ext x
    simp [q,signal_sq,tilt,mix]
  have hc : ConvexOn ℝ (Ici 0) q := by
    refine ⟨convex_Ici _,?_⟩
    intro x _ y _ a d ha hd hsum
    simp only [smul_eq_mul,q]
    rw [show d = 1-a by linarith]
    have hm := mul_nonneg (mul_nonneg ha hd) (sq_nonneg (x-y))
    rw [show d = 1-a by linarith] at hm
    linarith
  have hj := hS.jensen _ (signal_positive hb) _ hc
    (by rw [he]; exact positive_of_density (tilt_good hb).1.1) t ht
  rw [he] at hj
  filter_upwards [hj] with x hx
  unfold q at hx
  linarith

theorem retained (ex : PairExchange) (hn : 1 ≤ n) (hb : smallSet n B)
    (hk : cutoff b) (hd : slowSet n B γ D) (hD : 0 ≤ D)
    (hS : Markov S) (spec : SpectralMeasure (form (.jump b) γ) S)
    (t : ℝ) (ht : 0 ≤ t) :
    1/2 * exp (-(16*D)*t) ≤ ∫ x in someMark n B, S t (tilt n B) x ∂πN n := by
  have hf := signal_form ex hn hb hk hd hD
  have hi : Integrable (fun x => signal n B x ^ 2) (πN n) := by
    simp only [signal_sq]
    exact density_integrable (tag_good hb).1
  have hu : (∫ x, signal n B x ^ 2 ∂πN n) = 1 := by
    simp only [signal_sq]
    exact (tag_good hb).1.mass
  obtain ⟨μ,hμ,h0,hj,he,h⟩ := spec _ (signal_positive hb) hi hu
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have ha : (∫ x, x ∂μ) ≤ 8 * D := by
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hl := laplace_bound μ h0 hj ha ht
  rw [← h t ht] at hl
  have hi' := (hS.positive _ (positive_of_density (tilt_good hb).1.1) t ht).2.2
  rw [show exp (-(16*D)*t) = exp (-(8*D)*t)^2 by
    rw [sq,← Real.exp_add]; congr 1; ring]
  exact persistence (union_small hb).1 hi hu (fun x hx => mark_absent x hx) hi'
    (signal_jensen hS hb t ht) (exp_pos _) hl

lemma size_limit : Tendsto Count atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

def RareTest (n : ℕ) (ε : ℝ) :=
  Count n * rare n * exp ((1-ε)*Count n) ≤ 1 ∧ 3/Count n ≤ ε/2

lemma rare_test {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, RareTest n ε := by
  have hp : 0 < ε/2 := by positivity
  have hh := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop size_limit
  filter_upwards [hh.eventually (ge_mem_nhds hp),
    size_limit.eventually (eventually_ge_atTop (4/ε^2))] with n h h'
  refine ⟨?_,h⟩
  have hN : 0 < Count n := by unfold Count; positivity
  change 4/ε^2 ≤ Count n at h'
  rw [div_le_iff₀ (by positivity)] at h'
  have h1 := Real.add_one_le_exp (ε*Count n/2)
  have h2 : Count n ≤ exp (ε*Count n) := by
    rw [show ε*Count n = ε*Count n/2+ε*Count n/2 by ring,Real.exp_add,← sq]
    have h3 := mul_le_mul_of_nonneg_right h' hN.le
    exact le_trans (b:=(ε*Count n/2+1)^2)
      (by nlinarith [mul_pos he hN]) (pow_le_pow_left₀ (by positivity) h1 _)
  rw [rare,mul_assoc,← Real.exp_add,show -Count n + (1-ε)*Count n = -(ε*Count n) by ring,
    Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr h2

theorem entropy_test {F : Gas n → ℝ} {ε p : ℝ} (he : ε ∈ Ioo (0:ℝ) 1)
    (hr : RareTest n ε) (hb : smallSet n B)
    (hf : Density (πN n) F) (hi : FiniteH (πN n) F) (hp : p ≤ 1/2)
    (hA : p ≤ ∫ x in someMark n B, F x ∂πN n) :
    p - ε ≤ h (πN n) F := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hh := union_small hb
  have hu := binary_local hf hi MeasurableSet.univ hh.1 (Set.subset_univ _) (1-ε)
    (le_trans (mul_le_mul_of_nonneg_left hh.2 bot_le) (by
      rw [← ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
      exact le_trans (ENNReal.ofReal_le_ofReal hr.1) (by norm_num)))
  rw [setIntegral_univ] at hu
  change _ ≤ h (πN n) F + 3/Count n at hu
  have h1 := (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr he.2.le)).trans hu
  nlinarith [hr.2,he.1]

theorem tilt_entropy {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1)
    (hr : RareTest n ε) (hb : smallSet n B) :
    1/2 - ε ≤ h (πN n) (tilt n B) := by
  have hf := tilt_good hb
  apply entropy_test he hr hb hf.1.1 hf.2 le_rfl
  have hm := (tag_good hb).1
  have hh : (∫ x, tagged B (rare n) x / 2 ∂πN n) = 1/2 := by
    rw [integral_div,hm.mass]
  rw [← hh,← integral_indicator (union_small hb).1]
  apply integral_mono ((density_integrable hm).div_const _)
    ((density_integrable hf.1.1).indicator (union_small hb).1)
  intro x
  by_cases hx : x ∈ someMark n B
  · rw [indicator_of_mem hx,tilt,mix]
    exact le_add_of_nonneg_left (by norm_num)
  dsimp only
  rw [indicator_of_notMem hx,← signal_sq,mark_absent x hx]
  norm_num

lemma bounded_solution {m : Model} (hS : BoundedHeat m γ S)
    {f : Gas n → ℝ} (hf : Density (πN n) f) {K : ℝ} (hb : ∀ x, f x ≤ K) :
    Solution m γ (fun t => S t f) ∧ ∀ t, 0 ≤ t →
      Density (πN n) (S t f) ∧ FiniteH (πN n) (S t f) := by
  let _ := gas_probability n
  have hp := positive_of_density hf
  have ht (t) (h : 0 ≤ t) := hS.positive f hp t h
  constructor
  · refine ⟨fun t h => ⟨(ht t h).1,(ht t h).2.2⟩,
      fun k t => S t (clipped f k),?_,?_⟩
    · intro k
      exact ⟨hS.evi _ (clip_pos hp k).1 (clip_pos hp k).2, by
        dsimp only
        rw [hS.zero,hS.zero]
        exact ae_eq_refl _⟩
    intro t _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with k hk
    have he : clipped f k = f := funext fun x => min_eq_left ((hb x).trans hk)
    simp [he]
  intro t h
  have hd : Density (πN n) (S t f) :=
    ⟨(ht t h).1,(ht t h).2.1,(hS.mass _ hp t h).trans hf.mass⟩
  exact ⟨hd,finite_of_bdd hd (hS.bounded _ hp ⟨K,ae_of_all _ hb⟩ t h)⟩

theorem cutoff_curve {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1)
    (hr : RareTest n ε) (ex : PairExchange) (hn : 1 ≤ n) (hb : smallSet n B)
    (hk : cutoff b) (hd : slowSet n B γ D) (hD : 0 ≤ D)
    (hS : BoundedHeat (.jump b) γ S) (spec : SpectralMeasure (form (.jump b) γ) S) :
    ∃ F : ℝ → Gas n → ℝ, F 0 = tilt n B ∧ Solution (.jump b) γ F ∧
      jumpPair b γ 1 (tilt n B) 0 1 / 2 ≤ ENNReal.ofReal (16 * D) ∧
      ∀ t, 0 ≤ t → FiniteH (πN n) (F t) ∧
        1/2 * exp (-(16*D)*t) - ε ≤ h (πN n) (F t) := by
  obtain ⟨hs,hf⟩ := bounded_solution hS (tilt_good hb).1.1 (fun x => (tilt_bounds B x).2)
  refine ⟨_,hS.zero _,hs,(tilt_production ex hn hb hk hd hD).trans
    (ENNReal.ofReal_le_ofReal (by linarith)),?_⟩
  intro t ht
  obtain ⟨hh,hi⟩ := hf t ht
  refine ⟨hi,entropy_test he hr hb hh hi ?_
    (retained ex hn hb hk hd hD hS.toMarkov spec t ht)⟩
  exact mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))

end KacRelaxation.Soft
