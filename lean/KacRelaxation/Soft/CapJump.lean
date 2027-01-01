-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cap
public import KacRelaxation.Proofs.RootGap

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma pair_le_twice_raw (law : PairLaw) {b : Profile} (hb : Measurable b)
    {G : X → ℝ} (hG : Measurable G) (e : Edge) :
    jumpPair b 0 1 G (e 0) (e 1) ≤ 2 * raw (.jump b) 0 1 G := by
  have hne : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  have hlt : min (e 0) (e 1) < max (e 0) (e 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  have htwo (s : ℝ≥0∞) : 2 * (s / 2) = s := by
    rw [mul_comm]
    apply ENNReal.div_mul_cancel <;> norm_num
  rw [law.order b hb G hG e]
  simp only [raw, htwo]
  calc
    _ ≤ ∑ j ∈ Finset.Ioi (min (e 0) (e 1)),
          jumpPair b 0 1 G (min (e 0) (e 1)) j :=
      Finset.single_le_sum
        (f := fun j => jumpPair b 0 1 G (min (e 0) (e 1)) j)
        (fun _ _ => bot_le) (Finset.mem_Ioi.mpr hlt)
    _ ≤ _ :=
      Finset.single_le_sum
        (f := fun i : Idx 1 => ∑ j ∈ Finset.Ioi i, jumpPair b 0 1 G i j)
        (fun _ _ => bot_le) (Finset.mem_univ (min (e 0) (e 1)))

private lemma cap_profile_bound {b : Profile} {m a ν r θ : ℝ}
    (hm : 0 < m) (hn : 0 < ν)
    (hlower : ∀ t ∈ Ioc (0 : ℝ) a,
      ENNReal.ofReal (m * t ^ (-2 - ν)) ≤ b (cos t))
    (hr : 0 < r) (hra : r ≤ a) (ht : θ ∈ Ioc (0 : ℝ) r) :
    1 ≤ ENNReal.ofReal ((1 / m) * r ^ (2 + ν)) * b (cos θ) := by
  have hc : 0 ≤ (1 / m) * r ^ (2 + ν) := by positivity
  have hp : 0 < θ ^ (2 + ν) := Real.rpow_pos_of_pos ht.1 _
  have hb := hlower θ ⟨ht.1, ht.2.trans hra⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb bot_le)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [show -2 - ν = -(2 + ν) by ring, Real.rpow_neg ht.1.le,
    one_div, mul_mul_mul_comm, inv_mul_cancel₀ hm.ne', one_mul,
    ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact Real.rpow_le_rpow ht.1.le ht.2 (by positivity)

private lemma cap_measurable (e : Edge) (x : X) (r : ℝ) :
    MeasurableSet (cap e x r) := by
  have hi : Continuous (fun ω : V => cosine (x (e 0) - x (e 1)) ω) := by
    unfold cosine
    fun_prop
  have ha : Continuous (fun ω : V => ang e x ω) :=
    Real.continuous_arccos.comp hi
  change MeasurableSet ((fun ω : V => ang e x ω) ⁻¹' Ioc (0 : ℝ) r)
  exact measurableSet_Ioc.preimage ha.measurable

private lemma scaled_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {ρ σ : Measure Ω} {f g : Ω → ℝ≥0∞} {c : ℝ}
    (hρ : ρ ≤ σ)
    (h : ∀ᵐ x ∂ρ, f x ≤ ENNReal.ofReal c * g x) :
    (∫⁻ x, f x ∂ρ) ≤ ENNReal.ofReal c * ∫⁻ x, g x ∂σ := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal c * g x ∂ρ := lintegral_mono_ae h
    _ ≤ ∫⁻ x, ENNReal.ofReal c * g x ∂σ := lintegral_mono' hρ le_rfl
    _ = _ := by
      apply lintegral_const_mul'
      exact ENNReal.ofReal_ne_top

private lemma jumpSq_le_scaled_pair (law : PairLaw) {m a ν : ℝ}
    (hm : 0 < m) (hn : 0 < ν) {b : Profile}
    (hlower : ∀ t ∈ Ioc (0 : ℝ) a,
      ENNReal.ofReal (m * t ^ (-2 - ν)) ≤ b (cos t))
    {G : X → ℝ} (hG : Density μ G) (e : Edge) (z r : ℝ)
    (hr : 0 < r) (hra : r ≤ a) :
    jumpSq e (root G z) r ≤
      ENNReal.ofReal ((1 / m) * r ^ (2 + ν)) *
        jumpPair b 0 1 G (e 0) (e 1) := by
  simp only [jumpSq, jumpPair, weight, ENNReal.rpow_zero, one_mul]
  refine scaled_lintegral_le le_rfl ?_
  filter_upwards [hG.nonneg, law.polar e, law.null e G hG.meas hG.nonneg]
    with x hx hpolar hturn
  refine scaled_lintegral_le Measure.restrict_le_self ?_
  filter_upwards [ae_restrict_mem (cap_measurable e x r),
    ae_restrict_of_ae hpolar, ae_restrict_of_ae hturn]
    with ω hω hcos hy
  have hc := cap_profile_bound (θ := ang e x ω) hm hn hlower hr hra hω
  rw [hcos] at hc
  have hcancel : root G z x - root G z (turn3 e x ω) =
      √(G x) - √(G (turn3 e x ω)) := by
    unfold root
    ring
  rw [hcancel, ← mul_assoc]
  refine (root_diss hx hy).trans ?_
  calc
    _ = 1 * diss (G x) (G (turn3 e x ω)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc bot_le

theorem jump_small (law : PairLaw) {m a ν : ℝ} (hm : 0 < m) (hn : 0 < ν) :
    Small (.grazing m a ν) ν a (2/m) := by
  intro model hmatch G hG e z r hr hra
  cases model with
  | landau =>
    exact False.elim hmatch
  | jump b =>
    simp only [Matches] at hmatch
    rcases hmatch with ⟨hb, hlower⟩
    have hs := jumpSq_le_scaled_pair law hm hn hlower hG e z r hr hra
    have hp := pair_le_twice_raw law hb hG.meas e
    have hc : 0 ≤ (1 / m) * r ^ (2 + ν) := by positivity
    have hcoef : ENNReal.ofReal ((2 / m) * r ^ (2 + ν)) =
        ENNReal.ofReal ((1 / m) * r ^ (2 + ν)) * 2 := by
      rw [show (2 / m) * r ^ (2 + ν) =
        ((1 / m) * r ^ (2 + ν)) * 2 by ring, ENNReal.ofReal_mul hc]
      norm_num
    rw [hcoef, mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hp bot_le)

end KacRelaxation.Soft
