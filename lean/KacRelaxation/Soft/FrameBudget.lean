-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TestMaster
public import KacRelaxation.Soft.Typical
public import KacRelaxation.Soft.Flux
public import KacRelaxation.Soft.SamplePair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f φ : V → ℝ} {ρ : ℕ → Measure Frame} {d : Data} {m : Model}
  {γ C L z t δ c : ℝ} {q : V → V → ℝ≥0∞}

def sampleTail (n : ℕ) (f : V → ℝ) (L : ℝ) (y : Frame) :=
  ∫⁻ x : Gas n, ENNReal.ofReal (high L (physical y x 0) * sectionF f y x) ∂πN n

def sampleMass (n : ℕ) (f : V → ℝ) (y : Frame) :=
  ∫⁻ x : Gas n, ENNReal.ofReal (sectionF f y x) ∂πN n

lemma bill_le (hL : 48 ≤ L) {y : Frame} (hy : y ∈ near δ) (hd : δ ≤ 1/4)
    (hn : ∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (physical y x i)) :
    bill L (sectionF (n:=n) f y) ≤ 4 * sampleTail n f (L/18) y := by
  rw [sampleTail,← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [hn] with x hx
  have h := empirical_high hy hd (show 16 ≤ L/3 by linarith) x 0
  rw [show L/3/6 = L/18 by ring] at h
  have hp : 0 ≤ sectionF f y x := Finset.prod_nonneg (s:=Finset.univ) fun i _ => hx i
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hp)

theorem frame_bound [SigmaFinite (ρ n)] (hp : PolarVolume n (ρ n))
    (hm : Matches d m) (hf : normed f) (hc : 1 ≤ C) (hn : 2 ≤ n)
    (master : Master d γ C) (lin : Unconditional d γ c)
    (hL : 48 ≤ L) (ht : 0 ≤ t) (hd : δ ≤ 1/4)
    (ha : Measurable φ)
    (hsmall : ENNReal.ofReal (exp (t*Count n)) * πN n (event n φ L z) ≤ 2)
    (hcost : envelope ρ m γ f q) :
    ∀ᵐ y ∂ρ n,
    ENNReal.ofReal t * (∫⁻ x, (regionEvent n φ L z δ).indicator
        (fun p => ENNReal.ofReal (sectionF f p.1 p.2)) (y,x) ∂πN n) ≤
      (ENNReal.ofReal (C*L^(α γ)) * ENNReal.ofReal ((2:ℝ)^|γ|)) * costLift n f q y +
        (ENNReal.ofReal C * 4) * sampleTail n f (L/18) y +
          ENNReal.ofReal (3 / Count n) * sampleMass n f y := by
  filter_upwards [section_good hp hf.1,hp.positive,hcost n hn] with y h hy hs
  obtain ⟨hx,hi,hg⟩ := h
  by_cases hnear : y ∈ near δ
  case neg =>
    have h0 (x : Gas n) : (y,x) ∉ regionEvent n φ L z δ := fun e => hnear e.1
    have hz : (fun x => (regionEvent n φ L z δ).indicator
        (fun p => ENNReal.ofReal (sectionF f p.1 p.2)) (y,x)) = (fun _ => 0) :=
      funext fun x => indicator_of_notMem (h0 x) _
    rw [hz,lintegral_zero,mul_zero]
    exact bot_le
  have hA := event_meas n ha L z
  have he : (∫⁻ x, (regionEvent n φ L z δ).indicator
        (fun p => ENNReal.ofReal (sectionF f p.1 p.2)) (y,x) ∂πN n) =
      ∫⁻ x in event n φ L z, ENNReal.ofReal (sectionF f y x) ∂πN n := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hm : x ∈ event n φ L z
    · rw [indicator_of_mem (show (y,x) ∈ regionEvent n φ L z δ from ⟨hnear,hm⟩),
        indicator_of_mem hm]
    rw [indicator_of_notMem (show (y,x) ∉ regionEvent n φ L z δ from fun h => hm h.2),
      indicator_of_notMem hm]
  rw [he]
  have hnn : 0 ≤ᵐ[πN n] sectionF f y := hx.mono fun _ h =>
    Finset.prod_nonneg (s:=Finset.univ) fun i _ => h i
  have hu : y.2 ≤ 2 := by linarith [(abs_le.mp hnear.2).2]
  apply (test_unnormalized master lin hc hm hn hL _ hnn hi hg hA
    (fun _ h => h.1) t ht hsmall).trans
  rw [mul_assoc (ENNReal.ofReal (C*L^(α γ))),mul_assoc (ENNReal.ofReal C)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hs hy hu hx) bot_le)
    (mul_le_mul_of_nonneg_left (bill_le hL hnear hd hx) bot_le)) le_rfl

theorem integrated_budget [SigmaFinite (ρ n)] (hp : PolarVolume n (ρ n))
    (hm : Matches d m) (hf : normed f) (hc : 1 ≤ C) (hn : 2 ≤ n)
    (master : Master d γ C) (lin : Unconditional d γ c)
    (hL : 48 ≤ L) (ht : 0 ≤ t) (hd : δ ≤ 1/4)
    (ha : Measurable φ)
    (hsmall : ENNReal.ofReal (exp (t*Count n)) * πN n (event n φ L z) ≤ 2)
    (hcost : envelope ρ m γ f q) (hq : Measurable (Function.uncurry q))
    {D : ℝ} (hD : (∫⁻ v, ∫⁻ w, q v w) ≤ ENNReal.ofReal D)
    (hl : 1/2 ≤ expectation (ρ n) n f (regionEvent n φ L z δ)) :
    ENNReal.ofReal t * (1/2) ≤
      (ENNReal.ofReal (C * L^(α γ)) * ENNReal.ofReal ((2:ℝ)^|γ|)) *
        (4 * ENNReal.ofReal D) +
      (ENNReal.ofReal C * 4) * ENNReal.ofReal (mean f (high (L/18))) + ENNReal.ofReal (3 / Count n) := by
  let _ := gas_probability n
  have hT (i j : Idx n) : Measurable (fun p : Frame × Gas n =>
      two f q i j (physical p.1 p.2)) := (two_meas hf.1.meas hq i j).comp physical_meas
  have hW : (∫⁻ y, costLift n f q y ∂ρ n) ≤ 4 * ENNReal.ofReal D :=
    (pair_integral_le hp hf.1 q hq hT hn).trans (mul_le_mul_of_nonneg_left hD bot_le)
  have hM : Measurable (fun v : Gas n => ENNReal.ofReal (sample f v)) :=
    (sample_meas hf.1.meas).ennreal_ofReal
  have hB : Measurable (fun v : Gas n =>
      ENNReal.ofReal (high (L/18) (v 0) * sample f v)) :=
    (((high_measurable' _).comp (measurable_pi_apply (0:Idx n))).mul
      (sample_meas hf.1.meas)).ennreal_ofReal
  have h1 : (∫⁻ y, sampleMass n f y ∂ρ n) = 1 :=
    (frame_average hp _ hM).trans (hp.product _ hf.1)
  have h2 : (∫⁻ y, sampleTail n f (L/18) y ∂ρ n) = ENNReal.ofReal (mean f (high (L/18))) :=
    (frame_average hp _ hB).trans (hp.one f hf.1 _ (high_measurable' _)
      (fun v => by unfold high; split <;> positivity) (empirical_tail hf _))
  have hm1 : Measurable (sampleMass n f) :=
    (hM.comp physical_meas).lintegral_prod_right' (ν:=πN n)
  have hm2 : Measurable (sampleTail n f (L/18)) :=
    (hB.comp physical_meas).lintegral_prod_right' (ν:=πN n)
  have h := lintegral_mono_ae (frame_bound hp hm hf hc hn master lin hL ht hd ha hsmall hcost)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _
    (show Measurable (fun y => ENNReal.ofReal (3/Count n) * sampleMass n f y) from
      measurable_const.mul hm1),lintegral_add_right _
    (show Measurable (fun y => ENNReal.ofReal C * 4 * sampleTail n f (L/18) y) from
      measurable_const.mul hm2),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num :
      (4:ℝ≥0∞) ≠ ∞)), h2] at h
  exact (mul_le_mul_of_nonneg_left hl bot_le).trans
    (h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW bot_le) le_rfl) le_rfl))

end KacRelaxation.Soft
