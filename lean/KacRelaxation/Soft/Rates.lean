-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolyProfile
public import KacRelaxation.Soft.ExpProfile
public import KacRelaxation.Soft.PolyD
public import KacRelaxation.Soft.RatePower
public import KacRelaxation.Soft.RateExp

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {d : Data} {m : Model} {γ k p A C c : ℝ} {ck : ℝ → ℝ} {B : ℝ → ℝ → ℝ}

lemma polynomial_of_windows (hstat : Static d γ C c ck B) (hm : Matches d m)
    (hk : 1 < k) (law : EntropyLaw m γ) (control : PolySizeControl m γ k p A)
    {K : ℝ}
    (hu : ∀ H z W D Z M, ProfileBound H z W Z M p → Dissipates H D →
      PowerD H z W D (ck k) (δ γ k) →
      ∀ t, 0 ≤ t → H t ≤ K * Z * M * (1+t)^(-(1/δ γ k-p))) :
    Polynomial m γ k (1/δ γ k-p) (K*A) := by
  intro n hn F hsol hf t ht
  let _ := gas_probability n
  have hbase (hi : FiniteH (πN n) (F 0)) := law.2 n hn F hsol hf hi
  constructor
  · intro hi
    obtain ⟨hs,hd⟩ := hbase hi
    have hp := (control n hn F hsol hf hi).1
    have hq := particle_power (D := fun s => production m γ (F s)) (d := δ γ k) (c := ck k)
      hp.pos hp (by
        intro s h hD
        obtain ⟨hG,hI,_⟩ := hs s h
        exact (hstat m hm n hn _ hG hI hD).2.1 k hk |>.2)
    refine ⟨(hs t ht).2.1,?_⟩
    rw [mul_right_comm K A]
    exact hu _ _ _ _ _ _ hp hd hq t ht
  · intro L hL hcap
    have hi := finite_of_bdd hf.1 ⟨_,hcap⟩
    obtain ⟨hs,hd⟩ := hbase hi
    have hp := (control n hn F hsol hf hi).2 L hL hcap
    have hq := particle_power (D := fun s => production m γ (F s)) (d := δ γ k) (c := ck k)
      hp.pos hp (by
        intro s h hD
        obtain ⟨hG,hI,hK⟩ := hs s h
        exact ((hstat m hm n hn _ hG hI hD).1 L hL (hK L hL hcap)).2.1 k hk)
    refine ⟨(hs t ht).2.1,?_⟩
    rw [mul_right_comm K A]
    exact hu _ _ _ _ _ _ hp hd hq t ht

lemma gaussian_of_windows (hstat : Static .diffusion γ C c ck B)
    (law : EntropyLaw .landau γ) (control : GaussianSizeControl γ A)
    {K r : ℝ}
    (hu : ∀ H z W D Z M, ProfileBound H z W Z M 1 → Dissipates H D →
      ExpD H z W D c ((2+|γ|)/2) starA (B 2 starA) →
      ∀ t, 0 ≤ t → H t ≤ K * Z * M * exp (-r*t^(1/(1+(2+|γ|)/2)))) :
    Stretched γ (K*A) r := by
  intro n hn F hsol hf t ht
  let _ := gas_probability n
  have hbase (hi : FiniteH (πN n) (F 0)) := law.2 n hn F hsol hf hi
  have ha : 0 < starA := by norm_num [starA]
  have hb : (2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num,le_rfl⟩
  have he : 2/(4+|γ|) = 1/(1+(2+|γ|)/2) := by field_simp <;> ring
  dsimp only
  rw [he]
  constructor
  · intro hi
    obtain ⟨hs,hd⟩ := hbase hi
    have hp := (control n hn F hsol hf hi).1
    have hq := particle_exponential (H := entropy F) (W := fun s => expSize (F s) 2 starA)
      (D := fun s => production .landau γ (F s)) (d := (2+|γ|)/2)
      (a := starA) (K := B 2 starA) (c := c) hp.pos (by
        intro s h hD hH
        obtain ⟨hG,hI,_⟩ := hs s h
        exact (hstat .landau trivial n hn _ hG hI hD).2.2 2 starA hb ha |>.2 hH)
    refine ⟨(hs t ht).2.1,?_⟩
    rw [mul_right_comm K A]
    exact hu _ _ _ _ _ _ hp hd hq t ht
  · intro L hL hcap
    have hi := finite_of_bdd hf.1 ⟨_,hcap⟩
    obtain ⟨hs,hd⟩ := hbase hi
    have hp := (control n hn F hsol hf hi).2 L hL hcap
    have hq := particle_exponential (H := entropy F)
      (W := fun s => (1+L) * avg (F s) (expo 2 starA))
      (D := fun s => production .landau γ (F s)) (d := (2+|γ|)/2)
      (a := starA) (K := B 2 starA) (c := c) hp.pos (by
        intro s h hD hH
        obtain ⟨hG,hI,hK⟩ := hs s h
        exact ((hstat .landau trivial n hn _ hG hI hD).1 L hL (hK L hL hcap)).2.2
          2 starA hb ha hH)
    refine ⟨(hs t ht).2.1,?_⟩
    rw [mul_right_comm K A]
    exact hu _ _ _ _ _ _ hp hd hq t ht

def EvolutionInput :=
  ∀ d m γ, Valid d → Matches d m → weakAngle m → γ ∈ Icc (-2:ℝ) 0 →
    EntropyLaw m γ

def MomentInput :=
  ∀ d γ k Λ, Valid d → γ ∈ Icc (-2:ℝ) 0 → 2 + |γ|/2 < k → 0 < Λ →
    ∃ A : ℝ, 0 < A ∧ ∀ m, Matches d m → weakAngle m → sinBound Λ m →
      PolyGrowth m γ k 1 A ∧ (γ = 0 → PolyGrowth m γ k 0 A)

def GaussianInput :=
  ∀ γ ∈ Icc (-2:ℝ) 0, ∃ A : ℝ, 0 < A ∧ GaussianGrowth γ A

theorem polynomial_of_inputs (st : StaticGoal) (law : EvolutionInput) (mom : MomentInput) :
    PolynomialGoal := by
  intro d γ k Λ hv hg hk hl
  have hr : Range d γ := by
    refine ⟨hv,hg.2,?_⟩
    cases d <;> dsimp <;> linarith [hg.1]
  obtain ⟨C,c,ck,B,⟨_,_,hck,_⟩,hs⟩ := st d γ hr
  obtain ⟨A,hA,hgrowth⟩ := mom d γ k Λ hv hg hk hl
  have hk1 : 1 < k := by linarith [abs_nonneg γ]
  have hd := delta_pos γ hk1
  have ha := alpha_pos γ
  have he : 1/δ γ k = (k-1)/α γ := by rw [δ,one_div,inv_div]
  have hgt : 1 < 1/δ γ k := by
    rw [he,lt_div_iff₀ ha,α]
    linarith
  obtain ⟨K,hK,hu⟩ := normalized_poly (hck k hk1) hd zero_le_one hgt
  obtain ⟨J,hJ,hz⟩ := normalized_poly (hck k hk1) hd le_rfl (zero_lt_one.trans hgt)
  refine ⟨K*(1+2*A),J*(1+2*A),by positivity,by positivity,?_⟩
  intro m hm hw hb
  have hE := law d m γ hv hm hw hg
  obtain ⟨hp,hp'⟩ := hgrowth m hm hw hb
  refine ⟨hE.1,?_,?_⟩
  · rw [show polyRate γ k = 1/δ γ k-1 by
          rw [he,polyRate]; field_simp; unfold α; ring]
    exact polynomial_of_windows hs hm hk1 hE (polynomial_profile hk1 zero_le_one hA hE hp) hu
  · intro h
    have hz' := polynomial_of_windows hs hm hk1 hE (polynomial_profile hk1 le_rfl hA hE (hp' h)) hz
    rw [he,h,α] at hz'
    subst γ
    simpa using hz'

theorem stretched_of_inputs (st : StaticGoal) (law : EvolutionInput) (mom : GaussianInput) :
    StretchedGoal := by
  intro γ hg
  have hr : Range .diffusion γ := ⟨trivial,hg.2,show -3 ≤ γ by linarith [hg.1]⟩
  obtain ⟨C,c,ck,B,⟨_,hc,_,hB⟩,hs⟩ := st .diffusion γ hr
  obtain ⟨A,hA,hg'⟩ := mom γ hg
  have hE := law .diffusion .landau γ trivial trivial trivial hg
  have hh := gaussian_profile hA hE hg'
  obtain ⟨K,r,hK,hR,hu⟩ := normalized_exp hc (show 0 < (2+|γ|)/2 by positivity) zero_le_one
    (by norm_num [starA] : 0 < starA) (hB 2 starA (by norm_num) (by norm_num [starA]))
  exact ⟨hE.1,K*(1+2*A),r,by positivity,hR,gaussian_of_windows hs hE hh hu⟩

end KacRelaxation.Soft
