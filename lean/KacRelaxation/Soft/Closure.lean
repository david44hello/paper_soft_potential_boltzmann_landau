-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.BoxBound
public import KacRelaxation.Soft.FatouH

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
variable {n : ℕ} {f : Gas n → ℝ} {γ C : ℝ} {m : Model} {d : Data}

def region (s : Set (Gas n)) (f : Gas n → ℝ) :=
  ∫ x in s, f x * log (f x) ∂πN n

lemma complement (L : ℝ) (hf : FiniteH (πN n) f) :
    h (πN n) f = outsideH L f + region (bad L n)ᶜ f / Count n := by
  unfold h H outsideH region
  rw [← add_div,integral_add_compl (Peel.bad_meas L n) hf]

theorem passage (hl : RefreshLaw) (s : Set (Gas n)) (hs : MeasurableSet s)
    (A B L : ℝ) (ha : 0 ≤ A) (hf : Good f) (hd : production m γ f ≠ ∞)
    (h : ∀ g : Gas n → ℝ, Density (πN n) g → Peel.invariant g → (∃ M, Boxed g M) →
      production m γ g ≠ ∞ →
      region s g / Count n ≤ A * (production m γ g).toReal + B * avg g (high L)) :
    IntegrableOn (fun x => f x * log (f x)) s (πN n) ∧
    region s f / Count n ≤ A * (production m γ f).toReal + B * avg f (high L) := by
  let _ := gas_probability n
  obtain ⟨g,c,ht,hc,havg,hg⟩ := regularize hl m γ hf
  have hN : 0 < Count n := by unfold Count; positivity
  let D := (production m γ f).toReal
  let b := fun k => (A * (c k * D) + B * avg (g k) (high L)) * Count n
  have hb : Tendsto b atTop (𝓝 ((A * D + B * avg f (high L)) * Count n)) := by
    have hx := ((tendsto_const_nhds (x:=A)).mul (hc.mul (tendsto_const_nhds (x:=D)))).add
      ((tendsto_const_nhds (x:=B)).mul (havg L))
    rw [one_mul] at hx
    exact hx.mul tendsto_const_nhds
  suffices IntegrableOn (fun x => f x * log (f x)) s (πN n) ∧
      region s f ≤ (A * D + B * avg f (high L)) * Count n from
    ⟨this.1,(div_le_iff₀ hN).mpr this.2⟩
  apply entropy_fatou s hs f hf.1 g b _ ht hb
  filter_upwards [hg] with k hk
  obtain ⟨hp,hg',hi,⟨M,hM⟩,hu⟩ := hk
  have hz := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=c k)) hd
  have hr := ENNReal.toReal_mono hz hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at hr
  have hbound := h (g k) hg' hi ⟨M,hM⟩ (ne_top_of_le_ne_top hz hu)
  exact ⟨hg',hM.entropy,(div_le_iff₀ hN).mp
    (hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hr ha) le_rfl))⟩

theorem master_pass (hl : RefreshLaw) (hC : 1 ≤ C) (hbox : BoxMaster d γ C) :
    Master d γ C := by
  intro m hm n hn f hf hi hd L hL
  have hp : 0 < C := by linarith
  have hL' : 0 < L := by linarith
  rw [complement L hi, add_assoc]
  refine add_le_add le_rfl (passage hl _ (Peel.bad_meas L n).compl
    (C * L^(α γ)) C (L/3) (by positivity) hf hd ?_).2
  rintro g hg hs ⟨M,hM⟩ hd'
  let _ := gas_probability n
  have h := hbox m hm n hn g hg hs ⟨M,hM⟩ hd' L hL
  rw [complement L hM.entropy, add_assoc] at h
  exact le_of_add_le_add_left h

lemma linear_pass (hl : RefreshLaw) (hC : 1 ≤ C) (hbox : BoxLinear d γ C)
    (hm : Matches d m) (hn : 2 ≤ n) (hf : Good f) (hd : production m γ f ≠ ∞) :
    FiniteH (πN n) f ∧ h (πN n) f ≤ C * Count n^(α γ) * (production m γ f).toReal := by
  have hp : 0 < C := by linarith
  have hN : 0 < Count n := by unfold Count; positivity
  have hi := passage hl Set.univ MeasurableSet.univ (C * Count n^(α γ)) 0 0
    (by positivity) hf hd
  have hb : ∀ g : Gas n → ℝ, Density (πN n) g → Peel.invariant g → (∃ M, Boxed g M) →
      production m γ g ≠ ∞ →
      region Set.univ g / Count n ≤ C * Count n^(α γ) * (production m γ g).toReal +
        0 * avg g (high 0) := by
    intro g hg hs hb hd'
    simpa only [region,Measure.restrict_univ,zero_mul,add_zero,h,H] using
      hbox m hm n hn g hg hs hb hd'
  simpa only [FiniteH,IntegrableOn,region,Measure.restrict_univ,zero_mul,add_zero,h,H] using hi hb

theorem master_static (inputs : SurfaceInputs) (three : ThreeGoal) : MasterGoal := by
  intro d γ hg
  obtain ⟨C,hC,hbox⟩ := (box_bounds inputs three hg).1
  exact ⟨C,hC,master_pass inputs.refresh hC hbox⟩

theorem unconditional (inputs : SurfaceInputs) (three : ThreeGoal) :
    UnconditionalGoal := by
  intro d γ hg
  obtain ⟨C,hC,hbox⟩ := (box_bounds inputs three hg).2
  obtain ⟨a,b,c,ha,_,hc,h3⟩ := three d hg.1
  let K := max C (c * (18:ℝ)^(|γ|/2))
  have hk : 1 ≤ K := hC.trans (le_max_left ..)
  have hk' : 0 < K := by linarith
  refine ⟨K⁻¹,by positivity,?_⟩
  intro m hm n hn f hf hd
  have hN : 1 ≤ Count n := by unfold Count; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hn' : 0 < Count n := by linarith
  have hp : 1 ≤ Count n^(α γ) := one_le_rpow hN (by unfold α; positivity)
  have hbound : FiniteH (πN n) f ∧
      h (πN n) f ≤ K * Count n^(α γ) * (production m γ f).toReal := by
    rcases eq_or_lt_of_le hn with h1|h1
    · subst n
      obtain ⟨hi,hl⟩ := three_linear hg.2.1 ha hc h3 m hm f hf hd
      exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right ..) (le_mul_of_one_le_right hk'.le hp)) ENNReal.toReal_nonneg)⟩
    obtain ⟨hi,hl⟩ := linear_pass inputs.refresh hC hbox hm h1 hf hd
    exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) ENNReal.toReal_nonneg)⟩
  refine ⟨hbound.1,?_⟩
  rw [Real.rpow_neg hn'.le,← mul_inv,inv_mul_le_iff₀ (by positivity)]
  exact hbound.2

end KacRelaxation.Soft
