-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.DiffProduct
public import KacRelaxation.Soft.JumpProduct
public import KacRelaxation.Soft.LocalMeas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {f : V → ℝ} {ρ : ℕ → Measure Frame} {m : Model} {γ : ℝ} {d : Data}

lemma boltz_meas (b : Profile) (hb : Measurable b) (hf : Measurable f) (γ : ℝ) :
    Measurable (Function.uncurry (boltz γ b f)) := by
  let _ : IsFiniteMeasure angular := by unfold angular; infer_instance
  let v := fun p : (V × V) × V => p.1.1
  let w := fun p : (V × V) × V => p.1.2
  have hd : Measurable (fun p => diss (f (v p) * f (w p))
      (f (post (v p) (w p) p.2) * f (post (v p) (w p) (-p.2)))) := by
    clear hb
    refine diss_meas ?_ ?_
    · unfold v w; fun_prop
    · unfold v w post; fun_prop
  have hw : Measurable (fun p => weight γ ‖v p-w p‖) := by
    unfold weight v w
    fun_prop
  have hc : Measurable (fun p => b (cosine (v p-w p) p.2)) := by
    refine hb.comp (show Measurable (fun p => cosine (v p-w p) p.2) from ?_)
    unfold cosine v w
    fun_prop
  exact (((hw.mul hc).mul hd).lintegral_prod_right' (ν:=angular)).div_const 2

lemma landau_pair_meas (g : V → V) (hg : Measurable g) (hf : Measurable f) (γ : ℝ) :
    Measurable (Function.uncurry (coulomb γ f g)) := by
  unfold Function.uncurry coulomb weight tangent
  fun_prop

def envelope (ρ : ℕ → Measure Frame) (m : Model) (γ : ℝ) (f : V → ℝ)
    (q : V → V → ℝ≥0∞) : Prop :=
  ∀ n, 2 ≤ n → ∀ᵐ y ∂ρ n, 0 < y.2 → y.2 ≤ 2 →
    (∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (physical y x i)) →
    production m γ (sectionF (n:=n) f y) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * costLift n f q y

lemma flux (hs : SobolevSlices ρ) (hf : Density volume f) (hm : Matches d m)
    (hg : γ ≤ 0) {D : ℝ≥0∞} (hd : nl m γ f < D) :
    ∃ q, Measurable (Function.uncurry q) ∧ (∫⁻ v, ∫⁻ w, q v w) < D ∧
      envelope ρ m γ f q := by
  cases m with
  | jump b =>
    have hb : Measurable b := by
      cases d with
      | grazing x y z => exact hm.1
      | diffusion => exact False.elim hm
    refine ⟨boltz γ b f,boltz_meas b hb hf.meas γ,?_,?_⟩
    · unfold boltz
      simp only [div_eq_mul_inv,lintegral_mul_const' _ _ (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ∞)]
      exact hd
    · intro n _
      exact ae_of_all _ fun _ hy hu hn => jump_section b hn hy hu hg
  | landau =>
    unfold nl diffusionNL at hd
    obtain ⟨g,hg'⟩ := iInf_lt_iff.mp hd
    obtain ⟨hr,hg'⟩ := iInf_lt_iff.mp hg'
    refine ⟨coulomb γ f g,landau_pair_meas g hr.1 hf.meas γ,?_,?_⟩
    · unfold coulomb
      simp only [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
      exact hg'
    · intro n hn
      filter_upwards [hs n hn f hf g hr] with y h
      obtain ⟨u,G,h1,h2,h3⟩ := h
      exact fun hy hu hx => diff_section g hx hy hu hg h1 h2 h3

end KacRelaxation.Soft
