-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Contract
public import KacRelaxation.Soft.LocalMeas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {b : Profile} {f : Gas n → ℝ} {i j : Idx n}

def joint (b : Profile) (γ : ℝ) (i j : Idx n)
    (f : Gas n → ℝ) (q : ℝ → ℝ → ℝ≥0∞) (p : Gas n × V) :=
  weight γ ‖p.1 i - p.1 j‖ * b (cosine (p.1 i - p.1 j) p.2) *
    q (f p.1) (f (changePair i j p.1 p.2))

def squared (x y : ℝ) := ENNReal.ofReal ((x-y)^2)

lemma joint_meas (l : RefreshLaw) (h : i ≠ j) (γ : ℝ) (hb : Measurable b)
    (hf : Measurable f) {q : ℝ → ℝ → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) :
    Measurable (joint b γ i j f q) := by
  have hc := (l n i j h).measurable
  have hz : Measurable (fun p : Gas n × V => p.1 i - p.1 j) := by clear hb; fun_prop
  have hcos : Measurable (fun p : Gas n × V =>
      cosine (p.1 i - p.1 j) p.2) := by clear hb; unfold cosine; fun_prop
  exact ((hz.norm.ennreal_ofReal.pow_const γ).mul (hb.comp hcos)).mul
    (hq.comp ((hf.comp measurable_fst).prodMk (hf.comp hc)))

lemma diss_joint (l : RefreshLaw) (h : i ≠ j) (γ : ℝ) (hb : Measurable b)
    (hf : Measurable f) : Measurable (joint b γ i j f diss) :=
  joint_meas l h γ hb hf (diss_meas measurable_fst measurable_snd)

lemma jump_joint (l : RefreshLaw) (h : i ≠ j) (γ : ℝ) (hb : Measurable b)
    (hf : Measurable f) :
    jumpPair b γ 1 f i j = ∫⁻ p, joint b γ i j f diss p ∂(πN n).prod angular := by
  let _ := angle_probability
  rw [lintegral_prod _ (diss_joint l h γ hb hf).aemeasurable]
  simp only [joint,jumpPair,one_mul]

lemma both_nonneg (l : RefreshLaw) (h : i ≠ j) (hf : 0 ≤ᵐ[πN n] f) :
    ∀ᵐ p : Gas n × V ∂(πN n).prod angular, 0 ≤ f p.1 ∧ 0 ≤ f (changePair i j p.1 p.2) := by
  let _ := angle_probability
  exact (Measure.quasiMeasurePreserving_fst.ae hf).and
    ((l n i j h).quasiMeasurePreserving.ae hf)

end KacRelaxation.Soft
