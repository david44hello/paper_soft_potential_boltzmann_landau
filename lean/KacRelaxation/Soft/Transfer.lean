-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cap
public import KacRelaxation.Proofs.RootGap
public import KacRelaxation.Proofs.PruneGas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma W_finite {G : X → ℝ} (hf : Density μ G) (z : ℝ) {g : X → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    W (root G z) g ≠ ∞ := by
  let _ := gas_probability 1
  have hu : Integrable (fun x => 2 * G x + 2 * z^2) μ :=
    ((density_integrable hf).const_mul 2).add (integrable_const _)
  refine ne_top_of_le_ne_top (show (∫⁻ x, ENNReal.ofReal (2 * G x + 2*z^2) ∂μ) ≠ ∞ from
    by rw [← ofReal_integral_eq_lintegral_ofReal hu
         (by filter_upwards [hf.nonneg] with x hx; dsimp; positivity)]
       exact ENNReal.ofReal_ne_top) ?_
  apply lintegral_mono_ae
  filter_upwards [hf.nonneg] with x hx
  refine (mul_le_of_le_one_right' (hg x)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold root
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√(G x) + z)]

lemma Q_le_one {g : X → ℝ≥0∞} (hg : Test g) (e : Edge) (x : X) : Q e g x ≤ 1 := by
  let _ := angle_probability
  have _ : IsProbabilityMeasure (refresh e x) :=
    (Measure.isProbabilityMeasure_map_iff (Shell.change_meas _ _ x).aemeasurable).mpr angle_probability
  exact (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) hg.2).trans (by simp)

lemma real_cap {G : X → ℝ} (hf : Density μ G) (z : ℝ) (e : Edge)
    {g : X → ℝ≥0∞} (hg : Test g) {r L : ℝ} (hl : 0 ≤ L)
    {D : ℝ≥0∞} (hd : D ≠ ∞)
    (hJ : jumpSq e (root G z) r ≤ ENNReal.ofReal L * D)
    (hs : ENNReal.ofReal ((1 - cos r)/2) * W (root G z) g ≤
      2 * jumpSq e (root G z) r + 2 * W (root G z) (Q e g)) :
    (1 - cos r)/2 * (W (root G z) g).toReal ≤
      2 * (L * D.toReal) + 2 * (W (root G z) (Q e g)).toReal := by
  have hw := W_finite hf z (Q_le_one hg e)
  have hh := hs.trans (add_le_add (mul_le_mul_right hJ 2) le_rfl)
  have h1 : 2 * (ENNReal.ofReal L * D) ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)
  have h2 : 2 * W (root G z) (Q e g) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hw
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) hh
  rw [ENNReal.toReal_add h1 h2] at hh'
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal
    (show 0 ≤ (1 - cos r)/2 by linarith [Real.cos_le_one r]), ENNReal.toReal_ofNat] using hh'

lemma variance_control (gap : MaxwellGap) {d : Data} {ν θ K : ℝ}
    (small : Small d ν θ K) (hk : 0 < K) (ht : 0 < θ) (ht' : θ ≤ 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ m, Matches d m → ∀ G : X → ℝ, Density μ G → raw m 0 1 G ≠ ∞ →
      (∫ x, (root G 1 x)^2 ∂μ) ≤ P * (raw m 0 1 G).toReal := by
  let _ := gas_probability 1
  obtain ⟨P,hP,hgap⟩ := gap θ ht ht'
  refine ⟨2 * P * (K*θ^(2+ν)),by positivity,?_⟩
  intro m hm G hf hd
  let L := K * θ^(2+ν)
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ (e : Edge) : jumpSq e (fun x => √(G x)) θ ≤
      ENNReal.ofReal (L * (raw m 0 1 G).toReal) := by
    rw [ENNReal.ofReal_mul hL,ENNReal.ofReal_toReal hd]
    have hroot : root G 0 = (fun x => √(G x)) := by ext; simp [root]
    simpa only [hroot,L] using small m hm G hf e 0 θ ht le_rfl
  have hi : Integrable (fun x => √(G x)^2) μ := by
    refine (density_integrable hf).congr ?_
    filter_upwards [hf.nonneg] with x hx
    exact (Real.sq_sqrt hx).symm
  have hu := hgap _ hf.meas.sqrt hi _ (mul_nonneg hL ENNReal.toReal_nonneg) hJ
  apply (root_variance hf).2.trans
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold L; ring)

end KacRelaxation.Soft
