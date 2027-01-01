-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {u w : V} {t p k : ℝ}

lemma Balanced.warm (hb : Balanced u w t p) : 0 < t := by linarith [hb.broad.1]
lemma Balanced.left (hb : Balanced u w t p) : 0 < 1-p := by linarith [hb.small]
lemma narrow_pos (p : ℝ) : 0 < narrow p := exp_pos _

lemma blend_sum {f g a : V → ℝ} (p : ℝ) (hf : hasMoment f a) (hg : hasMoment g a) :
    hasMoment (blend p f g) a ∧
      mean (blend p f g) a = (1-p)*mean f a + p*mean g a := by
  have h : (fun v => a v * blend p f g v) =
      fun v => (1-p)*(a v*f v)+p*(a v*g v) := by ext v; unfold blend; ring
  unfold mean hasMoment
  rw [h,integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  exact ⟨(hf.const_mul _).add (hg.const_mul _),rfl⟩

theorem normed_doublet (l : BellLaw) (hb : Balanced u w t p) :
    normed (blend p (bell u t) (bell w (narrow p))) := by
  let f := bell u t
  let g := bell w (narrow p)
  have hf := l.density u _ hb.warm
  have hg := l.density w _ (narrow_pos p)
  obtain ⟨h1,h1'⟩ := l.center u _ hb.warm
  obtain ⟨h2,h2'⟩ := l.center w _ (narrow_pos p)
  have hc : (fun v => blend p f g v • v) =
      fun v => (1-p) • (bell u t v • v) + p • (bell w (narrow p) v • v) := by
    ext v
    simp only [blend,f,g,add_smul,smul_smul]
  have hc1 : Integrable (fun v => (1-p) • (bell u t v • v)) := h1.smul (1-p)
  have hc2 : Integrable (fun v => p • (bell w (narrow p) v • v)) := h2.smul p
  have hi := density_integrable hf
  have hj := density_integrable hg
  refine ⟨⟨(measurable_const.mul hf.meas).add (measurable_const.mul hg.meas),?_,?_⟩,?_,?_,?_⟩
  · exact ae_of_all _ fun v => add_nonneg
      (mul_nonneg hb.left.le (bell_pos u hb.warm v).le)
      (mul_nonneg hb.pos.le (bell_pos w (narrow_pos p) v).le)
  · unfold blend
    rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
      hf.mass,hg.mass]
    ring
  · rw [hc]
    exact hc1.add hc2
  · rw [hc,integral_add hc1 hc2,integral_smul,integral_smul,h1',h2']
    exact hb.center
  have hh := (blend_sum (a:=fun v => ‖v‖^2) (f:=f) (g:=g) p
    (l.energy u _ hb.warm).1 (l.energy w _ (narrow_pos p)).1).2
  unfold mean f g at hh
  rw [(l.energy u _ hb.warm).2,(l.energy w _ (narrow_pos p)).2] at hh
  exact hh.trans hb.energy

theorem moment_doublet (l : BellLaw) (hk : 1 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ u w t p, Balanced u w t p → p * ‖w‖^(2*k) ≤ 1 →
      hasMoment (blend p (bell u t) (bell w (narrow p))) (power k) ∧
      mean (blend p (bell u t) (bell w (narrow p))) (power k) ≤ B := by
  obtain ⟨A,hA,h⟩ := l.moment k hk
  refine ⟨4*A,by positivity,?_⟩
  intro u w t p hb hc
  obtain ⟨hi,hm⟩ := h u t ⟨hb.warm,by linarith [hb.broad.2]⟩
  obtain ⟨hj,hn⟩ := h w (narrow p) ⟨narrow_pos _,by linarith [hb.thin]⟩
  obtain ⟨hx,hy⟩ := blend_sum p hi hj
  have hu : ‖u‖^(2*k) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) (by nlinarith [hb.close]) (by linarith)
  have hm' : mean (bell u t) (power k) ≤ 2*A := by nlinarith
  refine ⟨hx,hy.trans_le ?_⟩
  have hl := mul_le_mul_of_nonneg_left hm' hb.left.le
  have hr := mul_le_mul_of_nonneg_left hn hb.pos.le
  linarith only [hA,hl,hr,mul_le_mul_of_nonneg_left hc hA.le,mul_pos hb.pos hA]

end KacRelaxation.Soft
