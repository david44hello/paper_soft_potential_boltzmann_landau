-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem cross_diss {f g : V → ℝ} {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (hl : ∀ v, 0 ≤ log (blend p f g v) - log ((1-p)*f v) ∧
      log (blend p f g v) - log ((1-p)*f v) ≤ 20/p)
    (v w y z : V) (he : f v * f w = f y * f z) (he' : g v * g w = g y * g z) :
    diss (blend p f g v * blend p f g w) (blend p f g y * blend p f g z) ≤
      ENNReal.ofReal 40 * (ENNReal.ofReal (cross f g v w) + ENNReal.ofReal (cross f g y z)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hu
  have hbase (a : V) : 0 < (1-p) * f a := mul_pos hq (hf a)
  have hb (a : V) : 0 < blend p f g a :=
    add_pos (hbase a) (mul_pos hp (hg a))
  have hc (a b : V) : 0 ≤ cross f g a b :=
    (add_pos (mul_pos (hf a) (hg b)) (mul_pos (hg a) (hf b))).le
  have hprod (a b : V) :
      blend p f g a * blend p f g b =
        (1-p)^2 * (f a * f b) + p^2 * (g a * g b) +
          (1-p)*p * cross f g a b := by
    unfold blend cross
    ring
  have hdiff :
      blend p f g v * blend p f g w - blend p f g y * blend p f g z =
        (1-p)*p * (cross f g v w - cross f g y z) := by
    rw [hprod v w, hprod y z, he, he']
    ring
  have hcoeff : (1-p)*p ≤ p := by
    calc
      (1-p)*p ≤ 1*p := mul_le_mul_of_nonneg_right (sub_le_self _ hp.le) hp.le
      _ = p := one_mul p
  have hcross :
      |cross f g v w - cross f g y z| ≤ cross f g v w + cross f g y z := by
    apply abs_le.mpr
    constructor
    · linarith only [hc v w]
    · linarith only [hc y z]
  have habs :
      |blend p f g v * blend p f g w - blend p f g y * blend p f g z| ≤
        p * (cross f g v w + cross f g y z) := by
    rw [hdiff, abs_mul, abs_of_nonneg (mul_pos hq hp).le]
    exact mul_le_mul hcoeff hcross (abs_nonneg _) hp.le
  have hlogbase :
      log ((1-p)*f v) + log ((1-p)*f w) =
        log ((1-p)*f y) + log ((1-p)*f z) := by
    rw [← Real.log_mul (hbase v).ne' (hbase w).ne',
      ← Real.log_mul (hbase y).ne' (hbase z).ne',
      mul_mul_mul_comm (1-p) (f v) (1-p) (f w),
      mul_mul_mul_comm (1-p) (f y) (1-p) (f z), he]
  have hlog :
      |log (blend p f g v * blend p f g w) -
        log (blend p f g y * blend p f g z)| ≤ 40/p := by
    rw [Real.log_mul (hb v).ne' (hb w).ne',
      Real.log_mul (hb y).ne' (hb z).ne',
      show (40 : ℝ)/p = 20/p + 20/p by ring]
    apply abs_le.mpr
    constructor
    · linarith only [hlogbase, (hl v).1, (hl w).1, (hl y).2, (hl z).2]
    · linarith only [hlogbase, (hl v).2, (hl w).2, (hl y).1, (hl z).1]
  have hn : ¬ (blend p f g v * blend p f g w = 0 ∨
      blend p f g y * blend p f g z = 0) :=
    not_or.mpr ⟨(mul_pos (hb v) (hb w)).ne', (mul_pos (hb y) (hb z)).ne'⟩
  rw [diss, if_neg hn]
  split
  · exact bot_le
  · rw [← ENNReal.ofReal_add (hc v w) (hc y z),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 40)]
    apply ENNReal.ofReal_le_ofReal
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul habs hlog (abs_nonneg _)
      (mul_nonneg hp.le (add_nonneg (hc v w) (hc y z)))).trans ?_
    apply le_of_eq
    calc
      p * (cross f g v w + cross f g y z) * (40/p) =
          (40/p * p) * (cross f g v w + cross f g y z) := by ring
      _ = 40 * (cross f g v w + cross f g y z) := by
        rw [div_mul_cancel₀ _ hp.ne']

end KacRelaxation.Soft
