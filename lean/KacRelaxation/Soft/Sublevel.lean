-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LineSublevel

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Metric

/-- Rogers, Lemma 1, with an unspecified constant depending on the order.
We use only smooth functions, because the maps in this proof are analytic. -/
def DividedDifferences :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
    ∀ (a b D s : ℝ), a < b → 0 < D → 0 < s →
    ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x ∈ Ioo a b, D ≤ |iteratedDeriv n f x|) →
      volume ({x | |f x| ≤ s} ∩ Ioo a b) ≤
        ENNReal.ofReal (C * (s / D)^(1/(n:ℝ)))

theorem sublevel (rogers : DividedDifferences) : Shell.IntervalSublevel := by
  intro n hn d hd
  obtain ⟨C,hC,h⟩ := rogers n hn
  refine ⟨C / d^(1/(n:ℝ)),by positivity,?_⟩
  intro δ hδ g hg hderiv r hr _
  have hc : ContDiff ℝ (⊤ : ℕ∞) g := by
    apply contDiff_iff_contDiffAt.mpr
    exact fun x => (hg x).contDiffAt
  have heq' : closedBall (0:ℝ) δ = Icc (-δ) δ := by
    ext x
    simp [Metric.mem_closedBall,abs_le]
  have hi := h (-δ) δ d (r^n) (by linarith) hd (pow_pos hr _) g hc
    (fun x hx => hderiv x (by rw [heq']; exact Ioo_subset_Icc_self hx))
  have he : (r^n / d)^(1/(n:ℝ)) = r / d^(1/(n:ℝ)) := by
    rw [Real.div_rpow (by positivity) hd.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]
  rw [he,← mul_div_assoc, mul_comm C r, mul_div_assoc, mul_comm r] at hi
  rw [heq']
  have hs : {x | |g x| < r^n} ⊆ {x | |g x| ≤ r^n} := by
    intro x hx
    exact (show |g x| < r^n from hx).le
  refine le_trans (measure_mono (inter_subset_inter hs Subset.rfl)) ?_
  have heq : Icc (-δ) δ =ᵐ[volume] Ioo (-δ) δ := Ioo_ae_eq_Icc.symm
  refine (measure_congr ?_).le.trans hi
  filter_upwards [heq] with x hx
  exact and_congr_right' hx

end KacRelaxation.Soft
