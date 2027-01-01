-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TripleDrift

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n} {F G : Curve n}

private lemma pairing_smul_self (a : ℝ) (u : Gas n) :
    pairing (a • u) u = a * energy u := by
  simp only [pairing, energy, Pi.smul_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Finset.mul_sum]

private lemma heat_entropy_dt (h : Diffusion C) (hf : HeatPath C F)
    {t : ℝ} (ht : 0 < t) :
    C.dt (F * logarithm F) t =ᵐ[πN n]
      fun x => C.lap ((F * logarithm F) t) x -
        F t x * energy (C.grad (logarithm F t) x) := by
  have hlog := h.log F hf.1 hf.2.1
  filter_upwards [h.dt_mul F (logarithm F) hf.1 hlog t ht,
    h.dt_log F hf.1 hf.2.1 t ht,
    hf.2.2 t ht,
    h.lap_mul F (logarithm F) hf.1 hlog t ht,
    h.lap_log F hf.1 hf.2.1 t ht,
    h.grad_log F hf.1 hf.2.1 t ht] with x hdm hdl he hlm hll hg
  change C.dt F t x = C.lap (F t) x at he
  change C.dt (F * logarithm F) t x =
    C.lap ((F * logarithm F) t) x -
      F t x * energy (C.grad (logarithm F t) x)
  rw [hdm, hdl, he, hlm, hll, hg, pairing_smul_self]
  ring

theorem heat_entropy_deriv (h : Diffusion C) (hf : HeatPath C F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => H (πN n) (F s))
      (-(∫ x, F t x * energy (C.grad (logarithm F t) x) ∂πN n)) t := by
  let U := F * logarithm F
  have hlog := h.log F hf.1 hf.2.1
  have hU : C.regular U := h.mul F (logarithm F) hf.1 hlog
  have hd := h.test_derivative U (fun _ => 1) hU h.one.1 t ht
  obtain ⟨hi, hg⟩ := h.green U (fun _ => 1) hU h.one.1 t ht
  simp only [one_mul] at hd hi hg
  have hzero : (∫ x, C.lap (U t) x ∂πN n) = 0 := by
    calc
      _ = ∫ x, C.lap (fun _ => 1) x * U t x ∂πN n := hg
      _ = ∫ _ : Gas n, (0 : ℝ) ∂πN n := by
        apply integral_congr_ae
        filter_upwards [h.one.2] with x hx
        change C.lap (fun _ => 1) x = (0 : ℝ) at hx
        simp only [hx, zero_mul]
      _ = 0 := by simp
  have hgrad := h.grad_integrable F (logarithm F) hf.1 hlog t ht
  have hdt : (∫ x, C.dt U t x ∂πN n) =
      -(∫ x, F t x * energy (C.grad (logarithm F t) x) ∂πN n) := by
    calc
      _ = ∫ x, C.lap (U t) x -
          F t x * energy (C.grad (logarithm F t) x) ∂πN n :=
        integral_congr_ae (heat_entropy_dt h hf ht)
      _ = (∫ x, C.lap (U t) x ∂πN n) -
          (∫ x, F t x * energy (C.grad (logarithm F t) x) ∂πN n) :=
        integral_sub hi hgrad
      _ = _ := by rw [hzero, zero_sub]
  rw [hdt] at hd
  exact hd

private lemma relative_pairing (a : ℝ) (u v : Gas n) :
    2 * pairing (a • u) (u - v) - a * energy (u - v) =
      a * (energy u - energy v) := by
  simp only [pairing, energy, Pi.smul_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

theorem relative_heat (h : Diffusion C) (hf : HeatPath C F) (hg : HeatPath C G)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂πN n, C.dt (relative F G) t x =
      C.lap (relative F G t) x -
        F t x * energy (C.grad ((logarithm F - logarithm G) t) x) := by
  have hlf := h.log F hf.1 hf.2.1
  have hlg := h.log G hg.1 hg.2.1
  have hsub := h.sub (logarithm F) (logarithm G) hlf hlg
  unfold relative
  filter_upwards [
    h.dt_mul F (logarithm F - logarithm G) hf.1 hsub t ht,
    h.lap_mul F (logarithm F - logarithm G) hf.1 hsub t ht,
    h.dt_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.lap_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.grad_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.grad_log F hf.1 hf.2.1 t ht,
    h.dt_log F hf.1 hf.2.1 t ht,
    h.dt_log G hg.1 hg.2.1 t ht,
    h.lap_log F hf.1 hf.2.1 t ht,
    h.lap_log G hg.1 hg.2.1 t ht,
    hf.2.2 t ht, hg.2.2 t ht] with
    x hdtMul hlapMul hdtSub hlapSub hgradSub hgradF
      hdtLogF hdtLogG hlapLogF hlapLogG hheatF hheatG
  rw [hdtMul, hlapMul, hdtSub, hlapSub, hgradSub, hgradF,
    hdtLogF, hdtLogG, hlapLogF, hlapLogG, hheatF, hheatG]
  linarith only [relative_pairing (F t x)
    (C.grad (logarithm F t) x) (C.grad (logarithm G t) x)]

theorem cost_deriv (h : Diffusion C) (hf : HeatPath C F) (hg : HeatPath C G)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => cost (F s) (G s) weight) (costDerivative C (F t) (G t)) t := by
  let R := logarithm F - logarithm G
  have hr : C.regular R :=
    h.sub _ _ (h.log _ hf.1 hf.2.1) (h.log _ hg.1 hg.2.1)
  have hu := h.mul F R hf.1 hr
  have hd := h.test_derivative _ _ hu h.projection.1 t ht
  obtain ⟨hi,he⟩ := h.green _ _ hu h.projection.1 t ht
  have ha := h.grad_integrable _ R (h.mul _ _ h.projection.1 hf.1) hr t ht
  change Integrable (fun x => weight x * F t x * energy (C.grad (R t) x)) (πN n) at ha
  have hval : (∫ x, weight x * C.dt (F * R) t x ∂πN n) =
      costDerivative C (F t) (G t) := by
    calc
      _ = ∫ x, weight x * C.lap ((F * R) t) x -
          (weight x * F t x) * energy (C.grad (R t) x) ∂πN n := by
        apply integral_congr_ae
        filter_upwards [relative_heat h hf hg ht] with x hx
        change C.dt (F * R) t x = C.lap ((F * R) t) x -
          F t x * energy (C.grad (R t) x) at hx
        rw [hx, mul_sub, ← mul_assoc]
      _ = _ := by
        rw [integral_sub hi ha, he, costDerivative]
        congr 1
        · apply integral_congr_ae
          filter_upwards [h.projection.2] with x hx
          rw [hx]
          rfl
        · apply integral_congr_ae
          filter_upwards [h.grad_sub _ _ (h.log _ hf.1 hf.2.1)
            (h.log _ hg.1 hg.2.1) t ht] with x hx
          change C.grad (R t) x = _ at hx
          rw [hx]
          rw [mul_assoc]
          rfl
  rw [hval] at hd
  exact hd

end KacRelaxation.Triples
