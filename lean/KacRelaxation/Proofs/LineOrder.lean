-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SliceJacobian

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option maxHeartbeats 900000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma derivative_family {g : F × ℝ → ℝ} (hg : ∀ p, AnalyticAt ℝ g p)
    (k : ℕ) (p : F × ℝ) :
    AnalyticAt ℝ (fun s => iteratedDeriv k (fun t => g (s.1,t)) s.2) p := by
  induction k generalizing p with
  | zero => simpa only [iteratedDeriv_zero] using hg p
  | succ k ih =>
    let h := fun s : F × ℝ => iteratedDeriv k (fun t => g (s.1,t)) s.2
    have he (s : F × ℝ) :
        iteratedDeriv (k+1) (fun t => g (s.1,t)) s.2 = fderiv ℝ h s (0,1) := by
      rw [iteratedDeriv_succ]
      have hh : DifferentiableAt ℝ h s := (ih s).differentiableAt
      exact (hh.hasFDerivAt.comp s.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s.1 s.2)).hasDerivAt.deriv
    simp_rw [he]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : F),(1:ℝ))).analyticAt _).comp (ih p).fderiv

lemma analytic_finite_order {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t) (h : f 1 ≠ 0) :
    ∃ k : ℕ, iteratedDeriv k f 0 ≠ 0 := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ha
    have hf' : AnalyticOnNhd ℝ f univ := fun t _ => hf t
    have hzero : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ := fun _ _ => analyticAt_const
    have he : f = fun _ => (0:ℝ) := hf'.eq_of_eventuallyEq hzero
      (z₀ := 0) (analyticOrderAt_eq_top.mp ha)
    exact h (congrFun he 1)
  refine ⟨analyticOrderNatAt f 0,?_⟩
  exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf 0)).mp
    (Nat.cast_analyticOrderNatAt htop).symm).2

def lineFamily (g : F × E → ℝ) (v : ℝ →L[ℝ] E) (s : (F × E) × ℝ) : ℝ :=
  g (s.1.1,s.1.2 + v s.2)

lemma analytic_lineFamily {g : F × E → ℝ} (hg : ∀ p, AnalyticAt ℝ g p)
    (v : ℝ →L[ℝ] E) (p : (F × E) × ℝ) : AnalyticAt ℝ (lineFamily g v) p := by
  exact (hg _).comp (f := fun s : (F × E) × ℝ => (s.1.1,s.1.2 + v s.2))
    ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add
      ((v.analyticAt _).comp analyticAt_snd)))

/-- On the line from a to 0 there is always a finite-order witness. -/
lemma line_order {g : F × E → ℝ} {x : F} (hg : ∀ p, AnalyticAt ℝ g p) (hx : g (x,0) ≠ 0)
    (a : E) : ∃ (v : ℝ →L[ℝ] E) (k : ℕ),
      iteratedDeriv k (fun t => g (x,a + v t)) 0 ≠ 0 := by
  let v := (ContinuousLinearMap.id ℝ ℝ).smulRight (-a)
  refine ⟨v,analytic_finite_order ?_ ?_⟩
  · intro t
    exact (analytic_lineFamily hg v ((x,a),t)).comp (f := fun s => ((x,a),s))
      (analyticAt_const.prod analyticAt_id)
  · simpa [v] using hx

lemma line_control {g : F × E → ℝ} {x : F} (hg : ∀ p, AnalyticAt ℝ g p)
    (hx : g (x,0) ≠ 0) (a : E) :
    ∃ (v : ℝ →L[ℝ] E) (k : ℕ) (d δ : ℝ), 0 < d ∧ 0 < δ ∧
      ∀ᶠ y in 𝓝 x, ∀ z ∈ Metric.closedBall a δ, ∀ u ∈ Metric.closedBall (0:ℝ) δ,
        ∀ t ∈ Metric.closedBall (0:ℝ) δ,
        d ≤ |iteratedDeriv k (fun s => g (y,z - v u + v s)) t| := by
  obtain ⟨v,k,hk⟩ := line_order hg hx a
  let D := fun s : (F × E) × ℝ =>
    iteratedDeriv k (fun t => g (s.1.1,s.1.2 + v t)) s.2
  have hD : Continuous D := continuous_iff_continuousAt.mpr
    (fun p => (derivative_family (analytic_lineFamily hg v) k p).continuousAt)
  let P := fun s : (F × E) × ℝ × ℝ => |D ((s.1.1,s.1.2 - v s.2.1),s.2.2)|
  have hp : Continuous P := (hD.comp (by fun_prop :
    Continuous (fun s : (F × E) × ℝ × ℝ => ((s.1.1,s.1.2 - v s.2.1),s.2.2)))).abs
  let p := ((x,a),(0:ℝ),(0:ℝ))
  have hpos : 0 < P p := by simpa [P,D,p] using abs_pos.mpr hk
  obtain ⟨d,hd,hd'⟩ := exists_between hpos
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hp.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hd'))
  refine ⟨v,k,d,δ,hd,hδ,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hδ] with y hy
  intro z hz u hu t ht
  have hmem : ((y,z),u,t) ∈ Metric.closedBall p δ := by
    simpa only [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,p] using
      And.intro (And.intro hy hz) (And.intro hu ht)
  exact le_of_lt (show d < P ((y,z),u,t) from hsub hmem)

end Shell

end KacRelaxation
