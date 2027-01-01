-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000

theorem edge_on_shell {x : Gas n} (hx : x ∈ shellSet n) (e : Label n) (B : Frame) (A : Op) :
    edgeChart e B A x ∈ shellSet n := by
  let v := angleOp A (B (deltaMap e x))
  have hv : ‖v‖ = ‖deltaMap e x‖ :=
    (angleOp_norm A _).trans (B.norm_map _)
  change replaceDelta e x v ∈ shellSet n
  by_cases h : deltaMap e x = 0
  · have h0 : v = 0 := norm_eq_zero.mp (by rw [hv,h,norm_zero])
    simpa only [replaceDelta,h,h0,sub_zero,map_zero,add_zero] using hx
  have ht := norm_pos_iff.mpr h
  let u := ‖deltaMap e x‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hv,inv_mul_cancel₀ ht.ne']
  have he : ‖deltaMap e x‖ • u = v := smul_inv_smul₀ ht.ne' _
  obtain ⟨h1,h2⟩ := gas_conservation (e 0) (e 1) (e.injective.ne Fin.zero_ne_one) x u hu
  rw [← he,replace_eq]
  exact ⟨h1.trans hx.1,h2.trans hx.2⟩

theorem endpoint_on_shell {x : Gas n} (hx : x ∈ shellSet n) (w : List (Label n))
    (B : Fin w.length → Frame) (A : Fin w.length → Op) :
    endpoint w B A x ∈ shellSet n := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih => exact ih (edge_on_shell hx e (B 0) (A 0)) _ _

lemma angle_analytic (A : Op) : AnalyticAt ℝ angleOp A := by
  have hi : AnalyticAt ℝ (fun t : Op => t) A := analyticAt_id
  have hs : AnalyticAt ℝ (fun t : Op => star t) A :=
    (starL' ℝ (A := Op)).toContinuousLinearMap.analyticAt A
  have he : AnalyticAt ℝ (NormedSpace.exp : Op → Op) (A - star A) :=
    NormedSpace.exp_analytic _
  exact he.comp (f := fun t => t - star t) (hi.sub hs)

theorem analytic_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E}
    (w : List (Label n)) (B : Fin w.length → Frame) (A : E → Fin w.length → Op)
    (f : E → Gas n) (hA : ∀ i, AnalyticAt ℝ (fun t => A t i) t)
    (hf : AnalyticAt ℝ f t) : AnalyticAt ℝ (fun s => endpoint w B (A s) (f s)) t := by
  induction w generalizing f with
  | nil => exact hf
  | cons e w ih =>
    apply ih (fun i => B i.succ) (fun t i => A t i.succ)
      (fun t => edgeChart e (B 0) (A t 0) (f t)) (fun i => hA i.succ)
    have hd := ((deltaMap e).analyticAt _).comp hf
    have hv := ((B 0).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hd
    have ha := (angle_analytic _).comp (f := fun s => A s 0) (hA 0)
    have hmul := (ContinuousLinearMap.id ℝ Op).analyticAt_bilinear
      (angleOp (A t 0), B 0 (deltaMap e (f t)))
    have hp := hmul.comp (f := fun s => (angleOp (A s 0),B 0 (deltaMap e (f s)))) (ha.prod hv)
    exact hf.add (((halfDip e).analyticAt _).comp (hp.sub hd))

theorem endpoint_analytic (w : List (Label n)) (B : Fin w.length → Frame)
    (p : Gas n × (Fin w.length → Op)) :
    AnalyticAt ℝ (fun q => endpoint w B q.2 q.1) p := by
  refine analytic_path w B Prod.snd Prod.fst ?_ analyticAt_fst
  intro i
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin w.length => Op) i).analyticAt _).comp
    analyticAt_snd

end Shell

end KacRelaxation
