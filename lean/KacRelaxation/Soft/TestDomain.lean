-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.AngularCut
public import KacRelaxation.Soft.SmoothWeight

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open InnerProductGeometry
variable {n : ℕ}

def heightPair (u v : ℝ → ℝ) (i j : Idx n) (x : Gas n) :=
  radialPair u v (x i) (x j) / Count n

lemma sum_change (w : V → ℝ) (x : Gas n) (i j : Idx n) (h : i ≠ j) (a : V) :
    psi w (changePair i j x a) = psi w x +
    ((w (post (x i) (x j) a) + w (post (x i) (x j) (-a))) -
      (w (x i) + w (x j))) / Count n := by
  let z := changePair i j x a
  have he : (∑ k, (w (z k) - w (x k))) =
      ∑ k ∈ ({i,j} : Finset (Idx n)), (w (z k) - w (x k)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hi : k ≠ i := fun e => hk (by simp [e])
    have hj : k ≠ j := fun e => hk (by simp [e])
    simp [z,changePair,hi,hj]
  rw [Finset.sum_sub_distrib,Finset.sum_pair h] at he
  have h1 : z i = post (x i) (x j) a := by simp [z,changePair,h]
  have h2 : z j = post (x i) (x j) (-a) := by simp [z,changePair]
  rw [h1,h2] at he
  unfold psi
  rw [← add_div]
  exact congrArg (· / Count n) (show (∑ k, w (z k)) = _ by linarith only [he])

lemma height_test {φ u v : ℝ → ℝ} {w : V → ℝ}
    (hφ : Derivatives φ u v) (hw : ContDiff ℝ 2 w)
    (he : ∀ z, w z = φ (‖z‖^2)) :
    HeightTest (psi (n:=n) w) (heightPair u v) := by
  have hv : ContinuousOn v (Ici 0) := fun x hx => (hφ.2.1 x hx).continuousAt.continuousWithinAt
  have hcont (i : Idx n) (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
      Continuous (fun x : Gas n => f (‖x i‖^2)) :=
    hf.comp_continuous (by fun_prop) (fun x => sq_nonneg _)
  refine ⟨smooth_average hw,?_,?_⟩
  · intro i j
    have h1 := hcont i u hφ.2.2
    have h2 := hcont j u hφ.2.2
    have h3 := hcont i v hv
    have h4 := hcont j v hv
    unfold heightPair radialPair wedge
    exact (((h1.add h2).mul (by fun_prop)).sub
      ((h3.sub h4).mul (by fun_prop))).div_const _
  intro i j h x _
  let M := (‖x i‖^2 + ‖x j‖^2)/2
  refine ⟨φ,u,v,M,psi w x - (w (x i) + w (x j))/Count n,(Count n)⁻¹,
    pole (x i) (x j), hφ,?_,?_⟩
  · intro a ha
    have hl := pole_update (x i) (x j) a ha
    have hr := pole_update (x i) (x j) (-a) (by simpa using ha)
    rw [inner_neg_right,← sub_eq_add_neg] at hr
    refine ⟨(sq_nonneg _).trans_eq hl,(sq_nonneg _).trans_eq hr,?_⟩
    rw [sum_change w x i j h,he (post _ _ a),he (post _ _ (-a)),hl,hr]
    unfold M
    ring
  · rw [show M + inner ℝ (pole (x i) (x j)) (direct (x i) (x j)) = ‖x i‖^2 by
      rw [pole_zero]; unfold M; ring,
      show M - inner ℝ (pole (x i) (x j)) (direct (x i) (x j)) = ‖x j‖^2 by
        rw [pole_zero]; unfold M; ring]
    unfold heightPair radialPair height
    rw [inner_neg_left,norm_neg,neg_sq,pole_square,pole_zero]
    ring

lemma diff_identity (γ : ℝ) (u v : ℝ → ℝ) (k : ℕ) :
    diffAction γ (heightPair (n:=n) u v) k =
      pairSum (n:=n) (radial γ (stepSize k) u v) := by
  funext x
  unfold diffAction pairSum
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold radial heightPair
  rw [div_mul_eq_div_div]
  ring

lemma jump_identity (γ k : ℝ) (b : Profile) (l : ℕ) :
    jumpAction γ b (psi (n:=n) (power k)) l = pairSum (n:=n) (soften γ (stepSize l)
      (fun v w => 2 * maxwellPair (boundedProfile b l) k v w)) := by
  funext x
  unfold jumpAction pairSum
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have he : energyJump (boundedProfile b l) (psi (power k)) i j x =
      maxwellPair (boundedProfile b l) k (x i) (x j) / Count n := by
    rw [energyJump,maxwellPair,← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [sum_change _ _ _ _ h,add_sub_cancel_left,rate,Real.rpow_zero,one_mul]
    unfold power
    ring
  rw [he,soften,div_mul_eq_div_div]
  ring

theorem power_tests {k : ℝ} (hk : 2 < k) :
    Derivatives (fun t => t^k) (powDD k) (powD k) := by
  have hk1 : 1 ≤ k-1 := by linarith
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simpa [powD] using (hasDerivAt_id' t).rpow_const (p:=k) (Or.inr (by linarith))
  · intro t ht
    have h := ((hasDerivAt_id' t).rpow_const (p:=k-1) (Or.inr hk1)).const_mul k
    change HasDerivAt (fun t => k*t^(k-1)) (k*(k-1)*t^(k-2)) t
    rw [show k-2=k-1-1 by ring,mul_assoc]
    simpa only [mul_one,one_mul] using h
  exact (continuous_const.mul (continuous_id'.rpow_const
    (fun x => Or.inr (by linarith : 0 ≤ k-2)))).continuousOn

theorem exp_tests : Derivatives (fun t => exp (t/2000)) expDD expD := by
  have he (x : ℝ) : HasDerivAt (fun t => exp (t/2000)) (expD x) x := by
    convert ((hasDerivAt_id' x).div_const 2000).exp using 1
    unfold expD
    ring
  refine ⟨fun t _ => he t,?_,by unfold expDD; fun_prop⟩
  intro t _
  change HasDerivAt (fun x => exp (x/2000)/2000) _ _
  rw [show expDD t = expD t / 2000 by unfold expDD expD; ring]
  exact (he t).div_const 2000

end KacRelaxation.Soft
