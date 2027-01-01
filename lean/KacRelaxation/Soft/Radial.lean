-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.JumpLoss

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {k γ : ℝ}

def pairSum (q : V → V → ℝ) (x : Gas n) :=
  (∑ i, ∑ j ∈ Finset.Ioi i, q (x i) (x j)) / (Count n * (Count n-1))

def radialPair (u v : ℝ → ℝ) (x y : V) :=
  (u (‖x‖^2) + u (‖y‖^2))*wedge x y -
  (v (‖x‖^2) - v (‖y‖^2)) * (‖x‖^2-‖y‖^2)

def radial (γ ε : ℝ) (u v : ℝ → ℝ) (x y : V) :=
  4 * (‖x-y‖^2+ε)^(γ/2) * radialPair u v x y

def powD (k t : ℝ) := k*t^(k-1)
def powDD (k t : ℝ) := k*(k-1)*t^(k-2)
def expD (t : ℝ) := exp (t/2000)/2000
def expDD (t : ℝ) := exp (t/2000)/2000^2

lemma radial_power (γ ε k : ℝ) :
    radial γ ε (powDD k) (powD k) = soften γ ε (diffPoly k) := by
  funext v w
  unfold radial radialPair powD powDD soften diffPoly
  ring

lemma radial_exp (γ ε : ℝ) :
    radial γ ε expDD expD = contribution γ ε := by
  funext v w
  unfold radial radialPair expD expDD contribution bracket
  ring

def pole (v w : V) := (‖v-w‖/2) • (v+w)

lemma pole_zero (v w : V) :
    inner ℝ (pole v w) (direct v w) = (‖v‖^2 - ‖w‖^2)/2 := by
  by_cases h : v-w = 0
  · rw [sub_eq_zero.mp h]
    simp [pole]
  have h1 : inner ℝ (v+w) (v-w) = ‖v‖^2 - ‖w‖^2 := by
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm w v]
    ring
  rw [pole,direct,real_inner_smul_left,real_inner_smul_right,h1]
  field_simp [norm_ne_zero_iff.mpr h]

lemma pole_square (v w : V) :
    ‖pole v w‖^2 - inner ℝ (pole v w) (direct v w)^2 = wedge v w := by
  rw [pole_zero,pole,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,
    norm_sub_sq_real,norm_add_sq_real,wedge]
  ring

lemma pole_update (v w a : V) (ha : ‖a‖ = 1) :
    ‖post v w a‖^2 = (‖v‖^2+‖w‖^2)/2 + inner ℝ (pole v w) a := by
  rw [post_sq _ _ _ ha,pole,real_inner_smul_left]
  ring

theorem diff_drift (hg : γ ∈ Icc (-2:ℝ) 0) (hk : 2 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ n (x : Gas n), energy x = 3*Count n →
    pairSum (radial γ ε (powDD k) (powD k)) x ≤
      4 * (B - psi (power (k+γ/2)) x / 40) := by
  have hk' : 0 < k-1 := by linarith
  have hk0 : 0 < k := by linarith
  have hx : 0 < 4*k*(k-1) := by positivity
  obtain ⟨B,hB,h⟩ := power_sum hg hk (show 0 < 2*k*(k-1) by positivity)
    (show 1 ≤ 4+4*k*(k-1) by linarith)
  refine ⟨B,hB,?_⟩
  intro ε he n x hv
  rw [radial_power]
  exact h (by norm_num) _ (diff_bounds hk) (diff_swap k) ε he n x hv

theorem jump_drift (hg : γ ∈ Icc (-2:ℝ) 0) (hk : 2 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : Kernel, Cutoff b → ∀ r : ℝ, 0 ≤ r →
      (∀ a, a ≠ 0 → fractionMass b a = r) →
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ n (x : Gas n), energy x = 3*Count n →
      pairSum (soften γ ε (fun v w => 2 * maxwellPair b k v w)) x ≤
        (2*r) * (B - psi (power (k+γ/2)) x / 40) := by
  have hk' : 0 < k-1 := by linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨C,hC,ht⟩ := centered_power hk.le
  let A := 8*k*(k-1)*2^(k-2)
  obtain ⟨B,hB,h⟩ := power_sum hg hk (show 0 < A by unfold A; positivity)
    (show 1 ≤ 4*C+1 by linarith)
  refine ⟨B,hB,?_⟩
  intro b hb r hr he ε hε n x hx
  have hpair : PairBounds k A (4*C+1) (2*r) (fun v w => 2 * maxwellPair b k v w) := by
    intro v w hv
    obtain ⟨h1,h2⟩ := jump_bounds hk hC ht hb hr he v w hv
    unfold A
    constructor
    · rw [mul_assoc 2 r]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · intro h3
      rw [mul_assoc 2 r]
      exact mul_le_mul_of_nonneg_left (h2 h3) (by norm_num)
  exact h (by positivity) _ hpair (fun v w => congrArg (2 * ·) (jump_swap b k v w))
    ε hε n x hx

end KacRelaxation.Soft
