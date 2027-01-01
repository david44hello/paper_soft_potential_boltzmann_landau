-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.TestDomain
public import KacRelaxation.Soft.StaticPrep

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {γ k Λ : ℝ} {m : Model} {d : Data} {n : ℕ}

theorem jump_control (iso : Isotropy) (hg : γ ∈ Icc (-2:ℝ) 0) (hk : 2 < k)
    (hl : 0 < Λ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {d : Data} {b : Profile}, Valid d → Matches d (.jump b) →
      sinBound Λ (.jump b) → ∀ n (S : Operator n), Approximation (.jump b) γ S →
      Controls S (power k) A 1 ∧ (γ = 0 → Controls S (power k) A 0) := by
  obtain ⟨B,hB,h⟩ := jump_drift hg hk
  let A := (40+2*Λ)*B
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro d b hv hm hΛ n S hs
  have hw : Continuous (power k) := power_cont (by linarith)
  have hp (v : V) : 0 ≤ power k v := Real.rpow_nonneg (norm_nonneg _) _
  have htest := hs (psi (power k)) (by unfold psi; fun_prop)
  have hd (l : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ Λ ∧
      ∀ x : Gas n, energy x = 3*Count n →
        jumpAction γ b (psi (power k)) l x ≤ 2*r*(B-psi (power (k+γ/2)) x / 40) := by
    obtain ⟨r,hr,hr',he⟩ := fraction_control iso hv hm hl hΛ l
    refine ⟨r,hr,hr',?_⟩
    intro x hx
    rw [jump_identity]
    exact h _ (bounded_cutoff hv hm _) _ hr he _ (step_range _) n x hx
  constructor
  · apply forward_control hw hp htest ha.le
    intro l
    obtain ⟨r,hr,hr',hh⟩ := hd l
    refine Or.inl ⟨rfl,?_⟩
    intro x hx
    have hnn : 0 ≤ psi (power (k+γ/2)) x :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by unfold power; positivity)
        (by unfold Count; positivity)
    apply (hh x hx).trans
    refine (mul_le_mul_of_nonneg_left (sub_le_self B (by positivity :
        0 ≤ psi (power (k+γ/2)) x / 40)) (show 0 ≤ 2*r by positivity)).trans ?_
    unfold A
    gcongr
    linarith
  intro hz
  apply forward_control hw hp htest ha.le
  intro l
  obtain ⟨r,hr,_,hh⟩ := hd l
  refine Or.inr ⟨rfl,r/20,by positivity,?_⟩
  intro x hx
  apply (hh x hx).trans
  rw [hz,zero_div,add_zero]
  have hu : 40*B ≤ A := by unfold A; nlinarith
  linarith only [mul_le_mul_of_nonneg_left hu hr]

theorem diff_control (hg : γ ∈ Icc (-2:ℝ) 0) (hk : 2 < k) :
    ∃ A : ℝ, 0 < A ∧ ∀ n (S : Operator n), Approximation .landau γ S →
      Controls S (power k) A 1 ∧ (γ = 0 → Controls S (power k) A 0) := by
  obtain ⟨B,hB,h⟩ := diff_drift hg hk
  refine ⟨40*B,by positivity,?_⟩
  intro n S hs
  have hw : Continuous (power k) := power_cont (by linarith)
  have hp (v : V) : 0 ≤ power k v := Real.rpow_nonneg (norm_nonneg _) _
  have he (z : V) : power k z = (‖z‖^2)^k := by
    rw [power,Real.rpow_mul (norm_nonneg _),Real.rpow_two]
  have htest := hs _ _ (height_test (power_tests hk) (smooth_poly hk) he)
  constructor
  · apply forward_control hw hp htest (by positivity)
    intro l
    refine Or.inl ⟨rfl,?_⟩
    intro x hx
    have hnn : 0 ≤ psi (power (k+γ/2)) x :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by unfold power; positivity)
        (by unfold Count; positivity)
    rw [diff_identity]
    linarith only [h _ (step_range l) n x hx,hB,hnn]
  intro hz
  apply forward_control hw hp htest (by positivity)
  intro l
  refine Or.inr ⟨rfl,1/10,by norm_num,?_⟩
  intro x hx
  rw [diff_identity]
  apply (h _ (step_range l) n x hx).trans
  rw [hz,zero_div,add_zero]
  exact le_of_eq (by ring)

theorem gaussian_control (hg : γ ∈ Icc (-2:ℝ) 0) (hn : 2 ≤ n)
    (S : Operator n) (hs : Approximation .landau γ S) :
    Controls S (expo 2 starA) 1 1 := by
  have hw : Continuous (expo 2 starA) := expo_cont (by norm_num) starA
  have he (z : V) : expo 2 starA z = exp (‖z‖^2/2000) := by
    rw [expo,starA,Real.rpow_two]; ring_nf
  have htest := hs _ _ (height_test exp_tests (smooth_exp starA) he)
  refine forward_control hw (fun _ => (exp_pos _).le) htest zero_le_one ?_
  intro l
  refine Or.inl ⟨rfl,?_⟩
  intro x hx
  rw [diff_identity,radial_exp]
  apply (gaussian_drift hn hg (step_range l) x hx).trans
  apply sub_le_self
  have hN : 0 < Count n := by unfold Count; positivity
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · unfold hot; split <;> norm_num
  · unfold drift; positivity

end KacRelaxation.Soft
