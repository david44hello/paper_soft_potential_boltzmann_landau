-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Observable
public import KacRelaxation.Soft.Rates

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {γ k A p B : ℝ} {w : V → ℝ} {n : ℕ} {S : Operator n}

lemma Controls.mono (h : Controls S w A p) (hle : A ≤ B) : Controls S w B p := by
  intro g hg t ht
  apply (h g hg t ht).trans
  have hp := integral_nonneg_of_ae hg.2.1
  gcongr

lemma Controls.one_add (h : Controls S w A p) (hS : Markov S) (hw : Continuous w) :
    Controls S (fun v => 1 + w v) A p := by
  have hn : 0 < Count n := by unfold Count; positivity
  have he (x : Gas n) : psi (fun v => 1 + w v) x = 1 + psi w x := by
    rw [psi,psi,Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,div_self hn.ne']
  have h1 (f : Gas n → ℝ) (hf : Positive f) :
      pairing (psi (fun v => 1 + w v)) f =
      (∫ x, f x ∂πN n) + pairing (psi w) f := by
    simp only [pairing,he,add_mul,one_mul]
    rw [integral_add hf.2.2 (pairing_integrable (by unfold psi; fun_prop) hf)]
  intro g hg t ht
  rw [h1 _ (hS.positive _ hg t ht),h1 _ hg,hS.mass _ hg t ht,add_assoc]
  exact add_le_add le_rfl (h g hg t ht)

lemma small_gaussian (hS : Markov S) (hn : n ≤ 1) :
    Controls S (expo 2 starA) (exp 1) 1 := by
  let _ := gas_probability n
  intro g hg t ht
  have h0 : 0 ≤ pairing (psi (expo 2 starA)) g :=
    integral_nonneg_of_ae (hg.2.1.mono fun x hx => mul_nonneg
      (div_nonneg (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (by unfold Count; positivity)) hx)
  apply le_trans _ (le_add_of_nonneg_left h0)
  rw [← hS.mass _ hg t ht,← integral_const_mul]
  have hg' := hS.positive _ hg t ht
  refine integral_mono_ae (pairing_integrable
    (show Continuous (psi (n:=n) (expo 2 starA)) by
      have hw := expo_cont (β:=2) (by norm_num) starA
      unfold psi; fun_prop) hg') (hg'.2.2.const_mul _) ?_
  filter_upwards [gas_shell n,hg'.2.1] with x hx hn'
  apply mul_le_mul_of_nonneg_right _ hn'
  rw [Real.rpow_one]
  apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos 1).le
    (show 1 ≤ 1+t by linarith))
  rw [psi,div_le_iff₀ (by unfold Count; positivity : 0 < Count n)]
  have he : Real.exp 1 * Count n = ∑ _i : Idx n, Real.exp 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  have h1 := (Finset.single_le_sum (f:=fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans_eq hx.1
  have hu : Count n ≤ 3 := by unfold Count; exact_mod_cast (show n+2 ≤ 3 by omega)
  rw [expo,starA,Real.rpow_two]
  exact Real.exp_le_exp.mpr (by linarith)

def ApproximateFlow :=
  ∀ d m γ, Valid d → Matches d m → weakAngle m → γ ∈ Icc (-2:ℝ) 0 →
  ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution m γ F → Good (F 0) →
    ∃ S : Operator n, Markov S ∧ Approximation m γ S ∧
      ∀ t, 0 ≤ t → F t =ᵐ[πN n] S t (F 0)

lemma growth_of_control (m : Model) (γ p A : ℝ) (w : V → ℝ) (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hE : EntropyLaw m γ)
    (hF : ∀ n, 1 ≤ n → ∀ F : ℝ → Gas n → ℝ, Solution m γ F → Good (F 0) →
      ∃ S : Operator n, Markov S ∧ Approximation m γ S ∧
        ∀ t, 0 ≤ t → F t =ᵐ[πN n] S t (F 0))
    (hC : ∀ n, 1 ≤ n → ∀ S : Operator n, Markov S → Approximation m γ S → Controls S w A p) :
    CostGrowth m γ w (fun F => weighted F w) p A ∧
    CostGrowth m γ w (fun F => weighted F (fun v => 1+w v)) p A := by
  have both (n : ℕ) (hn : 1 ≤ n) (F : ℝ → Gas n → ℝ) (hs : Solution m γ F)
      (hf : Good (F 0)) (hi : FiniteH (πN n) (F 0)) (t : ℝ) (ht : 0 ≤ t) :
      (avg (F t) w ≤ avg (F 0) w + A * (1+t)^p ∧
        weighted (F t) w ≤ weighted (F 0) w + A * (1+t)^p * entropy F 0) ∧
      weighted (F t) (fun v => 1+w v) ≤ weighted (F 0) (fun v => 1+w v) +
        A * (1+t)^p * entropy F 0 := by
    obtain ⟨S,hS,happ,he⟩ := hF n hn F hs hf
    obtain ⟨hg,hj,_⟩ := (hE.2 n hn F hs hf hi).1 t ht
    have hc := hC n hn S hS happ
    exact And.intro (jensen_transfer hS hc hw hw0 hf hi hg hj t ht (he t ht))
      (jensen_transfer hS (hc.one_add hS hw) (continuous_const.add hw)
        (fun v => add_nonneg zero_le_one (hw0 v)) hf hi hg hj t ht (he t ht)).2
  constructor
  · exact fun n hn F hs hf hi t ht => (both n hn F hs hf hi t ht).1
  intro n hn F hs hf hi t ht
  exact ⟨(both n hn F hs hf hi t ht).1.1,(both n hn F hs hf hi t ht).2⟩

end KacRelaxation.Soft
