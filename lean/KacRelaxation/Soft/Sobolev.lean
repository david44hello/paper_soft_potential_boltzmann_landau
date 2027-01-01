-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Mollify
public import KacRelaxation.Soft.Dominated

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

private lemma prod_bound (s : Finset (Idx n)) {u v : Idx n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact mul_le_mul (hv i) ih (Finset.prod_nonneg fun i _ => hu i) ((hu i).trans (hv i))

private lemma product_control {B a : V → ℝ} {b : V → V} (y : Frame) (x : Gas n)
    (hB : ∀ v, 0 ≤ B v)
    (hb : ∀ i, |a (physical y x i)| ≤ B (physical y x i) ∧
      ‖b (physical y x i)‖ ≤ B (physical y x i)) :
    |sectionF a y x| ≤ sectionF B y x ∧
    ‖productGrad a b y x‖ ≤ |y.2| * sectionF B y x := by
  let v := physical y x
  have hu (s : Finset (Idx n)) :
      |∏ i ∈ s, a (v i)| ≤ ∏ i ∈ s, B (v i) := by
    rw [Finset.abs_prod]
    exact prod_bound s (fun i => abs_nonneg (a (v i))) (fun i => (hb i).1)
  refine ⟨hu Finset.univ,?_⟩
  have hnn : 0 ≤ sectionF B y x := Finset.prod_nonneg (s:=Finset.univ) fun i _ => hB (v i)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [productGrad,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul (hu (Finset.univ.erase i)) (hb i).2 (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => hB _)).trans_eq ?_
  exact Finset.prod_erase_mul _ (fun j => B (v j)) (Finset.mem_univ i)

theorem sobolev_slices {ρ : ℕ → Measure Frame} [∀ n, SigmaFinite (ρ n)]
    (hp : ∀ n, 2 ≤ n → PolarVolume n (ρ n)) (h : Mollification) : SobolevSlices ρ := by
  intro n hn f hf g hg
  obtain ⟨a,b,B,hB,hB',hi,hs,hc⟩ := h f hf g hg
  have hfull := pull_all (hp n hn) (hf.nonneg.and hc)
  filter_upwards [hfull, product_bound (hp n hn) hi] with y hy hI
  let u := fun k => sectionF (n:=n) (a k) y
  let G := fun k => productGrad (n:=n) (a k) (b k) y
  let Z := sectionF (n:=n) B y
  have hsm (k) := product_smooth (n:=n) y (hs k).1 (hs k).2.2
  have hdom : ∀ᵐ x ∂πN n, ∀ k, |u k x| ≤ Z x ∧ ‖G k x‖ ≤ |y.2| * Z x :=
    hy.mono fun x hx k => product_control y x hB' (fun i => (hx i).2.2.2.2 k)
  have hroot : ∀ᵐ x ∂πN n, √(sectionF f y x) ≤ Z x ∧
      Tendsto (fun k => u k x) atTop (𝓝 (√(sectionF f y x))) ∧
      Tendsto (fun k => G k x) atTop
        (𝓝 (y.2 • tensorField f g (physical y x))) := by
    filter_upwards [hy] with x hx
    let v := physical y x
    have ht (s : Finset (Idx n)) :
        Tendsto (fun k => ∏ i ∈ s, a k (v i)) atTop (𝓝 (∏ i ∈ s, √(f (v i)))) :=
      tendsto_finsetProd _ (fun i _ => (hx i).2.2.1)
    have he : √(sectionF f y x) = ∏ i, √(f (v i)) := by
      have hp : 0 ≤ ∏ i, √(f (v i)) := Finset.prod_nonneg fun _ _ => sqrt_nonneg _
      rw [← Real.sqrt_sq hp,← Finset.prod_pow]
      simp only [fun i => Real.sq_sqrt (show 0 ≤ f (v i) from (hx i).1)]
      rfl
    rw [he]
    refine ⟨prod_bound Finset.univ (fun i => sqrt_nonneg (f (v i))) (fun i => (hx i).2.1),ht Finset.univ,?_⟩
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact tendsto_const_nhds.smul ((ht (Finset.univ.erase i)).smul (hx i).2.2.2.1)
  refine ⟨u,G,hsm,?_,?_⟩
  · have hm : Measurable (sectionF (n:=n) f y) :=
      (sample_meas hf.meas).comp (by apply Measurable.of_eval; intro i; unfold physical; fun_prop)
    have ht := dominated_real_cost (n:=n) (fun k x => (√(sectionF f y x) - u k x)^2)
      (fun _ => 0) Z 4
      (fun k => (hm.sqrt.sub (hsm k).1.continuous.measurable).pow_const 2) hI
    simp only [ENNReal.ofReal_zero,lintegral_zero] at ht
    apply ht
    · intro k
      filter_upwards [hdom,hroot] with x h h'
      have h1 := (abs_le.mp (h k).1)
      rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
      have he : |√(sectionF f y x) - u k x| ≤ 2 * Z x := by
        rw [abs_le]
        constructor <;> linarith [h'.1,Real.sqrt_nonneg (sectionF f y x)]
      nlinarith only [sq_le_sq.mpr (he.trans (le_abs_self _))]
    filter_upwards [hroot] with x hx
    simpa using ((tendsto_const_nhds (x:=√(sectionF f y x))).sub hx.2.1).pow 2
  intro T hT c hcm hc0
  have hI' : Integrable (fun x => (|y.2| * Z x)^2) (πN n) := by
    simp only [mul_pow]
    exact hI.const_mul _
  exact dominated_observe G _ (fun k => grad_meas (hs k).1.continuous.measurable (hs k).2.1 y)
    hI' (hdom.mono fun _ h k => (h k).2) (hroot.mono fun _ h => h.2.2) T hT c hcm hc0

end KacRelaxation.Soft
