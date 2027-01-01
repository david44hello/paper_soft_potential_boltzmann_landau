-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Euclid
public import KacRelaxation.Soft.ProductMeas
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def productGrad (a : V → ℝ) (b : V → V) (y : Frame) (x : Gas n) : Gas n :=
  fun i => y.2 • ((∏ j ∈ Finset.univ.erase i, a (physical y x j)) • b (physical y x i))

lemma product_smooth (y : Frame) {a : V → ℝ} {b : V → V}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ∀ v z, fderiv ℝ a v z = inner ℝ (b v) z) :
    ContDiff ℝ (⊤ : ℕ∞) (sectionF (n:=n) a y) ∧
    represents (sectionF (n:=n) a y) (productGrad a b y) := by
  let u := fun (i : Idx n) (x : Gas n) => a (physical y x i)
  have hc (i) : ContDiff ℝ (⊤ : ℕ∞) (u i) := by unfold u physical; fun_prop
  constructor
  · unfold sectionF sample physical
    fun_prop
  intro x z
  have hdiff (i : Idx n) :
      fderiv ℝ (u i) x z = y.2 * inner ℝ (b (physical y x i)) (z i) := by
    let T : Gas n →L[ℝ] V := y.2 • ContinuousLinearMap.proj i
    have hh : HasFDerivAt (fun x : Gas n => physical y x i) T x :=
      T.hasFDerivAt.const_add y.1
    have h := ((ha.differentiable (by simp) (physical y x i)).hasFDerivAt.comp x hh).fderiv
    refine (DFunLike.congr_fun h z).trans ?_
    change fderiv ℝ a (physical y x i) (y.2 • z i) = _
    rw [hb,real_inner_smul_right]
  have he := fderiv_finsetProd (u:=Finset.univ) (g:=u)
    (fun i _ => (hc i).differentiable (by simp) x)
  refine (DFunLike.congr_fun he z).trans ?_
  have ev (S : Finset (Idx n)) (F : Idx n → Gas n →L[ℝ] ℝ) :
      (∑ i ∈ S, F i) z = ∑ i ∈ S, F i z := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => simp [hi,ih]
  rw [ev]
  apply Finset.sum_congr rfl
  intro i _
  change (∏ j ∈ Finset.univ.erase i, u j x) * fderiv ℝ (u i) x z = _
  rw [hdiff,productGrad,real_inner_smul_left,real_inner_smul_left]
  unfold u
  ring

lemma grad_meas {a : V → ℝ} {b : V → V} (ha : Measurable a) (hb : Measurable b)
    (y : Frame) : Measurable (productGrad (n:=n) a b y) := by
  apply Measurable.of_eval
  intro i
  unfold productGrad physical
  fun_prop

lemma pull_all {ρ : Measure Frame} (hp : PolarVolume n ρ)
    {P : V → Prop} (h : ∀ᵐ v, P v) : ∀ᵐ y ∂ρ, ∀ᵐ x ∂πN n, ∀ i, P (physical y x i) := by
  let _ := gas_probability n
  have h1 : ∀ᵐ v : Gas n, ∀ i, P (v i) := by
    refine ae_all_iff.mpr fun i => ?_
    exact Measure.pi_eval_preimage_null (α:=fun _ : Idx n => V)
      (fun _ => (volume : Measure V)) (i:=i) (s:={z | ¬P z}) h
  exact Measure.ae_ae_of_ae_prod (hp.coords.quasiMeasurePreserving.ae h1)

theorem product_bound {ρ : Measure Frame} [SigmaFinite ρ] (hp : PolarVolume n ρ)
    {B : V → ℝ} (hi : LocallyIntegrable (fun v => B v ^ 2) volume) :
    ∀ᵐ y ∂ρ, Integrable (fun x => sectionF B y x ^ 2) (πN n) := by
  let _ := gas_probability n
  let b := fun (k : ℕ) => (Metric.closedBall (0:V) k).indicator (fun v => B v ^ 2)
  have hb (k) : Integrable (b k) volume := (hi.integrableOn_isCompact
    (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have h (k) : Integrable (sample (n:=n) (b k)) volume :=
    Integrable.fintype_prod (fun _ => hb k)
  have h' (k) : ∀ᵐ y ∂ρ, Integrable (sectionF (n:=n) (b k) y) (πN n) :=
    (hp.coords.integrable_comp_of_integrable (h k)).prod_right_ae
  filter_upwards [ae_all_iff.mpr h'] with y hy
  have hc (i : Idx n) : Continuous (fun x : Gas n => physical y x i) := by unfold physical; fun_prop
  have hbd (i : Idx n) := (Shell.compact_shell n).exists_bound_of_continuousOn
    (hc i).continuousOn
  choose C hC using hbd
  obtain ⟨k,hk⟩ := exists_nat_gt (∑ i, |C i|)
  refine (hy k).congr ?_
  filter_upwards [gas_shell n] with x hx
  change (∏ i, b k (physical y x i)) = (∏ i, B (physical y x i)) ^ 2
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have hle := (hC i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  exact indicator_of_mem (show physical y x i ∈ Metric.closedBall (0:V) k by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hle.trans hk.le) _

end KacRelaxation.Soft
