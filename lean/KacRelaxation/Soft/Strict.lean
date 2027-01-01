-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Slow
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Peel.Strict
open Sphere (Boxed)
variable {n : ℕ} {B L : ℝ} {f : Gas n → ℝ}

def high (L : ℝ) (i : Idx n) (v : Gas n) :=
  if L/3 < ‖v i‖^2 then ‖v i‖^2 else 0

def excess (L : ℝ) (v : Gas n) := ∑ i, high L i v

lemma high_nonneg (L : ℝ) (i : Idx n) (v : Gas n) : 0 ≤ high L i v :=
  ite_nonneg (sq_nonneg _) le_rfl

lemma excess_nonneg (L : ℝ) (v : Gas n) : 0 ≤ excess L v :=
  Finset.sum_nonneg (fun _ _ => high_nonneg ..)

lemma high_meas (L : ℝ) (i : Idx n) : Measurable (high L i) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma load_le_excess (hL : 48 ≤ L) (v : Gas n) : load (fast L v) v ≤ excess L v := by
  have he : load (fast L v) v = ∑ i ∈ fast L v, high L i v := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (ite_eq_left (show L/3 < ‖v i‖^2 by linarith [mem_fast.mp hi])).symm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => high_nonneg ..)

lemma high_int (hf : Boxed f B) (L : ℝ) (i : Idx n) :
    Integrable (fun v => high L i v * f v) (πN n) := by
  let _ := gas_probability n
  refine weight_int (B:=3*Count n) hf.integrable (high_meas L i) ?_
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_nonneg (high_nonneg _ _ _)]
  have hb := (load_le {i} v).trans_eq hv.1
  simp only [load,Finset.sum_singleton] at hb
  unfold high
  split
  · exact hb
  · exact (sq_nonneg _).trans hb

lemma high_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ) (i : Idx n) :
    (∫ v, high L i v * f v ∂πN n) = Soft.avg f (Soft.high (L/3)) := by
  let e := Equiv.swap (0 : Idx n) i
  have he := perm_int ((high_meas L (0:Idx n)).mul hf.meas) e
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [hs e] with v hv
  rw [Pi.mul_apply,hv]
  simp only [high,Function.comp_apply,e,Equiv.swap_apply_left]

lemma excess_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ) :
    Integrable (fun v => excess L v * f v) (πN n) ∧
    (∫ v, excess L v * f v ∂πN n) = Count n * Soft.avg f (Soft.high (L/3)) := by
  simp only [excess,Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ => high_int hf L i,?_⟩
  rw [integral_finsetSum _ (fun i _ => high_int hf L i)]
  simp only [high_mean hf hs,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Count]

lemma sum_load (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    ∑ A, loadCost L f A ≤ Count n * Soft.avg f (Soft.high (L/3)) := by
  obtain ⟨hi,he⟩ := excess_mean hf hs L
  have hj := load_piece_int hf L
  unfold loadCost
  rw [← integral_finsetSum _ (fun A _ => hj A),← he]
  apply integral_mono (integrable_finsetSum _ (fun A _ => hj A)) hi
  intro v
  change (∑ i, load i v * piece L i f v) ≤ excess L v * f v
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases h : v ∈ selected L (fast L v)
    · rw [piece,indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (load_le_excess hL v) (hf.bound v).1
    rw [piece,indicator_of_notMem h,mul_zero]
    exact mul_nonneg (excess_nonneg _ _) (hf.bound v).1
  · intro A _ ha
    have h : v ∉ selected L A := fun hm => ha hm.1.symm
    rw [piece,indicator_of_notMem h,mul_zero]
  · simp

lemma large_point (hL : 48 ≤ L) (v : Gas n) :
    (large n L).indicator (fun _ => (1:ℝ)) v ≤
      3 / L * (high L 0 v + high L 1 v + high L 2 v) := by
  have h0 : 0 < L := by linarith
  by_cases hv : v ∈ large n L
  · rw [indicator_of_mem hv,div_mul_eq_mul_div,le_div_iff₀ h0]
    change L < ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 at hv
    unfold high
    split_ifs <;> linarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖,sq_nonneg ‖v 2‖]
  rw [indicator_of_notMem hv]
  exact mul_nonneg (by positivity) (add_nonneg
    (add_nonneg (high_nonneg ..) (high_nonneg ..)) (high_nonneg ..))

lemma large_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    (∫ v, (large n L).indicator f v ∂πN n) ≤ 9/L * Soft.avg f (Soft.high (L/3)) := by
  let _ := gas_probability n
  have hi := high_int hf L
  let g := fun i (v : Gas n) => high L i v * f v
  have hu : Integrable (fun v => g 0 v + g 1 v + g 2 v) (πN n) :=
    ((hi 0).add (hi 1)).add (hi 2)
  refine (integral_mono (hf.integrable.indicator (large_meas n L)) (hu.const_mul (3/L)) ?_).trans ?_
  · intro v
    have h := mul_le_mul_of_nonneg_right (large_point hL v) (hf.bound v).1
    by_cases hv : v ∈ large n L <;> simpa [hv,mul_assoc,add_mul,g] using h
  · unfold g
    have h01 : Integrable (fun v => high L 0 v * f v + high L 1 v * f v) (πN n) :=
      (hi 0).add (hi 1)
    rw [integral_const_mul,integral_add h01 (hi 2),
      integral_add (hi 0) (hi 1)]
    simp only [high_mean hf hs]
    exact le_of_eq (by ring)

end KacRelaxation.Peel.Strict
