-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {B : Set V}

private lemma count_pos (n : ℕ) : 0 < Count n := by
  have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact hpos

private lemma rare_pos (n : ℕ) : 0 < rare n := exp_pos _

private lemma single_eq (B : Set V) (i : Idx n) (x : Gas n) :
    single B i x = (hit (n:=n) B i).indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x i ∈ B
  · have hx' : x ∈ hit (n:=n) B i := hx
    unfold single
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · have hx' : x ∉ hit (n:=n) B i := hx
    unfold single
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

private lemma single_nonneg (B : Set V) (i : Idx n) (x : Gas n) : 0 ≤ single B i x := by
  unfold single
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma single_le_one (B : Set V) (i : Idx n) (x : Gas n) : single B i x ≤ 1 := by
  unfold single
  by_cases hx : x i ∈ B
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le_one

private lemma marked_nonneg (B : Set V) (x : Gas n) : 0 ≤ marked B x := by
  unfold marked
  exact div_nonneg (Finset.sum_nonneg fun i _ => single_nonneg B i x) (count_pos n).le

private lemma marked_le_one (B : Set V) (x : Gas n) : marked B x ≤ 1 := by
  unfold marked
  rw [div_le_iff₀ (count_pos n), one_mul]
  have hsum : (∑ i, single B i x) ≤ ∑ _i : Idx n, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => single_le_one B i x
  have hcard : (∑ _i : Idx n, (1:ℝ)) = ((n + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact hsum.trans hcard.le

private lemma tagged_eq (B : Set V) (x : Gas n) :
    tagged B (rare n) x = exp (Count n) * marked B x := by
  unfold tagged rare
  rw [exp_neg, div_inv_eq_mul, mul_comm]

private lemma tagged_nonneg (B : Set V) (x : Gas n) : 0 ≤ tagged B (rare n) x := by
  rw [tagged_eq]
  exact mul_nonneg (exp_pos _).le (marked_nonneg B x)

private lemma tagged_le (B : Set V) (x : Gas n) : tagged B (rare n) x ≤ exp (Count n) := by
  rw [tagged_eq]
  exact mul_le_of_le_one_right (exp_pos _).le (marked_le_one B x)

private lemma tilt_eq (B : Set V) (x : Gas n) :
    tilt n B x = 1/2 + tagged B (rare n) x / 2 := rfl

private lemma tilt_range (B : Set V) (x : Gas n) :
    1/2 ≤ tilt n B x ∧ tilt n B x ≤ exp (Count n) := by
  have hlow := tagged_nonneg B x
  have hupp := tagged_le B x
  have hone : 1 ≤ exp (Count n) := one_le_exp (count_pos n).le
  rw [tilt_eq]
  constructor <;> linarith

private lemma tagged_permute (B : Set V) (p : ℝ) (e : Equiv.Perm (Idx n)) (x : Gas n) :
    tagged B p (x ∘ e) = tagged B p x := by
  have hsum : (∑ i, single B i (x ∘ e)) = ∑ i, single B i x :=
    Equiv.sum_comp e (fun i => single B i x)
  unfold tagged marked
  rw [hsum]

private lemma hit_measurable (hB : MeasurableSet B) (i : Idx n) :
    MeasurableSet (hit (n:=n) B i) := by
  have hpre : hit (n:=n) B i = (fun x : Gas n => x i) ⁻¹' B := by
    ext x
    exact Iff.rfl
  rw [hpre]
  exact (measurable_pi_apply i) hB

private lemma single_measurable (hB : MeasurableSet B) (i : Idx n) :
    Measurable (single (n:=n) B i) := by
  have hfun : single (n:=n) B i = (hit (n:=n) B i).indicator (fun _ => (1:ℝ)) :=
    funext fun x => single_eq B i x
  rw [hfun]
  exact measurable_const.indicator (hit_measurable hB i)

private lemma single_integrable (hB : MeasurableSet B) (i : Idx n) :
    Integrable (single (n:=n) B i) (πN n) := by
  haveI := gas_probability n
  have hfun : single (n:=n) B i = (hit (n:=n) B i).indicator (fun _ => (1:ℝ)) :=
    funext fun x => single_eq B i x
  rw [hfun]
  exact (integrable_const (1:ℝ)).indicator (hit_measurable hB i)

private lemma single_integral (hb : smallSet n B) (i : Idx n) :
    ∫ x, single (n:=n) B i x ∂πN n = rare n := by
  have hfun : single (n:=n) B i = (hit (n:=n) B i).indicator (fun _ => (1:ℝ)) :=
    funext fun x => single_eq B i x
  rw [hfun, integral_indicator_const (1:ℝ) (hit_measurable hb.1 i), hb.2 i, smul_eq_mul, mul_one]

private lemma tagged_measurable (hB : MeasurableSet B) :
    Measurable (tagged (n:=n) B (rare n)) := by
  have hsum : Measurable (fun x : Gas n => ∑ i, single B i x) := by
    first
    | exact Finset.measurable_sum _ fun i _ => single_measurable hB i
    | exact Finset.measurable_fun_sum _ fun i _ => single_measurable hB i
  exact (hsum.div_const (Count n)).div_const (rare n)

private lemma sum_integrable (hB : MeasurableSet B) :
    Integrable (fun x : Gas n => ∑ i, single B i x) (πN n) := by
  first
  | exact integrable_finsetSum _ fun i _ => single_integrable hB i
  | exact integrable_finset_sum _ fun i _ => single_integrable hB i

private lemma tagged_integrable (hB : MeasurableSet B) :
    Integrable (tagged (n:=n) B (rare n)) (πN n) :=
  ((sum_integrable hB).div_const (Count n)).div_const (rare n)

private lemma sum_integral (hb : smallSet n B) :
    ∫ x : Gas n, (∑ i, single B i x) ∂πN n = Count n * rare n := by
  have hswap : ∫ x : Gas n, (∑ i, single B i x) ∂πN n =
      ∑ i, ∫ x : Gas n, single B i x ∂πN n := by
    first
    | exact integral_finsetSum _ fun i _ => single_integrable hb.1 i
    | exact integral_finset_sum _ fun i _ => single_integrable hb.1 i
  have hrare : (∑ i, ∫ x : Gas n, single B i x ∂πN n) = ∑ _i : Idx n, rare n :=
    Finset.sum_congr rfl fun i _ => single_integral hb i
  rw [hswap, hrare, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma tagged_mass (hb : smallSet n B) :
    ∫ x, tagged (n:=n) B (rare n) x ∂πN n = 1 := by
  have hdiv : ∫ x, tagged (n:=n) B (rare n) x ∂πN n =
      (∫ x : Gas n, (∑ i, single B i x) ∂πN n) / Count n / rare n := by
    have hinner : ∫ x : Gas n, (∑ i, single B i x) / Count n ∂πN n =
        (∫ x : Gas n, (∑ i, single B i x) ∂πN n) / Count n :=
      integral_div (Count n) (fun x : Gas n => ∑ i, single B i x)
    have houter : ∫ x : Gas n, (∑ i, single B i x) / Count n / rare n ∂πN n =
        (∫ x : Gas n, (∑ i, single B i x) / Count n ∂πN n) / rare n :=
      integral_div (rare n) (fun x : Gas n => (∑ i, single B i x) / Count n)
    rw [← hinner]
    exact houter
  rw [hdiv, sum_integral hb, mul_div_cancel_left₀ _ (count_pos n).ne',
    div_self (rare_pos n).ne']

private lemma tilt_mass (hb : smallSet n B) : ∫ x, tilt n B x ∂πN n = 1 := by
  haveI := gas_probability n
  have hadd : ∫ x, tilt n B x ∂πN n =
      (∫ _x : Gas n, (1/2:ℝ) ∂πN n) + ∫ x : Gas n, tagged B (rare n) x / 2 ∂πN n :=
    integral_add (f := fun _ : Gas n => (1/2:ℝ)) (g := fun x : Gas n => tagged B (rare n) x / 2)
      (integrable_const (1/2:ℝ)) ((tagged_integrable hb.1).div_const 2)
  have hhalf : ∫ x : Gas n, tagged B (rare n) x / 2 ∂πN n =
      (∫ x : Gas n, tagged B (rare n) x ∂πN n) / 2 :=
    integral_div (2:ℝ) (fun x : Gas n => tagged B (rare n) x)
  have hconst : (∫ _x : Gas n, (1/2:ℝ) ∂πN n) = 1/2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hadd, hhalf, hconst, tagged_mass hb]
  norm_num

private lemma tilt_density (hb : smallSet n B) : Density (πN n) (tilt n B) where
  meas := by
    have hsum : Measurable (fun x : Gas n => (1/2:ℝ) + tagged B (rare n) x / 2) := by
      have hdiv : Measurable (fun x : Gas n => tagged B (rare n) x / 2) :=
        (tagged_measurable hb.1).div_const 2
      first
      | exact hdiv.const_add (1/2:ℝ)
      | exact measurable_const.add hdiv
      | fun_prop
    exact hsum
  nonneg := Filter.Eventually.of_forall fun x =>
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (tilt_range B x).1
  mass := tilt_mass hb

private lemma hit_measure (hb : smallSet n B) (i : Idx n) :
    πN n (hit B i) = ENNReal.ofReal (rare n) := by
  haveI := gas_probability n
  rw [← hb.2 i]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm

private lemma someMark_eq (B : Set V) : someMark n B = ⋃ i, hit (n:=n) B i := by
  ext x
  rw [Set.mem_iUnion]
  exact Iff.rfl

theorem tag_good (hb : smallSet n B) : Good (tagged (n:=n) B (rare n)) :=
  ⟨{ meas := tagged_measurable hb.1
     nonneg := Filter.Eventually.of_forall fun x => tagged_nonneg B x
     mass := tagged_mass hb },
   fun e => Filter.Eventually.of_forall fun x => tagged_permute B (rare n) e x⟩

theorem tilt_good (hb : smallSet n B) : Good (tilt n B) ∧ FiniteH (πN n) (tilt n B) := by
  haveI := gas_probability n
  refine ⟨⟨tilt_density hb, fun e => Filter.Eventually.of_forall fun x => ?_⟩,
    finite_of_bdd (tilt_density hb)
      ⟨exp (Count n), Filter.Eventually.of_forall fun x => (tilt_range B x).2⟩⟩
  rw [tilt_eq, tilt_eq, tagged_permute]

theorem tilt_bounds (B : Set V) (x : Gas n) :
    1/2 ≤ tilt n B x ∧ tilt n B x ≤ exp (Count n) :=
  tilt_range B x

theorem tilt_eta (B : Set V) (x : Gas n) :
    eta (tilt n B x) ≤ 1 + (Count n+2) * tagged B (rare n) x / 2 := by
  have hz := tagged_nonneg B x
  obtain ⟨hlow, hupp⟩ := tilt_range B x
  have ht : 0 < tilt n B x := lt_of_lt_of_le (by norm_num) hlow
  have hlogN : log (tilt n B x) ≤ Count n := by
    have hmono := log_le_log ht hupp
    rwa [log_exp] at hmono
  have hlog1 : log (tilt n B x) ≤ tilt n B x - 1 := log_le_sub_one_of_pos ht
  have hmul : tagged B (rare n) x * log (tilt n B x) ≤ tagged B (rare n) x * Count n :=
    mul_le_mul_of_nonneg_left hlogN hz
  have hsplit : tilt n B x * log (tilt n B x) =
      log (tilt n B x) / 2 + tagged B (rare n) x * log (tilt n B x) / 2 := by
    have hfac : tilt n B x * log (tilt n B x) =
        (1/2 + tagged B (rare n) x / 2) * log (tilt n B x) :=
      congrArg (fun s => s * log (tilt n B x)) (tilt_eq B x)
    rw [hfac]
    ring
  have hval : tilt n B x = 1/2 + tagged B (rare n) x / 2 := tilt_eq B x
  have hgoal : (Count n + 2) * tagged B (rare n) x / 2 =
      tagged B (rare n) x * Count n / 2 + tagged B (rare n) x := by ring
  unfold eta
  rw [hsplit, hgoal]
  linarith

theorem union_small (hb : smallSet n B) :
    MeasurableSet (someMark n B) ∧ πN n (someMark n B) ≤ ENNReal.ofReal (Count n * rare n) := by
  rw [someMark_eq]
  refine ⟨MeasurableSet.iUnion fun i => hit_measurable hb.1 i, ?_⟩
  calc πN n (⋃ i, hit (n:=n) B i)
      ≤ ∑ i, πN n (hit (n:=n) B i) := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Idx n, ENNReal.ofReal (rare n) :=
      Finset.sum_congr rfl fun i _ => hit_measure hb i
    _ = ENNReal.ofReal (Count n * rare n) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (count_pos n).le, ENNReal.ofReal_natCast]

end KacRelaxation.Soft
