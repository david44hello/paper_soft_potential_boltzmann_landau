-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Tag

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {B : Set V} {w : V → ℝ} {T d ε : ℝ}

private lemma mem_hit (i : Idx n) (x : Gas n) : x ∈ hit B i ↔ x i ∈ B := by
  first
    | exact Iff.rfl
    | simp [hit]

private lemma hit_measurable (hB : MeasurableSet B) (i : Idx n) :
    MeasurableSet (hit B i : Set (Gas n)) := by
  have he : (hit B i : Set (Gas n)) = (fun x : Gas n => x i) ⁻¹' B := by
    ext x
    rw [mem_hit]
    first
      | exact Iff.rfl
      | simp
  rw [he]
  exact (measurable_pi_apply i) hB

private lemma count_pos (n : ℕ) : 0 < Count n := by
  have h : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact h

private lemma rare_pos (n : ℕ) : 0 < rare n := by
  unfold rare
  exact Real.exp_pos _

private lemma tag_integrand (i : Idx n) (x : Gas n) :
    w (x 0) * single B i x = (hit B i).indicator (fun y : Gas n => w (y 0)) x := by
  unfold single
  by_cases hx : x i ∈ B
  · have hy : x ∈ hit B i := (mem_hit i x).mpr hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_one]
  · have hy : x ∉ hit B i := fun hm => hx ((mem_hit i x).mp hm)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, mul_zero]

private lemma scale_aux (a S N r : ℝ) : a * (S / N / r) = a * S * (1 / (N * r)) := by
  ring

private lemma tag_expand (x : Gas n) :
    w (x 0) * tagged B (rare n) x =
      (∑ i, (hit B i).indicator (fun y : Gas n => w (y 0)) x) *
        (1 / (Count n * rare n)) := by
  have hs : (∑ i, (hit B i).indicator (fun y : Gas n => w (y 0)) x) =
      w (x 0) * ∑ i, single B i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (tag_integrand i x).symm
  rw [hs]
  unfold tagged marked
  exact scale_aux _ _ _ _

private lemma tagMoment_eq (hB : MeasurableSet B)
    (hi : Integrable (fun x : Gas n => w (x 0)) (πN n)) :
    tagMoment n B w =
      (∑ i : Idx n, ∫ x in hit B i, w (x 0) ∂πN n) * (1 / (Count n * rare n)) := by
  have h0 : tagMoment n B w = ∫ x : Gas n, w (x 0) * tagged B (rare n) x ∂πN n := rfl
  have hfun : (fun x : Gas n => w (x 0) * tagged B (rare n) x) =
      fun x : Gas n => (∑ i, (hit B i).indicator (fun y : Gas n => w (y 0)) x) *
        (1 / (Count n * rare n)) := funext fun x => tag_expand x
  have hint : ∀ i ∈ (Finset.univ : Finset (Idx n)),
      Integrable (fun x : Gas n => (hit B i).indicator (fun y : Gas n => w (y 0)) x) (πN n) :=
    fun i _ => hi.indicator (hit_measurable hB i)
  have hsum : (∫ x : Gas n, ∑ i, (hit B i).indicator (fun y : Gas n => w (y 0)) x ∂πN n) =
      ∑ i : Idx n, ∫ x : Gas n, (hit B i).indicator (fun y : Gas n => w (y 0)) x ∂πN n := by
    first
      | exact integral_finsetSum _ hint
      | exact integral_finset_sum _ hint
  have hterm : (∑ i : Idx n, ∫ x : Gas n,
        (hit B i).indicator (fun y : Gas n => w (y 0)) x ∂πN n) =
      ∑ i : Idx n, ∫ x in hit B i, w (x 0) ∂πN n :=
    Finset.sum_congr rfl fun i _ => integral_indicator (hit_measurable hB i)
  rw [h0, hfun, integral_mul_const, hsum, hterm]

private lemma tag_term (hb : smallSet n B)
    (hi : Integrable (fun x : Gas n => w (x 0)) (πN n))
    (hd : 0 ≤ d) (hbound : ∀ v ∈ B, w v ≤ T)
    (hcond : ∀ i : Idx n, i ≠ 0 →
      (∫ x in hit B i, w (x 0) ∂πN n) ≤ rare n * d) (i : Idx n) :
    (∫ x in hit B i, w (x 0) ∂πN n) ≤
      rare n * d + (if i = 0 then rare n * T else 0) := by
  haveI := gas_probability n
  by_cases hz : i = 0
  · subst hz
    have h0 : (∫ x in hit B (0 : Idx n), w (x 0) ∂πN n) ≤
        ∫ _x in hit B (0 : Idx n), T ∂πN n :=
      setIntegral_mono_on hi.integrableOn (integrable_const T).integrableOn
        (hit_measurable hb.1 0) (fun x hx => hbound _ ((mem_hit 0 x).mp hx))
    rw [setIntegral_const T, hb.2 0, smul_eq_mul] at h0
    have h1 : 0 ≤ rare n * d := mul_nonneg (rare_pos n).le hd
    rw [if_pos rfl]
    linarith
  · rw [if_neg hz, add_zero]
    exact hcond i hz

private lemma finish_aux (N r D S : ℝ) (hN : N ≠ 0) (hr : r ≠ 0) :
    (N * (r * D) + r * S) * (1 / (N * r)) = D + S / N := by
  field_simp <;> ring

theorem mark_test (hb : smallSet n B) (hw : Measurable w)
    (hi : Integrable (fun x : Gas n => w (x 0)) (πN n))
    (hT : 0 ≤ T) (hd : 0 ≤ d) (hw0 : ∀ v, 0 ≤ w v)
    (hbound : ∀ v ∈ B, w v ≤ T)
    (hcond : ∀ i : Idx n, i ≠ 0 →
      (∫ x in hit B i, w (x 0) ∂πN n) ≤ rare n * d) :
    tagMoment n B w ≤ d + T/Count n := by
  have hN := count_pos n
  have hr := rare_pos n
  have hconst : (∑ _i : Idx n, rare n * d) = Count n * (rare n * d) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hite : (∑ i : Idx n, if i = 0 then rare n * T else 0) = rare n * T := by
    simp
  have hs : (∑ i : Idx n, ∫ x in hit B i, w (x 0) ∂πN n) ≤
      Count n * (rare n * d) + rare n * T := by
    calc (∑ i : Idx n, ∫ x in hit B i, w (x 0) ∂πN n)
        ≤ ∑ i : Idx n, (rare n * d + (if i = 0 then rare n * T else 0)) :=
          Finset.sum_le_sum fun i _ => tag_term hb hi hd hbound hcond i
      _ = Count n * (rare n * d) + rare n * T := by
          rw [Finset.sum_add_distrib, hconst, hite]
  have hc : 0 ≤ 1 / (Count n * rare n) := (one_div_pos.mpr (mul_pos hN hr)).le
  rw [tagMoment_eq hb.1 hi]
  calc (∑ i : Idx n, ∫ x in hit B i, w (x 0) ∂πN n) * (1 / (Count n * rare n))
      ≤ (Count n * (rare n * d) + rare n * T) * (1 / (Count n * rare n)) :=
        mul_le_mul_of_nonneg_right hs hc
    _ = d + T / Count n := finish_aux _ _ _ _ hN.ne' hr.ne'

theorem tilt_mean (hb : smallSet n B)
    (hi : Integrable (fun x : Gas n => w (x 0)) (πN n))
    (hj : Integrable (fun x : Gas n => w (x 0) * tagged B (rare n) x) (πN n)) :
    avg (tilt n B) w = (shellMean n w + tagMoment n B w)/2 := by
  have h0 : avg (tilt n B) w = ∫ x : Gas n, w (x 0) * tilt n B x ∂πN n := rfl
  have h1 : shellMean n w = ∫ x : Gas n, w (x 0) ∂πN n := rfl
  have h2 : tagMoment n B w = ∫ x : Gas n, w (x 0) * tagged B (rare n) x ∂πN n := rfl
  have hfun : (fun x : Gas n => w (x 0) * tilt n B x) =
      fun x : Gas n => (1/2 : ℝ) * w (x 0) +
        (1/2 : ℝ) * (w (x 0) * tagged B (rare n) x) := by
    funext x
    have hx : tilt n B x = 1/2 + tagged B (rare n) x / 2 := rfl
    rw [hx]
    ring
  have hi' : Integrable (fun x : Gas n => (1/2 : ℝ) * w (x 0)) (πN n) :=
    hi.const_mul (1/2 : ℝ)
  have hj' : Integrable
      (fun x : Gas n => (1/2 : ℝ) * (w (x 0) * tagged B (rare n) x)) (πN n) :=
    hj.const_mul (1/2 : ℝ)
  rw [h0, h1, h2, hfun, integral_add hi' hj', integral_const_mul, integral_const_mul]
  ring

end KacRelaxation.Soft
