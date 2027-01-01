-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelLaw
public import KacRelaxation.Soft.Reference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

lemma momentum_bound (a : Data A) :
    ‖∑ i, a i‖ ^ 2 ≤ A.card * observed a := by
  have h : ‖∑ i, a i‖ ≤ ∑ i, ‖a i‖ := norm_sum_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [Finset.card_univ,Fintype.card_coe,observed] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖))

lemma avg_support (hL : 48 ≤ L) (a : Data A) (ha : 0 < avg r (piece L A f) a) :
    48 * (A.card : ℝ) ≤ observed a ∧ observed a ≤ 3/2 * Count n := by
  have he : ∃ y, fill r a y ∈ selected L A := by
    by_contra! h
    have hz (y) : piece L A f (fill r a y) = 0 := Set.indicator_of_notMem (h y) _
    simp only [avg,hz,integral_zero,lt_self_iff_false] at ha
  obtain ⟨y,hy⟩ := he
  have hc := load_count L (fill r a y)
  rw [hy.1,r.load_fill] at hc
  exact ⟨(le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) hc),
    (r.load_fill a y).symm.trans_le hy.2⟩

lemma used_upper (r : Frame A k) (hA : 16 * A.card ≤ n+2) (a : Data A) :
    used k a ≤ 3 / 2 * observed a := by
  have hN : 16 * (A.card : ℝ) ≤ Count n := by unfold Count; exact_mod_cast hA
  have hk : 0 < Count k := by unfold Count; positivity
  have hi : (A.card : ℝ) ≤ Count k / 2 := by linarith [r.count]
  have hp := (momentum_bound a).trans (mul_le_mul_of_nonneg_right hi (observed_nonneg a))
  have hu : ‖∑ i, a i‖^2 / Count k ≤ observed a / 2 := by
    rw [div_le_iff₀ hk]
    linarith only [hp]
  unfold used
  linarith only [hu]

lemma variance_lower (r : Frame A k) (hA : 16 * A.card ≤ n+2) {a : Data A}
    (he : observed a ≤ 3/2 * Count n) : 1 / 4 ≤ variance k a := by
  rw [variance,le_div_iff₀ (by unfold Count; positivity)]
  linarith [used_upper r hA a,r.count,Nat.cast_nonneg (α:=ℝ) A.card,
    show 0 < Count n by unfold Count; positivity]

lemma reference_bound (r : Frame A k) (hA : 16 * A.card ≤ n+2)
    (hc : (1:ℝ) ≤ A.card) (a : Data A)
    (he : 48 * (A.card:ℝ) ≤ observed a) (hu : observed a ≤ 3/2 * Count n) :
    -logRef k a ≤ 4 * observed a := by
  let D := dim n
  let m : ℝ := 3 * A.card
  let T := 3 * Count n
  let E := D * (used k a / T)
  have hN : 16 * (A.card : ℝ) ≤ Count n := by unfold Count; exact_mod_cast hA
  have hk : 0 < Count k := by unfold Count; positivity
  have hn : 0 < Count n := by linarith
  have hd : 0 < D := by unfold D dim; linarith
  have ht : 0 < T := by unfold T; positivity
  have hd' : D ≤ T := by unfold D dim T; linarith
  have hd'' : T ≤ 2 * D := by unfold T D dim; linarith
  have hm : 1 ≤ m := by unfold m; linarith
  have hx : 0 ≤ used k a / T := div_nonneg ((observed_nonneg a).trans (observed_le k a)) ht.le
  have htx : T * (used k a / T) = used k a := mul_div_cancel₀ _ ht.ne'
  have hl : 8*m ≤ E := by
    have h := mul_le_mul_of_nonneg_right hd'' hx
    unfold m E
    linarith only [h,htx,he,observed_le k a]
  have hg : E ≤ 3*D/4 := by
    have h : used k a / T ≤ 3/4 := by
      rw [div_le_iff₀ ht]
      unfold T
      linarith [used_upper r hA a]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left h hd.le]
  have hE : E ≤ 3/2 * observed a :=
    (mul_le_mul_of_nonneg_right hd' hx).trans (htx.trans_le (used_upper r hA a))
  have hbound := Sphere.wide_reference_bound hm (N:=D) (by linarith) hl hg
  have heq : E / D = used k a / T := by unfold E; field_simp
  rw [heq] at hbound
  have hlog : log (π * T) ≤ log (π * D) + 1 := by
    have hle : π * T ≤ π * D * 2 := by nlinarith only [mul_le_mul_of_nonneg_left hd'' pi_pos.le]
    refine (log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hpos : 0 ≤ log (Count n / Count k) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hk]
    linarith [r.count]
  change -(log (Real.Gamma (D / 2)) - log (Real.Gamma ((D-m) / 2)) -
    m / 2 * log (π * T) + 3 / 2 * log (Count n / Count k) +
    (D-m-2) / 2 * log (1 - used k a / T)) ≤ _
  have hml : m ≤ observed a := by unfold m; linarith
  linarith only [hbound,hE,hpos,hml,hm,mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ m / 2 by linarith)]

end KacRelaxation.Peel
