-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelWeight

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {C : ℝ} {p : Idx n → Gas n → ℝ}

lemma Frame.residual (r : Frame A k) (ht : TripleLaw)
    (hC : 1 ≤ C) (hw : Homogeneous C) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hf : Boxed f B) (hs : invariant f) (ha : eligible A) (hA : 16 * A.card ≤ n+2)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 48 ≤ L) (a : Data A) :
    rawEntropy (πN k) (fun y => piece L A f (fill r a y)) ≤
      16 * C * Count n * L^(1-γ/2) *
        avg r (fun x => weight γ x * gap (piece L A f) x) a := by
  let _ := gas_probability k
  let g := fun y => piece L A f (fill r a y)
  have hb : Boxed g B := (piece_box hf L A).precomp (r.fill_meas a)
  have hc : 0 ≤ C := by linarith
  have hl : 0 < L := by linarith
  have hN : 0 < Count n := by unfold Count; positivity
  have hpos : 0 ≤ avg r (fun x => weight γ x * gap (piece L A f) x) a :=
    integral_nonneg fun y => mul_nonneg (weight_pos _ _).le (gap_nonneg (piece_box hf L A) _)
  have hm : 0 ≤ avg r (piece L A f) a := hb.mean.1
  rcases hm.eq_or_lt with hz|hm
  · rw [raw_zero hb hz.symm]
    exact mul_nonneg (by positivity) hpos
  have hv := variance_lower r hA (avg_support hL a hm).2
  have hi := r.int_fill (show 0 ≤ variance k a by linarith) ht hk (piece_box hf L A) hγ
  have hle := integral_mono (weighted_gap_int ht hk (show (0:ℝ) ≤ 2 by norm_num) hb)
    (hi.const_mul (16 * L^(1-γ/2))) (r.weight_fill hv hn hf ha hγ hg hL)
  rw [integral_const_mul] at hle
  have hsize : Count k ≤ Count n := by linarith [r.count,Nat.cast_nonneg (α:=ℝ) A.card]
  refine (hw hk hb (r.slice_inv hs L a)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsize hc) hle
    (integral_nonneg fun y => mul_nonneg (weight_pos _ _).le (gap_nonneg hb _)) (by positivity)).trans_eq ?_
  unfold avg
  ring

lemma Frame.estimate (r : Frame A k) (ht : TripleLaw)
    (hC : 1 ≤ C) (hw : Homogeneous C) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hf : Boxed f B) (hs : invariant f) (ha : eligible A) (hA : 16 * A.card ≤ n+2)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 48 ≤ L) (hp : Factor A p) (a : Data A)
    (hu : ∀ v : Gas n, readout A v = a → 0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 5 * observed a + total A p v) :
    avg r (fun x => piece L A f x * log (piece L A f x)) a ≤
      16 * C * avg r (fun x => load A x * piece L A f x) a +
      avg r (fun x => total A p x * piece L A f x) a +
      16 * C * Count n * L^(1-γ/2) *
        avg r (fun x => weight γ x * gap (piece L A f) x) a := by
  let m := avg r (piece L A f) a
  let v := fill r a 0
  have ht' (y : Gas k) : total A p (fill r a y) = total A p v := by
    apply Finset.sum_congr rfl
    intro i _
    have he := hp.localize i (fill r a y) v fun j hj => by
      simp only [v,fill,dite_eq_left hj]
    rw [score,score,he]
  have he₁ : avg r (fun v => load A v * piece L A f v) a = observed a * m := by
    simp only [avg,r.load_fill,integral_const_mul,m]
  have he₂ : avg r (fun v => total A p v * piece L A f v) a = total A p v * m := by
    simp only [avg,ht',integral_const_mul,m]
  have hm : 0 ≤ m := integral_nonneg fun _ => ((piece_box hf L A).bound _).1
  have hh : m * log m ≤ 16 * C * (observed a * m) + total A p v * m := by
    rcases hm.eq_or_lt with hz | hpos
    · rw [← hz]; simp
    have hb := mul_le_mul_of_nonneg_right (show 5 ≤ 16*C by linarith)
      (mul_nonneg (observed_nonneg a) hm)
    linarith only [hb,mul_le_mul_of_nonneg_left (hu v (r.read_fill a 0) hpos) hm]
  rw [he₁,he₂]
  have hr := r.residual ht hC hw hn hk hf hs ha hA hγ hg hL a
  change avg r (fun x => piece L A f x * log (piece L A f x)) a - m * log m ≤ _ at hr
  linarith only [hh,hr]

end KacRelaxation.Peel
