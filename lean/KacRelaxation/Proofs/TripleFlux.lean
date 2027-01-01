-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TripleTrace
public import KacRelaxation.Proofs.TripleSum
public import KacRelaxation.Proofs.TripleZero
public import KacRelaxation.Proofs.TripleVertical

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n} {F G : Curve n}

theorem cost_mono (hq : Projection n) (hp : HeatPair C F G) {t : ℝ} (ht : 0 ≤ t)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ e, 0 ≤ e → a e ≤ b e) :
    cost (F t) (G t) (fun x => a (tripleEnergy x)) ≤
    cost (F t) (G t) (fun x => b (tripleEnergy x)) := by
  have h0 := hq _ _ (hp.trace.dens t ht) (hp.trace.bdd t ht) (hp.cond t ht)
  have hs := (h0 (fun e => b e - a e) (hb.sub ha)).2.2 fun e he => sub_nonneg.mpr (h e he)
  apply sub_nonneg.mp
  rw [cost, cost, ← integral_sub (h0 b hb).1 (h0 a ha).1]
  simpa only [cost, sub_mul] using hs

private theorem drift_upper {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    max 0 (12 - 2 * (1 - 1 / Count n) * e) * e / 8 ≤ 12 := by
  have hn' : 4 ≤ Count n := by unfold Count; norm_cast; omega
  have hn0 : 0 < Count n := by linarith
  have hn1 : 1 / Count n ≤ 1/4 := by rw [div_le_iff₀ hn0]; linarith
  have ha : 12 - 2 * (1 - 1 / Count n) * e ≤ 12 - 3/2 * e := by
    linarith only [mul_le_mul_of_nonneg_right hn1 he]
  by_cases h8 : e ≤ 8
  · have hu : max 0 (12 - 2 * (1 - 1 / Count n) * e) ≤ 12 :=
      max_le (by norm_num) (by linarith)
    linarith only [mul_le_mul hu h8 he (by norm_num : (0 : ℝ) ≤ 12)]
  rw [max_eq_left (by linarith)]
  norm_num

def OrbitBound (n : ℕ) : Prop :=
  ∀ x g p : Gas n, (∀ i : Idx n, (i = 0 ∨ i = 1 ∨ i = 2) → angularGrad x p i = 0) →
    orbitSquare x g ≤ energy (g - p)

theorem flux_bound (hn : 2 ≤ n) (ho : OrbitBound n) (hq : Projection n)
    (h : Regularity C) (hls : OrbitLS C) (hp : HeatPair C F G)
    {t : ℝ} (ht : 0 < t) :
    costDerivative C (F t) (G t) ≤ -orbitInfo C (F t) := by
  let a := fun e : ℝ => 12 - 2 * (1 - 1 / Count n) * e
  let b := fun e => max 0 (a e)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := continuous_const.max ha
  have h1 := cost_mono hq hp ht.le ha hb (fun _ _ => le_max_right ..)
  have h2 := hls F G hp t ht b hb (fun _ _ => le_max_left ..)
  rw [verticalInfo_eq] at h2
  have hi := h.orbit_int F hp.path t ht (fun e => e) continuous_id
  have hj := h.orbit_int F hp.path t ht (fun e => b e * e / 8) (by fun_prop)
  suffices cost (F t) (G t) drift + orbitInfo C (F t) ≤
      ∫ x, weight x * excess C (F t) (G t) x ∂πN n by
    rw [costDerivative]
    linarith
  rw [orbitInfo]
  refine (add_le_add (h1.trans h2) le_rfl).trans ?_
  rw [← integral_add hj hi]
  refine integral_mono_ae (hj.add hi) (h.extra _ _ hp _ ht) ?_
  filter_upwards [hp.invariant t ht, (hp.trace.dens t ht.le).nonneg] with x hx hx'
  have hle := ho x (logGrad C (F t) x) (logGrad C (G t) x) hx
  have hle' : orbit C (F t) x ≤ excess C (F t) (G t) x :=
    mul_le_mul_of_nonneg_left hle hx'
  have hor : 0 ≤ orbit C (F t) x := by unfold orbit orbitSquare tripleSq; positivity
  have hd : b (tripleEnergy x) * tripleEnergy x / 8 ≤ 12 := drift_upper hn (triple_nonneg x)
  have hw : 0 ≤ weight x := add_nonneg (by norm_num) (triple_nonneg x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle' hw)
  unfold weight
  linarith only [hor, mul_le_mul_of_nonneg_right hd hor]

end KacRelaxation.Triples
