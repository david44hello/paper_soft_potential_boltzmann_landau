-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TripleFlux
public import KacRelaxation.Proofs.HeatCompare

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n} {F G : Curve n}

theorem weight_initial (hq : Projection n) (hp : HeatPair C F G) :
    cost (F 0) (G 0) weight ≤ 13 * tripleCost 2 (F 0) := by
  have h := cost_mono hq hp (t := 0) le_rfl
    (a := fun u => 13 + u) (b := fun u => 13 * (1+u)) (by fun_prop) (by fun_prop)
    (fun u hu => by linarith)
  refine h.trans_eq ?_
  rw [← initial_cost (hp.trace.dens 0 le_rfl) (hp.cond 0 le_rfl), cost, cost, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem weight_comparison (hn : 2 ≤ n) (hu : UpperMinor) (hr : Relabel) (ho : OrbitBound n)
    (hd : Diffusion C) (h : Regularity C) (hq : Projection n) (hls : OrbitLS C)
    (hp : HeatPair C F G) :
    KacRelaxation.h (πN n) (F 0) ≤ (104/3) * tripleCost 2 (F 0) := by
  let P := fun (_ : Unit) t => cost (F t) (G t) weight
  let D := fun (_ : Unit) t => costDerivative C (F t) (G t)
  have hN : 0 < Count n := by unfold Count; positivity
  have hc := heat_compare (ι := Unit) (N := 3/(8 * Count n)) (by positivity)
    (fun t => H (πN n) (F t)) (fun t => -info C (F t)) P D
    (heat_continuous hd hp) (fun _ => cost_continuous hd hq hp)
    (fun _ ht => heat_entropy_deriv hd hp.path ht)
    (fun _ _ ht => cost_deriv hd hp.path hp.projected ht) (by
      intro t ht
      simp only [D, Fintype.sum_unique, mul_neg]
      exact (flux_bound hn ho hq h hls hp ht).trans
        (neg_le_neg (orbit_comparison hn hu hr hd h hp ht)))
    hp.mean (by
      intro _ t ht
      exact (hq _ _ (hp.trace.dens t ht.le) (hp.trace.bdd t ht.le) (hp.cond t ht.le)
        (fun e => 13+e) (by fun_prop)).2.2 fun _ he => by linarith)
  simp only [P,Fintype.sum_unique] at hc
  have hfinal := hc.trans (weight_initial hq hp)
  rw [KacRelaxation.h]
  calc
    _ = (8/3) * (3/(8 * Count n) * H (πN n) (F 0)) := by field_simp
    _ ≤ (8/3) * (13 * tripleCost 2 (F 0)) :=
      mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ = _ := by ring

theorem weighted_from_inputs (hin : Inputs) (hu : UpperMinor) (hr : Relabel)
    (ho : ∀ n, 2 ≤ n → OrbitBound n) : WeightedTriples := by
  refine ⟨104/3, by norm_num, ?_⟩
  intro n hn f hf hs hb
  obtain ⟨hq,C,hd,h,hls,hsmooth⟩ := hin n hn
  obtain ⟨h0,G,hp⟩ := hsmooth f hf hs hb
  simpa only [h0] using weight_comparison hn hu hr (ho n hn) hd h hq hls hp

end KacRelaxation.Triples
