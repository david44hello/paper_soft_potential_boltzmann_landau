-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.GasHeat
public import KacRelaxation.Proofs.WedgeSum
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ} {C : Calculus n} {F G : Curve n}

def UpperMinor : Prop :=
  ∀ {n : ℕ} (x g : Gas n) (j k : Idx n),
    (j = 0 ∨ j = 1 ∨ j = 2) → (k = 0 ∨ k = 1 ∨ k = 2) →
    minorSq x g 0 j k ≤ 16 * tripleEnergy x * orbitSquare x g

def Relabel : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ i j k : Idx n, ∃ (e : Equiv.Perm (Idx n)) (r s : Idx n),
    e 0 = i ∧ e r = j ∧ e s = k ∧
    (r = 0 ∨ r = 1 ∨ r = 2) ∧ (s = 0 ∨ s = 1 ∨ s = 2)

def orbitInfo (C : Calculus n) (f : Field n) :=
  ∫ x, tripleEnergy x * orbit C f x ∂πN n

private theorem minor_integral (hn : 2 ≤ n) (hu : UpperMinor) (hr : Relabel)
    (h : Regularity C) (hp : HeatPair C F G) {t : ℝ} (ht : 0 < t) (i j k : Idx n) :
    (∫ x, F t x * minorSq x (logGrad C (F t) x) i j k ∂πN n) ≤ 16 * orbitInfo C (F t) := by
  obtain ⟨e,r,s,hei,her,hes,hr',hs'⟩ := hr hn i j k
  let a := fun x => F t x * minorSq x (logGrad C (F t) x) 0 r s
  have hi : Integrable a (πN n) := h.minor _ hp.path _ ht _ _ _
  have hem := gas_permute e
  have him : Integrable a ((πN n).map (fun x => x ∘ e)) := by rwa [hem.map_eq]
  have he := integral_map hem.measurable.aemeasurable him.aestronglyMeasurable
  rw [hem.map_eq] at he
  calc
    _ = ∫ x, a x ∂πN n := by
      rw [he]
      apply integral_congr_ae
      filter_upwards [hp.symm _ ht e, hp.equivariant _ ht e] with x hx hx'
      simp only [a, hx, hx', minorSq, Function.comp_apply, hei, her, hes]
    _ ≤ _ := by
      unfold orbitInfo
      rw [← integral_const_mul]
      refine integral_mono_ae hi ((h.orbit_int _ hp.path _ ht id continuous_id).const_mul _) ?_
      filter_upwards [(hp.trace.dens _ ht.le).nonneg] with x hx
      unfold a orbit
      linarith only [mul_le_mul_of_nonneg_left (hu x (logGrad C (F t) x) r s hr' hs') hx]

theorem orbit_comparison (hn : 2 ≤ n) (hu : UpperMinor) (hr : Relabel)
    (hd : Diffusion C) (h : Regularity C) (hp : HeatPair C F G) {t : ℝ} (ht : 0 < t) :
    3 / (8 * Count n) * info C (F t) ≤ orbitInfo C (F t) := by
  let a := fun i j k x => F t x * minorSq x (logGrad C (F t) x) i j k
  have ha i j k : Integrable (a i j k) (πN n) := h.minor _ hp.path _ ht i j k
  have hx i j : Integrable (fun x => ∑ k, a i j k x) (πN n) :=
    integrable_finsetSum _ fun k _ => ha i j k
  have hy i : Integrable (fun x => ∑ j, ∑ k, a i j k x) (πN n) :=
    integrable_finsetSum _ fun j _ => hx i j
  have hl := hd.log F hp.path.1 hp.path.2.1
  have hi := hd.grad_integrable F (logarithm F) hp.path.1 hl t ht
  have hN : 0 < Count n := by unfold Count; positivity
  have hh : 6 * Count n ^ 2 * info C (F t) ≤ Count n ^ 3 * (16 * orbitInfo C (F t)) := by
    calc
      _ ≤ ∫ x, ∑ i, ∑ j, ∑ k, a i j k x ∂πN n := by
        rw [info, ← integral_const_mul]
        refine integral_mono_ae (hi.const_mul _) (integrable_finsetSum _ fun i _ => hy i) ?_
        filter_upwards [gas_shell n, hd.tangent _ hl t ht, (hp.trace.dens _ ht.le).nonneg]
          with x hxx hxg hxf
        have hlow := mul_le_mul_of_nonneg_left (minor_lower hxx.2 hxx.1 hxg) hxf
        simp only [a, ← Finset.mul_sum]
        exact le_trans (le_of_eq (mul_left_comm _ _ _)) hlow
      _ = ∑ i, ∑ j, ∑ k, ∫ x, a i j k x ∂πN n := by
        rw [integral_finsetSum _ fun i _ => hy i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hx i j]
        exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => ha i j k
      _ ≤ ∑ _i : Idx n, ∑ _j : Idx n, ∑ _k : Idx n, 16 * orbitInfo C (F t) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => minor_integral hn hu hr h hp ht i j k
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Count]
        ring
  apply le_of_mul_le_mul_left _ (show 0 < 16 * Count n ^ 3 by positivity)
  calc
    _ = 6 * Count n ^ 2 * info C (F t) := by field_simp; ring
    _ ≤ _ := hh.trans_eq (by ring)

end KacRelaxation.Triples
