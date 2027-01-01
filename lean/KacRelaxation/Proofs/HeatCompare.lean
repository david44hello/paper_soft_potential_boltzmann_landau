-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace KacRelaxation

theorem heat_compare {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 < N)
    (H d : ℝ → ℝ) (P D : ι → ℝ → ℝ)
    (hh : ContinuousOn H (Ici 0)) (hp : ∀ i, ContinuousOn (P i) (Ici 0))
    (hhd : ∀ t : ℝ, 0 < t → HasDerivAt H (d t) t)
    (hpd : ∀ i t, 0 < t → HasDerivAt (P i) (D i t) t)
    (hsm : ∀ t : ℝ, 0 < t → ∑ i, D i t ≤ N * d t)
    (hend : Tendsto H atTop (𝓝 0)) (hn : ∀ i t, 0 < t → 0 ≤ P i t) :
    N * H 0 ≤ ∑ i, P i 0 := by
  let R (t : ℝ) := (∑ i, P i t) - N * H t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt R ((∑ i, D i t) - N * d t) t :=
    (HasDerivAt.fun_sum fun i _ => hpd i t ht).sub ((hhd t ht).const_mul N)
  have hc : ContinuousOn R (Ici 0) :=
    (continuousOn_finsetSum _ fun i _ => hp i).sub (continuousOn_const.mul hh)
  have hant : AntitoneOn R (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      exact sub_nonpos.mpr (hsm t ht)
  have hl : Tendsto (fun t => N * H t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hend.const_mul N
  have h : N * H 0 - (∑ i, P i 0) ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hmono := hant (Set.mem_Ici.mpr (le_refl (0:ℝ))) ht.le ht.le
    have hpos := Finset.sum_nonneg (s := Finset.univ) fun i _ => hn i t ht
    unfold R at hmono
    linarith
  exact sub_nonpos.mp h

end KacRelaxation
