-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct
public import KacRelaxation.Soft.Quadratic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}
theorem physical_change (y : Frame) (hy : 0 < y.2)
    (i j : Idx n) (x : Gas n) (ω : V) :
    physical y (changePair i j x ω) = changePair i j (physical y x) ω := by
  have hp (z : V) :
      post (physical y x i) (physical y x j) z = y.1 + y.2 • post (x i) (x j) z := by
    unfold physical post
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hy.le]
    module
  funext k
  by_cases hk : k = j
  · subst k
    conv_rhs => rw [changePair,Function.update_self,hp]
    simp [physical,changePair]
  by_cases h : k = i
  · subst k
    conv_rhs => rw [changePair,Function.update_of_ne hk,Function.update_self,hp]
    simp [physical,changePair,hk]
  simp [physical,changePair,hk,h]

theorem pair_factor (f : V → ℝ) (i j : Idx n) (hij : i ≠ j) (v : Gas n) :
    sample f v = other f i j v * (f (v i) * f (v j)) := by
  let w := fun k => f (v k)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have h₁ := Finset.prod_erase_mul _ w hj
  have h₂ := Finset.prod_erase_mul _ w (Finset.mem_univ i)
  change (∏ k, w k) = (∏ k ∈ (Finset.univ.erase i).erase j, w k) * (w i * w j)
  rw [← h₂,← h₁]
  ring
theorem pair_factor_out (f : V → ℝ) (i j : Idx n) (hij : i ≠ j)
    (v : Gas n) (w : V) :
    sample f (changePair i j v w) = other f i j v *
      (f (post (v i) (v j) w) * f (post (v i) (v j) (-w))) := by
  have ho : other f i j (changePair i j v w) = other f i j v := by
    unfold other
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    simp [changePair,hkj,(Finset.mem_erase.mp hki).1]
  rw [pair_factor f i j hij,ho]
  simp [changePair,hij]

theorem diss_multiplier (x y c : ℝ) (hc : 0 ≤ c) :
    diss (c*x) (c*y) = ENNReal.ofReal c * diss x y := by
  rcases hc.eq_or_lt with hz | hp
  · simp [← hz,diss]
  exact diss_scale x y hp

end KacRelaxation.Soft
