-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordLaw
public import KacRelaxation.Proofs.TreeSpread

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

lemma compact_shell (n : ℕ) : IsCompact (shellSet n) := by
  have hclosed : IsClosed (shellSet n) :=
    (isClosed_eq (show Continuous (energy (n := n) (X := V)) by unfold energy; fun_prop)
      continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_closedBall (0 : Gas n) (√(3 * Count n))).of_isClosed_subset hclosed
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt (norm_nonneg _) (by unfold Count; positivity) |>.mpr
  rw [← hx.1]
  exact Finset.single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def SplitBound (k : ℕ) (P : Set (Gas n) → ℝ≥0∞) :=
  ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ bad good : Measure (Gas n), bad Set.univ ≤ ENNReal.ofReal (k*r) ∧
    (∀ S : Set (Gas n), MeasurableSet S →
      good S ≤ ENNReal.ofReal (k/r^k) * πN n S) ∧
    ∀ S : Set (Gas n), MeasurableSet S → P S = bad S + good S

/-- The local smoothing estimate. For a single full-rank parameterization,
bound the law uniformly for initial points near x on the shell. -/
def LocalSmoothing (n : ℕ) :=
  ∃ R, UniformAction R ∧
    ∀ w ∈ words (rankLength n) (seed n), ∀ x ∈ shellSet n, ∀ B : Fin w.length → Frame,
    endpoint w B 0 x = x →
    (∀ z, centeredTangent x z → ∃ A, fderiv ℝ (fun C => endpoint w B C x) 0 A = z) →
    ∃ m : ℕ, ∀ᶠ y in 𝓝 x, y ∈ shellSet n → ∀ k ≥ m, SplitBound k (fun S =>
      accumulate R w (fun A => S.indicator (fun _ => 1) (endpoint w B A y)))

theorem split_of_local (h : LocalSmoothing n) : WordSplit n := by
  obtain ⟨R,hR,h⟩ := h
  let P (w : List (Label n)) (y : Gas n) (k : ℕ) := SplitBound k (fun S => arrival S w y)
  have hw : ∀ᶠ k : ℕ in atTop, ∀ w ∈ words (rankLength n) (seed n),
      ∀ y ∈ shellSet n, P w y k := by
    rw [eventually_all_finset]
    intro w hmem
    let U (m : ℕ) := interior {y | y ∈ shellSet n → ∀ k ≥ m, P w y k}
    have hu : Monotone U := fun _ _ hle => interior_mono
      (fun _ hy hys k hk => hy hys k (hle.trans hk))
    have hcover : shellSet n ⊆ ⋃ m, U m := by
      intro x hx
      obtain ⟨B,hB,hD⟩ := endpoint_rank hx hmem
      obtain ⟨m,hm⟩ := h w hmem x hx B hB hD
      refine mem_iUnion.mpr ⟨m,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [hm] with y hy
      intro hys k hk r hr hr'
      obtain ⟨b,g,hb,hg,he⟩ := hy hys k hk r hr hr'
      exact ⟨b,g,hb,hg,fun S hS => (word_law hR hS w B y).symm.trans (he S hS)⟩
    obtain ⟨m,hm⟩ := (compact_shell n).elim_directed_cover U (fun _ => isOpen_interior)
      hcover hu.directed_le
    filter_upwards [eventually_ge_atTop m] with k hk
    exact fun y hy => interior_subset (hm hy) hy k hk
  obtain ⟨k,hk,hpos⟩ := (hw.and (eventually_gt_atTop 0)).exists
  exact ⟨rankLength n,k,k,rank_pos n,hpos,by positivity,hk⟩

end Shell

end KacRelaxation
