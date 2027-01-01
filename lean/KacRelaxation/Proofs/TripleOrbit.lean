-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TripleComparison
public import KacRelaxation.Proofs.WedgeTop
public import KacRelaxation.Proofs.TripleNames

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ}

theorem orbit_remove (x g p : Gas n)
    (hp : ∀ i : Idx n, (i = 0 ∨ i = 1 ∨ i = 2) → angularGrad x p i = 0) :
    orbitSquare x g = orbitSquare x (g-p) := by
  have hm : tripleMean (g-p) = tripleMean g - tripleMean p := by
    simp only [tripleMean, Pi.sub_apply]
    module
  have hz (i : Idx n) : (g-p) i - tripleMean (g-p) =
      (g i - tripleMean g) - (p i - tripleMean p) := by
    rw [hm, Pi.sub_apply]
    abel
  have hs (i : Idx n) : angularGrad x (g-p) i = angularGrad x g i - angularGrad x p i := by
    simp only [angularGrad, hz, inner_sub_right]
    module
    <;> ring
  unfold orbitSquare tripleSq
  simp only [hs, hp 0 (Or.inl rfl), hp 1 (Or.inr (Or.inl rfl)),
    hp 2 (Or.inr (Or.inr rfl)), sub_zero]

theorem weight_from_projection (hin : Inputs)
    (hproj : ∀ {n : ℕ}, 2 ≤ n → ∀ x g : Gas n, orbitSquare x g ≤ energy g) :
    WeightedTriples := by
  refine weighted_from_inputs hin (by intro n; exact minor_upper) (by intro n; exact triple_names) ?_
  intro n hn x g p hp
  rw [orbit_remove x g p hp]
  exact hproj hn x (g-p)

end KacRelaxation.Triples
