-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Triples
public import KacRelaxation.Soft.StaticJoin
public import KacRelaxation.Soft.StaticFinish

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

lemma master_mono {d : Data} {γ C K : ℝ} (h : Master d γ C)
    (hc : C ≤ K) : Master d γ K := by
  intro m hm n hn F hf hi hd L hl
  have ha : 0 ≤ L := by linarith
  have ht := avg_nonneg hf.1 (high_nonneg (L/3))
  apply (h m hm n hn F hf hi hd L hl).trans
  gcongr

/-- All seven conclusions, including the three-particle case, follow from
the master threshold estimate and the three-particle inequalities. -/
theorem uniform_of_master (three : ThreeGoal) (master : MasterGoal) : StaticGoal := by
  intro d γ hr
  obtain ⟨a,b,c,ha,_,hc,ht⟩ := three d hr.1
  obtain ⟨C,hC,hm⟩ := master d γ hr
  let L := c * (18:ℝ)^(|γ|/2)
  let K := max C L
  have hK := hC.trans (le_max_left C L)
  have h3 : ∀ m, Matches d m → ∀ F : Gas 1 → ℝ, Good F → production m γ F ≠ ∞ →
      h (πN 1) F ≤ K * (production m γ F).toReal := by
    intro m hmatch F hf hd
    exact (three_linear hr.2.1 ha hc ht m hmatch F hf hd).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right C L) ENNReal.toReal_nonneg)
  exact ⟨K+1,static_of_basic (by linarith : 1 ≤ max C L + 1)
    (basic_of_master hK (master_mono hm (le_max_left C L)) h3)⟩

end KacRelaxation.Soft
