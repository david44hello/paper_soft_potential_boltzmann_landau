-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Total
public import KacRelaxation.Soft.Growth
public import KacRelaxation.Soft.Regularize
public import KacRelaxation.Soft.Triples

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
variable {n : ℕ} {γ M : ℝ} {m : Model} {d : Data} {f : Gas n → ℝ}

def BoxMaster (d : Data) (γ C : ℝ) :=
  ∀ m, Matches d m → ∀ n, 2 ≤ n → ∀ F : Gas n → ℝ, Density (πN n) F →
    Peel.invariant F → (∃ B, Boxed F B) → production m γ F ≠ ∞ → ∀ L : ℝ, 48 ≤ L →
    h (πN n) F ≤ outsideH L F + C * L^(α γ) * (production m γ F).toReal +
      C * avg F (high (L/3))

def BoxLinear (d : Data) (γ C : ℝ) :=
  ∀ m, Matches d m → ∀ n, 2 ≤ n → ∀ F : Gas n → ℝ, Density (πN n) F →
    Peel.invariant F → (∃ B, Boxed F B) → production m γ F ≠ ∞ →
    h (πN n) F ≤ C * Count n^(α γ) * (production m γ F).toReal

theorem box_slices (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hg : γ ≤ 0)
    (hm : Matches d m) (hf : Boxed f M) (hs : Peel.invariant f)
    (hD : production m γ f ≠ ∞) : SliceBound m γ f (production m γ f) := by
  cases m with
  | jump b =>
    have hb : Measurable b := by
      cases d with
      | grazing x y z => exact hm.1
      | diffusion => exact False.elim hm
    exact jump_slices ht hn hg b hb hf hs
  | landau => exact landau_slices ht hn hg hf hs hD

theorem box_bounds (inputs : SurfaceInputs) (three : ThreeGoal) (hg : Range d γ) :
    (∃ K, 1 ≤ K ∧ BoxMaster d γ K) ∧ (∃ K, 1 ≤ K ∧ BoxLinear d γ K) := by
  have ht := inputs.triples
  have hq := fun n hn => (inputs.heat n hn).1
  have hw := weighted_triples inputs.heat
  obtain ⟨a,b,c,ha,hb,hc,h3⟩ := three d hg.1
  constructor
  · obtain ⟨C,hC,hw'⟩ := Peel.homogeneous ht hq hw
    obtain ⟨K,hK,h⟩ := master_constants C a b c γ hC ha hb hc
    refine ⟨K,hK,?_⟩
    rintro m hm n hn f hd hs ⟨M,hf⟩ hD L hL
    have hw'' := box_slices ht hn hg.2.1 hm hf hs hD
    have hsym : Symmetric (πN n) f := fun e => ae_of_all _ (hs e)
    have hfast := fast_total ht hn hf hsym hm ha hb hc h3 hL hw'' hD
    have hslow := slow_total ht hn hf hsym hm ha hb hc h3 hL hw'' hD
    have hsum := (Peel.signed_sum hf hsym hL).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Peel.pattern_cost inputs.marginal ht inputs.chain
        inputs.projection hC hw' hn hL hf hd hs) (by norm_num)) le_rfl)
    have hN : 1 ≤ Count n := by unfold Count; exact_mod_cast (show 1 ≤ n+2 by omega)
    have hp : 0 ≤ avg f (high (L/3)) :=
      integral_nonneg fun v => mul_nonneg (Peel.Strict.high_nonneg L 0 v) (hf.bound v).1
    exact h _ _ _ _ _ _ _ _ hN hL ENNReal.toReal_nonneg hp hfast hslow hsum
  · obtain ⟨C,hC,hw'⟩ := hw
    obtain ⟨K,hK,h⟩ := unconditional_constants C c γ hC hc
    refine ⟨K,hK,?_⟩
    rintro m hm n hn f hd hs ⟨M,hf⟩ hD
    have hw'' := box_slices ht hn hg.2.1 hm hf hs hD
    have hsym : Symmetric (πN n) f := fun e => ae_of_all _ (hs e)
    have hh := hw' n hn f hd hsym ⟨M,ae_of_all _ fun v => (hf.bound v).2⟩
    rw [← Peel.gap_cost ht (hq n hn) hn hf hd (by norm_num : (0:ℝ) ≤ 2)] at hh
    have hN : 1 ≤ Count n := by unfold Count; exact_mod_cast (show 1 ≤ n+2 by omega)
    exact h _ _ _ hN ENNReal.toReal_nonneg (hh.trans (mul_le_mul_of_nonneg_left
      (weighted_total ht hn hf hm ha hb hc h3 hw'' hD) (by linarith)))

end KacRelaxation.Soft
