-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Slice

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

theorem slice_smooth (e : Equiv.Perm (Idx n)) (v : Gas n) :
    ContDiff ℝ (⊤ : ℕ∞) (slice e v) := by
  apply contDiff_pi.mpr
  intro k
  simp only [slice, Function.comp_apply]
  split_ifs <;> fun_prop

theorem slice_meas (e : Equiv.Perm (Idx n)) :
    Measurable (Function.uncurry (slice e)) := by
  apply Continuous.measurable
  apply continuous_pi
  intro k
  change Continuous (fun p : Gas n × Gas 1 => slice e p.1 p.2 k)
  simp only [slice, Function.comp_apply, tripleMean, tripleEnergy]
  split_ifs <;> fun_prop

private lemma embed_zero (hn : 2 ≤ n) :
    embed hn 0 = 0 := by
  apply Fin.ext
  simp [embed]

private lemma embed_one (hn : 2 ≤ n) :
    embed hn 1 = 1 := by
  apply Fin.ext
  change 1 = 1 % (n + 2)
  exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma embed_two (hn : 2 ≤ n) :
    embed hn 2 = 2 := by
  apply Fin.ext
  change 2 = 2 % (n + 2)
  exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma embed_injective (hn : 2 ≤ n) :
    Function.Injective (embed hn) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Idx n => k.val) hij

private lemma slice_at_index (hn : 2 ≤ n) (e : Equiv.Perm (Idx n))
    (v : Gas n) (y : Gas 1) (i : Idx 1) :
    slice e v y (index hn e i) =
      tripleMean v + √(tripleEnergy v/9) • y i := by
  simp only [slice, Function.comp_apply, index, Equiv.apply_symm_apply]
  rw [← embed_zero hn, ← embed_one hn, ← embed_two hn]
  simp only [(embed_injective hn).eq_iff]
  fin_cases i <;> rfl

private lemma slice_away (hn : 2 ≤ n) (e : Equiv.Perm (Idx n))
    (v : Gas n) (y : Gas 1) (k : Idx n)
    (hk : ¬ ∃ a : Idx 1, e k = embed hn a) :
    slice e v y k = v (e k) := by
  have h0 : e k ≠ 0 := fun h => hk ⟨0, h.trans (embed_zero hn).symm⟩
  have h1 : e k ≠ 1 := fun h => hk ⟨1, h.trans (embed_one hn).symm⟩
  have h2 : e k ≠ 2 := fun h => hk ⟨2, h.trans (embed_two hn).symm⟩
  simp only [slice, Function.comp_apply, if_neg h0, if_neg h1, if_neg h2]

private lemma post_affine (m : V) (s : ℝ) (hs : 0 ≤ s) (a b w : V) :
    post (m + s • a) (m + s • b) w = m + s • post a b w := by
  have hd : (m + s • a) - (m + s • b) = s • (a - b) := by
    rw [smul_sub]
    abel
  unfold post
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  module

theorem slice_difference (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n) (y : Gas 1)
    (i j : Idx 1) :
    slice e v y (index hn e i) - slice e v y (index hn e j) =
      √(tripleEnergy v/9) • (y i - y j) := by
  rw [slice_at_index, slice_at_index, smul_sub]
  abel

theorem slice_collision (hn : 2 ≤ n) (e : Equiv.Perm (Idx n)) (v : Gas n) (y : Gas 1)
    (i j : Idx 1) (h : i ≠ j) (w : V) :
    slice e v (changePair i j y w) =
      changePair (index hn e i) (index hn e j) (slice e v y) w := by
  have hij : index hn e i ≠ index hn e j := by
    intro he
    exact h (embed_injective hn (e.symm.injective he))
  funext k
  by_cases hi : k = index hn e i
  · subst k
    simp only [changePair, Function.update_of_ne h, Function.update_of_ne hij,
      Function.update_self, slice_at_index]
    exact (post_affine (tripleMean v) _ (Real.sqrt_nonneg _) (y i) (y j) w).symm
  by_cases hj : k = index hn e j
  · subst k
    simp only [changePair, Function.update_self, slice_at_index]
    exact (post_affine (tripleMean v) _ (Real.sqrt_nonneg _) (y i) (y j) (-w)).symm
  simp only [changePair, Function.update_of_ne hj, Function.update_of_ne hi]
  by_cases hk : ∃ a : Idx 1, e k = embed hn a
  · obtain ⟨a, ha⟩ := hk
    have he : k = index hn e a := by
      apply e.injective
      exact ha.trans (e.apply_symm_apply (embed hn a)).symm
    have hai : a ≠ i := fun h' =>
      hi (he.trans (congrArg (index hn e) h'))
    have haj : a ≠ j := fun h' =>
      hj (he.trans (congrArg (index hn e) h'))
    rw [he, slice_at_index, slice_at_index, Function.update_of_ne haj,
      Function.update_of_ne hai]
  · rw [slice_away hn e v _ k hk, slice_away hn e v y k hk]

end KacRelaxation.Soft
