-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TreeWords
public import KacRelaxation.Proofs.PruneResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- For each fixed word, the law can be split at every scale r into
a part of mass at most Cr and a part with density at most C/r^k.
The constants may depend on the size. This is still a proof obligation. -/
def WordSplit (n : ℕ) :=
  ∃ (l k : ℕ) (C : ℝ), 0 < l ∧ 0 < k ∧ 0 < C ∧
    ∀ w ∈ words l (seed n), ∀ x ∈ shellSet n, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ bad good : Measure (Gas n), bad Set.univ ≤ ENNReal.ofReal (C*r) ∧
      (∀ S : Set (Gas n), MeasurableSet S →
        good S ≤ ENNReal.ofReal (C/r^k) * πN n S) ∧
      ∀ S : Set (Gas n), MeasurableSet S → arrival S w x = bad S + good S

lemma split_small {u : ℝ≥0∞} {k : ℕ} {C z : ℝ}
    (hC : 0 < C) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hu : ∀ r : ℝ, 0 < r → r ≤ 1 →
      u ≤ ENNReal.ofReal (C*r) + ENNReal.ofReal (C/r^k) * ENNReal.ofReal z) :
    u ≤ ENNReal.ofReal (2*C*z^((1:ℝ)/(k+1:ℝ))) := by
  rcases hz.eq_or_lt with h|h
  · subst z
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hh : Continuous (fun r : ℝ => ENNReal.ofReal (C*r)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
      simpa using hh.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
    have he : u ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with r hr hr'
      simpa using hu r hr (le_of_lt hr')
    exact he.trans bot_le
  let r := z^((1:ℝ)/(k+1:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := rpow_le_one hz hz' (by positivity)
  have hk : r^(k+1) = z := by
    unfold r
    rw [← rpow_natCast, ← rpow_mul hz, Nat.cast_add,Nat.cast_one,
      div_mul_cancel₀ _ (by positivity : (k+1:ℝ) ≠ 0),rpow_one]
  refine (hu r hr hr1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  change C*r + C/r^k*z = 2*C*r
  rw [← hk,pow_succ,← mul_assoc (C/r^k),div_mul_cancel₀ _ (by positivity)]
  ring

theorem estimate_of_split (hw : WordSplit n) : WordEstimate n := by
  let _ := gas_probability n
  obtain ⟨l,k,C,hl,hk,hC,hsplit⟩ := hw
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let δ := (1:ℝ)/(k+1:ℝ)/l
  have hδ : δ < 1 := by
    unfold δ
    exact (div_lt_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact ((div_lt_one (by positivity)).mpr (by linarith)).trans_le hl')
  refine ⟨l,2*C+1,δ,hl,by positivity,by unfold δ; positivity,hδ,?_⟩
  intro S hS _ x hx w hw
  have hz : 0 ≤ (πN n).real S := measureReal_nonneg
  have hz' : (πN n).real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
  have hu : arrival S w x ≤ ENNReal.ofReal (2*C*(πN n).real S ^ ((1:ℝ)/(k+1:ℝ))) := by
    refine split_small hC hz hz' ?_
    intro r hr hr1
    obtain ⟨bad,good,hb,hg,he⟩ := hsplit w hw x hx r hr hr1
    rw [he S hS, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact add_le_add ((measure_mono (subset_univ S)).trans hb) (hg S hS)
  refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, ← rpow_natCast ((πN n).real S ^ δ), ← rpow_mul hz,
    show δ * l = (1:ℝ)/(k+1:ℝ) from div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right ((show 2*C ≤ 2*C+1 by linarith).trans
    (le_self_pow₀ (by linarith) hl.ne')) (by positivity)

end Shell

end KacRelaxation
