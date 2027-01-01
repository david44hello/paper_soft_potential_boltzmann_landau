-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.RateLimit
public import KacRelaxation.Soft.DynamicResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {m : Model} {γ : ℝ} {f : Gas n → ℝ} {F : ℝ → Gas n → ℝ}

lemma clip_pos (hf : Positive f) (k : ℕ) : Positive (clipped f k) ∧ Bdd (πN n) (clipped f k) := by
  let _ := gas_probability n
  exact ⟨⟨hf.1.min measurable_const,hf.2.1.mono (fun _ h => le_min h (by positivity)),
    hf.2.2.inf (integrable_const (k:ℝ))⟩,
    ⟨k,ae_of_all _ fun x => min_le_right (f x) (k:ℝ)⟩⟩

variable {S : Operator n}

lemma heat_limit (h : Canonical m γ S) (hf : Positive f) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun k => ∫ x, |S t (clipped f k) x - S t f x| ∂πN n) atTop (𝓝 0) := by
  have hh := h.positive f hf t ht
  have hk (k) := h.positive _ (clip_pos hf k).1 t ht
  rw [← integral_zero (μ:=πN n) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (S t f)
    (fun k => (((hk k).1.sub hh.1).abs).aestronglyMeasurable) hh.2.2 ?_ ?_
  · intro k
    filter_upwards [h.monotone _ hf t ht,(hk k).2.1,hh.2.1] with x hx hy hz
    change 0 ≤ S t (clipped f k) x at hy
    change 0 ≤ S t f x at hz
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by linarith,by linarith [hx.1 k]⟩
  filter_upwards [h.monotone _ hf t ht] with x hx
  simpa using (hx.2.sub (tendsto_const_nhds (x:=S t f x))).abs

theorem solution (h : Canonical m γ S) (hf : Good f) :
    Solution m γ (fun t => S t f) ∧ S 0 f = f := by
  have hp := positive_of_density hf.1
  refine ⟨⟨fun t ht => ⟨(h.positive f hp t ht).1,(h.positive f hp t ht).2.2⟩,
    fun k t => S t (clipped f k), ?_,?_⟩, h.zero f⟩
  · intro k
    dsimp only
    rw [h.zero f,h.zero]
    obtain ⟨hk,hk'⟩ := clip_pos hp k
    exact ⟨h.evi _ hk hk',ae_eq_refl _⟩
  exact heat_limit h hp

theorem agrees (h : Canonical m γ S) (hF : Solution m γ F) (hf : Good (F 0))
    (t : ℝ) (ht : 0 ≤ t) : F t =ᵐ[πN n] S t (F 0) := by
  obtain ⟨U,hU,hl⟩ := hF.2
  have hp := positive_of_density hf.1
  let g := S t (F 0)
  have hgi := (h.positive _ hp t ht).2.2
  have hu (k) : U k t =ᵐ[πN n] S t (clipped (F 0) k) := by
    obtain ⟨h1,h2⟩ := clip_pos hp k
    exact h.unique _ h1 h2 _ (hU k).1 (hU k).2 t ht
  have hi (k) := (h.positive _ (clip_pos hp k).1 t ht).2.2.congr (hu k).symm
  have ht' : Tendsto (fun k => ∫ x, |U k t x - g x| ∂πN n) atTop (𝓝 0) := by
    refine (heat_limit h hp t ht).congr' (Eventually.of_forall fun k => integral_congr_ae ?_)
    filter_upwards [hu k] with x hx
    rw [hx]
  have hfi := (hF.1 t ht).2
  have hd : (∫ x, |F t x - g x| ∂πN n) ≤ 0 := by
    have hl' := (hl t ht).add ht'
    rw [add_zero] at hl'
    apply ge_of_tendsto hl'
    filter_upwards with k
    have h1 : Integrable (fun x => |U k t x - F t x|) (πN n) := ((hi k).sub hfi).abs
    have h2 : Integrable (fun x => |U k t x - g x|) (πN n) := ((hi k).sub hgi).abs
    rw [← integral_add h1 h2]
    apply integral_mono ((hfi.sub hgi).abs) (((hi k).sub hfi).abs.add ((hi k).sub hgi).abs)
    intro x
    exact (abs_sub_le _ (U k t x) _).trans_eq (by rw [abs_sub_comm (F t x)]; rfl)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) ((hfi.sub hgi).abs)).mp
    (le_antisymm hd (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem entropy_law (l : RefreshLaw) (hm : ProfileMeasurable m)
    (h : ∀ n, 1 ≤ n → ∃ S : Operator n, Canonical m γ S) :
    EntropyLaw m γ := by
  constructor
  · intro n hn f hf
    obtain ⟨S,hS⟩ := h n hn
    exact ⟨_, solution hS hf⟩
  intro n hn F hF hf hi
  obtain ⟨S,hS⟩ := h n hn
  have he := agrees hS hF hf
  have hgood (t) (ht : 0 ≤ t) := entropy_good hS.toHeatCalculus hf hi t ht
    (he t ht) (hF.1 t ht).1
  refine ⟨hgood,?_⟩
  let X := fun k t => S t (clipped (F 0) k)
  have hp := positive_of_density hf.1
  have hh (k) := clip_pos hp k
  choose g hg using fun k => hS.chain _ (hh k).1 (hh k).2 _ (step_range k).1
  refine pass_dissipation l hm (fun t ht => ⟨(hgood t ht).1.1,(hgood t ht).2.1⟩)
    (X:=X) (fun k t ht => hS.positive _ (hh k).1 t ht) ?_ hg
  intro t ht
  filter_upwards [hS.monotone _ hp t ht,he t ht] with x hx hy
  rw [hy]
  exact hx

end KacRelaxation.Soft
