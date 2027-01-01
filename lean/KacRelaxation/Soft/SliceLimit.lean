-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Cheap
public import KacRelaxation.Soft.Approximate
public import KacRelaxation.Soft.SummableError

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open Sphere (Boxed)
variable {n : ℕ} {B γ : ℝ} {f : Gas n → ℝ}

lemma mul_liminf_le (c : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) (h : ∀ k, c * a k ≤ b k) :
    c * liminf a atTop ≤ liminf b atTop := by
  simp only [liminf_eq_iSup_iInf, ENNReal.mul_iSup]
  refine iSup_mono fun s => iSup_mono fun _ => ?_
  refine le_iInf fun k => le_iInf fun hk => ?_
  exact (mul_le_mul_of_nonneg_left
    (iInf_le_of_le k (iInf_le_of_le hk le_rfl)) bot_le).trans (h k)

lemma relaxed_maxwell (g : Gas 1 → ℝ) (v : ℕ → Gas 1 → ℝ)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (he : Tendsto (fun k => squareError (fun y => √(g y)) (v k)) atTop (𝓝 0)) :
    raw .landau 0 1 g ≤ 8 * liminf (fun k => angularForm 0 1 1 (v k)) atTop := by
  rw [raw]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine iSup_le fun ε => iSup_le fun _ => ?_
  have hc : closedForm 0 1 ε (fun y => √(g y)) =
      closedForm 0 1 1 (fun y => √(g y)) := by
    simp only [closedForm,angularForm,zero_div,Real.rpow_zero]
  rw [hc]
  exact relaxed_lower _ 0 1 1 v hv he

theorem permute_error (u v : Gas n → ℝ) (hu : Measurable u) (hv : Measurable v)
    (hs : Peel.invariant u) (e : Equiv.Perm (Idx n)) :
    squareError u (fun x => v (x ∘ e)) = squareError u v := by
  have hp := gas_permute e
  have hm : Measurable (fun x => ENNReal.ofReal ((u x - v x)^2)) :=
    ((hu.sub hv).pow_const _).ennreal_ofReal
  have h := lintegral_map (μ:=πN n) hm hp.measurable
  rw [hp.map_eq] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr_ae
  filter_upwards with x
  rw [hs e x]

theorem landau_slices (ht : Peel.TripleLaw) (hn : 2 ≤ n) (hg : γ ≤ 0)
    (hf : Boxed f B) (hs : Peel.invariant f) (hD : production .landau γ f ≠ ∞) :
    SliceBound .landau γ f (production .landau γ f) := by
  let u := fun x => √(f x)
  let K := ENNReal.ofReal (2 / (Count n * (Count n - 1)))
  have hkp : 0 < K := by
    have hx : 1 < Count n := by unfold Count; exact_mod_cast (show 1 < n+2 by omega)
    unfold K
    exact ENNReal.ofReal_pos.mpr (by have : 0 < Count n := by linarith
                                     have : 0 < Count n - 1 := by linarith
                                     positivity)
  have hle : K * (8 * closedForm γ 1 1 u) ≤ production .landau γ f := by
    rw [production,raw]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
    exact le_iSup_of_le 1 (le_iSup_of_le (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩) le_rfl)
  have hfin : closedForm γ 1 1 u ≠ ∞ := by
    intro htop
    rw [htop,ENNReal.mul_top (by norm_num),ENNReal.mul_top hkp.ne'] at hle
    exact hD (top_unique hle)
  obtain ⟨v,hv,herr,heng⟩ := relaxed_sequence u γ 1 1 hfin
  let w := fun k => landauLocal γ (v k)
  choose e hm he using fun k => low_cost ht hn (w k) (landau_meas γ _ (hv k))
  let q := fun k => draw hn (e k) (w k)
  have hb (k) : (∫⁻ x, q k x ∂πN n) ≤ 12 * (K * angularForm γ 1 1 (v k)) := by
    simpa only [K,q,w,threeSum,landauLocal,angularForm,one_mul] using he k
  let V := fun k (x : Gas n) => v k (x ∘ e k)
  have hu : Measurable u := hf.meas.sqrt
  have hsm : Peel.invariant u := fun e x => congrArg Real.sqrt (hs e x)
  have hh : ∀ k, squareError u (V k) ≤ (1/2:ℝ≥0∞)^k := by
    intro k
    exact (permute_error u _ hu (hv k).continuous.measurable hsm (e k)).trans_le (herr k)
  have hmV : ∀ k, Measurable (V k) :=
    fun k => (hv k).continuous.measurable.comp (gas_permute (e k)).measurable
  let T := slice (Equiv.refl (Idx n))
  have ha := slice_convergence T (slice_uniform ht hn _) u hu V hmV hh
  have hpoint : ∀ᵐ x ∂πN n, partCost .landau γ f x ≤ 8 * liminf (fun k => q k x) atTop := by
    filter_upwards [ha] with x hx
    let g := f ∘ T x
    let a := fun k => v k ∘ slice (e k) x
    have hsm' : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) :=
      fun k => (hv k).comp (slice_smooth _ _)
    have hz := relaxed_maxwell g a hsm' hx
    apply (part_le _ _ hf x).trans
    apply (mul_le_mul_of_nonneg_left hz bot_le).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine mul_liminf_le _ _ _ fun k => ?_
    exact (mul_le_mul_of_nonneg_left (slice_smooth_energy hn (e k) x hg (v k))
      bot_le).trans_eq (loss_cancel γ x (q k x))
  have ht0 : Tendsto (fun k : ℕ => (1/2 : ℝ≥0∞)^k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hlim : liminf (fun k => ∫⁻ x, q k x ∂πN n) atTop ≤ 12 * (K * closedForm γ 1 1 u) := by
    have hT : Tendsto (fun k : ℕ => 12 * (K * (closedForm γ 1 1 u + (1/2:ℝ≥0∞)^k)))
        atTop (𝓝 (12 * (K * closedForm γ 1 1 u))) := by
      have ha' := (tendsto_const_nhds (x:=closedForm γ 1 1 u)).add ht0
      rw [add_zero] at ha'
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (a:=K) ha'
        (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (by norm_num))
    rw [← hT.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    exact (hb k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (heng k) bot_le) bot_le)
  apply (lintegral_mono_ae hpoint).trans
  rw [lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ∞)]
  refine (mul_le_mul_of_nonneg_left
    ((lintegral_liminf_le (f:=q) hm).trans hlim) bot_le).trans ?_
  rw [mul_left_comm, mul_left_comm 8 K]
  exact mul_le_mul_of_nonneg_left hle bot_le

end KacRelaxation.Soft
