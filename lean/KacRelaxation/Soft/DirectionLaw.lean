-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PairReturn
public import KacRelaxation.Soft.CoreBound
public import KacRelaxation.Soft.ShellLipschitz
public import KacRelaxation.Proofs.Refresh

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n} {γ : ℝ} {b : Profile}

lemma refresh_integral (l : RefreshLaw) (hij : i ≠ j)
    (f : Gas n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂πN n) = ∫⁻ x, ∫⁻ u, f (changePair i j x u) ∂angular ∂πN n := by
  let _ := angle_probability
  have ht := l n i j hij
  have hh := lintegral_map (μ:=(πN n).prod angular) hf ht.measurable
  rw [ht.map_eq] at hh
  exact hh.trans (lintegral_prod _ (hf.comp ht.measurable).aemeasurable)

theorem kernel_symmetry (l : RefreshLaw) (n : ℕ) : KernelSymmetry n := by
  let _ := angle_probability
  intro i j hij W hW g hg
  have hz : Measurable (fun p : Gas n × V => p.1 i - p.1 j) := by fun_prop
  have hcos : Measurable (fun p : Gas n × V => cosine (p.1 i - p.1 j) p.2) := by
    unfold cosine
    fun_prop
  refine refresh_swap (T:=changePair i j) (W:=fun x u => W ‖x i-x j‖ (cosine (x i-x j) u))
    (μ:=πN n) (ν:=angular) (l n i j hij).measurable
    (hW.comp (hz.norm.prodMk hcos)) (refresh_integral l hij) ?_ g hg
  intro x
  filter_upwards [angular_unit] with u hu
  filter_upwards [angular_unit] with v hv
  obtain ⟨hu1,hu2,hu3,_⟩ := refreshed x hij u hu
  obtain ⟨hv1,hv2,hv3,_⟩ := refreshed x hij v hv
  refine ⟨hu3 _,hv3 _,?_⟩
  rw [hu1,hv1]
  change W _ (inner ℝ (direction (changePair i j x u) i j) v) =
    W _ (inner ℝ (direction (changePair i j x v) i j) u)
  by_cases hh : x i = x j
  · rw [hh,sub_self,norm_zero] at hu1 hv1
    simp only [direction,norm_eq_zero.mp hu1,norm_eq_zero.mp hv1,smul_zero,inner_zero_left]
  rw [hu2 hh,hv2 hh,real_inner_comm]

lemma jump_domain (hm : ∀ i j : Idx n, i ≠ j → jumpMoment b γ i j ≠ ∞) :
    SmoothDomain n (.jump b) γ := by
  intro f hf
  obtain ⟨K,_,_,h⟩ := shell_lipschitz hf
  exact smooth_jump (K:=K) h hm

lemma diffusion_domain (n : ℕ) (hg : γ ∈ Icc (-2:ℝ) 0) :
    SmoothDomain n .landau γ := by
  intro f hf
  obtain ⟨K,hK,h,_⟩ := shell_lipschitz hf
  exact smooth_diffusion hf hg hK h

end KacRelaxation.Soft
