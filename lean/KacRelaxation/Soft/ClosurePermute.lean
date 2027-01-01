-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma squareError_relabel {n : ℕ} (e : Equiv.Perm (Idx n))
    (f g : Gas n → ℝ) (hf : Measurable f) (hg : Measurable g) :
    squareError (fun x => f (x ∘ e)) (fun x => g (x ∘ e)) =
      squareError f g := by
  have hm : Measurable (fun x => ENNReal.ofReal ((f x - g x)^2)) := by
    fun_prop
  have he := lintegral_map (μ := πN n) hm (gas_permute e).measurable
  rw [(gas_permute e).map_eq] at he
  exact he.symm

private lemma contDiff_relabel {n : ℕ} (e : Equiv.Perm (Idx n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Gas n => x ∘ e) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_pi.mp
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : Gas n => x))) (e i)

theorem closed_relabel {n : ℕ} {γ ε : ℝ}
    (h : ∀ (e : Equiv.Perm (Idx n)) (f : Gas n → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      angularForm γ 1 ε (fun x => f (x ∘ e)) = angularForm γ 1 ε f)
    (e : Equiv.Perm (Idx n)) (f : Gas n → ℝ) (hf : Measurable f) :
    closedForm γ 1 ε (fun x => f (x ∘ e)) = closedForm γ 1 ε f := by
  have hle : ∀ (p : Equiv.Perm (Idx n)) (u : Gas n → ℝ), Measurable u →
      closedForm γ 1 ε (fun x => u (x ∘ p)) ≤ closedForm γ 1 ε u := by
    intro p u hu
    unfold closedForm
    refine iSup_le fun δ => iSup_le fun hδ => ?_
    refine le_iSup_of_le δ ?_
    refine le_iSup_of_le hδ ?_
    refine le_iInf fun g => le_iInf fun hg => le_iInf fun herr => ?_
    have hgp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Gas n => g (x ∘ p)) :=
      hg.comp (contDiff_relabel p)
    have herrp : squareError (fun x => u (x ∘ p)) (fun x => g (x ∘ p)) <
        ENNReal.ofReal δ := by
      rw [squareError_relabel p u g hu hg.continuous.measurable]
      exact herr
    refine iInf_le_of_le (fun x : Gas n => g (x ∘ p)) ?_
    refine iInf_le_of_le hgp ?_
    refine iInf_le_of_le herrp ?_
    exact (h p g hg).le
  apply le_antisymm (hle e f hf)
  have hrev := hle e.symm (fun x => f (x ∘ e))
    (hf.comp (gas_permute e).measurable)
  have hid : (fun x : Gas n => f ((x ∘ e.symm) ∘ e)) = f := by
    funext x
    have hx : (x ∘ e.symm) ∘ e = x := by
      funext i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hx]
  change closedForm γ 1 ε (fun x => f ((x ∘ e.symm) ∘ e)) ≤
    closedForm γ 1 ε (fun x => f (x ∘ e)) at hrev
  rw [hid] at hrev
  exact hrev

end KacRelaxation.Soft
