-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EdgeChart

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def endpoint : (w : List (Label n)) → (Fin w.length → Frame) →
    (Fin w.length → Op) → Gas n → Gas n
  | [], _, _, x => x
  | e::t, B, A, x => endpoint t (fun i => B i.succ) (fun i => A i.succ)
      (edgeChart e (B 0) (A 0) x)

def Travels (w : List (Label n)) (x : Gas n) (W : Submodule ℝ (Gas n))
    (y : Gas n) (Z : Submodule ℝ (Gas n)) :=
  ∃ B : Fin w.length → Frame, endpoint w B 0 x = y ∧
    ∀ z ∈ Z, ∃ d ∈ W, ∃ A : Fin w.length → Op,
    ∀ f : ℝ → Gas n, f 0 = x → HasDerivAt f d 0 →
      HasDerivAt (fun t : ℝ => endpoint w B (t • A) (f t)) z 0

lemma endpoint_cons (e : Label n) (w : List (Label n)) (b : Frame)
    (B : Fin w.length → Frame) (a : Op) (A : Fin w.length → Op) (x : Gas n) (t : ℝ) :
    endpoint (e::w) (Fin.cons b B) (t • Fin.cons a A) x =
      endpoint w B (t • A) (edgeChart e b (t • a) x) := by
  simp [endpoint,Pi.smul_apply]
  rfl

lemma prepend {w : List (Label n)} {x x' y : Gas n} {W U Z : Submodule ℝ (Gas n)}
    (h : Travels w x' U y Z) (e : Label n) (b : Frame)
    (hb : edgeChart e b 0 x = x')
    (hd : ∀ r ∈ U, ∃ d ∈ W, ∃ a : Op, ∀ f : ℝ → Gas n, f 0 = x → HasDerivAt f d 0 →
      HasDerivAt (fun t : ℝ => edgeChart e b (t • a) (f t)) r 0) :
    Travels (e::w) x W y Z := by
  obtain ⟨B,hB,hz⟩ := h
  refine ⟨Fin.cons b B,?_,?_⟩
  · rw [endpoint]
    simp only [Fin.cons_succ,Fin.cons_zero,Pi.zero_apply,hb]
    exact hB
  intro z hmem
  obtain ⟨r,hr,A,hA⟩ := hz z hmem
  obtain ⟨d,hW,a,ha⟩ := hd r hr
  refine ⟨d,hW,Fin.cons a A,fun f hf hfd => ?_⟩
  simp_rw [endpoint_cons]
  exact hA _ (by erw [hf,zero_smul ℝ a,hb]) (ha f hf hfd)

theorem Control.travels {w : List (Label n)} {x y : Gas n} {W Z : Submodule ℝ (Gas n)}
    (h : Control w x W y Z) : Travels w x W y Z := by
  induction h with
  | nil => exact ⟨Fin.elim0,rfl,fun z hz => ⟨z,hz,0,fun f _ h => h⟩⟩
  | @skip e _ x _ _ _ _ ih =>
    apply prepend ih e _ (chart_zero e x)
    intro r hr
    refine ⟨r,hr,0,fun f _ hf => ?_⟩
    have hz (t : ℝ) : t • (0 : Op) = 0 := smul_zero (A := Op) t
    simp only [hz,chart_zero]
    exact hf
  | @flip e _ x _ _ _ u _ ih =>
    apply prepend ih e _ (chart_flip e u x)
    rintro r ⟨d,hd,rfl⟩
    refine ⟨d,hd,0,fun f _ hf => ?_⟩
    have hz (t : ℝ) : t • (0 : Op) = 0 := smul_zero (A := Op) t
    simp only [hz,chart_flip]
    exact (route u (jumpSwap e)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf
  | @turn e _ x _ _ _ u v _ ih =>
    apply prepend ih e _ (chart_zero e x)
    intro r hr
    obtain ⟨d,hd,a,ha,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    refine ⟨d,hd,generator u v c,fun f h0 hf => ?_⟩
    simpa only [h0] using chart_derivative e u v c f d hf

end Shell

end KacRelaxation
