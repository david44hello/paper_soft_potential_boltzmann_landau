-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.ParticleData

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem particle_power {H W : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {Z B p c d : ℝ}
    (hZ : 0 < Z) (h : ProfileBound H (fun t => H t / Z) (fun t => W t / Z) Z B p)
    (h0 : ∀ t, 0 ≤ t → D t ≠ ∞ → c * H t ^ (1+d) / (W t)^d ≤ (D t).toReal) :
    PowerD H (fun t => H t / Z) (fun t => W t / Z) D c d := by
  intro t ht hD hH
  have hw : 0 < W t / Z := h.mass t ht
  have hW : 0 < W t := by
    simpa only [zero_mul] using (lt_div_iff₀ hZ).mp hw
  have hZd : 0 < Z ^ d := Real.rpow_pos_of_pos hZ d
  have hWd : 0 < W t ^ d := Real.rpow_pos_of_pos hW d
  calc
    c * H t * (H t / Z)^d / (W t / Z)^d =
        c * H t ^ (1+d) / (W t)^d := by
      rw [Real.div_rpow hH.le hZ.le, Real.div_rpow hW.le hZ.le,
        Real.rpow_add hH, Real.rpow_one]
      field_simp <;> ring
    _ ≤ (D t).toReal := h0 t ht hD

theorem particle_exponential {H W : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {Z c d a K : ℝ}
    (hZ : 0 < Z)
    (h0 : ∀ t, 0 ≤ t → D t ≠ ∞ → 0 < H t →
      c * H t / (1+2/a*log (K * W t / H t))^d ≤ (D t).toReal) :
    ExpD H (fun t => H t / Z) (fun t => W t / Z) D c d a K := by
  intro t ht hD hH
  have hratio : K * (W t / Z) / (H t / Z) = K * W t / H t := by
    field_simp <;> ring
  change c * H t / (1+2/a*log (K * (W t / Z) / (H t / Z)))^d ≤ (D t).toReal
  rw [hratio]
  exact h0 t ht hD hH

end KacRelaxation.Soft
