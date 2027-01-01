-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TripleOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma norm_sub_smul_sq (u v : V) (d : ℝ) :
    ‖u - d • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * d * inner ℝ v u + d ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private lemma tripleSq_angularGrad_le {n : ℕ} (x g : Gas n) :
    tripleSq (angularGrad x g) ≤ tripleSq (fun i => g i - tripleMean g) := by
  let p : Gas n := fun i => x i - tripleMean x
  let z : Gas n := fun i => g i - tripleMean g
  let s : ℝ := inner ℝ (p 0) (z 0) + inner ℝ (p 1) (z 1) + inner ℝ (p 2) (z 2)
  let E : ℝ := tripleEnergy x
  let d : ℝ := s / E
  change tripleSq (angularGrad x g) ≤ tripleSq z
  have hE_def : E = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 := rfl
  have hE_nonneg : 0 ≤ E := by
    rw [hE_def]
    positivity
  have h_exp : tripleSq (angularGrad x g) = tripleSq z - 2 * d * s + d ^ 2 * E := by
    change ‖z 0 - d • p 0‖ ^ 2 + ‖z 1 - d • p 1‖ ^ 2 + ‖z 2 - d • p 2‖ ^ 2 =
      (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) - 2 * d * s + d ^ 2 * E
    rw [norm_sub_smul_sq, norm_sub_smul_sq, norm_sub_smul_sq, hE_def]
    dsimp only [s]
    ring
  by_cases hE : E = 0
  · have hd : d = 0 := by simp [d, hE]
    have h_eq : tripleSq (angularGrad x g) = tripleSq z := by
      rw [h_exp, hd, hE]
      ring
    exact le_of_eq h_eq
  · have hd : d * E = s := div_mul_cancel₀ s hE
    have hloss : 0 ≤ d ^ 2 * E := mul_nonneg (sq_nonneg d) hE_nonneg
    have h_eq : tripleSq (angularGrad x g) = tripleSq z - d ^ 2 * E := by
      rw [h_exp, ← hd]
      ring
    linarith

private lemma tripleSq_sub_tripleMean_le {n : ℕ} (g : Gas n) :
    tripleSq (fun i => g i - tripleMean g) ≤ tripleSq g := by
  let m : V := tripleMean g
  change tripleSq (fun i => g i - m) ≤ tripleSq g
  have hsum : g 0 + g 1 + g 2 = (3 : ℝ) • m := by
    dsimp only [m, tripleMean]
    rw [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul]
  have hmm : inner ℝ m m = ‖m‖ ^ 2 := by
    have h0 := norm_sub_sq_real m m
    rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
    linarith
  have hinner : inner ℝ (g 0) m + inner ℝ (g 1) m + inner ℝ (g 2) m = 3 * ‖m‖ ^ 2 := by
    rw [← inner_add_left, ← inner_add_left, hsum, real_inner_comm, real_inner_smul_right, hmm]
  have h_eq : tripleSq (fun i => g i - m) = tripleSq g - 3 * ‖m‖ ^ 2 := by
    simp only [tripleSq]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
    linarith
  have hm_nonneg : 0 ≤ ‖m‖ ^ 2 := sq_nonneg ‖m‖
  linarith

private lemma tripleSq_le_energy {n : ℕ} (hn : 2 ≤ n) (g : Gas n) :
    tripleSq g ≤ energy g := by
  have hv1 : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n+2 by omega)
  have hv2 : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n+2 by omega)
  have h0 : (0 : Idx n).val = 0 := rfl
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  have h02 : (0 : Idx n) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h12 : (1 : Idx n) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖g i‖ ^ 2)
    (Finset.subset_univ ({0,1,2} : Finset (Idx n))) (fun _ _ _ => sq_nonneg _)
  simpa [h01, h02, h12, tripleSq, energy, add_assoc] using h

theorem orbit_norm_le {n : ℕ} (hn : 2 ≤ n) (x g : Gas n) :
    orbitSquare x g ≤ energy g := by
  calc orbitSquare x g
      ≤ tripleSq (fun i => g i - tripleMean g) := tripleSq_angularGrad_le x g
    _ ≤ tripleSq g := tripleSq_sub_tripleMean_le g
    _ ≤ energy g := tripleSq_le_energy hn g

/-- The weighted triple inequality given Triples.Inputs. The inputs give a Laplacian formula
for squared norms of centered linear combinations. They supply a second heat
path agreeing almost everywhere with the conditional average at each
nonnegative time. At each positive time its log-gradient pairs to zero
with every vertical direction almost everywhere. The logarithmic Sobolev input concerns the intrinsic derivative
on the five-sphere. The weight drift and angular projection are derived. -/
theorem weighted_triples (hin : Triples.Inputs) : WeightedTriples :=
  Triples.weight_from_projection hin (by intro n; exact orbit_norm_le)

end KacRelaxation
