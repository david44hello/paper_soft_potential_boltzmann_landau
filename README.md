# Grazing Collisions Give 3D Soft-Potential Gases Uniform Entropy Production Without Chaos

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/RFPLW.VLTFK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25835521  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25835520

## Abstract

We prove uniform-in-N entropy-production inequalities and quantitative entropic relaxation rates for three-dimensional N-particle non-cutoff Boltzmann and Landau systems with soft potentials, without propagation of chaos, L^∞ bounds, lower bounds, or Fisher information, and we prove that both fail for cutoff soft potentials. On the three-particle Boltzmann sphere S₃, an elementary small-angle averaging, divided-difference sublevel, and Rothaus argument gives H(G) ≤ C₁ log(1+D₀(G))+C₂ and H(G) ≤ C₃D₀(G) (including a tight three-particle Landau logarithmic Sobolev inequality) for all non-cutoff kernels b(cos θ) ≥ b₁θ^(−2−ν) (0 < ν < 2) and Landau diffusion. Combined with a weighted sphere inequality for triples, this yields zero-1/N, uniform-in-N static entropy-production bounds on S_N (N ≥ 3) for non-cutoff Boltzmann (−4 ≤ γ ≤ 0, 0 < ν < 2) and Landau (−3 ≤ γ ≤ 0, including Coulomb γ = −3). Passing to N = ∞ via a convolution-convexity estimate gives a static nonlinear Villani–Cercignani inequality on ℝ³ with entropy-cap-independent constants and no smoothness, lower-bound, L^∞, or Fisher-information assumptions. Dynamically, for −2 ≤ γ ≤ 0, pointwise 3D Povzner bounds on S_N give uniform-in-N polynomial relaxation of every order for non-cutoff Boltzmann (0 < ν < 2, under weak angular integrability) and Landau from weighted-entropy and moment data, while a pointwise Gaussian Lyapunov bound at a = 1/2000 gives uniform-in-N stretched-exponential relaxation exp(−c_γ t^(2/(4+|γ|))) for N-particle Landau. Conversely, for any cutoff soft potential (−3 < γ < 0, b ∈ L¹), we construct symmetric densities F_N(0) ≤ e^N with equilibrium-converging one-particle marginals and moments (polynomial of every fixed order, and Gaussian with 0 < a ≤ 1/4) and uniformly bounded polynomial weighted entropies whose entropy production is O(R^γ) and whose relative entropy per particle stays at least (1/2)e^(−C_γ R^γ t) − ε for all t ≥ 0.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_soft_potential_boltzmann_landau/tree/main/lean (checked with Lean 4, `lake comparator`, and `nanoda`).

The formalization proves eleven statements of version 1 of the paper in `lean/RegistryChallenge.lean` with no custom Lean axioms: Theorems 2.1, 3.3, 3.5, 4.5, 4.6, and 5.1, Corollaries 2.2, 3.4, and 4.7, and Propositions 3.2 and 5.2. One statement is unconditional (Corollary 2.2, the rescaling implication from any admissible three-particle bounds) and ten are conditional on explicit mathematical inputs from geometry, probability, harmonic analysis, and semigroup theory. Those inputs include both external theorems and standard applications used in the paper's own proofs: heat-semigroup averaging and the integrated conditional logarithmic Sobolev bound on five-dimensional triple spheres in Lemma 3.1 (`HeatPair`, `OrbitLS`), bounded-data Dirichlet-form semigroup theory and the Stroock–Varopoulos inequality in Lemma 4.1 (`FormTheory.jump`, `FormTheory.diffusion`), the cutoff flow and spectral representation in Lemma 4.1(a) and Theorem 5.1 (`FiniteJumpTheory`), and the single-Gaussian relative entropy and moment bounds in Proposition 5.2 (`BellLaw.entropy`, `BellLaw.moment`). These assumed inputs are not proved in this repository. Intermediate library estimates (Propositions 4.2 and 4.3), the post-Theorem 5.1 diagonal-sequence remark, and the printed ten-step rotation count are not separate comparison targets. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_soft_potential_boltzmann_landau/

## Contents

- `paper/soft_potential_boltzmann_landau_v1.pdf`: the paper (v1, 37 pages).
- `paper/soft_potential_boltzmann_landau_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of version 1 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_soft_potential_boltzmann_landau/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_soft_potential_boltzmann_landau/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 14:42:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_soft_potential_boltzmann_landau/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_soft_potential_boltzmann_landau/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (309 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 03:52:14 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2027-01-01 03:52 UTC`, upgrades automatically when confirmed)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
