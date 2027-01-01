<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the statements.**

The eleven results include one direct rescaling implication and ten conditional proofs. The assumptions include outside results and steps of the paper’s own proofs, such as the conditional sphere inequality and bounded-data semigroup theory. These assumed inputs are not proved here. The [proof guide](WHAT_TO_READ.md) identifies them.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | Passed |
| nanoda | A separate proof checker accepted the solution. | Passed |
| Comparator | The proved declarations match the standalone Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_soft_potential_boltzmann_landau/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Grazing Collisions Give 3D Soft-Potential Gases Uniform Entropy Production Without Chaos

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_soft_potential_boltzmann_landau).

Lean 4 proves eleven statements with no custom axioms. The [result list](KacRelaxation/Soft/Results.lean) includes Theorems 2.1, 3.3, 3.5, 4.5, 4.6 and 5.1, Corollaries 2.2, 3.4 and 4.7, and Propositions 3.2 and 5.2. Corollary 2.2 proves the change of scale from any admissible three-particle bounds. The other ten statements are proved given explicit inputs from geometry, probability, harmonic analysis or semigroup theory. The assumptions include applications used in the paper’s own reasoning. They cover heat averaging and the integrated conditional logarithmic Sobolev bound in Lemma 3.1, bounded-data flow theory in Lemma 4.1, the cutoff flow used in Theorem 5.1 and the entropy and moment formulas for individual Gaussians in Proposition 5.2. The [claim map](CLAIM_MAP.tsv) gives the scope of each statement. The [guide](WHAT_TO_READ.md) describes the proofs, differences from the printed arguments and the role of each input.

## How to verify

Install [elan](https://github.com/leanprover/elan) and Python 3. From this directory run

```sh
./scripts/check.sh
```

The project pins Lean and Mathlib to 4.37.1. The script checks the recorded statement hashes, builds the proof library and checks the dependency report. Its last line should read `PASS Build, source scan and theorem audit.`

For a separate comparison run

```sh
lake --no-cache comparator --config=comparator.json
```

The comparison uses [the standalone statement file](RegistryChallenge.lean), which contains eleven deliberately open proofs. The proof library contains the completed arguments. Only the statements and definitions of the two Lean projects are compared. Matching the paper's mathematical meaning requires reading them.

Copyright (C) Dave Goel 2026–now. This Lean source and documentation are licensed under CC-BY-NC-SA-4.0. See [LICENSE](../LICENSE). External dependencies retain their own terms.
