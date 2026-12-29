# A Free Gel of Any Shape Has Exactly Four Slow Swelling Modes Near Its Critical Point

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JTZGT.XPXVH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25747388  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25747387

## Abstract

A polymer gel swells when solvent flows into its elastic network. Exact results have mostly been limited to spheres, cylinders, disks, and flat layers. We prove five theorems for three-dimensional gels of general shape, the first in linear poroelasticity, the others for finite deformations. (1) Consider a gel with a traction-free, permeable surface, drained bulk modulus $`K`$, shear modulus $`G`$, and Darcy mobility $`\kappa_D`$. Its longest relaxation time is at most $`R^2/(\pi^2\kappa_D K)`$, where $`R`$ is the radius of the ball of equal volume. For a connected body with Lipschitz boundary, exactly four relaxation times grow like $`1/K`$ as $`K\to0`$ with $`G`$ fixed, and a $`4\times4`$ matrix gives their limits. If any patch of positive area on its boundary is clamped, and the permeable part of the boundary has positive area, then all relaxation times stay bounded. For a ball we derive the equation for the complete spectrum. (2) In Flory–Rehner theory we bound the work of a swelling gel from above. In a laterally confined slab, the mean square of the vertical stretch has a lower bound that holds for every fold and crease. (3) A stroke of given duration with uniform volume change dissipates at least an energy that is proportional to the torsional rigidity of the body. Hence, among fully permeable bodies with the same volume and stroke parameters, the ball has the lowest ceiling for the peak power. (4) For a homogeneous gel under periodic or affine boundary conditions, and without cavitation, elasticity excludes bulk phase separation in energy minimizers if the Flory parameter is at most $`\frac12(1+\sqrt a)^2`$, where $`a`$ combines the logarithmic term of the network energy and the fixed charge. (5) A connected composite gel with free boundary can reach its preferred volume everywhere without shear if and only if the preferred volume ratio can be chosen constant or equal to $`c^3|X-X_0|^{-6}`$ with $`X_0`$ outside the closed body. Finite-element computations for 27 shapes and published data on synthetic gels illustrate the results. We conjecture, but do not prove, that the ball has the longest relaxation time among all bodies of equal volume.

## Lean 4 Source (Partial)

Lean 4 source: https://github.com/david44hello/paper_gel_swelling_general_shape/tree/main/lean

Theorem numbers as in version 1 of the paper.

This folder (`PolymerGelSwelling`, Lean 4 `v4.37.1`, checked with `lake comparator` against `lean/RegistryChallenge.lean` and `nanoda 0.4.32`, no custom Lean axioms) is a partial formalization containing 30 compared statements (`12` labelled `PROVED` and `18` labelled `CONDITIONAL`) that depend on Lean's three standard axioms together with explicit typed hypotheses for cited external results and selected consequences of Sobolev/PDE steps of this paper's own proof that are not proved in this repository. Full Sobolev/PDE statements of Theorems 1–5 and Corollary 1 remain open in Lean. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statement scope and verification instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_gel_swelling_general_shape/

## Contents

- `paper/gel_swelling_general_shape_v1.pdf`: the paper (v1, 35 pages).
- `paper/gel_swelling_general_shape_v1.tex`: its LaTeX source.
- `paper/fig1_thm1_poroelastic_laws.pdf, paper/fig3_gpu_thm345.pdf, paper/fig2_thm2_actuation_and_data.pdf`: the figures.
- `lean/`: the Lean 4 partial formalization (`v4.37.1`).
- `LICENSE`, `NOTICE`: repository license and copyright notice.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gel_swelling_general_shape/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_gel_swelling_general_shape/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:31:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982144** (`2026-12-29 10:04:39 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gel_swelling_general_shape/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_gel_swelling_general_shape/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (26 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 13:10:44 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:10 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
