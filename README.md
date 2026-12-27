# Particles Account for Every State at Every Energy in High-Temperature 3D Ising Field Theory

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/DZTBS.SMRJV  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25678842  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25599031  
**Hexagon Math:** https://hexagonmath.org/2612.08012

## Abstract

We prove that the massive scaling limit of the three-dimensional Ising model, approached from high temperature at zero field, is asymptotically complete. At every energy each state is a superposition of scattering states of stable particles, incoming as well as outgoing. So the scattering matrix is unitary on the Fock space of all particles of the theory. It is not the identity, because the lightest particles scatter. There is no small parameter and no restriction on the number of particles. Besides the compactness of local states two facts replace the missing expansion. Connected correlations of the Ising model decay exponentially also when arbitrary spins are held fixed. This splits every state of bounded energy into a bounded number of separated clusters, each of which is again a state of the theory. And in a relativistic theory the centre of energy of a separated cluster moves on a straight line, although its parts interact. This gives a convex function of the positions of the clusters whose second derivative along the motion is not negative, whatever the forces inside the clusters are. For even states of invariant mass below four times the mass gap, and for all states of invariant mass below three times the gap, we also give a second proof, which counts states: for each smooth energy cutoff below four times the gap on a large torus, the weighted count of even states agrees with that of unordered pairs of odd states, up to an error of the order of the area.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/main/lean (both compared main theorems are checked with lake comparator and nanoda 0.4.32). Theorem 1.1 (IsingCompleteness.asymptotic_completeness) and Corollary 6.16 (IsingCompleteness.masses_accumulate) are compared in RegistryChallenge.lean and comparator.json and proved using Lean's three standard axioms (no custom axioms, no native_decide, and no own steps of this paper assumed) from cited results and scaling-limit interfaces passed as theorem inputs (not formalized in Lean): ScalingLimit S (Osterwalder–Schrader reconstruction and scaling-limit data, including field_laplace, from which field_euclidean and euclideanBoosts are proved in Lean), LimitInputs T (ExtremalAssignments, ExteriorComparison, CylinderComparison in the stronger density-ratio form, CriticalScales, MassiveScales, OscillationAfterObservations in the relative-oscillation finite-graph form up to beta_c, MomentKernels, ConditionalOdds, EuclideanInvariance, and KleinLandau, with shared critical law mu_c and common exponents 1 < p_- < p_+ < 3/2), and WignerRealization T (Wigner–Mackey spin-subspace and boost-generator realization). Not formalized: existence of a ScalingLimit S; Section 7 (Theorem 7.1, Corollary 7.2, Theorem 7.3, and Corollary 7.4, including the state-counting proof below 4m and 3m and nontriviality of the scattering matrix); and Appendices B to D (except Lemmas 2.1 and 2.3 and the parts of Lemmas B.5 and C.4 used in Sections 2 to 6).

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-completeness-all-energies/

## Contents

- `paper/3d_ising_completeness_all_energies_v4.pdf`: the paper (v4, 86 pages).
- `paper/3d_ising_completeness_all_energies_v4.tex`: its LaTeX source.
- `paper/figures/fig1_spectrum.pdf, paper/figures/fig2_proof.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 12:00:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981467** (`2026-12-24 20:08:08 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:25:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981597** (`2026-12-25 20:43:43 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-completeness-all-energies/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:45:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981811** (`2026-12-27 07:59:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
