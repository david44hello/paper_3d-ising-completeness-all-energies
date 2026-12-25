<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems (Theorem 1.1 and Corollary 6.16) are proved, given cited theorems from the literature (listed below; zero custom Lean axioms; scope exceptions listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every step of every proof is correct | passed |
| nanoda | an independent proof checker agrees | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-completeness-all-energies/
<!-- LIVE-LINKS-END -->

# Particles Account for Every State at Every Energy in High-Temperature 3D Ising Field Theory: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-completeness-all-energies).

Theorem numbers as in version 2 of the paper.

Theorem 1.1 and Corollary 6.16 are proved for any sequence of temperatures tending to the critical temperature from above (`S : ScalingSequence`) and any scaling limit `T : ScalingLimit S`, given the hypotheses `ScalingLimit S`, `LimitInputs T` and `WignerRealization T` (passed as theorem parameters, not custom Lean axioms; these external inputs are not formalized in Lean). Section 7 (Theorem 7.1, Corollary 7.2, Theorem 7.3 and Corollary 7.4) and Appendices B to D (except Lemmas 2.1 and 2.3, and the parts of Lemmas B.5 and C.4 used by Sections 2 to 6) are not in Lean.

## What is proved

Two theorems, for any sequence of temperatures tending to the critical one from above at zero field (`S : ScalingSequence`) and any scaling limit (`T : ScalingLimit S`):

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | `asymptotic_completeness` | The outgoing and the incoming scattering states of the particles exist, and each of the two families spans the whole Hilbert space: every state at every energy is made of particles. The mass operator has no singular continuous spectrum. |
| Corollary 6.16 | `masses_accumulate` | If a number is not the sum of at least two masses of particles, then only finitely many masses lie near it, and each of these has finite multiplicity (dimension of its eigenspace in the space at rest). |

Both rest on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and on the hypotheses below (`ScalingLimit S`, `LimitInputs T` and `WignerRealization T`), which are theorem parameters, not axioms. In `ScalingLimit.MultiplicityLE`, the multiplicity of a mass bounds the number of nonzero states of that mass with the same energy-momentum spectral measure and pairwise orthogonal translates; in Wigner's realization this equals the dimension of the eigenspace of that mass in the space at rest (in two space dimensions each irreducible representation of positive mass has dimension one at rest).

## What is assumed

**1. The scaling limit (`ScalingLimit S`).** `T : ScalingLimit S` (`IsingCompleteness/Defs/Challenge.lean`) is itself a hypothesis of both theorems: its existence is Theorems 1.1(a) and 2.1 of D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit* ([doi:10.5281/zenodo.25438636](https://doi.org/10.5281/zenodo.25438636)), not proved in Lean. The structure holds the properties from that construction and the reconstruction theorem of Osterwalder and Schrader: a Hilbert space with one vacuum up to a factor, a unitary representation of the translations and boosts, energy and momentum with their spectrum in the closed forward cone, the positive mass gap `m`, the spin flip, the vectors of the field at positive Euclidean times as limits of lattice expectations, and the local Wightman field whose energy-momentum transform at ordered Euclidean times is the Laplace transform in the times and the Fourier transform in space (`field_laplace`, Section 5.1 of that paper). From `field_laplace`, the library proves in `IsingCompleteness/Limit/Reconstruct*.lean` both the formula with an energy-momentum cutoff (`ScalingLimit.field_euclidean`) and the derivative of the boosts on Euclidean products (`ScalingLimit.euclideanBoosts`). `S : ScalingSequence` is any sequence of inverse temperatures `0 < β k < β_c` tending to `β_c` with infinite-volume zero-field Ising laws `μ k`, where `β_c` is defined by the pair correlations: they have a finite sum above the critical temperature (`β < β_c`) and an infinite sum below it (`β > β_c`).

**2. Cited results on the lattice and in analysis** (`LimitInputs T`):

| Name in Lean | Content | Source |
| --- | --- | --- |
| `ExtremalAssignments` | In a finite ferromagnet the log cross ratio of two assignments on two sets is at most that of the constant assignments, without pins and at zero field. | T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* (Hexagon 2612.02399v2), Lemma 14.5 |
| `ExteriorComparison` | Spins in a cube and distant spins are independent up to a factor that is exponentially close to one, with every rate below the mass gap. | D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*, Theorem 3.1 |
| `CylinderComparison` | The law on a wide periodic cylinder and the law in the whole space have quotient 1 + O(e^(-cw)) on a box, so expectations on the box differ by at most C e^(-cw) times the mean absolute value. | D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*, Lemma 4.2, in the stronger form that its proof gives: the quotient of the two laws on a box is 1 + O(e^(-cw)) |
| `CriticalScales` | The critical pair correlation is comparable to its averages over cubes, and these decrease between two powers of the distance with exponents between 1 and 3/2. | D. Goel, *Thermal critical exponents and hyperscaling proved for 3D Ising magnets* (Hexagon 2612.03280v1), (1.3) and (1.4) |
| `MassiveScales` | Near the critical temperature the susceptibility and the normalization of the field are comparable to those of the critical law at the correlation length, and the pair correlation is close to the critical one up to a multiple of the correlation length. | D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*, Section 2.1 with (2.3) |
| `OscillationAfterObservations` | On finite graphs containing a cube Q_D with fields and pins outside Q_D and β close enough to (and up to) β_c, noisy observations between two concentric cubes Q_b ⊂ Q_D suppress the mean oscillation D_Y(f, Q_b) of an increasing observable f outside Q_D relative to its prior oscillation D(f, Q_D) by any prescribed power of max(l, b)/D (the relative-oscillation, finite-graph form including β = β_c). | D. Goel, *Thermal critical exponents and hyperscaling proved for 3D Ising magnets* (Hexagon 2612.03280v1), Lemma 2.4 with (2.3) |
| `MomentKernels` | Bounds for the moment kernels of the critical field on cubes, with their growth in the order. | T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* (Hexagon 2612.02399v2), Lemma 15.3 and (15.9) |
| `ConditionalOdds` | For two finite sets whose first has diameter at most C_1 L and distance at least c_1 L from the second, the log ratio of the joint law to the product of the marginals is bounded by a constant depending only on c_1 and C_1. | T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* (Hexagon 2612.02399v2), Corollary 14.10 |
| `EuclideanInvariance` | The limits of the lattice expectations do not change if the tests are rotated in a plane of space and Euclidean time. | D. Goel, *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*, Theorem 2.1 |
| `KleinLandau` | A symmetric local semigroup has a self-adjoint generator. | A. Klein and L. J. Landau, *Construction of a unique self-adjoint generator for a symmetric local semigroup*, J. Funct. Anal. 44 (1981), 121–137 |

In `ScreeningInputs S` (part of `LimitInputs T`), the critical hypotheses share a single infinite-volume critical zero-field Ising law `μ_c` (`IsBulkLaw S.βc μ_c`) and common exponents `1 < p_- < p_+ < 3/2` across `CriticalScales`, `MassiveScales`, `OscillationAfterObservations` and `MomentKernels`.

**3. Wigner's realization** (`WignerRealization T`). A hypothesis encoding the spin-subspace and boost-generator formulation of Wigner's realization: the states orthogonal to the vacuum are identified with `L^2(R^2, d^2p; h)` for a separable Hilbert space `h` at rest, with the energy-momentum spectral functional calculus, a dense span of integer-spin subspaces in `h`, and the differential generator of the standard boosts written out (E. P. Wigner, *On unitary representations of the inhomogeneous Lorentz group*, Ann. of Math. (2) 40 (1939), 149–204; G. W. Mackey, *Imprimitivity for representations of locally compact groups. I*, Proc. Nat. Acad. Sci. 35 (1949), 537–545; not formalized in Lean).

No step of this paper's own proof is assumed.

## What is not in Lean

- Section 7 and Appendices B to D of the paper: Theorem 7.1 (the second proof, which counts even states below four times the mass gap on a torus) and Corollary 7.2 (completeness for all states below three times the mass gap and Haag–Ruelle unitarity below four times), Theorem 7.3 (the agreement of the scattering maps on pairs of odd particles from the odd shells below three times the mass gap, with total mass below four times the mass gap, with those of Haag and Ruelle), and Corollary 7.4 (the scattering matrix is not the identity, because the lightest particles scatter). The two theorems above do not use them. Lemmas 2.1 and 2.3, whose proofs stand in Appendices B and C, are proved in Lean, and parts of the proofs of Lemmas B.5 and C.4 are in the library because Sections 2 to 6 use them.
- That a `ScalingLimit S` exists (Theorems 1.1(a) and 2.1 of the first paper cited above), and the other items in the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

[WHAT_TO_READ.md](WHAT_TO_READ.md) says which file holds which step of the proof. `RegistryChallenge.lean` is the one file with open proofs. It states the two theorems with all definitions on Mathlib alone, for an independent check with `lake comparator`, which runs `nanoda` as a second kernel.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 36 distinct declarations across 26 mapped rows (3 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 697 files with about 179,000 lines.

To print the axioms of the two theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
