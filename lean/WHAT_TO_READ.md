# What to read

## The short way

1. `IsingCompleteness/Main/Theorem.lean` holds the two theorems and how they follow from the parts of the proof.
2. `RegistryChallenge.lean` holds the same two statements with every definition that they use, in one file on Mathlib alone. In the library the identical definitions stand in `Defs/Challenge.lean`.
3. `CLAIM_MAP.tsv` gives for the results of the paper the Lean name, the class (`PROVED GIVEN` the inputs named in the note, `PROVED`, or `NOT FORMALIZED`) and a note on the form.

All paths below are inside of `IsingCompleteness/`. All numbers are those of version 2 of the paper.

The comments above the two theorems name their hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean |
| --- | --- |
| The lattice, spins, the law at zero field | `Site`, `Spins`, `IsBulkLaw` (`Defs/Lattice.lean`): the limit of the laws on cubes with free boundary |
| The limit `β → β_c` from the side of high temperature | `ScalingSequence`: any sequence of inverse temperatures below `β_c` with limit `β_c`, the infinite-volume zero-field laws, and the scales `χ`, `ξ`, `R` |
| The limit theory `ℋ`, `Ω`, `H`, `P`, the boosts, the field | `ScalingLimit S` (`Defs/Theory.lean`), a hypothesis of the two theorems |
| The mass operator `M` and its eigenspaces | `mass`, the mass of an energy-momentum vector, and `T.massSpace A`, the range of the spectral projection to masses in `A` |
| `ℋ_p`, the particles | `T.particles`: the closed span of the `T.massSpace {μ}`, `μ > 0` |
| The Fock space `Γ(ℋ_p)` | `BosonFock T.particles`: a Hilbert space with the vectors `a*(x₁) ⋯ a*(x_n) Ω`. Their scalar products are sums over permutations, and they are total. This determines the space up to a unique unitary map |
| Products of localized states of the single particles | `LocalFunctional`, `LocalFunctional.product`, `T.Localizes`: functionals `A t i` of the field over the regions `t D_i` whose vectors come close to `e^{-itH} x_i` |
| `Ω_+` and `Ω_-` | `ScalingLimit.IsScattering F l W` with `l = atTop` and `l = atBot`: an isometry that commutes with translations and boosts, is the identity on the vacuum and on the particles, and is the limit of the products for every localized approximation of particles with different velocities |
| Theorem 1.1 | `T.AsymptoticallyComplete`: the Fock space exists, both maps exist and are onto, and the mass has an absolutely continuous distribution in every vector that is orthogonal to all eigenvectors of the mass |
| Corollary 6.16 | `T.MassesDiscrete`: uses `T.MultiplicityLE ⊤ μ N` (multiplicity bounded by `N`; in Wigner's realization the least admissible `N` equals the dimension of the eigenspace in the space at rest) |

## The proof, step by step

| Step | Paper | Files |
| --- | --- | --- |
| Pinned spins: far regions are almost independent, uniformly in the spins that are held fixed | Lemma 2.1 | `Proofs/Pins*.lean`, `Proofs/LemPins.lean`, for several copies `Rows/BasicPins.lean` |
| Functions of the energy as polynomials in the transfer matrix | Lemma 2.3 | `Proofs/Filter.lean`, `Proofs/LemFilter.lean`, `Rows/ClustersFilter.lean` |
| Finite readings of the field | Lemma 2.4, Appendix A | `Proofs/Readings/`, for several copies `Rows/Rn/` and `Rows/ReadingsN.lean` |
| The row of the lattice as a stationary Markov chain with a positive transfer operator | Section 2 | `Rows/Defs.lean`, `Rows/Basic*.lean` |
| Clusters on the row: locality, several separated excitations, an empty collar, products | Section 3 (including Lemma 3.2) | `Rows/Clusters.lean`, `Rows/ClustersNex.lean`, `Rows/ClustersMat.lean` and `Rows/Clusters*.lean` |
| One Hilbert space for the lattice and the limit theory, an ultraproduct | Section 4 | `Hilbert/Ultra.lean`, `Hilbert/Tensor.lean`, `Limit/Defs.lean`, `Limit/Embedding*.lean` |
| The Euclidean field with a cutoff and the derivative of the boosts from `field_laplace` | Section 4 | `Limit/Reconstruct*.lean` |
| Localized states are compact, boosts act on clusters separately, localization at all times | Lemma 4.1, Propositions 4.2 to 4.4 | `Limit/Statements.lean`, `Limit/Boosts*.lean` |
| The calculus of clusters: what it is | Sections 5.1 to 5.6, 6.2 and 6.3 | `Calculus/Defs.lean`, `Calculus/Interface.lean` (the structure `Calculus` lists the properties that the rest of the proof uses) |
| The calculus of clusters: its construction | the same | `Calculus/Quant*.lean` (functions of the generators), `Calculus/Block*.lean` (states in small cells), `Calculus/Motion*.lean` and `Calculus/Frame.lean` (small motions and product maps), `Calculus/Steps*.lean` (one cutting of the plane), `Calculus/OneGrid*.lean`, `Calculus/Norms*.lean`, `Calculus/Scales*.lean`, `Calculus/Special*.lean` and `Calculus/Assembly*.lean` (sums over grids, all properties together) |
| The convex function of the positions | Lemmas 5.14 and 5.15 | `Defs/Graf.lean`, `Proofs/Graf*.lean` |
| Propagation estimates and the asymptotic velocities | Lemma 5.16, Theorem 5.18 | `Velocity/Limits.lean`, `Velocity/Limits*.lean` |
| Particle states are slow and have localized approximations | Lemma 5.19 | `Velocity/Main*.lean`, `Velocity/Localizes*.lean` |
| The outgoing states | Lemma 5.20, Proposition 5.21 | `Velocity/Out.lean`, `Velocity/Out*.lean`, `Velocity/Outgoing.lean` |
| The outgoing states are all states, if slow states are particles | Lemma 5.22, Theorem 5.23 | `Velocity/Chain.lean`, `Velocity/Chain*.lean` |
| The incoming states, by reflection of the time; no singular continuous spectrum | Theorem 5.23, Corollary 5.24 | `Velocity/Incoming*.lean`, `Velocity/MainMass.lean` |
| The fibers of a localized cluster are compact | Lemmas 6.1 and 6.2 | `Slow/Fibers*.lean` |
| Splitting maps and towers of scales | Lemmas 6.5 to 6.9 | `Slow/Defs.lean`, `Slow/Split*.lean`, `Slow/VirialTower*.lean` |
| The virial estimate | Proposition 6.13 | `Slow/Virial*.lean` |
| Slow states are particles, and the masses are discrete | Theorem 6.15, Corollary 6.16 | `Slow/Final.lean`, `Slow/Steps.lean`, `Slow/Final*.lean` |

`Proofs/Span*.lean`, `HaagRuelle/`, `Hilbert/Strip*.lean` and the other files of `Proofs/` hold facts about the field, the spectrum and unitary groups that several steps use.

## Where the proof takes another route than the paper

1. **One space for all scales.** The lattice rows of all scales form one ultraproduct, and the limit theory is a part of it. So most errors of the passage to the limit are exactly zero.
2. **One calculus.** The paper has one calculus at the scale of the time (Section 5), one at a fixed length (Section 6), and maps between spaces with different numbers of factors. In Lean all of them are values of one map, for symbols whose points carry the names of the old and the new factor (`Calculus/Defs.lean`).
3. **True exponentials.** Functions of the generators are quantized with the exponentials of sums of the generators and not with ordered products (`Calculus/Group.lean`). Then the evolution in time and a change of the base point or of the scale are linear changes of the variables, without an error. Averages over small motions with Taylor's formula take the place of the series of generators (`Calculus/QuantExpand.lean`).
4. **Positivity.** An average over a box of motions takes the place of the square root of the symbol in Lemma 5.8 (iii) (`Calculus/BlockBox.lean`).
5. **Towers.** The towers for different thresholds are the beginnings of one list of scales, so two towers are never compared, and Lemma 6.11 is not needed (`Slow/Steps.lean`).
6. **Incoming states.** They come from the outgoing ones by an antiunitary reflection of the time (`Velocity/Incoming.lean`).
7. **Products of localized states (Lemma 5.20 (iv)).** Instead of the cluster-calculus product map on $\operatorname{Op}_t(f_i) e^{-itH} x_i$, `ScalingLimit.IsScattering` states the product limit for all bounded continuous Euclidean functionals (`LocalFunctional.product`) satisfying the uniform spatial, time-height and second-moment bounds of `T.Localizes`; the library proves both that such approximations exist (`exists_local`) and that their products converge to the scattering state (`limit`).

## What is assumed

The hypothesis `LimitInputs T` consists of `ExtremalAssignments`, `ExteriorComparison`, `CylinderComparison`, `CriticalScales`, `MassiveScales`, `OscillationAfterObservations`, `MomentKernels`, `ConditionalOdds`, `EuclideanInvariance` and `KleinLandau`. In `ScreeningInputs S`, the critical hypotheses (`CriticalScales`, `MassiveScales`, `OscillationAfterObservations` and `MomentKernels`) share a single infinite-volume critical Ising law `μ_c` (`IsBulkLaw S.βc μ_c`) and common exponents `1 < p_- < p_+ < 3/2`.

`T : ScalingLimit S` (for any `S : ScalingSequence`) is itself a hypothesis of the two theorems: its existence is Theorems 1.1(a) and 2.1 of the first paper cited in the [README](README.md) and is not proved in Lean. `WignerRealization T` (`Nonempty (Wigner T)`) is also a hypothesis, giving Wigner's realization of the representation with the space at rest. The [README](README.md) names the sources. No step of this paper's own proof is assumed.

## Code of others in the library

1. `Hilbert/TensorCore.lean`: the scalar product on the algebraic tensor product of finitely many spaces is adapted from the file `PaperLib/Analysis/InnerProductSpace/PiTensorProduct.lean` of [Formal Papers](https://github.com/google-deepmind/formal-papers) (Google DeepMind, Apache License 2.0).
2. `Hilbert/Ultra.lean` and `Hilbert/UltraCore.lean`: the construction of the ultraproduct follows the file `lean/OAI/Analysis/NuclearUltrapower/HilbertUltraproduct.lean` of [openai/math](https://github.com/openai/math) (Apache License 2.0).

They are proved here in full. Everything else rests on Mathlib.

## What is not formalized

1. Section 7: Theorem 7.1 (the count of even states below four times the mass gap) and Corollary 7.2 (completeness below three times the mass gap and Haag–Ruelle unitarity below four times), Theorem 7.3 (the agreement with the maps of Haag and Ruelle on pairs of odd particles from the odd shells below three times the mass gap, with total mass below four times the mass gap) and Corollary 7.4 (the scattering matrix is not the identity: the lightest particles scatter).
2. Appendices B to D, except Lemmas B.1 and C.1 and the parts of the other proofs that Sections 2 to 6 use.
3. That a scaling limit exists (Theorems 1.1(a) and 2.1 of the first paper cited in the README). The two theorems speak about any `S : ScalingSequence` and any `T : ScalingLimit S`.
4. Lemmas of Sections 5 and 6 in the words of the paper, where Lean proves what is needed in another form (see above). `CLAIM_MAP.tsv` lists them.
5. The introduction with the comparison to other work.
