-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Every state at every energy is made of particles: the scaling limit of the three-dimensional Ising model

All definitions and the two compared theorems. This file imports Mathlib only and has open proofs. The library in
`IsingCompleteness/` proves the theorems, in `IsingCompleteness/Main/Theorem.lean`.

The two theorems speak about any sequence of temperatures `S : ScalingSequence` tending to the critical one from above and
any `T : ScalingLimit S` (the quantum field theory of the scaling limit, taken as a hypothesis). Their further hypotheses are
`LimitInputs T`, a list of cited results, and `WignerRealization T`, Wigner's realization of the representation of the
Poincaré group. The comments at these definitions name the sources: [Stable] is D. Goel, *Stable Particles and Scattering
States Proven in the 3D Ising Scaling Limit*, doi:10.5281/zenodo.25438636, [Therm] is D. Goel, *Thermal critical exponents
and hyperscaling proved for 3D Ising magnets*, Hexagon 2612.03280v1, and [Huang] is T. C. Huang, *Construction of the
three-dimensional Ising conformal field theory*, Hexagon 2612.02399v2.
-/

@[expose] public section

/-! ### Finite spin rows -/

namespace IsingCompleteness
open scoped BigOperators

/-- A row of spins on the set `V` of sites, `true` for `+1` and `false` for `-1`. -/
abbrev Row (V : Type*) := V → Bool

/-- All spins reversed. -/
def flipRow {V : Type*} (σ : Row V) : Row V := fun x => !σ x

/-- The rows `σ` and `τ` agree on the set `A` of sites. -/
def AgreeOn {V : Type*} (A : Finset V) (σ τ : Row V) : Prop := ∀ x ∈ A, σ x = τ x

instance {V : Type*} (A : Finset V) (σ τ : Row V) : Decidable (AgreeOn A σ τ) :=
  inferInstanceAs (Decidable (∀ x ∈ A, σ x = τ x))

end IsingCompleteness

/-! ### The Ising model on `ℤ³`, its scaling sequence, and the periodic row -/

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### The model in infinite volume -/

/-- The sites of the lattice `ℤ³`. The third coordinate is time. -/
abbrev Site := ℤ × ℤ × ℤ

/-- Spin configurations on `ℤ³`. -/
abbrev Spins := Row Site

/-- The value `±1` of a spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The cube of radius `n` about the origin. -/
def cube (n : ℕ) : Finset Site :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- Nearest neighbors. -/
def Adj (i j : Site) : Prop := |i.1 - j.1| + |i.2.1 - j.2.1| + |i.2.2 - j.2.2| = 1

instance (i j : Site) : Decidable (Adj i j) :=
  inferInstanceAs (Decidable (|i.1 - j.1| + |i.2.1 - j.2.1| + |i.2.2 - j.2.2| = 1))

/-- The Boltzmann weight at zero field on the cube of radius `n` with free boundary; each bond counts
once. -/
noncomputable def cubeWeight (β : ℝ) (n : ℕ) (σ : cube n → Bool) : ℝ :=
  Real.exp (β / 2 * ∑ i, ∑ j, if Adj i.1 j.1 then spin (σ i) * spin (σ j) else 0)

/-- `μ` is the infinite-volume Ising law at the inverse temperature `β` and zero field: the limit of the
laws on the cubes with free boundary, on every finite set of sites. -/
def IsBulkLaw (β : ℝ) (μ : Measure Spins) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (A : Finset Site) (η : Spins),
    Tendsto (fun n : ℕ => (∑ σ : cube n → Bool,
        if ∀ x : cube n, x.1 ∈ A → σ x = η x.1 then cubeWeight β n σ else 0) /
          ∑ σ : cube n → Bool, cubeWeight β n σ)
      atTop (nhds (μ.real {σ | AgreeOn A η σ}))

/-- The pair correlation `E[σ₀ σ_i]`. -/
noncomputable def pairCorr (μ : Measure Spins) (i : Site) : ℝ := ∫ σ, spin (σ 0) * spin (σ i) ∂μ

/-- The square of the Euclidean length of a site. -/
def sqLen (i : Site) : ℝ := (i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2

/-- A sequence of inverse temperatures `β k` that converges to the critical value `β_c` from the high
temperature side, with the infinite-volume laws `μ k` at zero field. The critical value separates
summable from non-summable pair correlations. -/
structure ScalingSequence where
  /-- the critical inverse temperature -/
  βc : ℝ
  /-- the inverse temperatures -/
  β : ℕ → ℝ
  /-- the infinite-volume laws -/
  μ : ℕ → Measure Spins
  βc_pos : 0 < βc
  below : ∀ b, 0 < b → b < βc → ∀ ν, IsBulkLaw b ν → Summable (pairCorr ν)
  above : ∀ b, βc < b → ∀ ν, IsBulkLaw b ν → ¬ Summable (pairCorr ν)
  β_mem : ∀ k, 0 < β k ∧ β k < βc
  β_tendsto : Tendsto β atTop (nhds βc)
  bulk : ∀ k, IsBulkLaw (β k) (μ k)

/-- The susceptibility `χ`. -/
noncomputable def ScalingSequence.chi (S : ScalingSequence) (k : ℕ) : ℝ :=
  ∑' i, pairCorr (S.μ k) i

/-- The second-moment correlation length `ξ`. -/
noncomputable def ScalingSequence.xi (S : ScalingSequence) (k : ℕ) : ℝ :=
  Real.sqrt ((∑' i, sqLen i * pairCorr (S.μ k) i) / (6 * S.chi k))

/-- The scale `R`: the correlation length rounded to an integer. -/
noncomputable def ScalingSequence.R (S : ScalingSequence) (k : ℕ) : ℕ := ⌊S.xi k + 1 / 2⌋₊

/-- The normalization `S = (R³ χ)^(1/2)` of the field. -/
noncomputable def ScalingSequence.fieldScale (S : ScalingSequence) (k : ℕ) : ℝ :=
  Real.sqrt ((S.R k : ℝ) ^ 3 * S.chi k)

/-- Points of space-time, and momenta: two space components, then time or energy. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- The lattice field `X_R(f) = S⁻¹ ∑_i f(i / R) σ_i`, for tests `f` with compact support. -/
noncomputable def ScalingSequence.field (S : ScalingSequence) (k : ℕ) (f : Vec3 → ℝ) (σ : Spins) : ℝ :=
  (S.fieldScale k)⁻¹ * ∑ᶠ i : Site,
    f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) * spin (σ i)

/-! ### Patches and distances in infinite volume -/

/-- The distance in the maximum norm. -/
def siteDist (i j : Site) : ℤ := max |i.1 - j.1| (max |i.2.1 - j.2.1| |i.2.2 - j.2.2|)

/-! ### The periodic row -/

/-- The sites of a periodic square of side `n`. -/
abbrev Square (n : ℕ) := Fin n × Fin n

/-- The next number on a cycle of length `n`. -/
def nextOn {n : ℕ} (a : Fin n) : Fin n := ⟨(a.1 + 1) % n, Nat.mod_lt _ a.pos⟩

/-- The energy of the bonds inside a periodic row, times `β`. -/
noncomputable def rowEnergy (n : ℕ) (β : ℝ) (σ : Row (Square n)) : ℝ :=
  β * ∑ x : Square n, (spin (σ x) * spin (σ (nextOn x.1, x.2)) +
    spin (σ x) * spin (σ (x.1, nextOn x.2)))

/-- The symmetric transfer matrix of the periodic row. -/
noncomputable def transfer (n : ℕ) (β : ℝ) : Matrix (Row (Square n)) (Row (Square n)) ℝ :=
  Matrix.of fun σ τ => Real.exp (rowEnergy n β σ / 2 +
    β * ∑ x : Square n, spin (σ x) * spin (τ x) + rowEnergy n β τ / 2)

/-- The Perron eigenvalue and the positive unit eigenvector of the transfer matrix. The vector is
invariant under the spin flip because the eigenvalue is simple; this is part of the structure. -/
structure Perron (n : ℕ) (β : ℝ) where
  /-- the eigenvalue -/
  lam : ℝ
  /-- the eigenvector -/
  vec : Row (Square n) → ℝ
  lam_pos : 0 < lam
  vec_pos : ∀ σ, 0 < vec σ
  vec_unit : ∑ σ, vec σ ^ 2 = 1
  eig : (transfer n β).mulVec vec = lam • vec
  vec_flip : ∀ σ, vec (flipRow σ) = vec σ

/-- The normalized transfer matrix to the power `s`. As an operator on functions of the row it is
`e^{-(s/R) H}`. -/
noncomputable def Perron.power {n : ℕ} {β : ℝ} (P : Perron n β) (s : ℕ) :
    Matrix (Row (Square n)) (Row (Square n)) ℝ := (P.lam⁻¹ • transfer n β) ^ s

end IsingCompleteness

/-! ### Analytic functions that are small on a part of the boundary, and imaginary times of a unitary group -/

namespace IsingCompleteness
open scoped InnerProductSpace Real
open MeasureTheory Filter

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A strongly continuous one-parameter group of unitary operators. -/
structure UGroup (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  /-- the operators -/
  op : ℝ → X →L[ℂ] X
  zero : op 0 = ContinuousLinearMap.id ℂ X
  add : ∀ s t, op (s + t) = (op s).comp (op t)
  norm : ∀ t x, ‖op t x‖ = ‖x‖
  cont : ∀ x, Continuous fun t => op t x

/-- `v = e^{αK} u` for the group `V t = e^{itK}`: there is a bounded continuous function on the closed strip between `0` and `α` that is analytic inside, equal to `V t u` at `i t`, and
equal to `v` at `α`. This says that `u` is in the domain of the self-adjoint operator `e^{αK}`. -/
def UGroup.ExpAt (V : UGroup X) (α : ℝ) (u v : X) : Prop :=
  ∃ F : ℂ → X, ContinuousOn F {z | z.re ∈ Set.uIcc 0 α} ∧ DifferentiableOn ℂ F {z | z.re ∈ Set.Ioo (min 0 α) (max 0 α)} ∧
    (∃ C, ∀ z, z.re ∈ Set.uIcc 0 α → ‖F z‖ ≤ C) ∧ (∀ t : ℝ, F (t * Complex.I) = V.op t u) ∧ F α = v

end

end IsingCompleteness

/-! ### The quantum field theory of the scaling limit -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

/-! ### Tests, momenta and masses -/

/-- Test functions: smooth, with compact support. -/
def IsTest (f : Vec3 → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

/-- Test functions with support at positive times. -/
def IsPosTest (f : Vec3 → ℝ) : Prop := IsTest f ∧ tsupport f ⊆ {x | 0 < x.2.2}

/-- The reflection of the time. -/
def reflectTime (x : Vec3) : Vec3 := (x.1, x.2.1, -x.2.2)

/-- The translate of a test function by `a`. -/
def translate (a : Vec3) (f : Vec3 → ℝ) : Vec3 → ℝ := fun x => f (x - a)

/-- Continuous functions of at most polynomial growth. -/
def PolyGrowth {d : ℕ} (F : (Fin d → ℝ) → ℂ) : Prop :=
  Continuous F ∧ ∃ (C : ℝ) (N : ℕ), ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ N

/-- The Minkowski product; the third component is the energy or the time. -/
def mink (k a : Vec3) : ℝ := k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1

/-- The mass `(E² - |p|²)^(1/2)` of an energy-momentum vector. -/
noncomputable def mass (k : Vec3) : ℝ := Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))

/-- The energy `(μ² + |p|²)^(1/2)` of a particle of mass `μ`. -/
noncomputable def omega (μ : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (μ ^ 2 + p.1 ^ 2 + p.2 ^ 2)

/-- The boost with the rapidity `η` in the first or the second direction of space. -/
noncomputable def boostMap (i : Fin 2) (η : ℝ) (k : Vec3) : Vec3 :=
  if i = 0 then
    (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
  else
    (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)

/-- Two space-time points are spacelike to each other. -/
def Spacelike (x y : Vec3) : Prop :=
  (x.2.2 - y.2.2) ^ 2 < (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2

/-! ### The theory -/

/-- The quantum field theory of the scaling limit of `S`. -/
structure ScalingLimit (S : ScalingSequence) where
  /-- the Hilbert space -/
  H : Type
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the mass gap -/
  m : ℝ
  /-- the vacuum `Ω` -/
  vac : H
  /-- `F(φ(f₁), …, φ(f_d)) Ω` for tests at positive Euclidean times -/
  locVec : ∀ d : ℕ, (Fin d → Vec3 → ℝ) → ((Fin d → ℝ) → ℂ) → H
  /-- `e^{-tH}` -/
  heat : ℝ → H →L[ℂ] H
  /-- the translations `U(a) = exp i (a⁰ H - 𝐚 · 𝐏)` -/
  U : Vec3 → H →L[ℂ] H
  /-- the boosts in the two directions of space -/
  boost : Fin 2 → ℝ → H →L[ℂ] H
  /-- the spin flip -/
  flip : H →L[ℂ] H
  /-- `φ(x₁) ⋯ φ(x_n) Ω` smeared with a joint Schwartz function -/
  field : ∀ n : ℕ, 𝓢(Fin n → Vec3, ℂ) →L[ℂ] H
  /-- the spectral projections of energy and momentum -/
  E : Set Vec3 → H →L[ℂ] H
  /-- the spectral measure of energy and momentum in a vector -/
  spec : H → Measure Vec3
  /-- the scale tends to infinity as `β` tends to `β_c` -/
  R_tendsto : Tendsto S.R atTop atTop
  m_pos : 0 < m
  vac_norm : ‖vac‖ = 1
  /-- [Stable, Theorem 2.1 and Section 5.1]: scalar products are limits of lattice expectations. -/
  locVec_inner : ∀ (d d' : ℕ) (f : Fin d → Vec3 → ℝ) (f' : Fin d' → Vec3 → ℝ)
    (F : (Fin d → ℝ) → ℂ) (F' : (Fin d' → ℝ) → ℂ), (∀ i, IsPosTest (f i)) → (∀ i, IsPosTest (f' i)) →
    PolyGrowth F → PolyGrowth F' →
    Tendsto (fun k => ∫ σ, star (F fun i => S.field k (fun x => f i (reflectTime x)) σ) *
      F' (fun i => S.field k (f' i) σ) ∂(S.μ k)) atTop (nhds ⟪locVec d f F, locVec d' f' F'⟫_ℂ)
  locVec_one : ∀ f, locVec 0 f (fun _ => 1) = vac
  locVec_dense : (Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = locVec d f F}).topologicalClosure = ⊤
  heat_locVec : ∀ (t : ℝ) (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ), 0 ≤ t →
    (∀ i, IsPosTest (f i)) → PolyGrowth F →
    heat t (locVec d f F) = locVec d (fun i => translate (0, 0, t) (f i)) F
  U_locVec : ∀ (a : ℝ × ℝ) (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) → PolyGrowth F →
    U (a.1, a.2, 0) (locVec d f F) = locVec d (fun i => translate (a.1, a.2, 0) (f i)) F
  flip_locVec : ∀ (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) → PolyGrowth F → flip (locVec d f F) = locVec d f (fun x => F (-x))
  /-- [Stable, Theorem 1.1(a)]: a unitary representation of the translations and boosts. -/
  U_zero : U 0 = ContinuousLinearMap.id ℂ H
  U_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)
  U_norm : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖
  U_cont : ∀ ψ, Continuous fun a => U a ψ
  boost_zero : ∀ i, boost i 0 = ContinuousLinearMap.id ℂ H
  boost_add : ∀ i η η' ψ, boost i (η + η') ψ = boost i η (boost i η' ψ)
  boost_norm : ∀ i η ψ, ‖boost i η ψ‖ = ‖ψ‖
  boost_cont : ∀ i ψ, Continuous fun η => boost i η ψ
  boost_U : ∀ i η a ψ, boost i η (U a ψ) = U (boostMap i η a) (boost i η ψ)
  boost_flip : ∀ i η ψ, boost i η (flip ψ) = flip (boost i η ψ)
  /-- The joint spectral theorem, with the spectrum in the closed forward cone. -/
  spec_finite : ∀ ψ, IsFiniteMeasure (spec ψ)
  spec_E : ∀ A, MeasurableSet A → ∀ ψ, ((spec ψ).real A : ℂ) = ⟪ψ, E A ψ⟫_ℂ
  E_symm : ∀ A, MeasurableSet A → ∀ ψ φ, ⟪E A ψ, φ⟫_ℂ = ⟪ψ, E A φ⟫_ℂ
  E_inter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)
  spec_U : ∀ ψ a, ⟪ψ, U a ψ⟫_ℂ = ∫ k, Complex.exp (Complex.I * (mink k a : ℝ)) ∂(spec ψ)
  spec_heat : ∀ ψ t, 0 ≤ t → ⟪ψ, heat t ψ⟫_ℂ = ((∫ k, Real.exp (-(t * k.2.2)) ∂(spec ψ) : ℝ) : ℂ)
  spec_cone : ∀ ψ, spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0
  /-- The vacuum is unique, and `m` is the lower edge of the masses of the other states. -/
  vac_unique : ∀ ψ, (∀ a, U a ψ = ψ) → ∃ c : ℂ, ψ = c • vac
  gap : ∀ ψ, ⟪vac, ψ⟫_ℂ = 0 → spec ψ {k | mass k < m} = 0
  gap_sharp : ∀ ε, 0 < ε → ∃ ψ, ⟪vac, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 ∧ spec ψ {k | m + ε < mass k} = 0
  /-- [Stable, Theorem 1.1(a)]: the Wightman field: products, adjoints, covariance, locality, cyclicity. -/
  field_zero : ∀ f : 𝓢(Fin 0 → Vec3, ℂ), field 0 f = f 0 • vac
  field_inner : ∀ (n k : ℕ) (f : 𝓢(Fin n → Vec3, ℂ)) (g : 𝓢(Fin k → Vec3, ℂ))
    (h : 𝓢(Fin (n + k) → Vec3, ℂ)),
    (∀ x y, h (Fin.append x y) = star (f fun i => x (Fin.rev i)) * g y) →
    ⟪field n f, field k g⟫_ℂ = ⟪vac, field (n + k) h⟫_ℂ
  field_U : ∀ (a : Vec3) (n : ℕ) (f g : 𝓢(Fin n → Vec3, ℂ)), (∀ x, g x = f fun i => x i - a) →
    U a (field n f) = field n g
  field_boost : ∀ (i : Fin 2) (η : ℝ) (n : ℕ) (f g : 𝓢(Fin n → Vec3, ℂ)),
    (∀ x, g x = f fun l => boostMap i (-η) (x l)) → boost i η (field n f) = field n g
  field_flip : ∀ (n : ℕ) (f : 𝓢(Fin n → Vec3, ℂ)), flip (field n f) = (-1 : ℂ) ^ n • field n f
  field_local : ∀ (n : ℕ) (i j : Fin n), i.1 + 1 = j.1 → ∀ f g : 𝓢(Fin n → Vec3, ℂ),
    (∀ x ∈ tsupport (f : (Fin n → Vec3) → ℂ), Spacelike (x i) (x j)) →
    (∀ x, g x = f (x ∘ Equiv.swap i j)) → field n f = field n g
  /-- [Osterwalder, Schrader 1973, 1975], [Stable, Section 5.1]: at ordered Euclidean times the vectors of the Euclidean field are the
  vectors of the Wightman field with the test whose energy-momentum transform is the Laplace transform in the times and the Fourier
  transform in space, wherever the energies that the fields `l, …, n - 1` add to the vacuum are at least `-1/2`; energies are not negative,
  so the other values do not matter. -/
  field_laplace : ∀ (n : ℕ) (f : Fin n → Vec3 → ℝ), (∀ i, IsPosTest (f i)) →
    (∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x.2.2 < y.2.2) →
    ∀ g : 𝓢(Fin n → Vec3, ℂ), (∀ k : Fin n → Vec3, (∀ l, -(1 / 2) ≤ ∑ i ∈ Finset.Ici l, (k i).2.2) →
      ∫ x : Fin n → Vec3, g x * Complex.exp (Complex.I * ((∑ i, mink (k i) (x i) : ℝ) : ℂ)) =
        ∫ x : Fin n → Vec3, ∏ l, ((f l (x l) * Real.exp (-((x l).2.2 * (k l).2.2)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (((k l).1 * (x l).1 + (k l).2.1 * (x l).2.1 : ℝ) : ℂ)))) →
      locVec n f (fun x => ((∏ i, x i : ℝ) : ℂ)) = field n g
  field_dense : (⨆ n, LinearMap.range (field n).toLinearMap).topologicalClosure = ⊤

attribute [instance] ScalingLimit.normed ScalingLimit.innerSpace ScalingLimit.complete

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The states whose mass lies in `A`. -/
noncomputable def ScalingLimit.massSpace (A : Set ℝ) : Submodule ℂ T.H :=
  LinearMap.range (T.E {k | mass k ∈ A}).toLinearMap

/-- The states of the subspace `V` with the mass `μ` have at most the multiplicity `N` at a fixed momentum:
there are no more than `N` nonzero vectors with the same spectral measure whose translates are orthogonal
to each other. -/
def ScalingLimit.MultiplicityLE (V : Submodule ℂ T.H) (μ : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ) (ψ : Fin n → T.H), (∀ i, ψ i ∈ T.massSpace {μ} ⊓ V ∧ ψ i ≠ 0) →
    (∀ i j, T.spec (ψ i) = T.spec (ψ j)) →
    (∀ i j, i ≠ j → ∀ a, ⟪ψ i, T.U a (ψ j)⟫_ℂ = 0) → n ≤ N

end

end IsingCompleteness

/-! ### Notions of Appendix B: windows of the cylinder, patches on the torus, mixing, shells -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The infinite cylinder over the periodic row, seen through a window in time -/

/-- The sites of a window of `J + 1` successive rows of the periodic square of side `n`. -/
abbrev Window (J n : ℕ) := Fin (J + 1) × Square n

/-- The row at the time `i`. -/
def rowAt {J n : ℕ} (σ : Row (Window J n)) (i : Fin (J + 1)) : Row (Square n) := fun x => σ (i, x)

/-- The law of the spins of the infinite cylinder in a window: the stationary chain of rows. -/
noncomputable def Perron.window {n : ℕ} {β : ℝ} (P : Perron n β) (J : ℕ) (σ : Row (Window J n)) : ℝ :=
  P.vec (rowAt σ 0) * (∏ i : Fin J, P.power 1 (rowAt σ i.castSucc) (rowAt σ i.succ)) *
    P.vec (rowAt σ (Fin.last J))

end IsingCompleteness

/-! ### Asymptotic completeness at all energies: the statements -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

/-! ### The symmetric Fock space -/

/-- The symmetric Fock space over `h`: a Hilbert space with a vector `prod n x = a*(x₁) ⋯ a*(x_n) Ω` for every finite family `x` of vectors of `h`.
These vectors are multilinear in `x`, their scalar products are sums over all permutations, and they span a dense subspace. This determines the space
up to a unique unitary map. -/
structure BosonFock (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] where
  /-- the Hilbert space -/
  space : Type
  [normed : NormedAddCommGroup space]
  [innerSpace : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]
  /-- `a*(x₁) ⋯ a*(x_n) Ω` -/
  prod : ∀ n : ℕ, MultilinearMap ℂ (fun _ : Fin n => h) space
  inner_prod : ∀ (n : ℕ) (x y : Fin n → h), ⟪prod n x, prod n y⟫_ℂ = ∑ π : Equiv.Perm (Fin n), ∏ i, ⟪x i, y (π i)⟫_ℂ
  inner_ne : ∀ (n k : ℕ) (x : Fin n → h) (y : Fin k → h), n ≠ k → ⟪prod n x, prod k y⟫_ℂ = 0
  dense : (Submodule.span ℂ {v | ∃ (n : ℕ) (x : Fin n → h), v = prod n x}).topologicalClosure = ⊤

attribute [instance] BosonFock.normed BosonFock.innerSpace BosonFock.complete

/-! ### Localized states -/

/-- A local functional: a bounded continuous function `F` of the field smeared with tests `f₁, …, f_d` at positive Euclidean times. -/
structure LocalFunctional where
  /-- the number of tests -/
  d : ℕ
  /-- the tests -/
  f : Fin d → Vec3 → ℝ
  /-- the function -/
  F : (Fin d → ℝ) → ℂ
  test : ∀ i, IsPosTest (f i)
  continuous : Continuous F
  bounded : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C

/-- The functional lives over the region `D` of the plane. -/
def LocalFunctional.Over (A : LocalFunctional) (D : Set (ℝ × ℝ)) : Prop := ∀ i, ∀ x ∈ tsupport (A.f i), (x.1, x.2.1) ∈ D

/-- The product of finitely many functionals of the same field. -/
noncomputable def LocalFunctional.product {n : ℕ} (A : Fin n → LocalFunctional) : LocalFunctional where
  d := ∑ i, (A i).d
  f l := (A (finSigmaFinEquiv.symm l).1).f (finSigmaFinEquiv.symm l).2
  F x := ∏ i, (A i).F fun j => x (finSigmaFinEquiv ⟨i, j⟩)
  test l := (A _).test _
  continuous := continuous_finsetProd _ fun i _ => (A i).continuous.comp (by fun_prop)
  bounded := by
    choose C hC using fun i => (A i).bounded
    exact ⟨∏ i, C i, fun x => by
      rw [norm_prod]; gcongr with i _; exact hC i _⟩

section
variable {S : ScalingSequence}

/-- The second moment of the functional is at most `C` on the lattice, for all large scales. -/
def LocalFunctional.MomentLE (A : LocalFunctional) (S : ScalingSequence) (C : ℝ) : Prop :=
  ∀ᶠ (k : ℕ) in atTop, ∫ σ, ‖A.F fun i => S.field k (A.f i) σ‖ ^ 2 ∂(S.μ k) ≤ C

variable (T : ScalingLimit S)

/-- The vector `A Ω`. -/
noncomputable def ScalingLimit.vecOf (A : LocalFunctional) : T.H := T.locVec A.d A.f A.F

/-! ### Particles -/

/-- `ℋ_p`: the closed span of the eigenvectors of the mass operator that are orthogonal to the vacuum. -/
noncomputable def ScalingLimit.particles : Submodule ℂ T.H := (⨆ μ ∈ Set.Ioi (0 : ℝ), T.massSpace {μ}).topologicalClosure

/-- `μ` is the mass of a particle. -/
def ScalingLimit.IsMass (μ : ℝ) : Prop := 0 < μ ∧ T.massSpace {μ} ≠ ⊥

/-- The velocity `p / E` of an energy-momentum vector. -/
noncomputable def velocityOf (k : Vec3) : ℝ × ℝ := (k.1 / k.2.2, k.2.1 / k.2.2)

/-- The state `x` has bounded energy, and its velocities lie in the compact set `K`. -/
def ScalingLimit.VelocityIn (x : T.H) (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ T.spec x {k | velocityOf k ∉ K} = 0 ∧ ∃ y : ℝ, T.spec x {k | y < k.2.2} = 0

/-- `A t i` is, eventually along `l`, a localized approximation of the state `x i` at the time `t`: a functional over the region `t D i`, at bounded Euclidean times and with bounded second
moments, such that `A t i Ω - e^{-itH} x i` tends to zero. -/
structure ScalingLimit.Localizes (l : Filter ℝ) {n : ℕ} (D : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.H) (A : ℝ → Fin n → LocalFunctional) : Prop where
  «over» : ∃ h : ℝ, ∀ᶠ (t : ℝ) in l, ∀ i, (A t i).Over (t • D i) ∧ ∀ j, ∀ x ∈ tsupport ((A t i).f j), x.2.2 ≤ h
  moment : ∃ C : ℝ, ∀ᶠ (t : ℝ) in l, ∀ i, (A t i).MomentLE S C
  approx : ∀ i, Tendsto (fun t => ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖) l (nhds 0)

variable {T} in
/-- `W` gives the scattering states for `t → +∞` (`l = atTop`, outgoing) or for `t → -∞` (`l = atBot`, incoming). -/
structure ScalingLimit.IsScattering (F : BosonFock T.particles) (l : Filter ℝ) (W : F.space →ₗᵢ[ℂ] T.H) : Prop where
  /-- `W` is the identity on the vacuum and on the particle states. -/
  vacuum : ∀ x, W (F.prod 0 x) = T.vac
  one : ∀ x, W (F.prod 1 x) = x 0
  /-- `W` commutes with the translations and the boosts, which generate the connected Poincaré group. -/
  translation : ∀ (a : Vec3) (n : ℕ) (x x' : Fin n → T.particles), (∀ i, (x' i : T.H) = T.U a (x i)) →
    T.U a (W (F.prod n x)) = W (F.prod n x')
  boosts : ∀ (j : Fin 2) (η : ℝ) (n : ℕ) (x x' : Fin n → T.particles), (∀ i, (x' i : T.H) = T.boost j η (x i)) →
    T.boost j η (W (F.prod n x)) = W (F.prod n x')
  /-- For particles with different velocities there are localized approximations, and the products of all such approximations converge to the scattering state. -/
  exists_local : ∀ (n : ℕ) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.particles), (∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i) →
    (∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) → (∀ i, T.VelocityIn (x i) (K i)) →
    ∃ A, T.Localizes l D (fun i => (x i : T.H)) A
  limit : ∀ (n : ℕ) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.particles), (∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i) →
    (∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) → (∀ i, T.VelocityIn (x i) (K i)) →
    ∀ A, T.Localizes l D (fun i => (x i : T.H)) A →
      Tendsto (fun t => T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t)))) l (nhds (W (F.prod n x)))

/-- **The conclusion of the main theorem.** -/
def ScalingLimit.AsymptoticallyComplete : Prop :=
  Nonempty (BosonFock T.particles) ∧
  (∀ F : BosonFock T.particles, ∃ Wp Wm : F.space →ₗᵢ[ℂ] T.H, ScalingLimit.IsScattering F atTop Wp ∧ ScalingLimit.IsScattering F atBot Wm ∧
    Function.Surjective Wp ∧ Function.Surjective Wm) ∧
  /- The mass operator has no singular continuous spectrum. -/
  ∀ ψ : T.H, (∀ μ, ∀ φ ∈ T.massSpace {μ}, ⟪φ, ψ⟫_ℂ = 0) → (T.spec ψ).map mass ≪ volume

/-- **The conclusion of the corollary on the masses.** If `μ₀` is not a sum of at least two masses of particles, then only finitely many masses lie near `μ₀`, each of
finite multiplicity. -/
def ScalingLimit.MassesDiscrete : Prop :=
  ∀ μ₀ : ℝ, (∀ s : Multiset ℝ, 2 ≤ Multiset.card s → (∀ μ ∈ s, T.IsMass μ) → μ₀ ≠ s.sum) →
    ∃ δ > 0, {μ | |μ - μ₀| < δ ∧ T.IsMass μ}.Finite ∧ ∀ μ, |μ - μ₀| < δ → T.IsMass μ → ∃ N, T.MultiplicityLE ⊤ μ N

end

end IsingCompleteness

/-! ### Windows of the periodic row in infinite volume -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Vectors on the torus -/

/-- The configuration on `ℤ³` that repeats a window of the periodic row in the two directions of space. Outside of
the times `0, …, J` its values do not matter. -/
def unroll {J n : ℕ} (σ : Row (Window J n)) : Spins := fun x =>
  if h : 0 < n ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ J then
    σ (⟨x.2.2.toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr h.2.2)⟩,
      ⟨(x.1 % n).toNat, (Int.toNat_lt (Int.emod_nonneg x.1 (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt h.1)))).mpr (Int.emod_lt_of_pos x.1 (Int.natCast_pos.mpr h.1))⟩,
      ⟨(x.2.1 % n).toNat, (Int.toNat_lt (Int.emod_nonneg x.2.1 (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt h.1)))).mpr (Int.emod_lt_of_pos x.2.1 (Int.natCast_pos.mpr h.1))⟩)
  else true

end IsingCompleteness

/-! ### Cited results, as named hypotheses -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Finite Ising models and extremal assignments -/

/-- The Boltzmann weight of a finite Ising model with couplings `J` and fields `h`. -/
noncomputable def isingWeight {V : Type} [Fintype V] (J : V → V → ℝ) (h : V → ℝ) (σ : Row V) : ℝ :=
  Real.exp ((∑ x, ∑ y, J x y * (spin (σ x) * spin (σ y))) / 2 + ∑ x, h x * spin (σ x))

/-- The weight of all configurations that agree with `σ` on `A`. -/
noncomputable def isingMarg {V : Type} [Fintype V] (J : V → V → ℝ) (h : V → ℝ) (A : Finset V)
    (σ : Row V) : ℝ := by
  classical exact ∑ τ, if AgreeOn A σ τ then isingWeight J h τ else 0

/-- The configuration `σ` on `A` and `τ` elsewhere. -/
noncomputable def splice {V : Type*} (A : Finset V) (σ τ : Row V) : Row V := by
  classical exact fun x => if x ∈ A then σ x else τ x

/-- [Huang, Lemma 14.5]: in a finite ferromagnet with any fields and any pins `σ` on `C`, the log cross
ratio of two assignments on `A` and two on `B` is at most the one of the constant assignments, without
pins and at zero field. -/
def ExtremalAssignments : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ) (h : V → ℝ),
    (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ A B C : Finset V,
    A.Nonempty → B.Nonempty → Disjoint A B → Disjoint A C → Disjoint B C → ∀ σ τ : Row V, AgreeOn C σ τ →
      Real.log (isingMarg J h (A ∪ B ∪ C) σ * isingMarg J h (A ∪ B ∪ C) τ /
        (isingMarg J h (A ∪ B ∪ C) (splice A σ τ) * isingMarg J h (A ∪ B ∪ C) (splice A τ σ))) ≤
      Real.log (isingMarg J 0 (A ∪ B) (fun _ => true) * isingMarg J 0 (A ∪ B) (fun _ => false) /
        (isingMarg J 0 (A ∪ B) (splice A (fun _ => true) fun _ => false) *
          isingMarg J 0 (A ∪ B) (splice A (fun _ => false) fun _ => true)))

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The probability that the spins on the finite set `A` are those of `η`. -/
noncomputable def cylProb (μ : Measure Spins) (A : Finset Site) (η : Spins) : ℝ :=
  μ.real {σ | AgreeOn A η σ}

/-- [Stable, Theorem 3.1], for assignments: spins in a cube of radius `b R` about `x` and spins at Euclidean
distance at least `d R` from `x` are independent up to the factor `exp (± C e^{-ν d})`, for every `ν < m`. -/
def ExteriorComparison : Prop :=
  ∀ b ν : ℝ, 0 < b → 0 < ν → ν < T.m → ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ (k : ℕ) (d : ℝ), k₀ ≤ k → d₀ ≤ d →
    ∀ (x : Site) (A D : Finset Site), (∀ a ∈ A, (siteDist a x : ℝ) ≤ b * S.R k) →
      (∀ y ∈ D, (d * S.R k) ^ 2 ≤ sqLen (y - x)) → ∀ η : Spins,
        |Real.log (cylProb (S.μ k) (A ∪ D) η / (cylProb (S.μ k) A η * cylProb (S.μ k) D η))| ≤
          C * Real.exp (-(ν * d))

/-- [Stable, Lemma 4.2, in the stronger form that its proof gives: the quotient of the two laws on a box is 1 + O(e^(-cw))]: on the infinite cylinder over the periodic row of side `w` and in the bulk, the densities of the
spins in a box with spans at most `2 R w / 3` have the quotient `1 + O(e^{-cw})`. So the expectations of a function `G` of these spins differ by at
most `C e^{-cw} E|G|`. The box is a window of `J + 1` rows, `3 J ≤ 2 R w`, and a square of side `2 R w / 3`; `unroll` compares the two geometries. -/
def CylinderComparison (S : ScalingSequence) : Prop :=
  ∃ (C c : ℝ) (k₀ w₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ (k w J : ℕ), k₀ ≤ k → w₀ ≤ w → 3 * J ≤ 2 * (S.R k * w) →
    ∀ (P : Perron (S.R k * w) (S.β k)) (z : ℤ × ℤ) (G : Spins → ℝ),
      (∀ σ τ : Spins, (∀ x : Site, 0 ≤ x.2.2 → x.2.2 ≤ J → z.1 ≤ x.1 → 3 * (x.1 - z.1) ≤ 2 * (S.R k * w) →
        z.2 ≤ x.2.1 → 3 * (x.2.1 - z.2) ≤ 2 * (S.R k * w) → σ x = τ x) → G σ = G τ) →
      |∑ σ : Row (Window J (S.R k * w)), P.window J σ * G (unroll σ) - ∫ σ, G σ ∂(S.μ k)| ≤
        C * Real.exp (-(c * w)) * ∫ σ, |G σ| ∂(S.μ k)

/-- A named list of the cited results about the torus and the bulk that Sections 2 and 3 use. -/
structure LatticeInputs : Prop where
  extremal : ExtremalAssignments
  exterior : ExteriorComparison T
  cylinder : CylinderComparison S

end

end IsingCompleteness

/-! ### Cited results on noisy observations of the spins, and finite readings -/

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### Finite laws, given by weights -/

section weights
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean of `f` in the law with the weights `W`. -/
noncomputable def meanW (W : Row V → ℝ) (f : Row V → ℝ) : ℝ := (∑ σ, W σ * f σ) / ∑ σ, W σ

/-- The weights with the spins of `B` pinned to `η`. -/
noncomputable def pinW (B : Finset V) (η : Row V) (W : Row V → ℝ) (σ : Row V) : ℝ := by
  classical exact if AgreeOn B η σ then W σ else 0

/-- The weights in the additional field `h`. -/
noncomputable def tiltW (h : V → ℝ) (W : Row V → ℝ) (σ : Row V) : ℝ := W σ * Real.exp (∑ x, h x * spin (σ x))

/-- The oscillation `D(f, B)`: the difference of the conditional means of `f` given all plus and all minus on `B`. -/
noncomputable def oscW (B : Finset V) (W : Row V → ℝ) (f : Row V → ℝ) : ℝ :=
  meanW (pinW B (fun _ => true) W) f - meanW (pinW B (fun _ => false) W) f

/-- Every spin `σ_x` is observed at the precision `τ x`: the data are `√τ σ_x` plus independent standard normal variables, and the law of the spins given
the data `Y` is the one in the additional field `√τ Y`. `obsMean τ W φ` is the mean of `φ (√τ Y)`. -/
noncomputable def obsMean (τ : V → ℝ) (W : Row V → ℝ) (φ : (V → ℝ) → ℝ) : ℝ :=
  meanW W fun σ => ∫ n : V → ℝ, φ (fun x => Real.sqrt (τ x) * (Real.sqrt (τ x) * spin (σ x) + n x))
    ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1)

end weights

/-! ### Scales -/

/-- The closed cube of radius `r` about `z`, in the maximum norm. -/
def cubeAt (z : Site) (r : ℕ) : Finset Site := (cube r).image fun x => x + z

/-- `A_r = r⁻³ ∑_{i ∈ Q_r(0)} G(i)`. -/
noncomputable def scaleA (μ : Measure Spins) (r : ℕ) : ℝ := ((r : ℝ) ^ 3)⁻¹ * ∑ i ∈ cube r, pairCorr μ i

/-- `U_r = r³ A_r`. -/
noncomputable def scaleU (μ : Measure Spins) (r : ℕ) : ℝ := (r : ℝ) ^ 3 * scaleA μ r

/-- `s_r² = ∑_{i,j} e^{-(|i|² + |j|²)/r²} G(i - j)`. -/
noncomputable def scaleS (μ : Measure Spins) (r : ℕ) : ℝ :=
  Real.sqrt (∑' i : Site × Site, Real.exp (-((sqLen i.1 + sqLen i.2) / (r : ℝ) ^ 2)) * pairCorr μ (i.1 - i.2))

/-- The distance of a site from the origin in the maximum norm. -/
def siteNorm (i : Site) : ℕ := (siteDist i 0).toNat

/-- The pair correlation of `μ` is stable through the distance `r` at the tolerance `δ`: `0 ≤ G_c(z) - G(z) ≤ δ A_{|z|}` for `1 ≤ |z| ≤ r`. -/
def StableThrough (μc μ : Measure Spins) (δ : ℝ) (r : ℕ) : Prop :=
  ∀ z : Site, 1 ≤ siteNorm z → siteNorm z ≤ r →
    0 ≤ pairCorr μc z - pairCorr μ z ∧ pairCorr μc z - pairCorr μ z ≤ δ * scaleA μc (siteNorm z)

/-- The weights of the Ising model on the finite graph `Λ ⊂ ℤ³` with free boundary at the inverse temperature `β`, in the field `h`. -/
noncomputable def boxWeight (β : ℝ) (Λ : Finset Site) (h : Λ → ℝ) (σ : Row Λ) : ℝ :=
  isingWeight (fun x y : Λ => if Adj x.1 y.1 then β else 0) h σ

/-! ### The cited results -/

/-- [Therm, (1.3), (1.4)] (from [Huang]): the scales of the critical pair correlation, with exponents `1 < p₋ < p₊ < 3/2`. -/
def CriticalScales (μc : Measure Spins) (pm pp : ℝ) : Prop :=
  1 < pm ∧ pm < pp ∧ pp < 3 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    (∀ u v : ℕ, 1 ≤ u → u ≤ v → c * ((v : ℝ) / u) ^ pm ≤ scaleA μc u / scaleA μc v ∧ scaleA μc u / scaleA μc v ≤ C * ((v : ℝ) / u) ^ pp) ∧
    ∀ i : Site, c * scaleA μc (max 1 (siteNorm i)) ≤ pairCorr μc i ∧ pairCorr μc i ≤ C * scaleA μc (max 1 (siteNorm i))

/-- [Stable, Section 2.1 with (2.3)]: `χ ≍ U_R`, `S ≍ s_R`, and for every tolerance the pair correlation is stable through a multiple of `R`. -/
def MassiveScales (S : ScalingSequence) (μc : Measure Spins) : Prop :=
  (∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, c * scaleU μc (S.R k) ≤ S.chi k ∧ S.chi k ≤ C * scaleU μc (S.R k) ∧
    c * scaleS μc (S.R k) ≤ S.fieldScale k ∧ S.fieldScale k ≤ C * scaleS μc (S.R k)) ∧
  ∀ δ > 0, ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, StableThrough μc (S.μ k) δ ⌊c * S.R k⌋₊

/-- [Therm, Lemma 2.4, (2.3)], **oscillation after observations**, for finite graphs that contain the cube `Q_D(z)`: let `f` be increasing and
depend only on spins outside of `Q_D(z)`, let the fields and the pins be outside of it, and let the sites of `Q_D(z)` outside of the cube `Q_b(z)` with the same centre be observed at
precisions of at least `1/U_l`. Then, for `β` close enough to `β_c`, the mean of the oscillation `D_Y(f, Q_b(z))` is at most `C (max(l,b)/D)^N D(f, Q_D(z))`. -/
def OscillationAfterObservations (βc : ℝ) (μc : Measure Spins) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ δ C β₀ : ℝ, 0 < δ ∧ β₀ < βc ∧ ∀ (β : ℝ) (μ : Measure Spins), 0 < β → β₀ < β → β ≤ βc → IsBulkLaw β μ →
    ∀ (r D b l : ℕ) (z : Site), StableThrough μc μ δ r → 1 ≤ b → b ≤ D → 2 * D ≤ r → 1 ≤ l →
      ∀ (Λ : Finset Site), cubeAt z D ⊆ Λ → ∀ (h : Λ → ℝ) (P : Finset Λ) (η : Row Λ),
        (∀ x : Λ, x.1 ∈ cubeAt z D → h x = 0 ∧ x ∉ P) →
        ∀ f : Row Λ → ℝ, Monotone f → (∀ σ τ : Row Λ, (∀ x : Λ, x.1 ∉ cubeAt z D → σ x = τ x) → f σ = f τ) →
          ∀ τ : Λ → ℝ, (∀ x, 0 ≤ τ x) → (∀ x : Λ, x.1 ∈ cubeAt z D → x.1 ∉ cubeAt z b → 1 / scaleU μc l ≤ τ x) →
            let W := pinW P η (boxWeight β Λ h)
            let inside := fun Q : Finset Site => Finset.univ.filter fun x : Λ => x.1 ∈ Q
            obsMean τ W (fun y => oscW (inside (cubeAt z b)) (tiltW y W) f) ≤
              C * ((max l b : ℕ) / (D : ℝ)) ^ N * oscW (inside (cubeAt z D)) W f

/-- [Huang, Corollary 14.10], last sentence: for two finite sets of which the first has diameter at most `C₁ L` and distance at least `c₁ L` from
the second, the log of the quotient of the joint mass and the product of the marginals is bounded by a constant that depends only on `c₁, C₁`. -/
def ConditionalOdds (βc : ℝ) : Prop :=
  ∀ c₁ C₁ : ℝ, 0 < c₁ → ∃ K : ℝ, ∀ (β : ℝ) (μ : Measure Spins), 0 < β → β ≤ βc → IsBulkLaw β μ →
    ∀ (L : ℕ) (B D : Finset Site), 1 ≤ L → (∀ x ∈ B, ∀ y ∈ B, (siteDist x y : ℝ) ≤ C₁ * L) →
      (∀ x ∈ B, ∀ y ∈ D, c₁ * L ≤ (siteDist x y : ℝ)) → ∀ η : Spins,
        |Real.log (cylProb μ (B ∪ D) η / (cylProb μ B η * cylProb μ D η))| ≤ K

/-- [Huang, Lemma 15.3, (15.9)], the moment kernels of the critical step field on a cube of radius `a`, for even orders `j`:
`‖F_{n,j}‖_{L²(B^j)}^{1/j} ≤ C_B j^{p₊/6}`. The square of the norm is a sum over the cells, of volume `n⁻³` each. -/
def MomentKernels (μc : Measure Spins) (pp : ℝ) : Prop :=
  ∀ a : ℕ, ∃ C : ℝ, ∀ n j : ℕ, 1 ≤ n → 2 ≤ j → Even j →
    (((n : ℝ) ^ 3)⁻¹ ^ j * ∑ i : Fin j → cube (a * n), (((n : ℝ) ^ 3 / scaleS μc n) ^ j * ∫ σ, ∏ l, spin (σ (i l).1) ∂μc) ^ 2) ≤
      (C * (j : ℝ) ^ (pp / 6)) ^ (2 * j)

/-- The cited results for Lemma 2.4 in one list. -/
structure ScreeningInputs (S : ScalingSequence) : Prop where
  /-- the law at the critical point with its scales, [Huang], [Therm], [Stable] -/
  critical : ∃ (μc : Measure Spins) (pm pp : ℝ), IsBulkLaw S.βc μc ∧ CriticalScales μc pm pp ∧ MassiveScales S μc ∧
    OscillationAfterObservations S.βc μc ∧ MomentKernels μc pp
  odds : ConditionalOdds S.βc

end IsingCompleteness

/-! ### The cited results of Section 4 -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- [Klein, Landau 1981]: a symmetric local semigroup has a self-adjoint generator. `D α`, `0 ≤ α ≤ a`, are decreasing subspaces with dense union for `α > 0`, the operators `W α` on `D α` are symmetric, `W α ψ` is continuous in `α`,
`W β` maps `D α` into `D (α - β)` and `W (α - β) W β = W α`. Then there is a unitary group `V t = e^{itK}` with `W α = e^{αK}` on `D α`. -/
def KleinLandau : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (a : ℝ) (D : ℝ → Submodule ℂ X) (W : ℝ → X → X), 0 < a →
    (∀ α β, 0 ≤ α → α ≤ β → β ≤ a → D β ≤ D α) → Dense (⋃ α ∈ Set.Ioc 0 a, (D α : Set X)) →
    (∀ ψ ∈ D 0, W 0 ψ = ψ) →
    (∀ α ∈ Set.Icc 0 a, ∀ ψ ∈ D α, ∀ φ ∈ D α, ∀ c : ℂ, W α (ψ + c • φ) = W α ψ + c • W α φ) →
    (∀ α ∈ Set.Icc 0 a, ∀ ψ ∈ D α, ∀ φ ∈ D α, ⟪W α ψ, φ⟫_ℂ = ⟪ψ, W α φ⟫_ℂ) →
    (∀ α ∈ Set.Icc 0 a, ∀ β ∈ Set.Icc 0 α, ∀ ψ ∈ D α, W β ψ ∈ D (α - β) ∧ W (α - β) (W β ψ) = W α ψ) →
    (∀ α ∈ Set.Icc 0 a, ∀ ψ ∈ D α, ContinuousOn (fun β => W β ψ) (Set.Icc 0 α)) →
    ∃ V : UGroup X, ∀ α ∈ Set.Icc 0 a, ∀ ψ ∈ D α, V.ExpAt α ψ (W α ψ)

/-- The rotation of the plane of `x_i` and the Euclidean time by the angle `α`. -/
noncomputable def rotE (i : Fin 2) (α : ℝ) (x : Vec3) : Vec3 :=
  if i = 0 then (x.1 * Real.cos α - x.2.2 * Real.sin α, x.2.1, x.1 * Real.sin α + x.2.2 * Real.cos α)
  else (x.1, x.2.1 * Real.cos α - x.2.2 * Real.sin α, x.2.1 * Real.sin α + x.2.2 * Real.cos α)

/-- [Stable, Theorem 2.1]: the limits of the lattice expectations are invariant under Euclidean motions; here for the rotations in the planes of space and time. The expectation is
that of a bounded continuous function of finitely many smeared fields. If it has a limit, then with the rotated tests it has the same limit. -/
def EuclideanInvariance (S : ScalingSequence) : Prop :=
  ∀ (i : Fin 2) (α : ℝ) (d : ℕ) (f : Fin d → Vec3 → ℝ) (F : (Fin d → ℝ) → ℂ) (L : ℂ), (∀ l, IsTest (f l)) → Continuous F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
    Tendsto (fun k => ∫ σ, F (fun l => S.field k (f l) σ) ∂(S.μ k)) atTop (nhds L) →
    Tendsto (fun k => ∫ σ, F (fun l => S.field k (fun x => f l (rotE i α x)) σ) ∂(S.μ k)) atTop (nhds L)

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The cited results that Section 4 uses. -/
structure LimitInputs : Prop where
  lattice : LatticeInputs T
  screening : ScreeningInputs S
  euclidean : EuclideanInvariance S
  local_semigroup : KleinLandau

end

end IsingCompleteness

/-! ### Wigner's realization of the states orthogonal to the vacuum -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The direction of the momentum `p_j` in the space of the momenta and masses `((p₁, p₂), m)`. -/
def momDir (j : Fin 2) : (ℝ × ℝ) × ℝ := if j = 0 then ((1, 0), 0) else ((0, 1), 0)

/-- The derivative in the momentum `p_j` at a fixed mass. -/
noncomputable def momD (j : Fin 2) (G : (ℝ × ℝ) × ℝ → ℂ) (q : (ℝ × ℝ) × ℝ) : ℂ := fderiv ℝ G q (momDir j)

/-- The energy `(m² + |p|²)^{1/2}` as a complex function of momentum and mass. -/
noncomputable def en (q : (ℝ × ℝ) × ℝ) : ℂ := (omega q.2 q.1 : ℂ)

/-- The momentum `p_j`. -/
def momC (j : Fin 2) (q : (ℝ × ℝ) × ℝ) : ℂ := if j = 0 then (q.1.1 : ℂ) else (q.1.2 : ℂ)

/-- The coefficient of the spin in the generator of the boosts: `p₂ / (ω + m)` for `j = 1` and `-p₁ / (ω + m)` for `j = 2`. -/
noncomputable def spinC (j : Fin 2) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  if j = 0 then (q.1.2 : ℂ) / (en q + (q.2 : ℂ)) else -((q.1.1 : ℂ) / (en q + (q.2 : ℂ)))

/-- **The derivative of the boosts at rapidity zero** on wave functions of the momentum `p` and the mass `m` with the spin `n`:
`-(ω ∂_j + p_j / (2 ω)) + i n ∑_v ε_{jv} p_v / (ω + m)`, `ω = (m² + |p|²)^{1/2}`. -/
noncomputable def boostGen (j : Fin 2) (n : ℤ) (G : (ℝ × ℝ) × ℝ → ℂ) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  -(en q * momD j G q + momC j q / (2 * en q) * G q) + Complex.I * n * spinC j q * G q

/-- Test functions of momentum and mass: smooth with compact support at positive masses. -/
structure IsMomTest (G : (ℝ × ℝ) × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) G
  compact : HasCompactSupport G
  pos : tsupport G ⊆ {q | 0 < q.2}

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **Wigner's realization** of the states orthogonal to the vacuum: square integrable functions of the momentum with values in the space `h` at rest. On `h` act the mass `M`, here by its spectral projections `pr B` and its bounded functions `fn F`, and a representation of the rotations `SO(2)` that commutes with `M`,
here by subspaces `spin n` with a dense joint span on which the rotation by the angle `θ` is `e^{-inθ}`. The fiber at the momentum `p` is identified with `h` by the standard boost. This determines how the boosts act on the wave functions `p ↦ G(p, M) e`, see `boost_gen`. Without this last property the fibers could be changed by unitary operators
that commute with `M` and depend on `p` in an arbitrary measurable way. -/
structure Wigner where
  h : Type
  [normed : NormedAddCommGroup h]
  [inner : InnerProductSpace ℂ h]
  [complete : CompleteSpace h]
  /-- the unitary map -/
  toFun : T.H →L[ℂ] Lp h 2 (volume : Measure (ℝ × ℝ))
  isometry : ∀ x, ⟪T.vac, x⟫_ℂ = 0 → ‖toFun x‖ = ‖x‖
  vac : toFun T.vac = 0
  onto : ∀ f, ∃ x, ⟪T.vac, x⟫_ℂ = 0 ∧ toFun x = f
  /-- the spectral projections of the mass at rest -/
  pr : Set ℝ → h →L[ℂ] h
  mass : ∀ (B : Set ℝ), MeasurableSet B → ∀ x, ∀ᵐ p, toFun (T.E {k | IsingCompleteness.mass k ∈ B} x) p = pr B (toFun x p)
  /-- energy and momentum: `U a` is the multiplication by `e^{i (ω(M, p) a⁰ - p·𝐚)}`, with the function `ω(M, p) = (M² + p²)^{1/2}` of the mass -/
  phase : ∀ (_ : Vec3) (_ : ℝ × ℝ), h →L[ℂ] h
  phase_spec : ∀ a p φ, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ B, MeasurableSet B → (μ.real B : ℂ) = ⟪φ, pr B φ⟫_ℂ) ∧ ⟪φ, phase a p φ⟫_ℂ = ∫ m, Complex.exp (Complex.I * ((omega m p * a.2.2 - p.1 * a.1 - p.2 * a.2.1 : ℝ) : ℂ)) ∂μ
  U : ∀ a x, ∀ᵐ p, toFun (T.U a x) p = phase a p (toFun x p)
  separable : TopologicalSpace.SeparableSpace h
  /-- the bounded functions `F(M)` of the mass at rest -/
  fn : (ℝ → ℂ) → h →L[ℂ] h
  fn_spec : ∀ F : ℝ → ℂ, Measurable F → (∃ C : ℝ, ∀ m, ‖F m‖ ≤ C) → ∀ φ, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ B, MeasurableSet B → (μ.real B : ℂ) = ⟪φ, pr B φ⟫_ℂ) ∧
    ⟪φ, fn F φ⟫_ℂ = ∫ m, F m ∂μ ∧ ‖fn F φ‖ ^ 2 = ∫ m, ‖F m‖ ^ 2 ∂μ
  /-- the vectors at rest on which the rotation by the angle `θ` is `e^{-inθ}` -/
  spin : ℤ → Submodule ℂ h
  spin_dense : (⨆ n, spin n).topologicalClosure = ⊤
  /-- the generators of the boosts on smooth wave functions -/
  boost_gen : ∀ (j : Fin 2) (n : ℤ), ∀ e ∈ spin n, ∀ G : (ℝ × ℝ) × ℝ → ℂ, IsMomTest G → ∀ x y : T.H, ⟪T.vac, x⟫_ℂ = 0 → ⟪T.vac, y⟫_ℂ = 0 →
    (∀ᵐ p, toFun x p = fn (fun m => G (p, m)) e) → (∀ᵐ p, toFun y p = fn (fun m => boostGen j n G (p, m)) e) →
      HasDerivAt (fun η => T.boost j η x) y 0

attribute [instance] Wigner.normed Wigner.inner Wigner.complete

/-- Hypothesis that this realization exists. -/
def WignerRealization : Prop := Nonempty (Wigner T)

end

end IsingCompleteness

/-! ### The two theorems -/

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **Theorem 1.1: asymptotic completeness at all energies.** -/
theorem asymptotic_completeness (hIn : LimitInputs T) (hW : WignerRealization T) : T.AsymptoticallyComplete := by
  sorry

/-- **Corollary 6.16: the masses accumulate only at sums of at least two masses.** -/
theorem masses_accumulate (hIn : LimitInputs T) (hW : WignerRealization T) : T.MassesDiscrete := by
  sorry

end

end IsingCompleteness
