-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import IsingCompleteness.Defs.Localization
public import IsingCompleteness.Defs.Challenge

/-!
# Windows of the periodic row in infinite volume
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Local functionals -/

/-- A product `φ(f₁) ⋯ φ(f_n)` of an odd number of smeared fields, whose real tests have compact supports in
disjoint, ordered time slabs at positive times. -/
structure OddProduct where
  /-- the number of fields -/
  n : ℕ
  /-- the test functions -/
  f : Fin n → Vec3 → ℝ
  odd : Odd n
  test : ∀ i, IsPosTest (f i)
  ordered : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x.2.2 < y.2.2

/-- The space `𝔓`: finite linear combinations of odd products. -/
abbrev OddLocal := List (ℂ × OddProduct)

/-- The value of the functional, translated by `a`, on the lattice configuration `σ` at the scale `k`. -/
noncomputable def OddLocal.onLattice (A : OddLocal) (S : ScalingSequence) (k : ℕ) (a : Vec3)
    (σ : Spins) : ℂ :=
  (A.map fun c => c.1 * ((∏ i, S.field k (translate a (c.2.f i)) σ : ℝ) : ℂ)).sum

section continuum
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The vector `A(a) Ω` of the functional `A` translated by `a`, in the continuum. -/
noncomputable def OddLocal.vec (A : OddLocal) (a : Vec3) : T.H :=
  (A.map fun c => c.1 • T.locVec c.2.n (fun i => translate a (c.2.f i))
    fun x => ((∏ i, x i : ℝ) : ℂ)).sum

end continuum

/-! ### Vectors on the torus -/

/-- The projection on the even functions of the row. -/
noncomputable def evenProj (n : ℕ) : Matrix (Row (Square n)) (Row (Square n)) ℂ :=
  Matrix.of fun σ τ => ((if τ = σ then 1 else 0) + if τ = flipRow σ then 1 else 0) / 2

/-! ### The shells of two-particle states -/

section shells
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **The odd mass shells below `Mstar` as wave functions** with values in `ℂⁿ`: the classification of the unitary
representations of positive mass (Wigner), for finitely many shells listed with their multiplicity. The map `V` is a
partial isometry from the Hilbert space onto `L²(ℝ²; ℂⁿ)` whose initial space consists of the odd states of mass below
`Mstar`; translations act by phases and boosts by the change of variables on each shell with a smooth phase. -/
structure ShellModel (Mstar : ℝ) where
  /-- the number of shells, with multiplicity -/
  n : ℕ
  /-- the masses -/
  μ : Fin n → ℝ
  /-- the wave function of the part of a state in the shells -/
  V : T.H →L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 (volume : Measure (ℝ × ℝ))
  μ_mem : ∀ j, T.IsOddMass (μ j) ∧ μ j < Mstar
  isometric : ∀ ψ ∈ T.oddSpace ⊓ T.massSpace (Set.Iio Mstar), ‖V ψ‖ = ‖ψ‖
  zero_off : ∀ ψ ∈ (T.oddSpace ⊓ T.massSpace (Set.Iio Mstar))ᗮ, V ψ = 0
  onto : ∀ h, ∃ ψ ∈ T.oddSpace ⊓ T.massSpace (Set.Iio Mstar), V ψ = h
  translation : ∀ (a : Vec3) ψ, ∀ᵐ p, ∀ j, V (T.U a ψ) p j =
    Complex.exp (Complex.I * ((omega (μ j) p * a.2.2 - p.1 * a.1 - p.2 * a.2.1 : ℝ) : ℂ)) * V ψ p j
  /-- the phases of the boosts -/
  phase : Fin 2 → Fin n → ℝ → ℝ × ℝ → ℝ
  phase_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × ℝ × ℝ => phase i j q.1 q.2
  boost : ∀ (i : Fin 2) (η : ℝ) ψ, ∀ᵐ p, ∀ j,
    let k := boostMap i (-η) (p.1, p.2, omega (μ j) p)
    V (T.boost i η ψ) p j = (Real.sqrt (k.2.2 / omega (μ j) p) : ℂ) *
      Complex.exp (Complex.I * (phase i j η p : ℂ)) * V ψ (k.1, k.2.1) j

variable {T}

/-- `Φ` is the smooth wave function of `A Ω` in the shells. -/
def ShellModel.IsWave {Mstar : ℝ} (M : ShellModel T Mstar) (A : OddLocal)
    (Φ : ℝ × ℝ → EuclideanSpace ℂ (Fin M.n)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (M.V (A.vec T 0) : ℝ × ℝ → EuclideanSpace ℂ (Fin M.n)) =ᵐ[volume] Φ

/-- The data of the pair map of Appendix C.5 below the energy `b`: a number `Mstar` between `b - m` and `3m` with no odd
mass in `[Mstar - ε, Mstar]`, functionals `O a` whose waves span the shells at all momenta `|p| ≤ pstar + 1`, supported at times in
`(c₀, 2 c₀)`, and smooth matrices `Δ` with `Φ Δ = ζ`, for example the paper's `Δ = ζ Φ* (Φ Φ*)⁻¹`, and `Δ' = Δ e^{2 c₀ ω}`. -/
structure PairData (T : ScalingLimit S) (b : ℝ) where
  Mstar : ℝ
  M : ShellModel T Mstar
  pstar : ℝ
  c₀ : ℝ
  /-- the number of functionals -/
  N : ℕ
  O : Fin N → OddLocal
  Φ : Fin N → ℝ × ℝ → EuclideanSpace ℂ (Fin M.n)
  ζ : ℝ × ℝ → ℝ
  Δ : ℝ × ℝ → Matrix (Fin N) (Fin M.n) ℂ
  b_mem : 2 * T.m < b ∧ b < 4 * T.m
  Mstar_mem : b - T.m < Mstar ∧ Mstar < 3 * T.m
  isolated : ∃ ε > 0, ∀ μ ∈ Set.Icc (Mstar - ε) Mstar, ¬ T.IsOddMass μ
  c₀_pos : 0 < c₀
  slab : ∀ a, ∀ c ∈ O a, ∀ i, ∀ x ∈ tsupport (c.2.f i), c₀ < x.2.2 ∧ x.2.2 < 2 * c₀
  pstar_big : ∀ (j : Fin M.n) (p : ℝ × ℝ), omega (M.μ j) p ≤ b - T.m → Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ pstar
  wave : ∀ a, M.IsWave (O a) (Φ a)
  ζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ
  ζ_mem : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1
  ζ_one : ∀ p : ℝ × ℝ, Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ pstar → ζ p = 1
  ζ_zero : ∀ p : ℝ × ℝ, pstar + 1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) → ζ p = 0
  Δ_smooth : ∀ a j, ContDiff ℝ (⊤ : ℕ∞) fun p => Δ p a j
  Δ_zero : ∀ p : ℝ × ℝ, pstar + 1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) → Δ p = 0
  /-- `Φ Δ = ζ`: the dressed functionals create the wave function `ζ h` in the shells. -/
  dressing : ∀ p (i j : Fin M.n), ∑ a, Φ a p i * Δ p a j = if i = j then (ζ p : ℂ) else 0

end shells

end IsingCompleteness
