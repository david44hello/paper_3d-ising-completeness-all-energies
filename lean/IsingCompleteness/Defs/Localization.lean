-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import IsingCompleteness.Defs.Theory
public import IsingCompleteness.Defs.Challenge

/-!
# Notions of Appendix B: windows of the cylinder, patches on the torus, mixing, shells
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The infinite cylinder over the periodic row, seen through a window in time -/

/-- The probability that the spins on `A` are those of `η`. -/
noncomputable def Perron.windowProb {n : ℕ} {β : ℝ} (P : Perron n β) (J : ℕ) (A : Finset (Window J n))
    (η : Row (Window J n)) : ℝ :=
  ∑ σ, if AgreeOn A η σ then P.window J σ else 0

/-- The distance of two numbers on a cycle of length `n`. -/
def cycleDist {n : ℕ} (a b : Fin n) : ℕ := min (max a.1 b.1 - min a.1 b.1) (n - (max a.1 b.1 - min a.1 b.1))

/-- The distance on the periodic square, in the maximum norm. -/
def squareDist {n : ℕ} (x y : Square n) : ℕ := max (cycleDist x.1 y.1) (cycleDist x.2 y.2)

/-- The distance in a window of the cylinder, in the maximum norm. -/
def windowDist {J n : ℕ} (x y : Window J n) : ℕ :=
  max (max x.1.1 y.1.1 - min x.1.1 y.1.1) (squareDist x.2 y.2)

/-- `A` is covered by `p` sets of radius `r` for the distance `dist`. -/
def CoveredByBalls {V : Type*} (dist : V → V → ℕ) (r p : ℕ) (A : Finset V) : Prop :=
  ∃ z : Fin p → V, ∀ x ∈ A, ∃ i, dist x (z i) ≤ r

/-! ### Mixing with pinned spins -/

/-- The bound of the lemma on pinned spins for the bulk law at the scale `k`, for finite sets. -/
def ScalingSequence.PinsBulk (S : ScalingSequence) (k : ℕ) (d C ν : ℝ) : Prop :=
  ∀ (p : ℕ) (U V N : Finset Site), Disjoint U V → Disjoint U N → Disjoint V N →
    CoveredBy (S.R k) p (U : Set Site) → (∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) → ∀ η : Spins,
      |Real.log ((S.μ k).real {σ | AgreeOn (U ∪ V ∪ N) η σ} * (S.μ k).real {σ | AgreeOn N η σ} /
        ((S.μ k).real {σ | AgreeOn (U ∪ N) η σ} * (S.μ k).real {σ | AgreeOn (V ∪ N) η σ}))| ≤
        C * p * Real.exp (-(ν * d))

/-- The same bound for infinite sets `V` and `N`: given the spins on `N`, the joint law of the spins on `U` and
on `V` has a density with respect to the product of its marginals between `e^{-δ}` and `e^δ`. -/
def ScalingSequence.PinsBulkInfinite (S : ScalingSequence) (k : ℕ) (d C ν : ℝ) : Prop :=
  ∀ (p : ℕ) (U : Finset Site) (V N : Set Site), Disjoint (U : Set Site) V → Disjoint (U : Set Site) N →
    Disjoint V N → CoveredBy (S.R k) p (U : Set Site) →
    (∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) →
    ∀ f g : Spins → ℝ, Measurable[spinsOn (U : Set Site)] f → Measurable[spinsOn V] g →
      (∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) → (∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) →
      let δ := C * p * Real.exp (-(ν * d))
      let cond := fun h : Spins → ℝ => (S.μ k)[h|spinsOn N]
      (cond fun σ => f σ * g σ) ≤ᵐ[S.μ k] (fun σ => Real.exp δ * (cond f σ * cond g σ)) ∧
      (fun σ => Real.exp (-δ) * (cond f σ * cond g σ)) ≤ᵐ[S.μ k] cond fun σ => f σ * g σ

/-- The bound of the lemma on pinned spins on the infinite cylinder over the periodic row of side `n`, at the
scale `R`. -/
def Perron.Pins {n : ℕ} {β : ℝ} (P : Perron n β) (R : ℕ) (d C ν : ℝ) : Prop :=
  ∀ (J p : ℕ) (U V N : Finset (Window J n)), Disjoint U V → Disjoint U N → Disjoint V N →
    CoveredByBalls windowDist R p U → (∀ x ∈ U, ∀ y ∈ V, d * R ≤ (windowDist x y : ℝ)) →
    ∀ η : Row (Window J n),
      |Real.log (P.windowProb J (U ∪ V ∪ N) η * P.windowProb J N η /
        (P.windowProb J (U ∪ N) η * P.windowProb J (V ∪ N) η))| ≤ C * p * Real.exp (-(ν * d))

end IsingCompleteness
