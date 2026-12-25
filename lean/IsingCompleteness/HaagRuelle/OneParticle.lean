-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import IsingCompleteness.HaagRuelle.Smear
public import IsingCompleteness.Defs.Pairs

/-!
# The one-particle space

1. The projections `E A` commute with translations and are moved by boosts; they are additive.
2. The one-particle space is invariant under projections, translations and boosts. Its spectral measures live on the open forward cone.
3. Its vectors have no atoms in the velocity: a vector on one ray of velocities is moved to orthogonal vectors by arbitrarily small boosts.
4. Letters give vectors of the one-particle space.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Topology

variable {S : ScalingSequence} (T : ScalingLimit S)

/-! ### Projections and symmetries -/

lemma clm_eq_of_form {A B : T.H →L[ℂ] T.H} (h : ∀ ψ, ⟪ψ, A ψ⟫_ℂ = ⟪ψ, B ψ⟫_ℂ) (ψ : T.H) : A ψ = B ψ := by
  have h1 : A.toLinearMap = B.toLinearMap := (ext_inner_map _ _).1 fun x => by
    have := congrArg (starRingEnd ℂ) (h x)
    rwa [inner_conj_symm, inner_conj_symm] at this
  exact congrArg (fun L : T.H →ₗ[ℂ] T.H => L ψ) h1

lemma spec_U_eq (a : Vec3) (ψ : T.H) : T.spec (T.U a ψ) = T.spec ψ := by
  refine measure_ext_mink fun b => ?_
  rw [← spec_ph, ← spec_ph, ← T.U_add, add_comm, T.U_add, U_inner]

lemma E_U {A : Set Vec3} (hA : MeasurableSet A) (a : Vec3) (ψ : T.H) : T.E A (T.U a ψ) = T.U a (T.E A ψ) := by
  have h := clm_eq_of_form T (A := T.U (-a) ∘L T.E A ∘L T.U a) (B := T.E A) (fun φ => by
    change ⟪φ, T.U (-a) (T.E A (T.U a φ))⟫_ℂ = _
    rw [← U_adjoint, ← T.spec_E A hA, spec_U_eq, T.spec_E A hA]) ψ
  rw [← h]
  exact (U_cancel_neg T a _).symm

lemma E_boost (i : Fin 2) (η : ℝ) {A : Set Vec3} (hA : MeasurableSet A) (ψ : T.H) :
    T.E A (T.boost i η ψ) = T.boost i η (T.E {k | boostMap i η k ∈ A} ψ) := by
  have hA' : MeasurableSet {k | boostMap i η k ∈ A} := (continuous_boostMap i η).measurable hA
  have h := clm_eq_of_form T (A := T.boost i (-η) ∘L T.E A ∘L T.boost i η) (B := T.E {k | boostMap i η k ∈ A})
    (fun φ => by
      change ⟪φ, T.boost i (-η) (T.E A (T.boost i η φ))⟫_ℂ = _
      rw [← boost_adjoint, ← T.spec_E A hA, ← T.spec_E _ hA', measureReal_def, measureReal_def,
        spec_boost_apply T i η φ hA]) ψ
  rw [← h]
  exact (boost_cancel_neg T i η _).symm

lemma E_union {A B : Set Vec3} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) (ψ : T.H) :
    T.E (A ∪ B) ψ = T.E A ψ + T.E B ψ :=
  clm_eq_of_form T (A := T.E (A ∪ B)) (B := T.E A + T.E B) (fun φ => by
    change _ = ⟪φ, T.E A φ + T.E B φ⟫_ℂ
    rw [inner_add_right, ← T.spec_E _ (hA.union hB), ← T.spec_E A hA, ← T.spec_E B hB,
      measureReal_union h hB, Complex.ofReal_add]) ψ

lemma E_univ (ψ : T.H) : T.E Set.univ ψ = ψ := E_fix T MeasurableSet.univ (by simp)

/-! ### The one-particle space -/

lemma measurable_shell (μ : ℝ) : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} :=
  continuous_mass.measurable (measurableSet_singleton μ)

/-! ### Velocities -/

/-- The velocity `𝐤 / k⁰`. -/
noncomputable def vv (k : Vec3) : ℝ × ℝ := (k.1 / k.2.2, k.2.1 / k.2.2)

lemma measurable_vv : Measurable vv := by unfold vv; fun_prop

end IsingCompleteness.HR
