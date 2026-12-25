-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Topology.MetricSpace.Bounded
public import IsingCompleteness.Hilbert.Tensor
public import IsingCompleteness.Hilbert.Ultra
public import IsingCompleteness.Hilbert.Strip
public import IsingCompleteness.Rows.Defs
public import IsingCompleteness.Defs.Challenge

/-!
# One space for the lattice operators and for the limit theory

`KK ω ι` is the ultraproduct of the spaces of the rows of the copies `ι` over all scales. The conditional expectations act on it. It contains the Hilbert tensor product `HH T ι` of the spaces of the
limit theory, on which translations and boosts act in every factor.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι]

/-- The ultraproduct of the row spaces. -/
abbrev ScalingSequence.KK : Type := Ultra (fun k => S.L2 ι k) ω

variable {ι}

/-- The conditional expectations on the ultraproduct. -/
noncomputable def ScalingSequence.KE (B : Set (ι × Plane)) : S.KK ω ι →L[ℂ] S.KK ω ι := Ultra.map ω fun k => S.EB k B

/-- `e^{-∑ t_i H_i}` on the ultraproduct. -/
noncomputable def ScalingSequence.Kheat (t : ι → ℝ) : S.KK ω ι →L[ℂ] S.KK ω ι := Ultra.map ω fun k => S.heatN k fun i => ⌈t i * S.R k⌉₊

/-- The translation by `b i` in the copy `i`. -/
noncomputable def ScalingSequence.Kmove (b : ι → Plane) : S.KK ω ι →L[ℂ] S.KK ω ι :=
  Ultra.map ω fun k => S.moveN k fun i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋)

/-- The product maps on the ultraproduct. -/
noncomputable def ScalingSequence.Kread {κ : Type} [Fintype κ] (β : ι → κ) (B : Set (ι × Plane)) : S.KK ω ι →L[ℂ] S.KK ω κ :=
  Ultra.map ω fun k => S.readN k β B

end

section
variable {S : ScalingSequence} (T : ScalingLimit S) (ι : Type) [Fintype ι]

/-- The Hilbert tensor product of copies of the space of the limit theory. -/
abbrev ScalingLimit.HH : Type := HT fun _ : ι => T.H

/-- The vacuum in every factor. -/
noncomputable def ScalingLimit.vacN : T.HH ι := HT.tp fun _ => T.vac

/-- `e^{-H}` with the total energy. -/
noncomputable def ScalingLimit.stepH : T.HH ι →L[ℂ] T.HH ι := HT.map fun _ => T.heat 1

variable {ι}

/-- `e^{-∑ t_i H_i}`. -/
noncomputable def ScalingLimit.heatH (t : ι → ℝ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.heat (t i)

/-- The time evolution `e^{-i t H}` with the total energy. -/
noncomputable def ScalingLimit.evol (t : ℝ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun _ => T.U (0, 0, -t)

/-- The translations in space by `b i` in the factor `i`. -/
noncomputable def ScalingLimit.moveH (b : ι → Plane) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U ((b i).1, (b i).2, 0)

/-- The boosts in the direction `j` with the rapidity `η i` about the point `z i` in the factor `i`. -/
noncomputable def ScalingLimit.boostH (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) : T.HH ι →L[ℂ] T.HH ι :=
  HT.map fun i => (T.U ((z i).1, (z i).2, 0)).comp ((T.boost j (η i)).comp (T.U (-(z i).1, -(z i).2, 0)))

/-- The projection to the vectors that are orthogonal to the vacuum in every factor. -/
noncomputable def ScalingLimit.occ : T.HH ι →L[ℂ] T.HH ι :=
  HT.map fun _ => ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

/-- A vector is occupied if it is orthogonal to the vacuum in every factor. -/
def ScalingLimit.Occupied (v : T.HH ι) : Prop := T.occ v = v

end

/-! ### Functionals of several copies -/

/-- A bounded continuous function of finitely many smeared fields of the copies `ι`, with tests at positive times: the test `f l` belongs to the copy `c l`. -/
structure CopyFunctional (ι : Type) where
  /-- the number of tests -/
  d : ℕ
  /-- the copies -/
  c : Fin d → ι
  /-- the tests -/
  f : Fin d → Vec3 → ℝ
  /-- the function -/
  F : (Fin d → ℝ) → ℂ
  test : ∀ l, IsPosTest (f l)
  continuous : Continuous F
  bounded : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C

/-- The functional has its tests over the region `B` and at times in the interval `I`. -/
def CopyFunctional.Over {ι : Type} (A : CopyFunctional ι) (B : Set (ι × Plane)) (I : Set ℝ) : Prop :=
  ∀ l, ∀ x ∈ tsupport (A.f l), (A.c l, (x.1, x.2.1)) ∈ B ∧ x.2.2 ∈ I

section
variable (S : ScalingSequence) {ι : Type} [Fintype ι]

/-- The value of the functional on the lattice at the scale `k`. -/
noncomputable def CopyFunctional.onLattice (A : CopyFunctional ι) (k : ℕ) (σ : ι → Spins) : ℂ := A.F fun l => S.field k (A.f l) (σ (A.c l))

/-- The conditional mean of the functional given the rows at time zero, as a vector. -/
noncomputable def CopyFunctional.rowVec (A : CopyFunctional ι) (k : ℕ) : S.L2 ι k := by
  classical exact if h : MemLp (A.onLattice S k) 2 (S.lawN ι k) then S.EB k Set.univ (h.toLp _) else 0

/-- The second moment is at most `C` for all large scales. -/
def CopyFunctional.MomentLE (A : CopyFunctional ι) (C : ℝ) : Prop := ∀ᶠ k in atTop, ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ C

end

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- An embedding of the limit theory into the ultraproduct, for every number of copies. -/
structure ScalingLimit.Embedding (ω : Ultrafilter ℕ) where
  /-- the embedding -/
  emb : ∀ (ι : Type) [Fintype ι], T.HH ι →ₗᵢ[ℂ] S.KK ω ι
  /-- products of local vectors are mapped to the conditional means of the products -/
  emb_product : ∀ (ι : Type) [Fintype ι] (A : CopyFunctional ι) (v : T.HH ι) (B : ι → LocalFunctional),
    v = HT.tp (fun i => T.vecOf (B i)) → (∀ k σ, A.onLattice S k σ = ∏ i, (B i).F fun l => S.field k ((B i).f l) (σ i)) →
    emb ι v = Ultra.mk ω (A.rowVec S)
  /-- the vector of every functional is in the limit theory -/
  emb_functional : ∀ (ι : Type) [Fintype ι] (A : CopyFunctional ι), ∃ v : T.HH ι, emb ι v = Ultra.mk ω (A.rowVec S)
  emb_vac : ∀ (ι : Type) [Fintype ι], emb ι (T.vacN ι) = Ultra.mk ω (S.oneN ι)
  emb_heat : ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (v : T.HH ι), (∀ i, 0 ≤ t i) → emb ι (T.heatH t v) = S.Kheat ω t (emb ι v)
  emb_fun : ∀ (ι : Type) [Fintype ι] (F : ℝ → ℝ) (v : T.HH ι), Continuous F → HasCompactSupport F → tsupport F ⊆ Set.Ioi 0 →
    emb ι (funOf F (T.stepH ι) v) = funOf F (S.Kheat ω fun _ : ι => 1) (emb ι v)
  emb_move : ∀ (ι : Type) [Fintype ι] (b : ι → Plane) (v : T.HH ι), emb ι (T.moveH b v) = S.Kmove ω b (emb ι v)

end

end IsingCompleteness
