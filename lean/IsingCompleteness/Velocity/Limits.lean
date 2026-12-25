-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsLarge

/-!
# Propagation estimates and the limits of the asymptotic velocities (Sections 5.8 and 5.9 of the paper)

The definitions `Sym.scaled`, `wide` and `InS` stand in `Velocity/LimitsDefs.lean`, the proofs in the files `Velocity/Limits*.lean`. The condition `noise` of `CutFits` is used in `velocity_limit`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The vector of a family with one component. -/
def ScalingLimit.comp1 (T : ScalingLimit S) {ι : Type} [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) : T.HH ι := u ()

/-- **Theorem 5.18 for labelled symbols.** For finitely many factors `ι`, `κ` and a symbol of the class `𝒮` the limit exists on all vectors that are orthogonal to the vacuum in every factor and have energies at most `P.Y / 8`. -/
theorem velocity_limit (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) (K : ℕ → ℝ) (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (F : Sym (Idx.single ι) (Idx.single κ)) (hF : InS Z P εs K F) (u : T.Fam (Idx.single ι)) (hu : T.Occupied (T.comp1 u)) (hE : EnergiesIn (T.stepH ι) (Set.Iic (P.Y / 8)) (T.comp1 u)) :
    ∃ v : T.Fam (Idx.single κ), Tendsto (fun t : ℝ => T.evolF (Idx.single κ) (-t) (𝒞.op t (wide P t _) (F.scaled t) (T.evolF (Idx.single ι) t u))) atTop (nhds v) :=
  Vel.velocity_limit_of_noise 𝒞 hIn hω hm h h.noise εs hεs K ι κ F hF u hu hE

/-- **No large velocities** (Lemma 5.16, second part): a function that is one for all configurations with velocities at most `ℓ₁` has the limit one. `ℓ₁` depends on `P` and `Z` only. -/
theorem velocity_bound (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) : ∃ ℓ₁ : ℝ, ∀ (K : ℕ → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : ∀ n, (Fin n → Pt) → ℂ) (u : T.Fam (Idx.single ι)), InS Z P εs K (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) → (∀ n l, (∀ c, ‖(l c).2.2‖ ≤ ℓ₁) → f n l = 1) → T.Occupied (T.comp1 u) →
      EnergiesIn (T.stepH ι) (Set.Iic (P.Y / 8)) (T.comp1 u) →
      Tendsto (fun t : ℝ => ‖𝒞.op t (wide P t _) ((Sym.diag (I := Idx.single ι) fun _ n _ l => f n l).scaled t) (T.evolF (Idx.single ι) t u) - T.evolF (Idx.single ι) t u‖) atTop (nhds 0) := by
  obtain ⟨ℓ₁, h1⟩ := Vel.velocity_bound_proof 𝒞 hIn hω Z εs
  exact ⟨ℓ₁, fun K ι _ _ f u hF hf hu hE => h1 K ι f u hF hf hu hE⟩

/-- **States at late times** (Lemma 5.10): the vectors that are localized states at all late times are dense. -/
theorem late_states (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (ι : Type) [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) (hu : T.Occupied (T.comp1 u)) (y : ℝ) (hy : y ≤ P.Y / 8) (hE : EnergiesIn (T.stepH ι) (Set.Iic y) (T.comp1 u)) (ε : ℝ)
    (hε : 0 < ε) : ∃ (u' : T.Fam (Idx.single ι)) (c' t₀ : ℝ), 0 < c' ∧ ‖u - u'‖ ≤ ε ∧ ‖u'‖ ≤ ‖u‖ ∧ ∀ t ≥ t₀, ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∃ u'' : T.Fam (Idx.single ι), IsState Em c' t (2 * y) (‖u‖ + 1) (fun _ => {x | dist x.2 0 ≤ 2 * t ^ (1 + P.δ)}) u'' ∧
      ‖T.evolF (Idx.single ι) s u' - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5))) :=
  Vel.late_states_proof Em hIn hω P ι u hu y hE ε hε

end

end IsingCompleteness
