-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsLoc
public import IsingCompleteness.Limit.BoostsAdd

/-!
# Section 4: the limit theory and the boosts of a cluster
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- The limit theory is contained in the ultraproduct. -/
theorem exists_embedding (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : Nonempty (T.Embedding ω) := exists_embedding_proof T hIn hω

variable {T} (Em : T.Embedding ω)

/-- The boosts in the direction `j` with the speeds `α i` about the points `z i`, as a unitary group. -/
theorem exists_boostGroup {ι : Type} [Fintype ι] (j : Fin 2) (z : ι → Plane) (α : ι → ℝ) :
    ∃ V : UGroup (T.HH ι), ∀ τ, V.op τ = T.boostH j z fun i => τ * α i := exists_boostGroup_proof j z α

/-- **Lemma 4.1, localized states are states of the limit theory.** `s` is the time, one number for all copies. -/
theorem lim_compact (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B)) :
    ∃ Q : S.KK ω ι →L[ℂ] T.HH ι, IsCompactOperator Q ∧ (∀ f, Em.emb ι (Q f) = S.Kheat ω (fun _ => s) (S.KE ω B f)) ∧
      ∀ f, ∃ A : ℕ → CopyFunctional ι, (∀ n, (A n).Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2)) ∧ (A n).MomentLE S (‖f‖ ^ 2)) ∧
        Tendsto (fun n => ‖Ultra.mk ω ((A n).rowVec S) - Em.emb ι (Q f)‖) atTop (nhds 0) :=
  lim_compact_proof Em hIn hω s hs B hB

/-- **Proposition 4.2, boosts of localized vectors**, with real angles: the vector `Q f = e^{-sH} E_B f` is in the domain of `exp(∑ α_i (K_i - z_i H_i))`, the image has at most the norm of `f`, and it stays localized. -/
theorem lim_centre (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r α : ι → ℝ) (s : ℝ) (j : Fin 2) (V : UGroup (T.HH ι)) (f : S.KK ω ι) (u : T.HH ι),
      0 < s → (∀ i, 1 ≤ r i ∧ s ≤ r i ∧ |α i| ≤ c * s / r i) → (∀ τ, V.op τ = T.boostH j z fun i => τ * α i) →
      Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω (balls z r) f) →
      ∃ v, V.ExpAt 1 u v ∧ ‖v‖ ≤ ‖f‖ ∧
        ∀ (p : ℕ) (A : Set (ι × Plane)) (ς : ℝ), Covered p A → A ⊆ balls z r → s ≤ 1 → 2 ≤ ς → S.KE ω A f = f →
          ‖Em.emb ι v - S.KE ω (nbhd ς A) (Em.emb ι v)‖ ≤ C * p * Real.exp (-(ν * ς / 2)) * ‖f‖ := lim_centre_proof Em hIn hω ν hν hνm

/-- **Proposition 4.3, boosts act on clusters separately**, for the real boosts that the later sections use, with one rapidity `η i` for every copy. `β` puts the pieces of the region `B` into the copies `κ`. -/
theorem lim_additive (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ c c' C d₁ : ℝ, 0 < c ∧ 0 < c' ∧ 0 < C ∧
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (z : κ → Plane) (η : κ → ℝ) (r D s : ℝ) (p : ℕ) (j : Fin 2) (B : Set (ι × Plane)) (f : S.KK ω ι) (u : T.HH ι) (u' : T.HH κ),
      0 < s → s ≤ 1 → 1 ≤ r → d₁ ≤ D → (∀ i, |η i| ≤ c * s / r) → Covered p B → SeparatedBy β D B → B ⊆ liftReg β (balls z fun _ => r) → C * p * Real.exp (-(ν * D / 4)) ≤ 1 / 2 → S.KE ω B f = f →
      Em.emb ι u = S.Kheat ω (fun _ => s) f → Em.emb κ u' = S.Kheat ω (fun _ => s) (S.Kread ω β B f) →
        ‖Em.emb κ (T.boostH j z η u') - S.Kread ω β (nbhd (D / 3) B) (Em.emb ι (T.boostH j (fun i => z (β i)) (fun i => η (β i)) u))‖ ≤
          (C * p * Real.exp (-(ν * D / 4))) ^ c' * ‖f‖ := lim_additive_proof Em hIn hω ν hν hνm

/-- **Proposition 4.4, localization at all times.** -/
theorem lim_loc (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (s ρ r t : ℝ) (f : S.KK ω ι) (u : T.HH ι), 0 < s → 1 ≤ ρ →
      ρ + C * Real.log ((1 + ρ) * (Fintype.card ι + 1)) + C ≤ r → Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω (balls z fun _ => ρ) f) →
        ‖Em.emb ι (T.evol t u) - S.KE ω (balls z fun _ => r) (Em.emb ι (T.evol t u))‖ ≤ Real.exp (-(c * s * (r - ρ) / (s + |t|))) * ‖f‖ := lim_loc_proof Em hIn hω

end

end IsingCompleteness
