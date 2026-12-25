-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialMapEnd
public import IsingCompleteness.Calculus.SpecialPointFin
public import IsingCompleteness.Calculus.SpecialBoost

/-!
# Three special properties of the operators

The fields `relabel`, `one_point` and `boost_comm` of the calculus, for the operators `opGrid`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Product maps.** If the symbol only renames the factors by `β` near the state, the operator is the product map of the pieces. -/
theorem opGrid_relabel (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (β : ι → κ) (Ψ : Sym (Idx.single ι) (Idx.single κ)) (A : ℝ) (B : Set (ι × Plane))
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L A Ψ → IsCell (I := Idx.single ι) L (fun _ => B) → Y' ≤ P.Y → IsState Em c L Y' q (I := Idx.single ι) (fun _ => B) v → SeparatedBy β ((P.ε₂ + 3 * 𝒟.reach) * L) B →
    Fintype.card ι * P.m ≤ 2 * P.Y → Function.Surjective β → (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → Ψ () () n o t l = if t = β ∘ o ∧ Function.Surjective o then 1 else 0) →
      ‖Em.emb κ (opGrid Em 𝒟 L (fun _ => B) Ψ v ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (v ()))‖ ≤ C * (A + 1) * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h⟩ := Spc.opGrid_relabel_proof Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K c hc N => ?_⟩
  obtain ⟨C, L₀, h1⟩ := h 𝒟 h𝒟 K c hc N
  refine ⟨C, L₀, fun L hL ι κ _ _ _ _ β Ψ A B v Y' q hΨ hB hY' hv hsep hcard hβ hrel => ?_⟩
  exact h1 L hL ι κ β Ψ A B v Y' q hΨ hB hY' hv hsep hcard hβ (fun n o t l a1 a2 a3 => (hrel n o t l a1 a2).trans (if_pos a3)) fun n o t l a1 a2 a3 => (hrel n o t l a1 a2).trans (if_neg a3)

/-- **One cluster in every factor.** -/
theorem opGrid_one_point (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : 𝓢(ι → Vec3 × (ℝ × ℝ), ℂ)) (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (f : ∀ n : ℕ, (Fin n → ι) → (Fin n → Pt) → ℂ) (z : ι → Plane)
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L 1 (Sym.diag (I := Idx.single ι) fun _ => f) → (∀ i, dist (z i) 0 ≤ L ^ (1 + P.δ)) → Y' ≤ P.Y →
    IsState Em c L Y' q (I := Idx.single ι) (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) v →
    (∀ (o : Fin (Fintype.card ι) ≃ ι) l, Room P.m P.Y (1 / 6) l → f _ o l = ∫ a, h a * Complex.exp (Complex.I * ((∑ i, ((l (o.symm i)).1 * (a i).1.2.2 - (l (o.symm i)).2.1 0 * (a i).1.1 - (l (o.symm i)).2.1 1 * (a i).1.2.1 +
      (l (o.symm i)).1 * ((l (o.symm i)).2.2 0 * (a i).2.1 + (l (o.symm i)).2.2 1 * (a i).2.2) / L) : ℝ) : ℂ))) →
      (let u : T.HH ι := opGrid Em 𝒟 L (fun _ => balls z fun _ => L ^ (1 / 2 : ℝ)) (Sym.diag (I := Idx.single ι) fun _ => f) v ()
        let x : T.HH ι := v ()
        ‖u - ∫ a, h a • T.smallMotion L a x‖) ≤ C * q * L ^ (-(1 / 2) : ℝ) := Spc.opGrid_one_point_proof Em hIn hω hm

/-- **Commutators with small boosts.** `ξ` is one near the support of the gradient of `Ψ`. -/
theorem opGrid_boost_comm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (K : ℕ → ℝ), ∀ c > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (Ψ : Sym I I) (ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ) (j : Fin 2), IsSym P K L 1 Ψ → Flat P K L 1 Ψ → IsSym P K L 1 (Sym.diag ξ) → Flat P K L 1 (Sym.diag ξ) → |τ| ≤ 1 →
    (∀ w, B w ⊆ {x | dist x.2 0 ≤ 2 * L ^ (1 + P.δ)}) → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * L) →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in nhds l, ξ w n o l' = 1) →
      ‖opGrid Em 𝒟 L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) Ψ (T.boostStep I j L τ v) - T.boostStep I j L τ (opGrid Em 𝒟 L B Ψ v)‖ ≤ C / L * ‖opGrid Em 𝒟 L B (Sym.diag ξ) v‖ + C * q * L ^ (-(3 / 2) : ℝ) := opGrid_boost_comm_proof Em hIn hω hm

end

end IsingCompleteness
