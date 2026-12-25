-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Op
public import IsingCompleteness.Calculus.Quant

/-!
# Quantized functions on states that sit in small cells: the definitions

The theorems are in `Calculus/Block.lean`, their proofs in the files `Calculus/Block*.lean`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- A family of vectors of `n` clusters. -/
def Idx.pts (W : Type) (n : ℕ) : Idx := ⟨W, fun _ => Fin n⟩

/-- A matrix of functions of the generators of `n` clusters with the base points `z w` and `z' w'`: smooth, supported at energies and momenta of the domain of the symbols and at bounded `k`, with bounds for the sums over rows and columns. -/
structure IsBlk (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) {W W' : Type} {n : ℕ} (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) : Prop where
  scale_pos : 0 < L
  amp : 0 ≤ A
  base : ∀ w w', F w w' ≠ 0 → z w = z' w'
  smooth : ∀ w w', ContDiff ℝ (⊤ : ℕ∞) (F w w')
  supp : ∀ w w' l, F w w' l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ K 0
  row : ∀ N w l, ∀ s : Finset W', ∑ w' ∈ s, ‖iteratedFDeriv ℝ N (F w w') l‖ ≤ K N * A * L ^ (P.δ * N)
  col : ∀ N w' l, ∀ s : Finset W, ∑ w ∈ s, ‖iteratedFDeriv ℝ N (F w w') l‖ ≤ K N * A * L ^ (P.δ * N)

/-- The product of matrices of functions. -/
noncomputable def blkMul {W W' W'' : Type} {n : ℕ} (G : W' → W'' → (Fin n → Pt) → ℂ) (F : W → W' → (Fin n → Pt) → ℂ) : W → W'' → (Fin n → Pt) → ℂ :=
  fun w w'' l => ∑' w', G w' w'' l * F w w' l

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The operator of a matrix of functions. -/
noncomputable def blkOp (T : ScalingLimit S) {W W' : Type} {n : ℕ} (z : W → Fin n → Plane) (L : ℝ) (F : W → W' → (Fin n → Pt) → ℂ) : T.Fam (Idx.pts W n) →L[ℂ] T.Fam (Idx.pts W' n) :=
  matOp T (I := Idx.pts W n) (J := Idx.pts W' n) fun w w' => T.quant (z w) L (F w w')

/-- The balls of radius `s` about the base points. -/
def ptReg {W : Type} {n : ℕ} (z : W → Fin n → Plane) (s : ℝ) : Reg (Idx.pts W n) := fun w => {x | dist x.2 (z w x.1) ≤ s}

end

end IsingCompleteness
