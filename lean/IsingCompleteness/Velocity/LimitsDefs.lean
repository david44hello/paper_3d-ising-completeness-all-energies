-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Split

/-!
# Symbols of the asymptotic velocities: the definitions of `Velocity/Limits.lean`
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The symbol `F` of the velocities: positions are divided by the time `t`. -/
noncomputable def Sym.scaled {I J : Idx} (F : Sym I J) (t : ℝ) : Sym I J := fun w z n o u l => F w z n o u fun c => ((l c).1, (l c).2.1, t⁻¹ • (l c).2.2)

/-- The regions of a state at the time `t`: balls of radius `4 t^{1 + δ}` about the origin in every factor. -/
def wide (P : CalcParam) (t : ℝ) (I : Idx) : Reg I := fun _ => {x | dist x.2 0 ≤ 4 * t ^ (1 + P.δ)}

/-- The class `𝒮` of the paper for labelled symbols, at the resolutions `εs`: symbols without growth at every time, zero for large velocities, whose derivatives in the direction `η` of the variables `k = E x` are bounded by the powers of `|η|` that the relevant
partitions see. -/
structure InS (Z : Cut) (P : CalcParam) (εs : Finset ℝ) (K : ℕ → ℝ) {I J : Idx} (F : Sym I J) : Prop where
  sym : ∀ t ≥ 1, IsSym P K t 1 (F.scaled t) ∧ Flat P K t 1 (F.scaled t)
  compact : ∀ w z n o u l, F w z n o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ K 0
  dir : ∀ j ≥ 1, ∀ w z n o u (l : Fin n → Pt) (η : Fin n → Graf.V2), Room P.m P.Y (1 / 6) l →
    ‖iteratedDeriv j (fun s : ℝ => F w z n o u fun c => ((l c).1, (l c).2.1, (l c).2.2 + (s / (l c).1) • η c)) 0‖ ≤
      K j * Real.sqrt (∑ ε ∈ εs, Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) ^ j

end IsingCompleteness
