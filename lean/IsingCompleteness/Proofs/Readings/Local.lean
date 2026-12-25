-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Core
public import IsingCompleteness.Proofs.Readings.Scales

/-!
# The bound for patterns in a cube of the lattice
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

theorem mem_cubeAt {z x : Site} {r : ℕ} : x ∈ cubeAt z r ↔ x - z ∈ cube r := by
  unfold cubeAt
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, add_sub_cancel_right]; exact hy, fun h => ⟨x - z, h, sub_add_cancel x z⟩⟩

theorem siteDist_of_adj {x y : Site} (h : Adj x y) : siteDist x y ≤ 1 := by
  simp only [Adj, siteDist, abs_eq_max_neg] at *
  omega

/-- The sites of `Q` in the finite set `Λ`. -/
def inside (Λ Q : Finset Site) : Finset Λ := Finset.univ.filter fun x => x.1 ∈ Q

theorem mem_inside {Λ Q : Finset Site} {x : Λ} : x ∈ inside Λ Q ↔ x.1 ∈ Q := by simp [inside]

theorem pat_congr {V : Type} {A : Finset V} {a σ τ : Row V} (h : AgreeOn A σ τ) : pat A a σ = pat A a τ := by
  unfold pat
  by_cases h1 : AgreeOn A a σ
  · have h2 : AgreeOn A a τ := fun x hx => (h1 x hx).trans (h x hx)
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ AgreeOn A a τ := fun h2 => h1 fun x hx => (h2 x hx).trans (h x hx).symm
    rw [ite_eq_right h1, ite_eq_right h2]

end ReadingsAux
end IsingCompleteness
