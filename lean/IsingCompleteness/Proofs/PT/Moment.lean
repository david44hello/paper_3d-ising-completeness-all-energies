-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PT.Gibbs
public import IsingCompleteness.Proofs.LemPins

@[expose] public section

namespace IsingCompleteness.PairTorus
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Filter

/-! ### A box of the lattice in a window -/

section chart

/-- The cube of radius `m`. -/
lemma mem_cube (m : ℕ) (x : Site) : x ∈ cube m ↔ (-(m : ℤ) ≤ x.1 ∧ x.1 ≤ m) ∧ (-(m : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ m) ∧ -(m : ℤ) ≤ x.2.2 ∧ x.2.2 ≤ m := by
  simp only [cube, Finset.mem_product, Finset.mem_Icc]

lemma nbrs_cube {m : ℕ} {x : Site} (hx : x ∈ cube m) : nbrs x ⊆ cube (m + 1) := by
  intro y hy
  rw [mem_cube] at hx ⊢
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only; push_cast; omega)

lemma cube_mono {m m' : ℕ} (h : m ≤ m') : cube m ⊆ cube m' := fun x hx => by
  rw [mem_cube] at hx ⊢; omega

/-- Two weights with the same factors for flips in `I` are proportional on the patterns that agree outside of `I`. -/
lemma prop_of_flips (p₁ p₂ : Spins → ℝ) (h : Spins → Site → ℝ) (hpos : ∀ ζ x, 0 < h ζ x) (I : Finset Site)
    (h1 : ∀ x ∈ I, ∀ ζ, p₁ (flipAt x ζ) = p₁ ζ * h ζ x) (h2 : ∀ x ∈ I, ∀ ζ, p₂ (flipAt x ζ) = p₂ ζ * h ζ x) :
    ∀ J ⊆ I, ∀ ζ ζ' : Spins, (∀ x ∉ J, ζ x = ζ' x) → p₁ ζ' * p₂ ζ = p₁ ζ * p₂ ζ' := by
  classical
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _ ζ ζ' hz
    have : ζ = ζ' := funext fun x => hz x (Finset.notMem_empty x)
    rw [this]
  | insert a J ha ih =>
    intro hJ ζ ζ' hz
    have haI : a ∈ I := hJ (Finset.mem_insert_self _ _)
    have hJ' : J ⊆ I := fun x hx => hJ (Finset.mem_insert_of_mem hx)
    by_cases he : ζ a = ζ' a
    · refine ih hJ' ζ ζ' fun x hx => ?_
      by_cases hxa : x = a
      · rw [hxa, he]
      · exact hz x (by simp [hxa, hx])
    · have := ih hJ' (flipAt a ζ) ζ' fun x hx => by
        by_cases hxa : x = a
        · subst hxa
          simp only [flipAt, Function.update_self]
          revert he; cases ζ x <;> cases ζ' x <;> simp
        · simp only [flipAt, Function.update_of_ne hxa]
          exact hz x (by simp [hxa, hx])
      rw [h1 a haI, h2 a haI] at this
      have hp := (hpos ζ a).ne'
      apply mul_right_cancel₀ hp
      linear_combination this

end chart

/-! ### Comparison of the cylinder with the bulk -/

section compare

/-- The centers of the patches in a cube of radius `ρ R`. -/
lemma cover_cube (R ρ : ℕ) (hR : 0 < R) (U : Finset Site) (hU : U ⊆ cube (ρ * R)) :
    CoveredBy R ((2 * ρ + 1) ^ 3) (U : Set Site) := by
  let ι := Fin (2 * ρ + 1) × Fin (2 * ρ + 1) × Fin (2 * ρ + 1)
  have hc : Fintype.card ι = (2 * ρ + 1) ^ 3 := by simp [ι, Fintype.card_prod]; ring
  let e : Fin ((2 * ρ + 1) ^ 3) ≃ ι := (finCongr hc.symm).trans (Fintype.equivFin ι).symm
  let zc : ι → Site := fun i => (((i.1.1 : ℤ) - ρ) * R, ((i.2.1.1 : ℤ) - ρ) * R, ((i.2.2.1 : ℤ) - ρ) * R)
  refine ⟨fun i => zc (e i), fun x hx => ?_⟩
  have hx' := (mem_cube _ x).1 (hU hx)
  have key : ∀ a : ℤ, -((ρ * R : ℕ) : ℤ) ≤ a → a ≤ (ρ * R : ℕ) → ∃ i : Fin (2 * ρ + 1), |a - ((i.1 : ℤ) - ρ) * R| ≤ R := by
    intro a h1 h2
    have hR' : (0 : ℤ) < R := by exact_mod_cast hR
    push_cast at h1 h2
    have g1 : -(ρ : ℤ) ≤ a / R := by rw [Int.le_ediv_iff_mul_le hR']; linarith
    have g2 : a / R ≤ ρ := by
      have : a / R ≤ (ρ * R : ℤ) / R := Int.ediv_le_ediv hR' h2
      rwa [Int.mul_ediv_cancel _ hR'.ne'] at this
    refine ⟨⟨(a / R + ρ).toNat, by omega⟩, ?_⟩
    have g3 : (((a / R + ρ).toNat : ℕ) : ℤ) - ρ = a / R := by omega
    simp only [g3]
    have g4 := Int.emod_add_mul_ediv a R
    have g5 := Int.emod_nonneg a hR'.ne'
    have g6 := Int.emod_lt_of_pos a hR'
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨i₁, h1⟩ := key x.1 hx'.1.1 hx'.1.2
  obtain ⟨i₂, h2⟩ := key x.2.1 hx'.2.1.1 hx'.2.1.2
  obtain ⟨i₃, h3⟩ := key x.2.2 hx'.2.2.1 hx'.2.2.2
  refine ⟨e.symm (i₁, i₂, i₃), ?_⟩
  simp only [Equiv.apply_symm_apply, zc, siteDist]
  exact max_le h1 (max_le h2 h3)

end compare

end IsingCompleteness.PairTorus
