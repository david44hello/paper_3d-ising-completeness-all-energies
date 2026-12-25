-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import IsingCompleteness.Defs.Lattice

/-!
# The Perron vector and the eigenbasis of the periodic row
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators

/-! ### Basic spin, flip, and transfer-matrix properties -/

private lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

private lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

private lemma spin_mul_eq_one_or_neg_one (a b : Bool) :
    spin a * spin b = 1 ∨ spin a * spin b = -1 := by
  cases a <;> cases b <;> simp [spin]

private lemma spin_mul_eq_neg_one_of_ne {a b : Bool} (h : a ≠ b) : spin a * spin b = -1 := by
  cases a <;> cases b <;> simp [spin] at h ⊢

private lemma flipRow_flipRow {V : Type*} (σ : Row V) : flipRow (flipRow σ) = σ := by
  funext x; simp [flipRow]

private def flipEquiv (V : Type*) : Row V ≃ Row V :=
  ⟨flipRow, flipRow, flipRow_flipRow, flipRow_flipRow⟩

private lemma sum_flipRow {V : Type*} [Fintype V] [DecidableEq V] (f : Row V → ℝ) :
    ∑ σ, f (flipRow σ) = ∑ σ, f σ :=
  Equiv.sum_comp (flipEquiv V) f

private lemma rowEnergy_flip (n : ℕ) (β : ℝ) (σ : Row (Square n)) :
    rowEnergy n β (flipRow σ) = rowEnergy n β σ := by
  unfold rowEnergy
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [flipRow, spin_not]

private lemma transfer_pos (n : ℕ) (β : ℝ) (σ τ : Row (Square n)) : 0 < transfer n β σ τ := by
  simp [transfer, Real.exp_pos]

private lemma transfer_symm (n : ℕ) (β : ℝ) (σ τ : Row (Square n)) :
    transfer n β σ τ = transfer n β τ σ := by
  simp only [transfer, Matrix.of_apply]
  congr 1
  have hsum : ∑ x : Square n, spin (σ x) * spin (τ x) =
      ∑ x : Square n, spin (τ x) * spin (σ x) :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hsum]
  ring

private lemma transfer_isHermitian (n : ℕ) (β : ℝ) : (transfer n β).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext σ τ
  simp [Matrix.conjTranspose_apply, transfer_symm]

private lemma transfer_flip (n : ℕ) (β : ℝ) (σ τ : Row (Square n)) :
    transfer n β (flipRow σ) (flipRow τ) = transfer n β σ τ := by
  simp only [transfer, Matrix.of_apply, rowEnergy_flip]
  congr 1
  have hsum : ∑ x : Square n, spin (flipRow σ x) * spin (flipRow τ x) =
      ∑ x : Square n, spin (σ x) * spin (τ x) :=
    Finset.sum_congr rfl fun x _ => by simp [flipRow, spin_not]
  rw [hsum]

private lemma transfer_mulVec_symm (n : ℕ) (β : ℝ) (u v : Row (Square n) → ℝ) :
    ∑ σ, u σ * (transfer n β).mulVec v σ = ∑ σ, (transfer n β).mulVec u σ * v σ := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [transfer_symm n β τ σ]
  ring

private lemma transfer_mulVec_flip (n : ℕ) (β : ℝ) (v : Row (Square n) → ℝ)
    (σ : Row (Square n)) :
    (transfer n β).mulVec (fun τ => v (flipRow τ)) σ = (transfer n β).mulVec v (flipRow σ) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← sum_flipRow (fun τ => transfer n β (flipRow σ) τ * v τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [transfer_flip]

/-! ### Orthonormal eigenbasis expansion utilities -/

private lemma symmetric_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ (μ : ι → ℝ) (φ : ι → ι → ℝ),
      (∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) ∧
      (∀ i, A.mulVec (φ i) = μ i • φ i) := by
  refine ⟨hA.eigenvalues, fun i σ => hA.eigenvectorBasis i σ, ?_, ?_⟩
  · intro i j
    have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
  · intro i
    simpa using hA.mulVec_eigenvectorBasis i

private lemma orthonormal_completeness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ι → ℝ) (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) :
    ∀ σ τ, ∑ i, φ i σ * φ i τ = if σ = τ then 1 else 0 := by
  let A : ι → ι → ℝ := fun σ τ => ∑ i, φ i σ * φ i τ
  let I : ι → ι → ℝ := fun σ τ => if σ = τ then 1 else 0
  have hAA : ∑ σ, ∑ τ, A σ τ ^ 2 = ∑ _i : ι, (1 : ℝ) := by
    calc ∑ σ, ∑ τ, A σ τ ^ 2
        = ∑ σ, ∑ τ, (∑ i, φ i σ * φ i τ) * (∑ j, φ j σ * φ j τ) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => sq _
      _ = ∑ σ, ∑ τ, ∑ i, ∑ j, (φ i σ * φ j σ) * (φ i τ * φ j τ) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ σ, ∑ τ, (φ i σ * φ j σ) * (φ i τ * φ j τ) := by
            trans ∑ σ, ∑ i, ∑ τ, ∑ j, (φ i σ * φ j σ) * (φ i τ * φ j τ)
            · exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
            trans ∑ i, ∑ σ, ∑ τ, ∑ j, (φ i σ * φ j σ) * (φ i τ * φ j τ)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun i _ => ?_
            trans ∑ σ, ∑ j, ∑ τ, (φ i σ * φ j σ) * (φ i τ * φ j τ)
            · exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ i, ∑ j, (∑ σ, φ i σ * φ j σ) * (∑ τ, φ i τ * φ j τ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [horth i j]
            split_ifs <;> norm_num
      _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by simp
  have hAI : ∑ σ, ∑ τ, A σ τ * I σ τ = ∑ _i : ι, (1 : ℝ) := by
    calc ∑ σ, ∑ τ, A σ τ * I σ τ
        = ∑ σ, A σ σ := Finset.sum_congr rfl fun σ _ => by simp [I, mul_ite]
      _ = ∑ σ, ∑ i, φ i σ * φ i σ := rfl
      _ = ∑ i, ∑ σ, φ i σ * φ i σ := Finset.sum_comm
      _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [horth i i, if_pos rfl]
  have hII : ∑ σ, ∑ τ, I σ τ ^ 2 = ∑ _i : ι, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : ∀ τ, I σ τ ^ 2 = if σ = τ then (1 : ℝ) else 0 := fun τ => by
      dsimp only [I]
      split_ifs <;> norm_num
    simp [h1]
  have hdiff : ∑ σ, ∑ τ, (A σ τ - I σ τ) ^ 2 = 0 := by
    have hsub : ∀ σ, ∑ τ, (A σ τ - I σ τ) ^ 2 =
        (∑ τ, A σ τ ^ 2) - 2 * (∑ τ, A σ τ * I σ τ) + (∑ τ, I σ τ ^ 2) := fun σ => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have hexp : ∑ σ, ∑ τ, (A σ τ - I σ τ) ^ 2 =
        (∑ σ, ∑ τ, A σ τ ^ 2) - 2 * (∑ σ, ∑ τ, A σ τ * I σ τ) +
          (∑ σ, ∑ τ, I σ τ ^ 2) := by
      simp_rw [hsub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hAA, hAI, hII]
    ring
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
    Finset.sum_nonneg fun τ _ => sq_nonneg (A σ τ - I σ τ)).mp hdiff
  intro σ τ
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
    sq_nonneg (A σ τ - I σ τ)).mp (houter σ (Finset.mem_univ σ))
  have h0 : A σ τ - I σ τ = 0 := sq_eq_zero_iff.mp (hinner τ (Finset.mem_univ τ))
  exact sub_eq_zero.mp h0

private lemma orthonormal_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ι → ℝ) (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0)
    (w : ι → ℝ) (σ : ι) :
    w σ = ∑ i, (∑ τ, φ i τ * w τ) * φ i σ := by
  have hcomp := orthonormal_completeness φ horth
  calc w σ
      = ∑ τ, w τ * (if τ = σ then 1 else 0) := by simp [mul_ite]
    _ = ∑ τ, w τ * (∑ i, φ i τ * φ i σ) :=
          Finset.sum_congr rfl fun τ _ => by rw [hcomp τ σ]
    _ = ∑ τ, ∑ i, w τ * (φ i τ * φ i σ) :=
          Finset.sum_congr rfl fun τ _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ τ, w τ * (φ i τ * φ i σ) := Finset.sum_comm
    _ = ∑ i, (∑ τ, φ i τ * w τ) * φ i σ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => by ring

private lemma orthonormal_parseval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ι → ℝ) (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0)
    (w : ι → ℝ) :
    ∑ i, (∑ τ, φ i τ * w τ) ^ 2 = ∑ σ, w σ ^ 2 := by
  calc ∑ i, (∑ τ, φ i τ * w τ) ^ 2
      = ∑ i, (∑ τ, φ i τ * w τ) * (∑ σ, φ i σ * w σ) :=
          Finset.sum_congr rfl fun i _ => sq _
    _ = ∑ i, ∑ σ, (∑ τ, φ i τ * w τ) * (φ i σ * w σ) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ σ, ∑ i, (∑ τ, φ i τ * w τ) * (φ i σ * w σ) := Finset.sum_comm
    _ = ∑ σ, (∑ i, (∑ τ, φ i τ * w τ) * φ i σ) * w σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ σ, w σ * w σ :=
          Finset.sum_congr rfl fun σ _ => by rw [← orthonormal_expand φ horth w σ]
    _ = ∑ σ, w σ ^ 2 :=
          Finset.sum_congr rfl fun σ _ => (sq _).symm

private lemma eigenbasis_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (μ : ι → ℝ) (φ : ι → ι → ℝ)
    (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0)
    (heig : ∀ i, A.mulVec (φ i) = μ i • φ i) (w : ι → ℝ) (σ : ι) :
    A.mulVec w σ = ∑ i, (μ i * (∑ τ, φ i τ * w τ)) * φ i σ := by
  calc A.mulVec w σ
      = ∑ τ, A σ τ * w τ := rfl
    _ = ∑ τ, A σ τ * (∑ i, (∑ ρ, φ i ρ * w ρ) * φ i τ) :=
          Finset.sum_congr rfl fun τ _ => by rw [← orthonormal_expand φ horth w τ]
    _ = ∑ τ, ∑ i, A σ τ * ((∑ ρ, φ i ρ * w ρ) * φ i τ) :=
          Finset.sum_congr rfl fun τ _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ τ, A σ τ * ((∑ ρ, φ i ρ * w ρ) * φ i τ) := Finset.sum_comm
    _ = ∑ i, (∑ ρ, φ i ρ * w ρ) * (∑ τ, A σ τ * φ i τ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ i, (∑ ρ, φ i ρ * w ρ) * (A.mulVec (φ i) σ) := rfl
    _ = ∑ i, (∑ ρ, φ i ρ * w ρ) * (μ i * φ i σ) :=
          Finset.sum_congr rfl fun i _ => by rw [heig i]; rfl
    _ = ∑ i, (μ i * (∑ ρ, φ i ρ * w ρ)) * φ i σ :=
          Finset.sum_congr rfl fun i _ => by ring

private lemma eigenbasis_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (μ : ι → ℝ) (φ : ι → ι → ℝ)
    (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0)
    (heig : ∀ i, A.mulVec (φ i) = μ i • φ i) (w : ι → ℝ) :
    ∑ σ, w σ * A.mulVec w σ = ∑ i, μ i * (∑ τ, φ i τ * w τ) ^ 2 := by
  calc ∑ σ, w σ * A.mulVec w σ
      = ∑ σ, w σ * ∑ i, (μ i * (∑ τ, φ i τ * w τ)) * φ i σ :=
          Finset.sum_congr rfl fun σ _ => by rw [eigenbasis_mulVec A μ φ horth heig w σ]
    _ = ∑ σ, ∑ i, w σ * ((μ i * (∑ τ, φ i τ * w τ)) * φ i σ) :=
          Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ σ, w σ * ((μ i * (∑ τ, φ i τ * w τ)) * φ i σ) := Finset.sum_comm
    _ = ∑ i, (μ i * (∑ τ, φ i τ * w τ)) * (∑ σ, φ i σ * w σ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          set c := μ i * ∑ τ, φ i τ * w τ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ i, μ i * (∑ τ, φ i τ * w τ) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring

/-! ### Perron uniqueness and existence -/

private lemma perron_unique_aux {n : ℕ} {β : ℝ} {a b : ℝ} {v w : Row (Square n) → ℝ}
    (hv_pos : ∀ σ, 0 < v σ) (hw_pos : ∀ σ, 0 < w σ)
    (hv_unit : ∑ σ, v σ ^ 2 = 1) (hw_unit : ∑ σ, w σ ^ 2 = 1)
    (hv_eig : (transfer n β).mulVec v = a • v)
    (hw_eig : (transfer n β).mulVec w = b • w) :
    a = b ∧ v = w := by
  have hvw : 0 < ∑ σ, v σ * w σ :=
    Finset.sum_pos (fun σ _ => mul_pos (hv_pos σ) (hw_pos σ)) Finset.univ_nonempty
  have hab_mul : a * ∑ σ, v σ * w σ = b * ∑ σ, v σ * w σ := by
    calc a * ∑ σ, v σ * w σ
        = ∑ σ, (a * v σ) * w σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ σ, (transfer n β).mulVec v σ * w σ :=
            Finset.sum_congr rfl fun σ _ => by rw [hv_eig]; rfl
      _ = ∑ σ, v σ * (transfer n β).mulVec w σ := (transfer_mulVec_symm n β v w).symm
      _ = ∑ σ, v σ * (b * w σ) :=
            Finset.sum_congr rfl fun σ _ => by rw [hw_eig]; rfl
      _ = b * ∑ σ, v σ * w σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hab : a = b := mul_right_cancel₀ (ne_of_gt hvw) hab_mul
  obtain ⟨σ₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun σ => v σ / w σ) Finset.univ_nonempty
  set s := v σ₀ / w σ₀
  have hs_pos : 0 < s := div_pos (hv_pos σ₀) (hw_pos σ₀)
  have hu_nonneg : ∀ σ, 0 ≤ v σ - s * w σ := by
    intro σ
    have hle : s ≤ v σ / w σ := hmin σ (Finset.mem_univ σ)
    have hmul : s * w σ ≤ (v σ / w σ) * w σ :=
      mul_le_mul_of_nonneg_right hle (le_of_lt (hw_pos σ))
    rw [div_mul_cancel₀ (v σ) (ne_of_gt (hw_pos σ))] at hmul
    linarith
  have hsum_zero : ∑ τ, transfer n β σ₀ τ * (v τ - s * w τ) = 0 := by
    have h1 : ∑ τ, transfer n β σ₀ τ * (v τ - s * w τ) =
        (transfer n β).mulVec v σ₀ - s * (transfer n β).mulVec w σ₀ := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hv_eig, hw_eig, ← hab]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs_eq : s * w σ₀ = v σ₀ := div_mul_cancel₀ (v σ₀) (ne_of_gt (hw_pos σ₀))
    rw [← hs_eq]
    ring
  have hterm_zero : ∀ τ ∈ (Finset.univ : Finset (Row (Square n))),
      transfer n β σ₀ τ * (v τ - s * w τ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (le_of_lt (transfer_pos n β σ₀ τ)) (hu_nonneg τ)).mp hsum_zero
  have hvw_eq : ∀ τ, v τ = s * w τ := by
    intro τ
    have h0 := hterm_zero τ (Finset.mem_univ τ)
    have hsub : v τ - s * w τ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt (transfer_pos n β σ₀ τ))
    linarith
  have hs_sq : s ^ 2 = 1 := by
    have h : ∑ σ, v σ ^ 2 = s ^ 2 * ∑ σ, w σ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [hvw_eq σ]; ring
    rw [hv_unit, hw_unit] at h
    linarith
  have hs_one : s = 1 := by nlinarith
  exact ⟨hab, funext fun σ => by rw [hvw_eq σ, hs_one, one_mul]⟩

/-- The transfer matrix has a positive unit eigenvector that is invariant under the spin flip. -/
theorem exists_perron (n : ℕ) (β : ℝ) : Nonempty (Perron n β) := by
  obtain ⟨μ, φ, horth, heig⟩ := symmetric_eigenbasis (transfer n β) (transfer_isHermitian n β)
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  set lam := μ i₀
  let w : Row (Square n) → ℝ := fun σ => |φ i₀ σ|
  have hw_nonneg : ∀ σ, 0 ≤ w σ := fun σ => abs_nonneg _
  have hw_unit : ∑ σ, w σ ^ 2 = 1 := by
    have h := horth i₀ i₀
    rw [if_pos rfl] at h
    calc ∑ σ, w σ ^ 2
        = ∑ σ, φ i₀ σ * φ i₀ σ :=
            Finset.sum_congr rfl fun σ _ => by simp [w, sq_abs, sq]
      _ = 1 := h
  have hphi_quad : ∑ σ, φ i₀ σ * (transfer n β).mulVec (φ i₀) σ = lam := by
    have h := horth i₀ i₀
    rw [if_pos rfl] at h
    calc ∑ σ, φ i₀ σ * (transfer n β).mulVec (φ i₀) σ
        = ∑ σ, φ i₀ σ * (lam * φ i₀ σ) :=
            Finset.sum_congr rfl fun σ _ => by rw [heig i₀]; rfl
      _ = lam * ∑ σ, φ i₀ σ * φ i₀ σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = lam := by rw [h, mul_one]
  have hle_quad : lam ≤ ∑ σ, w σ * (transfer n β).mulVec w σ := by
    rw [← hphi_quad]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
    have hT := le_of_lt (transfer_pos n β σ τ)
    calc φ i₀ σ * (transfer n β σ τ * φ i₀ τ)
        = transfer n β σ τ * (φ i₀ σ * φ i₀ τ) := by ring
      _ ≤ transfer n β σ τ * |φ i₀ σ * φ i₀ τ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hT
      _ = w σ * (transfer n β σ τ * w τ) := by rw [abs_mul]; dsimp [w]; ring
  have hsum_diff : ∑ i, (lam - μ i) * (∑ τ, φ i τ * w τ) ^ 2 ≤ 0 := by
    have h1 : ∑ i, (lam - μ i) * (∑ τ, φ i τ * w τ) ^ 2 =
        lam * (∑ i, (∑ τ, φ i τ * w τ) ^ 2) - ∑ i, μ i * (∑ τ, φ i τ * w τ) ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, orthonormal_parseval φ horth w, hw_unit, mul_one,
        ← eigenbasis_quadForm (transfer n β) μ φ horth heig w]
    linarith
  have hsum_nonneg : 0 ≤ ∑ i, (lam - μ i) * (∑ τ, φ i τ * w τ) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hmax i (Finset.mem_univ i))) (sq_nonneg _)
  have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Row (Square n))),
      (lam - μ i) * (∑ τ, φ i τ * w τ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hmax i (Finset.mem_univ i))) (sq_nonneg _)).mp
      (le_antisymm hsum_diff hsum_nonneg)
  have hw_eig : (transfer n β).mulVec w = lam • w := by
    funext σ
    rw [eigenbasis_mulVec (transfer n β) μ φ horth heig w σ]
    change ∑ i, (μ i * ∑ τ, φ i τ * w τ) * φ i σ = lam * w σ
    rw [orthonormal_expand φ horth w σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := hterm_zero i (Finset.mem_univ i)
    have hcoeff : μ i * ∑ τ, φ i τ * w τ = lam * ∑ τ, φ i τ * w τ := by
      rcases mul_eq_zero.mp h0 with h | h
      · have hμ : μ i = lam := by linarith
        rw [hμ]
      · have hc : ∑ τ, φ i τ * w τ = 0 := sq_eq_zero_iff.mp h
        rw [hc, mul_zero, mul_zero]
    rw [hcoeff]; ring
  have hex_pos : ∃ τ₀, 0 < w τ₀ := by
    by_contra hall
    push_neg at hall
    have hw0 : ∀ σ, w σ = 0 := fun σ => le_antisymm (hall σ) (hw_nonneg σ)
    have h0 : ∑ σ, w σ ^ 2 = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hw0 σ]; norm_num
    linarith
  rcases hex_pos with ⟨τ₀, hτ₀⟩
  have hTw_pos : ∀ σ, 0 < (transfer n β).mulVec w σ := fun σ => by
    have hle := Finset.single_le_sum (f := fun τ => transfer n β σ τ * w τ)
      (fun τ _ => mul_nonneg (le_of_lt (transfer_pos n β σ τ)) (hw_nonneg τ))
      (Finset.mem_univ τ₀)
    exact lt_of_lt_of_le (mul_pos (transfer_pos n β σ τ₀) hτ₀) hle
  have hlam_pos : 0 < lam := by
    have h := hTw_pos τ₀
    rw [hw_eig] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    nlinarith
  have hw_pos : ∀ σ, 0 < w σ := fun σ => by
    have h := hTw_pos σ
    rw [hw_eig] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    nlinarith
  have hw_flip : ∀ σ, w (flipRow σ) = w σ := by
    let wf : Row (Square n) → ℝ := fun σ => w (flipRow σ)
    have hwf_pos : ∀ σ, 0 < wf σ := fun σ => hw_pos (flipRow σ)
    have hwf_unit : ∑ σ, wf σ ^ 2 = 1 :=
      (sum_flipRow (fun τ => w τ ^ 2)).trans hw_unit
    have hwf_eig : (transfer n β).mulVec wf = lam • wf := by
      funext σ
      rw [transfer_mulVec_flip, hw_eig]
      rfl
    have heq := (perron_unique_aux hwf_pos hw_pos hwf_unit hw_unit hwf_eig hw_eig).2
    intro σ
    exact congr_fun heq σ
  exact ⟨⟨lam, w, hlam_pos, hw_pos, hw_unit, hw_eig, hw_flip⟩⟩

/-! ### Positive definiteness and simplicity of the Perron eigenvalue -/

private lemma prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ) :
    ∏ x ∈ s, (1 + h x) = ∑ A ∈ s.powerset, ∏ x ∈ A, h x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, add_mul, one_mul, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun hmem => hx (Finset.mem_powerset.mp hA hmem)
        rw [Finset.prod_insert hxA]
      · intro A hA B hB hAB
        have hxA : x ∉ A := fun hmem => hx (Finset.mem_powerset.mp hA hmem)
        have hxB : x ∉ B := fun hmem => hx (Finset.mem_powerset.mp hB hmem)
        have h := congr_arg (fun t => t.erase x) hAB
        simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rw [Finset.mem_image] at hAim
      rcases hAim with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

private lemma walsh_orthogonality {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Row V) :
    ∑ A : Finset V, (∏ x ∈ A, spin (σ x)) * (∏ x ∈ A, spin (τ x)) =
      if σ = τ then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h1 : ∑ A : Finset V, (∏ x ∈ A, spin (σ x)) * (∏ x ∈ A, spin (τ x)) =
      ∏ x : V, (1 + spin (σ x) * spin (τ x)) := by
    rw [prod_one_add Finset.univ (fun x => spin (σ x) * spin (τ x)), Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [h1]
  by_cases h : σ = τ
  · rw [if_pos h, h]
    have hfac : ∀ x : V, 1 + spin (τ x) * spin (τ x) = 2 := fun x => by
      rw [spin_mul_self]; norm_num
    simp [hfac]
  · rw [if_neg h]
    have hex : ∃ x : V, σ x ≠ τ x := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    rcases hex with ⟨x, hx⟩
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    rw [spin_mul_eq_neg_one_of_ne hx]
    norm_num

private lemma exp_beta_spin_mul (β : ℝ) (a b : Bool) :
    Real.exp (β * (spin a * spin b)) =
      (Real.exp β + Real.exp (-β)) / 2 +
        ((Real.exp β - Real.exp (-β)) / 2) * (spin a * spin b) := by
  rcases spin_mul_eq_one_or_neg_one a b with h | h
  · rw [h, mul_one]; ring
  · rw [h, mul_neg_one]; ring

private lemma transfer_posDef {n : ℕ} {β : ℝ} (hβ : 0 < β) (v : Row (Square n) → ℝ)
    (hv : v ≠ 0) : 0 < ∑ σ, v σ * (transfer n β).mulVec v σ := by
  set a := (Real.exp β + Real.exp (-β)) / 2
  set b := (Real.exp β - Real.exp (-β)) / 2
  set r := b / a
  have ha_pos : 0 < a := by
    have h1 := Real.exp_pos β
    have h2 := Real.exp_pos (-β)
    dsimp only [a]
    linarith
  have hb_pos : 0 < b := by
    have hlt : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    dsimp only [b]
    linarith
  have hr_pos : 0 < r := div_pos hb_pos ha_pos
  let u : Row (Square n) → ℝ := fun σ => Real.exp (rowEnergy n β σ / 2) * v σ
  let χ : Finset (Square n) → Row (Square n) → ℝ := fun A σ => ∏ x ∈ A, spin (σ x)
  have hK : ∀ σ τ : Row (Square n),
      Real.exp (β * ∑ x : Square n, spin (σ x) * spin (τ x)) =
        a ^ Fintype.card (Square n) *
          ∑ A : Finset (Square n), r ^ A.card * (χ A σ * χ A τ) := by
    intro σ τ
    rw [Finset.mul_sum, Real.exp_sum]
    have hfac : ∀ x : Square n,
        Real.exp (β * (spin (σ x) * spin (τ x))) =
          a * (1 + r * (spin (σ x) * spin (τ x))) := by
      intro x
      rw [exp_beta_spin_mul]
      have hmul : a * r = b := mul_div_cancel₀ b (ne_of_gt ha_pos)
      change a + b * (spin (σ x) * spin (τ x)) = a * (1 + r * (spin (σ x) * spin (τ x)))
      rw [← hmul]
      ring
    calc ∏ x : Square n, Real.exp (β * (spin (σ x) * spin (τ x)))
        = ∏ x : Square n, (a * (1 + r * (spin (σ x) * spin (τ x)))) :=
            Finset.prod_congr rfl fun x _ => hfac x
      _ = (∏ _x : Square n, a) *
            ∏ x : Square n, (1 + r * (spin (σ x) * spin (τ x))) :=
            Finset.prod_mul_distrib
      _ = a ^ Fintype.card (Square n) *
            ∑ A ∈ (Finset.univ : Finset (Square n)).powerset,
              ∏ x ∈ A, (r * (spin (σ x) * spin (τ x))) := by
            rw [Finset.prod_const, Finset.card_univ, prod_one_add]
      _ = a ^ Fintype.card (Square n) *
            ∑ A : Finset (Square n), r ^ A.card * (χ A σ * χ A τ) := by
            rw [Finset.powerset_univ]
            congr 1
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib]
  have hquad : ∑ σ, v σ * (transfer n β).mulVec v σ =
      a ^ Fintype.card (Square n) *
        ∑ A : Finset (Square n), r ^ A.card * (∑ σ, u σ * χ A σ) ^ 2 := by
    have hstep1 : ∑ σ, v σ * (transfer n β).mulVec v σ =
        ∑ σ, ∑ τ, u σ * u τ *
          Real.exp (β * ∑ x : Square n, spin (σ x) * spin (τ x)) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, transfer, Matrix.of_apply]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [Real.exp_add, Real.exp_add]
      dsimp [u]
      ring
    rw [hstep1]
    calc ∑ σ, ∑ τ, u σ * u τ *
          Real.exp (β * ∑ x : Square n, spin (σ x) * spin (τ x))
        = ∑ σ, ∑ τ, u σ * u τ * (a ^ Fintype.card (Square n) *
            ∑ A : Finset (Square n), r ^ A.card * (χ A σ * χ A τ)) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by rw [hK σ τ]
      _ = a ^ Fintype.card (Square n) *
            ∑ σ, ∑ τ, ∑ A : Finset (Square n),
              u σ * u τ * (r ^ A.card * (χ A σ * χ A τ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← mul_assoc, mul_comm (u σ * u τ), mul_assoc, Finset.mul_sum]
      _ = a ^ Fintype.card (Square n) *
            ∑ A : Finset (Square n), ∑ σ, ∑ τ,
              u σ * u τ * (r ^ A.card * (χ A σ * χ A τ)) := by
            congr 1
            trans ∑ σ, ∑ A : Finset (Square n), ∑ τ,
                u σ * u τ * (r ^ A.card * (χ A σ * χ A τ))
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = a ^ Fintype.card (Square n) *
            ∑ A : Finset (Square n), r ^ A.card * (∑ σ, u σ * χ A σ) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hquad]
  have ha_pow : 0 < a ^ Fintype.card (Square n) := pow_pos ha_pos _
  have hsum_nonneg : 0 ≤ ∑ A : Finset (Square n), r ^ A.card * (∑ σ, u σ * χ A σ) ^ 2 :=
    Finset.sum_nonneg fun A _ => mul_nonneg (le_of_lt (pow_pos hr_pos _)) (sq_nonneg _)
  refine mul_pos ha_pow (lt_of_le_of_ne hsum_nonneg ?_)
  intro hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun A _ =>
    mul_nonneg (le_of_lt (pow_pos hr_pos _)) (sq_nonneg _)).mp hzero.symm
  have huA : ∀ A : Finset (Square n), ∑ σ, u σ * χ A σ = 0 := fun A => by
    have h0 := (mul_eq_zero.mp (hterm A (Finset.mem_univ A))).resolve_left
      (ne_of_gt (pow_pos hr_pos _))
    exact sq_eq_zero_iff.mp h0
  have hu_zero : ∀ τ : Row (Square n), u τ = 0 := by
    intro τ
    have h0 : ∑ A : Finset (Square n), (∑ σ, u σ * χ A σ) * χ A τ = 0 := by
      simp [huA]
    have h1 : ∑ A : Finset (Square n), (∑ σ, u σ * χ A σ) * χ A τ =
        u τ * (2 : ℝ) ^ Fintype.card (Square n) := by
      calc ∑ A : Finset (Square n), (∑ σ, u σ * χ A σ) * χ A τ
          = ∑ A : Finset (Square n), ∑ σ, (u σ * χ A σ) * χ A τ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        _ = ∑ σ, ∑ A : Finset (Square n), (u σ * χ A σ) * χ A τ := Finset.sum_comm
        _ = ∑ σ, u σ * ∑ A : Finset (Square n), χ A σ * χ A τ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ σ, u σ * (if σ = τ then (2 : ℝ) ^ Fintype.card (Square n) else 0) :=
              Finset.sum_congr rfl fun σ _ => by rw [walsh_orthogonality σ τ]
        _ = u τ * (2 : ℝ) ^ Fintype.card (Square n) := by simp [mul_ite]
    rw [h1] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (by norm_num))
  apply hv
  funext τ
  exact (mul_eq_zero.mp (hu_zero τ)).resolve_left (ne_of_gt (Real.exp_pos _))

private lemma transfer_eigval_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) {μ : ℝ} {u : Row (Square n) → ℝ}
    (hu : u ≠ 0) (heig : (transfer n β).mulVec u = μ • u) : 0 < μ := by
  have hpos := transfer_posDef hβ u hu
  have hquad : ∑ σ, u σ * (transfer n β).mulVec u σ = μ * ∑ σ, u σ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [heig]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hnorm : 0 < ∑ σ, u σ ^ 2 := by
    have hex : ∃ σ, u σ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hu (funext hall)
    rcases hex with ⟨σ₀, hσ₀⟩
    have hle := Finset.single_le_sum (f := fun σ => u σ ^ 2) (fun σ _ => sq_nonneg (u σ))
      (Finset.mem_univ σ₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hσ₀) hle
  rw [hquad] at hpos
  nlinarith

private lemma transfer_eigval_le_perron {n : ℕ} {β : ℝ} (P : Perron n β)
    {μ : ℝ} {u : Row (Square n) → ℝ} (hu : u ≠ 0)
    (heig : (transfer n β).mulVec u = μ • u) : μ ≤ P.lam := by
  have habs_le : ∀ σ, μ * |u σ| ≤ (transfer n β).mulVec (fun τ => |u τ|) σ := by
    intro σ
    calc μ * |u σ|
        ≤ |μ| * |u σ| := mul_le_mul_of_nonneg_right (le_abs_self μ) (abs_nonneg _)
      _ = |μ * u σ| := (abs_mul μ (u σ)).symm
      _ = |(transfer n β).mulVec u σ| := by rw [heig]; rfl
      _ = |∑ τ, transfer n β σ τ * u τ| := rfl
      _ ≤ ∑ τ, |transfer n β σ τ * u τ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ, transfer n β σ τ * |u τ| := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [abs_mul, abs_of_pos (transfer_pos n β σ τ)]
  have hsum_le : μ * ∑ σ, P.vec σ * |u σ| ≤ P.lam * ∑ σ, P.vec σ * |u σ| := by
    calc μ * ∑ σ, P.vec σ * |u σ|
        = ∑ σ, P.vec σ * (μ * |u σ|) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ σ, P.vec σ * (transfer n β).mulVec (fun τ => |u τ|) σ :=
            Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_left (habs_le σ) (le_of_lt (P.vec_pos σ))
      _ = ∑ σ, (transfer n β).mulVec P.vec σ * |u σ| :=
            transfer_mulVec_symm n β P.vec (fun τ => |u τ|)
      _ = ∑ σ, (P.lam * P.vec σ) * |u σ| :=
            Finset.sum_congr rfl fun σ _ => by rw [P.eig]; rfl
      _ = P.lam * ∑ σ, P.vec σ * |u σ| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hpos : 0 < ∑ σ, P.vec σ * |u σ| := by
    have hex : ∃ σ, u σ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hu (funext hall)
    rcases hex with ⟨σ₀, hσ₀⟩
    have hle := Finset.single_le_sum (f := fun σ => P.vec σ * |u σ|)
      (fun σ _ => mul_nonneg (le_of_lt (P.vec_pos σ)) (abs_nonneg _)) (Finset.mem_univ σ₀)
    exact lt_of_lt_of_le (mul_pos (P.vec_pos σ₀) (abs_pos.mpr hσ₀)) hle
  nlinarith

private lemma transfer_eigval_eq_perron_zero {n : ℕ} {β : ℝ} (P : Perron n β)
    {u : Row (Square n) → ℝ} (heig : (transfer n β).mulVec u = P.lam • u)
    (horth : ∑ σ, P.vec σ * u σ = 0) : u = 0 := by
  have habs_le : ∀ σ, P.lam * |u σ| ≤ (transfer n β).mulVec (fun τ => |u τ|) σ := by
    intro σ
    calc P.lam * |u σ|
        = |P.lam| * |u σ| := by rw [abs_of_pos P.lam_pos]
      _ = |P.lam * u σ| := (abs_mul P.lam (u σ)).symm
      _ = |(transfer n β).mulVec u σ| := by rw [heig]; rfl
      _ = |∑ τ, transfer n β σ τ * u τ| := rfl
      _ ≤ ∑ τ, |transfer n β σ τ * u τ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ, transfer n β σ τ * |u τ| := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [abs_mul, abs_of_pos (transfer_pos n β σ τ)]
  have hsum_zero :
      ∑ σ, P.vec σ * ((transfer n β).mulVec (fun τ => |u τ|) σ - P.lam * |u σ|) = 0 := by
    have h1 : ∑ σ, P.vec σ * (transfer n β).mulVec (fun τ => |u τ|) σ =
        P.lam * ∑ σ, P.vec σ * |u σ| := by
      rw [transfer_mulVec_symm n β P.vec (fun τ => |u τ|), Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [P.eig]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h1]
    have h2 : ∑ σ, P.vec σ * (P.lam * |u σ|) = P.lam * ∑ σ, P.vec σ * |u σ| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, sub_self]
  have habs_eig : (transfer n β).mulVec (fun τ => |u τ|) = P.lam • (fun τ => |u τ|) := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
      mul_nonneg (le_of_lt (P.vec_pos σ)) (sub_nonneg.mpr (habs_le σ))).mp hsum_zero
    funext σ
    have h0 := (mul_eq_zero.mp (hterm σ (Finset.mem_univ σ))).resolve_left
      (ne_of_gt (P.vec_pos σ))
    change (transfer n β).mulVec (fun τ => |u τ|) σ = P.lam * |u σ|
    linarith
  by_contra hu
  have hex : ∃ σ, u σ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hu (funext hall)
  rcases hex with ⟨σ₁, hσ₁⟩
  have habs_sum_pos : 0 < ∑ σ, P.vec σ * |u σ| := by
    have hle := Finset.single_le_sum (f := fun σ => P.vec σ * |u σ|)
      (fun σ _ => mul_nonneg (le_of_lt (P.vec_pos σ)) (abs_nonneg _)) (Finset.mem_univ σ₁)
    exact lt_of_lt_of_le (mul_pos (P.vec_pos σ₁) (abs_pos.mpr hσ₁)) hle
  have hpos_part : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ σ, 0 < (|u σ| + s * u σ) / 2 := by
    intro s hs
    let w : Row (Square n) → ℝ := fun σ => (|u σ| + s * u σ) / 2
    have hw_nonneg : ∀ σ, 0 ≤ w σ := fun σ => by
      rcases hs with rfl | rfl
      · have := neg_abs_le (u σ); dsimp [w]; linarith
      · have := le_abs_self (u σ); dsimp [w]; linarith
    have hw_sum_pos : 0 < ∑ σ, P.vec σ * w σ := by
      have heq : ∑ σ, P.vec σ * w σ =
          ((∑ σ, P.vec σ * |u σ|) + s * (∑ σ, P.vec σ * u σ)) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => by dsimp [w]; ring
      rw [heq, horth, mul_zero, add_zero]
      linarith
    have hw_ex : ∃ τ, 0 < w τ := by
      by_contra hall
      push_neg at hall
      have hle : ∑ σ, P.vec σ * w σ ≤ 0 :=
        Finset.sum_nonpos fun σ _ =>
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (P.vec_pos σ)) (hall σ)
      linarith
    rcases hw_ex with ⟨τ₀, hτ₀⟩
    have hw_eig : (transfer n β).mulVec w = P.lam • w := by
      funext σ
      have h1 : (transfer n β).mulVec w σ =
          ((transfer n β).mulVec (fun τ => |u τ|) σ + s * (transfer n β).mulVec u σ) / 2 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun τ _ => by dsimp [w]; ring
      rw [h1, habs_eig, heig]
      change (P.lam * |u σ| + s * (P.lam * u σ)) / 2 = P.lam * ((|u σ| + s * u σ) / 2)
      ring
    intro σ
    have hTw_pos : 0 < (transfer n β).mulVec w σ := by
      have hle := Finset.single_le_sum (f := fun τ => transfer n β σ τ * w τ)
        (fun τ _ => mul_nonneg (le_of_lt (transfer_pos n β σ τ)) (hw_nonneg τ))
        (Finset.mem_univ τ₀)
      exact lt_of_lt_of_le (mul_pos (transfer_pos n β σ τ₀) hτ₀) hle
    rw [hw_eig] at hTw_pos
    simp only [Pi.smul_apply, smul_eq_mul] at hTw_pos
    dsimp only [w] at hTw_pos
    have := P.lam_pos
    nlinarith
  have h1 := hpos_part 1 (Or.inl rfl) σ₁
  have h2 := hpos_part (-1) (Or.inr rfl) σ₁
  rcases le_or_gt 0 (u σ₁) with h | h
  · rw [abs_of_nonneg h] at h2; linarith
  · rw [abs_of_neg h] at h1; linarith

private lemma transfer_eigval_eq_perron_span {n : ℕ} {β : ℝ} (P : Perron n β)
    {u : Row (Square n) → ℝ} (heig : (transfer n β).mulVec u = P.lam • u) :
    u = (∑ σ, P.vec σ * u σ) • P.vec := by
  set c := ∑ σ, P.vec σ * u σ
  have heig' : (transfer n β).mulVec (u - c • P.vec) = P.lam • (u - c • P.vec) := by
    funext σ
    have hsub : (transfer n β).mulVec (u - c • P.vec) σ =
        (transfer n β).mulVec u σ - c * (transfer n β).mulVec P.vec σ := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, heig, P.eig]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horth' : ∑ σ, P.vec σ * (u - c • P.vec) σ = 0 := by
    have h : ∑ σ, P.vec σ * (u - c • P.vec) σ =
        (∑ σ, P.vec σ * u σ) - c * ∑ σ, P.vec σ ^ 2 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h, P.vec_unit, mul_one, sub_self]
  exact sub_eq_zero.mp (transfer_eigval_eq_perron_zero P heig' horth')

/-! ### Simultaneous diagonalization with the flip operator and spectrum count -/

private def flipMat (n : ℕ) : Matrix (Row (Square n)) (Row (Square n)) ℝ :=
  Matrix.of fun σ τ => if flipRow σ = τ then 1 else 0

private lemma flipMat_mulVec (n : ℕ) (v : Row (Square n) → ℝ) (σ : Row (Square n)) :
    (flipMat n).mulVec v σ = v (flipRow σ) := by
  simp [Matrix.mulVec, dotProduct, flipMat, ite_mul]

private lemma flipMat_symm (n : ℕ) (σ τ : Row (Square n)) :
    flipMat n σ τ = flipMat n τ σ := by
  simp only [flipMat, Matrix.of_apply]
  by_cases h : flipRow σ = τ
  · have h' : flipRow τ = σ := by rw [← h, flipRow_flipRow]
    rw [if_pos h, if_pos h']
  · have h' : flipRow τ ≠ σ := fun heq => h (by rw [← heq, flipRow_flipRow])
    rw [if_neg h, if_neg h']

private noncomputable def isNegBool (x : ℝ) : Bool :=
  if x < 0 then true else false

private lemma isNegBool_eq_true {x : ℝ} : isNegBool x = true ↔ x < 0 := by
  unfold isNegBool
  split_ifs with h <;> simp [h]

private lemma isNegBool_eq_false {x : ℝ} : isNegBool x = false ↔ 0 ≤ x := by
  unfold isNegBool
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [le_of_not_gt h]

private lemma combined_parity_dichotomy {n : ℕ} {β : ℝ} (hβ : 0 < β) (P : Perron n β)
    {ν : ℝ} {v : Row (Square n) → ℝ} (hv : v ≠ 0)
    (heig : ∀ σ, (transfer n β).mulVec v σ + (P.lam + 1) * v (flipRow σ) = ν * v σ) :
    (ν < 0 → (∀ σ, v (flipRow σ) = -v σ) ∧
      (transfer n β).mulVec v = (ν + (P.lam + 1)) • v ∧
      0 < ν + (P.lam + 1) ∧ ν + (P.lam + 1) ≤ P.lam) ∧
    (0 ≤ ν → (∀ σ, v (flipRow σ) = v σ) ∧
      (transfer n β).mulVec v = (ν - (P.lam + 1)) • v ∧
      0 < ν - (P.lam + 1) ∧ ν - (P.lam + 1) ≤ P.lam) := by
  let ve : Row (Square n) → ℝ := fun σ => (v σ + v (flipRow σ)) / 2
  let vo : Row (Square n) → ℝ := fun σ => (v σ - v (flipRow σ)) / 2
  have hTe : (transfer n β).mulVec ve = (ν - (P.lam + 1)) • ve := by
    funext σ
    have h1 : (transfer n β).mulVec ve σ =
        ((transfer n β).mulVec v σ + (transfer n β).mulVec (fun τ => v (flipRow τ)) σ) / 2 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => by dsimp [ve]; ring
    rw [h1, transfer_mulVec_flip]
    have ha := heig σ
    have hb := heig (flipRow σ)
    rw [flipRow_flipRow] at hb
    change ((transfer n β).mulVec v σ + (transfer n β).mulVec v (flipRow σ)) / 2 =
      (ν - (P.lam + 1)) * ((v σ + v (flipRow σ)) / 2)
    linarith
  have hTo : (transfer n β).mulVec vo = (ν + (P.lam + 1)) • vo := by
    funext σ
    have h1 : (transfer n β).mulVec vo σ =
        ((transfer n β).mulVec v σ - (transfer n β).mulVec (fun τ => v (flipRow τ)) σ) / 2 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => by dsimp [vo]; ring
    rw [h1, transfer_mulVec_flip]
    have ha := heig σ
    have hb := heig (flipRow σ)
    rw [flipRow_flipRow] at hb
    change ((transfer n β).mulVec v σ - (transfer n β).mulVec v (flipRow σ)) / 2 =
      (ν + (P.lam + 1)) * ((v σ - v (flipRow σ)) / 2)
    linarith
  constructor
  · intro hneg
    have hve0 : ve = 0 := by
      by_contra hve
      have hpos := transfer_eigval_pos hβ hve hTe
      linarith [P.lam_pos]
    have hfl : ∀ σ, v (flipRow σ) = -v σ := fun σ => by
      have h0 : ve σ = 0 := congr_fun hve0 σ
      dsimp [ve] at h0
      linarith
    have hTv : (transfer n β).mulVec v = (ν + (P.lam + 1)) • v := by
      funext σ
      have ha := heig σ
      rw [hfl σ] at ha
      change (transfer n β).mulVec v σ = (ν + (P.lam + 1)) * v σ
      linarith
    exact ⟨hfl, hTv, transfer_eigval_pos hβ hv hTv, transfer_eigval_le_perron P hv hTv⟩
  · intro hnonneg
    have hvo0 : vo = 0 := by
      by_contra hvo
      have hle := transfer_eigval_le_perron P hvo hTo
      linarith
    have hfl : ∀ σ, v (flipRow σ) = v σ := fun σ => by
      have h0 : vo σ = 0 := congr_fun hvo0 σ
      dsimp [vo] at h0
      linarith
    have hTv : (transfer n β).mulVec v = (ν - (P.lam + 1)) • v := by
      funext σ
      have ha := heig σ
      rw [hfl σ] at ha
      change (transfer n β).mulVec v σ = (ν - (P.lam + 1)) * v σ
      linarith
    exact ⟨hfl, hTv, transfer_eigval_pos hβ hv hTv, transfer_eigval_le_perron P hv hTv⟩

private lemma multiset_count_map {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (b : β) :
    (s.map f).count b = (s.filter fun a => f a = b).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : f a = b
    · simp [h, ih]
    · simp [h, ih, Ne.symm h]

private noncomputable def eigSubspace (R n : ℕ) (β : ℝ) (P : Perron n β) (p : Bool) (e : ℝ) :
    Submodule ℝ (Row (Square n) → ℝ) where
  carrier :=
    {f | (transfer n β).mulVec f = (P.lam * Real.exp (-(e / R))) • f ∧
      (∀ σ, f (flipRow σ) = (if p then -1 else 1) * f σ) ∧ ∑ σ, P.vec σ * f σ = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · funext σ; simp [Matrix.mulVec, dotProduct]
    · intro σ; simp
    · simp
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    refine ⟨?_, ?_, ?_⟩
    · funext σ
      have hadd : (transfer n β).mulVec (f + g) σ =
          (transfer n β).mulVec f σ + (transfer n β).mulVec g σ := by
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hadd, hf1, hg1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · intro σ
      simp only [Pi.add_apply, hf2 σ, hg2 σ]
      ring
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf3, hg3, add_zero]
  smul_mem' := by
    rintro r f ⟨hf1, hf2, hf3⟩
    refine ⟨?_, ?_, ?_⟩
    · funext σ
      have hsmul : (transfer n β).mulVec (r • f) σ = r * (transfer n β).mulVec f σ := by
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsmul, hf1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · intro σ
      simp only [Pi.smul_apply, smul_eq_mul, hf2 σ]
      ring
    · have hsum : ∑ σ, P.vec σ * (r • f) σ = r * ∑ σ, P.vec σ * f σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsum, hf3, mul_zero]

private lemma torusMultiplicity_eq_card {R n : ℕ} {β : ℝ} (hR : 0 < R) (P : Perron n β)
    (E : Row (Square n) → ℝ) (odd : Row (Square n) → Bool)
    (φ : Row (Square n) → Row (Square n) → ℝ) (o : Row (Square n))
    (hφ_orth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0)
    (hφ_eig : ∀ i, (transfer n β).mulVec (φ i) = (P.lam * Real.exp (-(E i / R))) • φ i)
    (hφ_odd : ∀ i σ, φ i (flipRow σ) = (if odd i then -1 else 1) * φ i σ)
    (hφ_o : φ o = P.vec) (p : Bool) (e : ℝ) :
    torusMultiplicity R n β P p e =
      (Finset.univ.filter fun i : Row (Square n) => odd i = p ∧ i ≠ o ∧ E i = e).card := by
  let S := eigSubspace R n β P p e
  have hspan : Submodule.span ℝ
      {f : Row (Square n) → ℝ | (transfer n β).mulVec f = (P.lam * Real.exp (-(e / R))) • f ∧
        (∀ σ, f (flipRow σ) = (if p then -1 else 1) * f σ) ∧ ∑ σ, P.vec σ * f σ = 0} = S :=
    Submodule.span_eq S
  rw [torusMultiplicity, hspan]
  let I : Finset (Row (Square n)) :=
    Finset.univ.filter fun i => odd i = p ∧ i ≠ o ∧ E i = e
  have hmem : ∀ i ∈ I, φ i ∈ S := by
    intro i hi
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨hodd_i, hne_i, hE_i⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ_eig i, hE_i]
    · intro σ; rw [hφ_odd i σ, hodd_i]
    · have h := hφ_orth o i
      rw [hφ_o, if_neg (Ne.symm hne_i)] at h
      exact h
  have hzero : ∀ (f : S) (i : Row (Square n)), i ∉ I → ∑ τ, φ i τ * f.1 τ = 0 := by
    intro f i hi
    by_cases hio : i = o
    · subst hio; rw [hφ_o]; exact f.2.2.2
    · by_cases hodd_i : odd i = p
      · have hEe : E i ≠ e := fun heq => hi (by simp [I, hodd_i, hio, heq])
        have hab : P.lam * Real.exp (-(E i / R)) ≠ P.lam * Real.exp (-(e / R)) := by
          intro heq
          have hexp : Real.exp (-(E i / R)) = Real.exp (-(e / R)) :=
            mul_left_cancel₀ (ne_of_gt P.lam_pos) heq
          have hdiv : E i / (R : ℝ) = e / (R : ℝ) := neg_inj.mp (Real.exp_injective hexp)
          have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hR)
          have hmul := congr_arg (· * (R : ℝ)) hdiv
          rw [div_mul_cancel₀ _ hR_ne, div_mul_cancel₀ _ hR_ne] at hmul
          exact hEe hmul
        have hmul : (P.lam * Real.exp (-(E i / R))) * ∑ τ, φ i τ * f.1 τ =
            (P.lam * Real.exp (-(e / R))) * ∑ τ, φ i τ * f.1 τ := by
          calc (P.lam * Real.exp (-(E i / R))) * ∑ τ, φ i τ * f.1 τ
              = ∑ τ, (transfer n β).mulVec (φ i) τ * f.1 τ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  rw [hφ_eig i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
            _ = ∑ τ, φ i τ * (transfer n β).mulVec f.1 τ :=
                  (transfer_mulVec_symm n β (φ i) f.1).symm
            _ = (P.lam * Real.exp (-(e / R))) * ∑ τ, φ i τ * f.1 τ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  rw [f.2.1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hsub : (P.lam * Real.exp (-(E i / R)) - P.lam * Real.exp (-(e / R))) *
            ∑ τ, φ i τ * f.1 τ = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)
      · have hneg : ∑ τ, φ i τ * f.1 τ = -(∑ τ, φ i τ * f.1 τ) := by
          calc ∑ τ, φ i τ * f.1 τ
              = ∑ τ, φ i (flipRow τ) * f.1 (flipRow τ) :=
                  (sum_flipRow (fun τ => φ i τ * f.1 τ)).symm
            _ = ∑ τ, ((if odd i then -1 else 1) * φ i τ) *
                  ((if p then -1 else 1) * f.1 τ) :=
                  Finset.sum_congr rfl fun τ _ => by rw [hφ_odd i τ, f.2.2.1 τ]
            _ = ((if odd i then (-1 : ℝ) else 1) * (if p then (-1 : ℝ) else 1)) *
                  ∑ τ, φ i τ * f.1 τ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = -(∑ τ, φ i τ * f.1 τ) := by
                  have hc : (if odd i then (-1 : ℝ) else 1) *
                      (if p then (-1 : ℝ) else 1) = -1 := by
                    cases h1 : odd i <;> cases h2 : p <;> simp_all
                  rw [hc]; ring
        linarith
  let e_iso : (I → ℝ) ≃ₗ[ℝ] S :=
    { toFun := fun c => ⟨∑ i : I, c i • φ i.1,
        Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (hmem i.1 i.2)⟩
      map_add' := fun c d => by
        apply Subtype.ext
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        apply Subtype.ext
        simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
      invFun := fun f i => ∑ σ, φ i.1 σ * f.1 σ
      left_inv := fun c => by
        funext j
        have hsum : ∀ σ, (∑ i : I, c i • φ i.1) σ = ∑ i : I, c i * φ i.1 σ := fun σ => by
          simp [Finset.sum_apply]
        calc ∑ σ, φ j.1 σ * (∑ i : I, c i • φ i.1) σ
            = ∑ σ, φ j.1 σ * ∑ i : I, c i * φ i.1 σ :=
                Finset.sum_congr rfl fun σ _ => by rw [hsum σ]
          _ = ∑ σ, ∑ i : I, φ j.1 σ * (c i * φ i.1 σ) :=
                Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
          _ = ∑ i : I, ∑ σ, φ j.1 σ * (c i * φ i.1 σ) := Finset.sum_comm
          _ = ∑ i : I, c i * ∑ σ, φ j.1 σ * φ i.1 σ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ i : I, c i * (if j.1 = i.1 then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => by rw [hφ_orth j.1 i.1]
          _ = ∑ i : I, if j = i then c i else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases h : j = i
                · subst h; simp
                · have h' : j.1 ≠ i.1 := fun heq => h (Subtype.ext heq)
                  rw [if_neg h', if_neg h, mul_zero]
          _ = c j := by simp
      right_inv := fun f => by
        apply Subtype.ext
        funext σ
        change (∑ i : I, (∑ τ, φ i.1 τ * f.1 τ) • φ i.1) σ = f.1 σ
        have hsum : (∑ i : I, (∑ τ, φ i.1 τ * f.1 τ) • φ i.1) σ =
            ∑ i ∈ I, (∑ τ, φ i τ * f.1 τ) * φ i σ := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_coe_sort I (fun i => (∑ τ, φ i τ * f.1 τ) * φ i σ)
        rw [hsum]
        have hsub : ∑ i ∈ I, (∑ τ, φ i τ * f.1 τ) * φ i σ =
            ∑ i : Row (Square n), (∑ τ, φ i τ * f.1 τ) * φ i σ := by
          refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
          rw [hzero f i hi, zero_mul]
        rw [hsub, ← orthonormal_expand φ hφ_orth f.1 σ] }
  rw [← e_iso.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun ℝ I), Fintype.card_coe]

/-- **Eigenbasis with parity.** For `β > 0` the transfer matrix has an orthonormal basis `φ` of
eigenvectors with the eigenvalues `λ e^{-E/R}`, each even or odd under the flip. The vacuum is the vector
number `o`, with the energy zero; all other energies are positive. The energies of the even vectors other
than the vacuum and those of the odd vectors make up the spectrum `X` of the torus. -/
theorem torus_eigenbasis (R n : ℕ) (β : ℝ) (hR : 0 < R) (hβ : 0 < β) (P : Perron n β) :
    ∃ (E : Row (Square n) → ℝ) (odd : Row (Square n) → Bool) (φ : Row (Square n) → Row (Square n) → ℝ)
      (o : Row (Square n)),
      (∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) ∧
      (∀ i, (transfer n β).mulVec (φ i) = (P.lam * Real.exp (-(E i / R))) • φ i) ∧
      (∀ i σ, φ i (flipRow σ) = (if odd i then -1 else 1) * φ i σ) ∧
      φ o = P.vec ∧ odd o = false ∧ E o = 0 ∧ (∀ i, i ≠ o → 0 < E i) ∧
      IsTorusSpectrum R n β P
        ⟨((Finset.univ.filter fun i => odd i = false ∧ i ≠ o).val.map E),
          ((Finset.univ.filter fun i => odd i = true).val.map E)⟩ := by
  let M : Matrix (Row (Square n)) (Row (Square n)) ℝ :=
    transfer n β + (P.lam + 1) • flipMat n
  have hM_symm : ∀ σ τ, M σ τ = M τ σ := fun σ τ => by
    simp [M, transfer_symm, flipMat_symm]
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext σ τ
    simp [Matrix.conjTranspose_apply, hM_symm]
  have hM_mulVec : ∀ (v : Row (Square n) → ℝ) (σ : Row (Square n)),
      M.mulVec v σ = (transfer n β).mulVec v σ + (P.lam + 1) * v (flipRow σ) := by
    intro v σ
    have h1 : M.mulVec v σ =
        ∑ τ, (transfer n β σ τ * v τ + (P.lam + 1) * (flipMat n σ τ * v τ)) := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact congr_arg _ (congr_arg _ (flipMat_mulVec n v σ))
  have hM_mulVec_symm : ∀ u v : Row (Square n) → ℝ,
      ∑ σ, u σ * M.mulVec v σ = ∑ σ, M.mulVec u σ * v σ := by
    intro u v
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [hM_symm τ σ]
    ring
  obtain ⟨ν, ψ, hψ_orth, hψ_eig⟩ := symmetric_eigenbasis M hM_herm
  have hψ_ne : ∀ i, ψ i ≠ 0 := fun i h0 => by
    have h := hψ_orth i i
    rw [if_pos rfl, h0] at h
    simp at h
  let odd : Row (Square n) → Bool := fun i => isNegBool (ν i)
  let μ : Row (Square n) → ℝ := fun i => if odd i then ν i + (P.lam + 1) else ν i - (P.lam + 1)
  have hψ_props : ∀ i, (∀ σ, ψ i (flipRow σ) = (if odd i then -1 else 1) * ψ i σ) ∧
      (transfer n β).mulVec (ψ i) = μ i • ψ i ∧ 0 < μ i ∧ μ i ≤ P.lam := by
    intro i
    have hM_i : ∀ σ, (transfer n β).mulVec (ψ i) σ + (P.lam + 1) * ψ i (flipRow σ) =
        ν i * ψ i σ := fun σ => by
      rw [← hM_mulVec (ψ i) σ, hψ_eig i]
      rfl
    have hdich := combined_parity_dichotomy hβ P (hψ_ne i) hM_i
    by_cases hneg : ν i < 0
    · have hodd_t : odd i = true := isNegBool_eq_true.mpr hneg
      obtain ⟨hfl, heig, hpos, hle⟩ := hdich.1 hneg
      refine ⟨fun σ => by rw [hodd_t]; simp [hfl σ], ?_, ?_, ?_⟩
      · simpa [μ, hodd_t] using heig
      · simpa [μ, hodd_t] using hpos
      · simpa [μ, hodd_t] using hle
    · have hnonneg : 0 ≤ ν i := le_of_not_gt hneg
      have hodd_f : odd i = false := isNegBool_eq_false.mpr hnonneg
      obtain ⟨hfl, heig, hpos, hle⟩ := hdich.2 hnonneg
      refine ⟨fun σ => by rw [hodd_f]; simp [hfl σ], ?_, ?_, ?_⟩
      · simpa [μ, hodd_f] using heig
      · simpa [μ, hodd_f] using hpos
      · simpa [μ, hodd_f] using hle
  have hψ_odd : ∀ i σ, ψ i (flipRow σ) = (if odd i then -1 else 1) * ψ i σ :=
    fun i => (hψ_props i).1
  have hψ_eig_μ : ∀ i, (transfer n β).mulVec (ψ i) = μ i • ψ i := fun i => (hψ_props i).2.1
  have hμ_pos : ∀ i, 0 < μ i := fun i => (hψ_props i).2.2.1
  have hμ_le : ∀ i, μ i ≤ P.lam := fun i => (hψ_props i).2.2.2
  have hM_Pvec : M.mulVec P.vec = (2 * P.lam + 1) • P.vec := by
    funext σ
    rw [hM_mulVec P.vec σ, P.eig, P.vec_flip σ]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hP_norm : ∑ i, (∑ σ, ψ i σ * P.vec σ) ^ 2 = 1 := by
    rw [orthonormal_parseval ψ hψ_orth P.vec, P.vec_unit]
  have hex_o : ∃ o : Row (Square n), ∑ σ, ψ o σ * P.vec σ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ i, (∑ σ, ψ i σ * P.vec σ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i]; norm_num
    linarith
  obtain ⟨o, hco_ne⟩ := hex_o
  set c_o := ∑ σ, ψ o σ * P.vec σ
  have hν_o : ν o = 2 * P.lam + 1 := by
    have hco_eq : ν o * c_o = (2 * P.lam + 1) * c_o := by
      calc ν o * c_o
          = ∑ σ, M.mulVec (ψ o) σ * P.vec σ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [hψ_eig o]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = ∑ σ, ψ o σ * M.mulVec P.vec σ := (hM_mulVec_symm (ψ o) P.vec).symm
        _ = (2 * P.lam + 1) * c_o := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [hM_Pvec]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact mul_right_cancel₀ hco_ne hco_eq
  have hodd_o : odd o = false := isNegBool_eq_false.mpr (by linarith [P.lam_pos])
  have hμ_o : μ o = P.lam := by
    simp only [μ, hodd_o, Bool.false_eq_true, ite_false, hν_o]; ring
  have hψ_o : ψ o = c_o • P.vec := by
    have hT_o : (transfer n β).mulVec (ψ o) = P.lam • ψ o := by
      rw [hψ_eig_μ o, hμ_o]
    have hsp := transfer_eigval_eq_perron_span P hT_o
    have hcomm : ∑ σ, P.vec σ * ψ o σ = c_o :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm] at hsp
    exact hsp
  have hc_o_sq : c_o ^ 2 = 1 := by
    have h1 := hψ_orth o o
    rw [if_pos rfl] at h1
    have h2 : ∑ σ, ψ o σ * ψ o σ = c_o ^ 2 * ∑ σ, P.vec σ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hψ_o]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, P.vec_unit, mul_one] at h1
    exact h1
  let s : Row (Square n) → ℝ := fun i => if i = o then c_o else 1
  let φ : Row (Square n) → Row (Square n) → ℝ := fun i => s i • ψ i
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by
    dsimp [s]
    split_ifs
    · rw [← sq]; exact hc_o_sq
    · ring
  have hφ_o : φ o = P.vec := by
    funext σ
    dsimp [φ, s]
    rw [if_pos rfl, hψ_o]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c_o * (c_o * P.vec σ) = c_o ^ 2 * P.vec σ := by ring
      _ = P.vec σ := by rw [hc_o_sq, one_mul]
  have hφ_orth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0 := by
    intro i j
    have h1 : ∑ σ, φ i σ * φ j σ = (s i * s j) * ∑ σ, ψ i σ * ψ j σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by
        simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hψ_orth i j]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, mul_one, hs_sq]
    · rw [if_neg hij, mul_zero]
  have hφ_eig_μ : ∀ i, (transfer n β).mulVec (φ i) = μ i • φ i := by
    intro i
    funext σ
    have hsmul : (transfer n β).mulVec (s i • ψ i) σ =
        s i * (transfer n β).mulVec (ψ i) σ := by
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    dsimp [φ]
    rw [hsmul, hψ_eig_μ i]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hφ_odd : ∀ i σ, φ i (flipRow σ) = (if odd i then -1 else 1) * φ i σ := by
    intro i σ
    dsimp [φ]
    simp only [Pi.smul_apply, smul_eq_mul, hψ_odd i σ]
    ring
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  let E : Row (Square n) → ℝ := fun i => -(R : ℝ) * Real.log (μ i / P.lam)
  have hφ_eig : ∀ i, (transfer n β).mulVec (φ i) = (P.lam * Real.exp (-(E i / R))) • φ i := by
    intro i
    rw [hφ_eig_μ i]
    have hdiv : -(E i / (R : ℝ)) = Real.log (μ i / P.lam) := by
      dsimp [E]
      rw [neg_mul, neg_div, neg_neg, mul_comm (R : ℝ), mul_div_assoc, div_self hR_ne, mul_one]
    rw [hdiv, Real.exp_log (div_pos (hμ_pos i) P.lam_pos),
        mul_div_cancel₀ _ (ne_of_gt P.lam_pos)]
  have hE_o : E o = 0 := by
    dsimp [E]
    rw [hμ_o, div_self (ne_of_gt P.lam_pos), Real.log_one, mul_zero]
  have hE_pos : ∀ i, i ≠ o → 0 < E i := by
    intro i hio
    have hlt : μ i < P.lam := lt_of_le_of_ne (hμ_le i) fun heq => by
      have heig_lam : (transfer n β).mulVec (φ i) = P.lam • φ i := by
        rw [hφ_eig_μ i, heq]
      have horth_o : ∑ σ, P.vec σ * φ i σ = 0 := by
        have h := hφ_orth o i
        rw [hφ_o, if_neg (Ne.symm hio)] at h
        exact h
      have hzero : φ i = 0 := transfer_eigval_eq_perron_zero P heig_lam horth_o
      have hunit := hφ_orth i i
      rw [if_pos rfl, hzero] at hunit
      simp at hunit
    have hdiv_pos : 0 < μ i / P.lam := div_pos (hμ_pos i) P.lam_pos
    have hdiv_lt : μ i / P.lam < 1 := (div_lt_one P.lam_pos).mpr hlt
    have hlog_neg : Real.log (μ i / P.lam) < 0 := Real.log_neg hdiv_pos hdiv_lt
    dsimp [E]
    nlinarith
  refine ⟨E, odd, φ, o, hφ_orth, hφ_eig, hφ_odd, hφ_o, hodd_o, hE_o, hE_pos, ?_, ?_⟩
  · intro e
    rw [multiset_count_map]
    have hcard :
        ((Finset.univ.filter fun i : Row (Square n) => odd i = false ∧ i ≠ o).val.filter
          fun i => E i = e).card =
        (Finset.univ.filter fun i : Row (Square n) => odd i = false ∧ i ≠ o ∧ E i = e).card := by
      change ((Finset.univ.filter fun i : Row (Square n) => odd i = false ∧ i ≠ o).filter
          fun i => E i = e).card = _
      congr 1
      ext i
      simp [and_assoc]
    rw [hcard]
    exact (torusMultiplicity_eq_card hR P E odd φ o hφ_orth hφ_eig hφ_odd hφ_o false e).symm
  · intro e
    rw [multiset_count_map]
    have hcard :
        ((Finset.univ.filter fun i : Row (Square n) => odd i = true).val.filter
          fun i => E i = e).card =
        (Finset.univ.filter fun i : Row (Square n) => odd i = true ∧ i ≠ o ∧ E i = e).card := by
      change ((Finset.univ.filter fun i : Row (Square n) => odd i = true).filter
          fun i => E i = e).card = _
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, h2⟩
        intro hio
        rw [hio, hodd_o] at h1
        exact Bool.noConfusion h1
      · rintro ⟨h1, _, h2⟩
        exact ⟨h1, h2⟩
    rw [hcard]
    exact (torusMultiplicity_eq_card hR P E odd φ o hφ_orth hφ_eig hφ_odd hφ_o true e).symm

end IsingCompleteness
