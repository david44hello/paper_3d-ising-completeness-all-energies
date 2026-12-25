-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import IsingCompleteness.Hilbert.Tensor
public import IsingCompleteness.Defs.Theory
public import IsingCompleteness.Defs.Challenge

/-!
# The symmetric Fock space exists

1. The space is the closed span of the vectors `(n!)^{-1/2} ∑_π x_{π 1} ⊗ ⋯ ⊗ x_{π n}` in the Hilbert sum of the tensor powers. This does not use the scattering theory.
2. A family of vectors with the scalar products of a total family defines an isometry.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open Filter

section
variable (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- The tensor power. -/
abbrev Pow (n : ℕ) : Type := HT fun _ : Fin n => h

/-- `(n!)^{-1/2} ∑_π x_{π 1} ⊗ ⋯ ⊗ x_{π n}`, multilinear in `x`. -/
noncomputable def symL (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => h) (Pow h n) :=
  (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin n), (HT.tpL fun _ : Fin n => h).toMultilinearMap.domDomCongr π

variable {h}

lemma symL_apply (n : ℕ) (x : Fin n → h) :
    symL h n x = (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin n), HT.tp fun i => x (π i) := by
  rw [symL, MultilinearMap.smul_apply, MultilinearMap.sum_apply]
  rfl

lemma inner_symL (n : ℕ) (x y : Fin n → h) : ⟪symL h n x, symL h n y⟫_ℂ = ∑ π : Equiv.Perm (Fin n), ∏ i, ⟪x i, y (π i)⟫_ℂ := by
  rw [symL_apply, symL_apply, inner_smul_left, inner_smul_right, sum_inner]
  have h1 : ∀ π : Equiv.Perm (Fin n), ⟪HT.tp fun i => x (π i), ∑ ρ : Equiv.Perm (Fin n), HT.tp fun i => y (ρ i)⟫_ℂ =
      ∑ π : Equiv.Perm (Fin n), ∏ i, ⟪x i, y (π i)⟫_ℂ := fun π => by
    rw [inner_sum]
    refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun ρ => ?_
    rw [HT.inner_tp]
    refine Fintype.prod_equiv π _ _ fun i => ?_
    simp
  rw [Finset.sum_congr rfl fun π _ => h1 π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Complex.conj_ofReal,
    ← mul_assoc, ← mul_assoc]
  have h2 : (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n.factorial)⁻¹ : ℝ) : ℂ) * (n.factorial : ℂ) = 1 := by
    have h3 : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
    have h4 : (Real.sqrt n.factorial)⁻¹ * (Real.sqrt n.factorial)⁻¹ * n.factorial = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
    exact_mod_cast h4
  rw [h2, one_mul]

variable (h) in
/-- The Hilbert sum of the tensor powers. -/
abbrev FullFock : Type := lp (fun n : ℕ => Pow h n) 2

variable (h) in
/-- `a*(x₁) ⋯ a*(x_n) Ω` in the Hilbert sum. -/
noncomputable def fullProd (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => h) (FullFock h) :=
  (lp.lsingle (𝕜 := ℂ) (E := fun n : ℕ => Pow h n) 2 n).compMultilinearMap (symL h n)

lemma fullProd_apply (n : ℕ) (x : Fin n → h) : fullProd h n x = lp.single 2 n (symL h n x) := rfl

variable (h) in
/-- The closed span of these vectors. -/
noncomputable def symSpace : Submodule ℂ (FullFock h) := (Submodule.span ℂ {v | ∃ (n : ℕ) (x : Fin n → h), v = fullProd h n x}).topologicalClosure

lemma fullProd_mem (n : ℕ) (x : Fin n → h) : fullProd h n x ∈ symSpace h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, x, rfl⟩)

variable (h) in
/-- **The symmetric Fock space exists**, for every space `h`. -/
theorem nonempty_bosonFock : Nonempty (BosonFock h) := by
  have hcl : IsClosed (symSpace h : Set (FullFock h)) := Submodule.isClosed_topologicalClosure _
  have hcomp : CompleteSpace (symSpace h) := hcl.completeSpace_coe
  refine ⟨{ space := symSpace h, prod := fun n => (fullProd h n).codRestrict (symSpace h) (fullProd_mem n), inner_prod := fun n x y => ?_, inner_ne := fun n k x y hnk => ?_, dense := ?_ }⟩
  · change ⟪fullProd h n x, fullProd h n y⟫_ℂ = _
    rw [fullProd_apply, fullProd_apply, lp.inner_single_left, lp.single_apply_self, inner_symL]
  · change ⟪fullProd h n x, fullProd h k y⟫_ℂ = _
    rw [fullProd_apply, fullProd_apply, lp.inner_single_left, lp.single_apply_ne _ _ _ hnk, inner_zero_right]
  · rw [eq_top_iff]
    rintro ⟨v, hv⟩ -
    refine closure_subtype.2 ?_
    refine closure_mono ?_ hv
    intro w hw
    have h1 : Submodule.map (symSpace h).subtype (Submodule.span ℂ {v | ∃ (n : ℕ) (x : Fin n → h), v = (fullProd h n).codRestrict (symSpace h) (fullProd_mem n) x}) =
        Submodule.span ℂ {v | ∃ (n : ℕ) (x : Fin n → h), v = fullProd h n x} := by
      rw [Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨_, ⟨n, x, rfl⟩, rfl⟩
        exact ⟨n, x, rfl⟩
      · rintro ⟨n, x, rfl⟩
        exact ⟨_, ⟨n, x, rfl⟩, rfl⟩
    have h2 : w ∈ Submodule.map (symSpace h).subtype (Submodule.span ℂ {v | ∃ (n : ℕ) (x : Fin n → h), v = (fullProd h n).codRestrict (symSpace h) (fullProd_mem n) x}) := by
      rw [h1]; exact hw
    exact h2

end

/-- A family of vectors `v` with the scalar products of a total family `u` defines an isometry. -/
theorem exists_isometry_of_gram {α H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : α → H) (v : α → K) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) (huv : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪u a, u b⟫_ℂ) :
    ∃ W : H →ₗᵢ[ℂ] K, (∀ a, W (u a) = v a) ∧ Set.range W = (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  let V := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hV : IsClosed (V : Set K) := Submodule.isClosed_topologicalClosure _
  have hVc : CompleteSpace V := hV.completeSpace_coe
  let v' : α → V := fun a => ⟨v a, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)⟩
  have hv' : (Submodule.span ℂ (Set.range v')).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    refine closure_subtype.2 (closure_mono ?_ hw)
    have h1 : Submodule.map V.subtype (Submodule.span ℂ (Set.range v')) = Submodule.span ℂ (Set.range v) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    intro z hz
    have h2 : z ∈ Submodule.map V.subtype (Submodule.span ℂ (Set.range v')) := by rw [h1]; exact hz
    exact h2
  obtain ⟨U, hU⟩ := HT.exists_unitary u v' hu hv' fun a b => huv a b
  refine ⟨V.subtypeₗᵢ.comp U.toLinearIsometry, fun a => ?_, ?_⟩
  · change ((U (u a) : V) : K) = v a
    rw [hU]
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (U x).2
    · intro hz
      obtain ⟨x, hx⟩ := U.surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩

end IsingCompleteness.VelMain
