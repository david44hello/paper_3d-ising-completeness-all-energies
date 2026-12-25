-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- The sesquilinear form (`rightInnerMultilinear` to `piInner_conj_symm`) and `norm_tprod` are ported from
-- `PaperLib/Analysis/InnerProductSpace/PiTensorProduct.lean` of the project `formal_papers` (Apache License 2.0).
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

/-!
# The inner product on the algebraic tensor product of a finite family of inner product spaces

`⟪⨂ x, ⨂ y⟫ = ∏ ⟪x i, y i⟫`. It is positive definite, because every vector is a finite sum of orthonormal product
vectors. A family of bounded operators acts with norm at most the product of the norms (Schur product theorem).
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace TensorProduct
open Filter

namespace HTCore
variable {ι : Type}

/-! ### Two algebraic facts -/

/-- Every vector is a finite sum of product vectors. -/
theorem exists_sum {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (X : ⨂[ℂ] i, E i) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (x : Fin n → ∀ i, E i), X = ∑ k, c k • PiTensorProduct.tprod ℂ (x k) := by
  have hX : X ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ : MultilinearMap ℂ E _)) := by
    rw [PiTensorProduct.span_tprod_eq_top]; trivial
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.1 hX
  choose x hx using fun k => (g k).2
  exact ⟨n, c, x, by rw [← h]; simp only [hx]⟩

/-- A multilinear map sends tuples from the spans into every subspace that contains the values on the generators. -/
theorem multilinear_mem [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] {M : Type} [AddCommGroup M]
    [Module ℂ M] (f : MultilinearMap ℂ E M) (S : ∀ i, Set (E i)) (W : Submodule ℂ M) (h : ∀ x : ∀ i, E i, (∀ i, x i ∈ S i) → f x ∈ W)
    (x : ∀ i, E i) (hx : ∀ i, x i ∈ Submodule.span ℂ (S i)) : f x ∈ W := by
  classical
  have key : ∀ s : Finset ι, ∀ x : ∀ i, E i, (∀ i ∈ s, x i ∈ Submodule.span ℂ (S i)) → (∀ i ∉ s, x i ∈ S i) → f x ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _ h2; exact h x fun i => h2 i (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro x h1 h2
      have h3 : ∀ y ∈ Submodule.span ℂ (S a), f (Function.update x a y) ∈ W := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          refine ih _ (fun i hi => ?_) (fun i hi => ?_)
          · rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
            exact h1 i (Finset.mem_insert_of_mem hi)
          · by_cases hia : i = a
            · subst hia; simpa using hy
            · rw [Function.update_of_ne hia]
              exact h2 i (by simp [hia, hi])
        | zero => rw [f.map_update_zero]; exact W.zero_mem
        | add y z _ _ hy hz => rw [f.map_update_add]; exact W.add_mem hy hz
        | smul c y _ hy => rw [f.map_update_smul]; exact W.smul_mem c hy
      simpa using h3 (x a) (h1 a (Finset.mem_insert_self a s))
  exact key Finset.univ x (fun i _ => hx i) (fun i hi => absurd (Finset.mem_univ i) hi)

/-! ### The sesquilinear form -/

variable [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

noncomputable def rightInnerMultilinear (x : ∀ i, E i) : MultilinearMap ℂ E ℂ :=
  (MultilinearMap.mkPiRing ℂ ι (1 : ℂ)).compLinearMap fun i => innerₛₗ ℂ (x i)

theorem rightInnerMultilinear_apply (x y : ∀ i, E i) : rightInnerMultilinear x y = ∏ i, ⟪x i, y i⟫_ℂ := by
  simp [rightInnerMultilinear, smul_eq_mul]

noncomputable def rightInnerLift (x : ∀ i, E i) : (⨂[ℂ] i, E i) →ₗ[ℂ] ℂ := PiTensorProduct.lift (rightInnerMultilinear x)

theorem rightInnerLift_tprod (x y : ∀ i, E i) : rightInnerLift x (PiTensorProduct.tprod ℂ y) = ∏ i, ⟪x i, y i⟫_ℂ := by
  simp [rightInnerLift, rightInnerMultilinear_apply]

theorem prod_update [DecidableEq ι] (x y : ∀ i, E i) (j : ι) (u : E j) :
    (∏ i, ⟪Function.update x j u i, y i⟫_ℂ) = ⟪u, y j⟫_ℂ * ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_ℂ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem rightInnerLift_update_add [DecidableEq ι] (x : ∀ i, E i) (j : ι) (u v : E j) :
    rightInnerLift (Function.update x j (u + v)) = rightInnerLift (Function.update x j u) + rightInnerLift (Function.update x j v) := by
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, rightInnerLift_tprod, prod_update, inner_add_left, add_mul]

theorem rightInnerLift_update_smul [DecidableEq ι] (x : ∀ i, E i) (j : ι) (c : ℂ) (u : E j) :
    rightInnerLift (Function.update x j (c • u)) = star c • rightInnerLift (Function.update x j u) := by
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, smul_eq_mul, rightInnerLift_tprod, prod_update,
    inner_smul_left, starRingEnd_apply, mul_assoc]

noncomputable def leftConjMultilinear (Y : ⨂[ℂ] i, E i) : MultilinearMap ℂ E ℂ where
  toFun x := star (rightInnerLift x Y)
  map_update_add' x j u v := by rw [rightInnerLift_update_add, LinearMap.add_apply, star_add]
  map_update_smul' x j c u := by
    rw [rightInnerLift_update_smul, LinearMap.smul_apply, smul_eq_mul, star_mul', star_star]
    rfl

noncomputable def leftConjLift (Y : ⨂[ℂ] i, E i) : (⨂[ℂ] i, E i) →ₗ[ℂ] ℂ := PiTensorProduct.lift (leftConjMultilinear Y)

theorem leftConjLift_tprod (Y : ⨂[ℂ] i, E i) (x : ∀ i, E i) :
    leftConjLift Y (PiTensorProduct.tprod ℂ x) = star (rightInnerLift x Y) := by
  simp [leftConjLift, leftConjMultilinear]

theorem leftConjLift_add (Y₁ Y₂ : ⨂[ℂ] i, E i) : leftConjLift (Y₁ + Y₂) = leftConjLift Y₁ + leftConjLift Y₂ := by
  apply PiTensorProduct.ext
  ext x
  simp [leftConjLift_tprod, map_add]

theorem leftConjLift_smul (c : ℂ) (Y : ⨂[ℂ] i, E i) : leftConjLift (c • Y) = star c • leftConjLift Y := by
  apply PiTensorProduct.ext
  ext x
  simp [leftConjLift_tprod, smul_eq_mul]

/-- The sesquilinear form with `⟪⨂ x, ⨂ y⟫ = ∏ ⟪x i, y i⟫`. -/
noncomputable def piInner (X Y : ⨂[ℂ] i, E i) : ℂ := star (leftConjLift Y X)

theorem piInner_tprod (x y : ∀ i, E i) :
    piInner (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) = ∏ i, ⟪x i, y i⟫_ℂ := by
  rw [piInner, leftConjLift_tprod, rightInnerLift_tprod, star_star]

theorem piInner_add_left (X₁ X₂ Y : ⨂[ℂ] i, E i) : piInner (X₁ + X₂) Y = piInner X₁ Y + piInner X₂ Y := by
  simp [piInner, map_add]

theorem piInner_smul_left (c : ℂ) (X Y : ⨂[ℂ] i, E i) : piInner (c • X) Y = star c * piInner X Y := by
  simp [piInner, map_smul, smul_eq_mul]

theorem piInner_add_right (X Y₁ Y₂ : ⨂[ℂ] i, E i) : piInner X (Y₁ + Y₂) = piInner X Y₁ + piInner X Y₂ := by
  simp [piInner, leftConjLift_add]

theorem piInner_smul_right (c : ℂ) (X Y : ⨂[ℂ] i, E i) : piInner X (c • Y) = c * piInner X Y := by
  simp [piInner, leftConjLift_smul, smul_eq_mul]

theorem piInner_sum_left {κ : Type} (s : Finset κ) (X : κ → ⨂[ℂ] i, E i) (Y : ⨂[ℂ] i, E i) :
    piInner (∑ k ∈ s, X k) Y = ∑ k ∈ s, piInner (X k) Y := by
  simp [piInner, map_sum]

theorem piInner_sum_right {κ : Type} (s : Finset κ) (X : ⨂[ℂ] i, E i) (Y : κ → ⨂[ℂ] i, E i) :
    piInner X (∑ k ∈ s, Y k) = ∑ k ∈ s, piInner X (Y k) :=
  map_sum (AddMonoidHom.mk' (piInner X) (piInner_add_right X)) Y s

theorem piInner_conj_symm (X Y : ⨂[ℂ] i, E i) : star (piInner Y X) = piInner X Y := by
  induction X using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction Y using PiTensorProduct.induction_on with
    | smul_tprod d y =>
      rw [piInner_smul_left, piInner_smul_right, piInner_smul_left, piInner_smul_right, piInner_tprod, piInner_tprod]
      have hprod : star (∏ i, ⟪y i, x i⟫_ℂ) = ∏ i, ⟪x i, y i⟫_ℂ := by
        rw [star_prod]
        exact Finset.prod_congr rfl fun i _ => inner_conj_symm (x i) (y i)
      simp only [star_mul', star_star, hprod]
      ring
    | add Y₁ Y₂ ih₁ ih₂ => rw [piInner_add_left, star_add, ih₁, ih₂, piInner_add_right]
  | add X₁ X₂ ih₁ ih₂ => rw [piInner_add_right, star_add, ih₁, ih₂, piInner_add_left]

/-! ### Positivity -/

/-- Every vector is a finite combination of the product vectors of orthonormal families. -/
theorem exists_orthonormal_sum (X : ⨂[ℂ] i, E i) :
    ∃ (κ : ι → Type) (_ : ∀ i, Fintype (κ i)) (b : ∀ i, κ i → E i) (_ : Fintype (∀ i, κ i)) (d : (∀ i, κ i) → ℂ),
      (∀ i, Orthonormal ℂ (b i)) ∧ X = ∑ p, d p • PiTensorProduct.tprod ℂ fun i => b i (p i) := by
  classical
  obtain ⟨n, c, x, rfl⟩ := exists_sum X
  let V : ∀ i, Submodule ℂ (E i) := fun i => Submodule.span ℂ (Set.range fun k => x k i)
  have hfin : ∀ i, FiniteDimensional ℂ (V i) := fun i => FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let e : ∀ i, OrthonormalBasis (Fin (Module.finrank ℂ (V i))) ℂ (V i) := fun i => stdOrthonormalBasis ℂ (V i)
  let y : ∀ k i, V i := fun k i => ⟨x k i, Submodule.subset_span ⟨k, rfl⟩⟩
  have hx : ∀ k i, x k i = ∑ j, (e i).repr (y k i) j • (e i j : E i) := by
    intro k i
    have h : ((∑ j, (e i).repr (y k i) j • e i j : V i) : E i) = x k i := congrArg Subtype.val ((e i).sum_repr (y k i))
    rw [← h]
    simp
  refine ⟨fun i => Fin (Module.finrank ℂ (V i)), inferInstance, fun i j => (e i j : E i), inferInstance,
    fun p => ∑ k, c k * ∏ i, (e i).repr (y k i) (p i), fun i => ?_, ?_⟩
  · exact (e i).orthonormal.comp_linearIsometry (V i).subtypeₗᵢ
  · simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : PiTensorProduct.tprod ℂ (x k) = PiTensorProduct.tprod ℂ fun i => ∑ j, (e i).repr (y k i) j • (e i j : E i) :=
      congrArg _ (funext (hx k))
    rw [h1, MultilinearMap.map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_smul]

theorem piInner_orthonormal {κ : ι → Type} {b : ∀ i, κ i → E i} (hb : ∀ i, Orthonormal ℂ (b i)) (p q : ∀ i, κ i) [Decidable (p = q)] :
    piInner (PiTensorProduct.tprod ℂ fun i => b i (p i)) (PiTensorProduct.tprod ℂ fun i => b i (q i)) = if p = q then 1 else 0 := by
  classical
  rw [piInner_tprod]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => by simpa using orthonormal_iff_ite.1 (hb i) (p i) (p i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hi] using orthonormal_iff_ite.1 (hb i) (p i) (q i))

theorem piInner_self_sum {κ : ι → Type} [Fintype (∀ i, κ i)] {b : ∀ i, κ i → E i} (hb : ∀ i, Orthonormal ℂ (b i)) (d : (∀ i, κ i) → ℂ) :
    piInner (∑ p, d p • PiTensorProduct.tprod ℂ fun i => b i (p i)) (∑ p, d p • PiTensorProduct.tprod ℂ fun i => b i (p i)) =
      ((∑ p, ‖d p‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [piInner_sum_left]
  simp_rw [piInner_sum_right, piInner_smul_left, piInner_smul_right, piInner_orthonormal hb]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp)]
  simp [Complex.conj_mul']

/-- The inner product as a core. -/
@[instance_reducible]
noncomputable def piCore (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    InnerProductSpace.Core ℂ (⨂[ℂ] i, E i) where
  inner := piInner
  conj_inner_symm X Y := piInner_conj_symm X Y
  re_inner_nonneg X := by
    obtain ⟨κ, _, b, _, d, hb, rfl⟩ := exists_orthonormal_sum X
    rw [piInner_self_sum hb, RCLike.re_to_complex, Complex.ofReal_re]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  definite X := by
    obtain ⟨κ, _, b, _, d, hb, rfl⟩ := exists_orthonormal_sum X
    intro h
    rw [piInner_self_sum hb, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _] at h
    refine Finset.sum_eq_zero fun p hp => ?_
    have : d p = 0 := by simpa using h p hp
    rw [this, zero_smul]
  add_left := piInner_add_left
  smul_left X Y c := piInner_smul_left c X Y

end HTCore

/-- The inner product of the algebraic tensor product, `⟪⨂ x, ⨂ y⟫ = ∏ ⟪x i, y i⟫`. -/
noncomputable abbrev HTCore.normed {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    NormedAddCommGroup (⨂[ℂ] i, E i) := (HTCore.piCore E).toNormedAddCommGroup

noncomputable abbrev HTCore.innerSpace {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    letI := HTCore.normed E
    InnerProductSpace ℂ (⨂[ℂ] i, E i) :=
  letI := HTCore.normed E
  InnerProductSpace.ofCore (HTCore.piCore E).toCore

namespace HTCore
variable {ι : Type} [Fintype ι] {E F : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

attribute [local instance] HTCore.normed HTCore.innerSpace

theorem inner_tprod (x y : ∀ i, E i) : ⟪PiTensorProduct.tprod ℂ x, PiTensorProduct.tprod ℂ y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ :=
  piInner_tprod x y

theorem norm_tprod (x : ∀ i, E i) : ‖PiTensorProduct.tprod ℂ x‖ = ∏ i, ‖x i‖ := by
  have h : ((‖PiTensorProduct.tprod ℂ x‖ ^ 2 : ℝ) : ℂ) = (((∏ i, ‖x i‖) ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (PiTensorProduct.tprod ℂ x)
    rw [inner_tprod] at h1
    push_cast
    rw [← Finset.prod_pow]
    simpa [inner_self_eq_norm_sq_to_K] using h1.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)).1 (Complex.ofReal_injective h)

/-! ### Operators -/

open scoped ComplexOrder in
omit [Fintype ι] in
/-- Entrywise products respect the order of positive semidefinite matrices. -/
theorem posSemidef_prod {κ : Type} (G H : ι → Matrix κ κ ℂ) (hH : ∀ i, (H i).PosSemidef) (hG : ∀ i, (G i).PosSemidef)
    (h : ∀ i, (G i - H i).PosSemidef) (s : Finset ι) (h1 : (Matrix.of fun _ _ => (1 : ℂ) : Matrix κ κ ℂ).PosSemidef) :
    (Matrix.of fun k l => ∏ i ∈ s, G i k l : Matrix κ κ ℂ).PosSemidef ∧
      ((Matrix.of fun k l => ∏ i ∈ s, G i k l) - (Matrix.of fun k l => ∏ i ∈ s, H i k l) : Matrix κ κ ℂ).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h1, by simpa using Matrix.PosSemidef.zero⟩
  | insert a s ha ih =>
    constructor
    · convert (hG a).hadamard ih.1 using 1
      ext k l
      simp [Finset.prod_insert ha]
    · convert ((h a).hadamard ih.1).add ((hH a).hadamard ih.2) using 1
      ext k l
      simp only [Matrix.sub_apply, Matrix.of_apply, Finset.prod_insert ha, Matrix.add_apply, Matrix.hadamard_apply]
      ring

open scoped ComplexOrder in
/-- The algebraic tensor product of bounded operators is bounded by the product of the norms. -/
theorem norm_map_le (A : ∀ i, E i →L[ℂ] F i) (X : ⨂[ℂ] i, E i) :
    ‖PiTensorProduct.map (fun i => (A i).toLinearMap) X‖ ≤ (∏ i, ‖A i‖) * ‖X‖ := by
  obtain ⟨n, c, x, rfl⟩ := exists_sum X
  let u : Fin n → ⨂[ℂ] i, E i := fun k => PiTensorProduct.tprod ℂ (x k)
  let v : Fin n → ⨂[ℂ] i, F i := fun k => PiTensorProduct.tprod ℂ fun i => A i (x k i)
  have hv : PiTensorProduct.map (fun i => (A i).toLinearMap) (∑ k, c k • PiTensorProduct.tprod ℂ (x k)) = ∑ k, c k • v k := by
    simp [v]
  have hone : (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
    convert Matrix.posSemidef_gram ℂ (fun _ : Fin n => (1 : ℂ)) using 1
    ext k l
    simp
  have key := (posSemidef_prod (fun i => ‖A i‖ ^ 2 • Matrix.gram ℂ fun k => x k i) (fun i => Matrix.gram ℂ (A i ∘ fun k => x k i))
    (fun i => Matrix.posSemidef_gram ℂ _) (fun i => (Matrix.posSemidef_gram ℂ _).smul (sq_nonneg _))
    (fun i => Matrix.posSemidef_opNorm_smul_gram_sub_gram _ _) Finset.univ hone).2
  have h1 : (Matrix.of fun k l => ∏ i, (‖A i‖ ^ 2 • Matrix.gram ℂ fun k => x k i) k l : Matrix (Fin n) (Fin n) ℂ) =
      ((∏ i, ‖A i‖) ^ 2 : ℝ) • Matrix.gram ℂ u := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.gram_apply, u, inner_tprod, Complex.real_smul, Finset.prod_mul_distrib]
    push_cast
    rw [Finset.prod_pow]
  have h2 : (Matrix.of fun k l => ∏ i, (Matrix.gram ℂ (A i ∘ fun k => x k i)) k l : Matrix (Fin n) (Fin n) ℂ) = Matrix.gram ℂ v := by
    ext k l
    simp [v, inner_tprod]
  rw [h1, h2] at key
  have h3 := key.re_dotProduct_nonneg c
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Matrix.star_dotProduct_gram_mulVec,
    Matrix.star_dotProduct_gram_mulVec, map_sub, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  rw [hv]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _) (norm_nonneg _))
  rw [mul_pow]
  have h4 : (0 : ℝ) ≤ (∏ i, ‖A i‖) ^ 2 * ‖∑ k, c k • u k‖ ^ 2 - ‖∑ k, c k • v k‖ ^ 2 := by
    rw [RCLike.smul_re] at h3
    exact_mod_cast h3
  linarith

/-- The product vector as a continuous multilinear map. -/
noncomputable def tprodL (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    ContinuousMultilinearMap ℂ E (⨂[ℂ] i, E i) :=
  (PiTensorProduct.tprod ℂ).mkContinuous 1 fun x => by rw [norm_tprod, one_mul]

end HTCore

end IsingCompleteness
