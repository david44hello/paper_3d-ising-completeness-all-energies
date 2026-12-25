-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainFock

/-!
# Conjugate linear isometries

1. `Cj H` is the space `H` with the conjugate multiplication and the conjugate scalar product.
2. A family of vectors with the conjugate scalar products of a total family defines a conjugate linear isometry.
3. A conjugate linear involution `θ` of `h` turns a Fock space `F` over `h` into another one: the conjugate space of `F` with the vectors `prod n (θ ∘ x)`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.Incoming
open scoped BigOperators InnerProductSpace
open Filter

/-- The space `H` with the conjugate multiplication and the conjugate scalar product. -/
def Cj (H : Type) : Type := H

namespace Cj
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector as a vector of the conjugate space. -/
def mk (x : H) : Cj H := x

/-- A vector of the conjugate space as a vector. -/
def out (x : Cj H) : H := x

noncomputable instance : NormedAddCommGroup (Cj H) := inferInstanceAs (NormedAddCommGroup H)

instance [h : CompleteSpace H] : CompleteSpace (Cj H) := h

noncomputable instance instModule : Module ℂ (Cj H) := Module.compHom H (starRingEnd ℂ)

lemma smul_mk (c : ℂ) (x : H) : c • mk x = mk ((starRingEnd ℂ) c • x) := rfl

lemma out_smul (c : ℂ) (x : Cj H) : out (c • x) = (starRingEnd ℂ) c • out x := rfl

omit [InnerProductSpace ℂ H] in
lemma norm_out (x : Cj H) : ‖out x‖ = ‖x‖ := rfl

noncomputable instance instNormedSpace : NormedSpace ℂ (Cj H) where
  norm_smul_le c x := by
    rw [← norm_out, out_smul, norm_smul, RCLike.norm_conj, norm_out]

noncomputable instance instInner : InnerProductSpace ℂ (Cj H) where
  inner x y := ⟪out y, out x⟫_ℂ
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) (out x)
  conj_inner_symm x y := inner_conj_symm (𝕜 := ℂ) (out y) (out x)
  add_left x y z := inner_add_right (𝕜 := ℂ) (out z) (out x) (out y)
  smul_left x y r := inner_smul_right (𝕜 := ℂ) (out y) (out x) ((starRingEnd ℂ) r)

/-- Total sets are total in the conjugate space. -/
lemma dense_span {s : Set H} {s' : Set (Cj H)} (hs : ∀ x ∈ s, mk x ∈ s') (h : (Submodule.span ℂ s).topologicalClosure = ⊤) :
    (Submodule.span ℂ s').topologicalClosure = ⊤ := by
  let M : Submodule ℂ (Cj H) := (Submodule.span ℂ s').topologicalClosure
  let M' : Submodule ℂ H :=
    { carrier := {x | mk x ∈ M}
      add_mem' := fun {x y} hx hy => M.add_mem (x := mk x) (y := mk y) hx hy
      zero_mem' := M.zero_mem
      smul_mem' := fun c x hx => by
        have h1 : (starRingEnd ℂ) c • mk x ∈ M := M.smul_mem ((starRingEnd ℂ) c) hx
        rw [smul_mk, Complex.conj_conj] at h1
        exact h1 }
  have hc0 : IsClosed (M : Set (Cj H)) := Submodule.isClosed_topologicalClosure _
  have hc : IsClosed (M' : Set H) := hc0
  have h1 : Submodule.span ℂ s ≤ M' := Submodule.span_le.2 fun x hx => by
    have h2 : mk x ∈ M := Submodule.le_topologicalClosure _ (Submodule.subset_span (hs x hx))
    exact h2
  have h2 := Submodule.topologicalClosure_minimal _ h1 hc
  rw [h] at h2
  exact eq_top_iff.2 fun x _ => h2 (Submodule.mem_top (x := out x))

end Cj

section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A conjugate linear isometry as a linear isometry of the conjugate space. -/
noncomputable def ofAnti (Θ : H →ₛₗᵢ[starRingEnd ℂ] K) : Cj H →ₗᵢ[ℂ] K where
  toFun x := Θ (Cj.out x)
  map_add' x y := map_add Θ (Cj.out x) (Cj.out y)
  map_smul' c x := by
    rw [Cj.out_smul, LinearIsometry.map_smulₛₗ, Complex.conj_conj]; rfl
  norm_map' x := Θ.norm_map (Cj.out x)

/-- A linear isometry of the conjugate space as a conjugate linear isometry. -/
noncomputable def toAnti (W : Cj H →ₗᵢ[ℂ] K) : H →ₛₗᵢ[starRingEnd ℂ] K where
  toFun x := W (Cj.mk x)
  map_add' x y := map_add W (Cj.mk x) (Cj.mk y)
  map_smul' c x := by
    have h : Cj.mk (c • x) = (starRingEnd ℂ) c • Cj.mk x := by rw [Cj.smul_mk, Complex.conj_conj]
    rw [h, map_smul]
  norm_map' x := W.norm_map (Cj.mk x)

lemma anti_inner (Θ : H →ₛₗᵢ[starRingEnd ℂ] K) (x y : H) : ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ :=
  (ofAnti Θ).inner_map_map (Cj.mk x) (Cj.mk y)

/-- A conjugate linear isometry after a linear isometry of the conjugate space is linear. -/
noncomputable def antiComp {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] (Θ : K →ₛₗᵢ[starRingEnd ℂ] L) (W : Cj H →ₗᵢ[ℂ] K) : H →ₗᵢ[ℂ] L where
  toFun x := Θ (toAnti W x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [LinearIsometry.map_smulₛₗ, LinearIsometry.map_smulₛₗ, Complex.conj_conj]; rfl
  norm_map' x := (Θ.norm_map _).trans ((toAnti W).norm_map x)

/-- A family of vectors `v` with the conjugate scalar products of a total family `u` defines a conjugate linear isometry. -/
theorem exists_anti_of_gram {α : Type} [CompleteSpace H] [CompleteSpace K] (u : α → H) (v : α → K) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (huv : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪u b, u a⟫_ℂ) : ∃ Θ : H →ₛₗᵢ[starRingEnd ℂ] K, ∀ a, Θ (u a) = v a := by
  have h1 : (Submodule.span ℂ (Set.range fun a => Cj.mk (u a))).topologicalClosure = ⊤ := Cj.dense_span (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩) hu
  obtain ⟨W, hW, -⟩ := exists_isometry_of_gram (fun a => Cj.mk (u a)) v h1 huv
  exact ⟨toAnti W, hW⟩

end

section
variable {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- The conjugate Fock space. -/
noncomputable def conjFock (F : BosonFock h) (θ : h →ₛₗᵢ[starRingEnd ℂ] h) (hθ : ∀ x, θ (θ x) = x) : BosonFock h where
  space := Cj F.space
  prod n :=
    { toFun := fun x => Cj.mk (F.prod n fun i => θ (x i))
      map_update_add' := by
        intro _ x i a b
        have e : ∀ c, (fun j => θ (Function.update x i c j)) = Function.update (fun j => θ (x j)) i (θ c) := fun c => Function.comp_update θ x i c
        rw [e, e, e, map_add, MultilinearMap.map_update_add]
        rfl
      map_update_smul' := by
        intro _ x i c a
        have e : ∀ c, (fun j => θ (Function.update x i c j)) = Function.update (fun j => θ (x j)) i (θ c) := fun c => Function.comp_update θ x i c
        rw [e, e, LinearIsometry.map_smulₛₗ, MultilinearMap.map_update_smul]
        rfl }
  inner_prod n x y := by
    change ⟪F.prod n fun i => θ (y i), F.prod n fun i => θ (x i)⟫_ℂ = _
    rw [F.inner_prod]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
    refine Fintype.prod_equiv π _ _ fun i => ?_
    rw [anti_inner]
    simp
  inner_ne n k x y hnk := F.inner_ne k n _ _ hnk.symm
  dense := by
    refine Cj.dense_span ?_ F.dense
    rintro _ ⟨n, x, rfl⟩
    refine ⟨n, fun i => θ (x i), ?_⟩
    change Cj.mk _ = Cj.mk (F.prod n fun i => θ (θ (x i)))
    simp only [hθ]

lemma conjFock_prod (F : BosonFock h) (θ : h →ₛₗᵢ[starRingEnd ℂ] h) (hθ : ∀ x, θ (θ x) = x) (n : ℕ) (x : Fin n → h) :
    (conjFock F θ hθ).prod n (fun i => θ (x i)) = Cj.mk (F.prod n x) := by
  change Cj.mk (F.prod n fun i => θ (θ (x i))) = _
  simp only [hθ]

end

end IsingCompleteness.VelMain.Incoming
