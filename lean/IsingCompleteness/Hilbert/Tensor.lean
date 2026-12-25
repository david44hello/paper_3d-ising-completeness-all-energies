-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import IsingCompleteness.Hilbert.TensorCore

/-!
# The Hilbert tensor product of a finite family of Hilbert spaces
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace TensorProduct
open Filter

section
variable {ι : Type} [Fintype ι]

/-- The inner product of the algebraic tensor product, `⟪⨂ x, ⨂ y⟫ = ∏ ⟪x i, y i⟫`. -/
noncomputable instance HT.instNormed (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    NormedAddCommGroup (⨂[ℂ] i, E i) := HTCore.normed E

noncomputable instance HT.instInner (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    InnerProductSpace ℂ (⨂[ℂ] i, E i) := HTCore.innerSpace E

/-- The Hilbert tensor product. -/
abbrev HT (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] : Type :=
  UniformSpace.Completion (⨂[ℂ] i, E i)

namespace HT
variable {E F G : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]

/-- The product vector `x₁ ⊗ ⋯ ⊗ x_n`. -/
noncomputable def tp (x : ∀ i, E i) : HT E := ((PiTensorProduct.tprod ℂ x : ⨂[ℂ] i, E i) : UniformSpace.Completion (⨂[ℂ] i, E i))

theorem inner_tp (x y : ∀ i, E i) : ⟪tp x, tp y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ := by
  rw [tp, tp, UniformSpace.Completion.inner_coe]
  exact HTCore.inner_tprod x y

theorem norm_tp (x : ∀ i, E i) : ‖tp x‖ = ∏ i, ‖x i‖ := by
  rw [tp, UniformSpace.Completion.norm_coe]
  exact HTCore.norm_tprod x

/-- The inclusion of the algebraic tensor product. -/
noncomputable def coeL (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] : (⨂[ℂ] i, E i) →L[ℂ] HT E :=
  UniformSpace.Completion.toComplL

/-- The product vector as a continuous multilinear map. -/
noncomputable def tpL (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    ContinuousMultilinearMap ℂ E (HT E) :=
  (coeL E).compContinuousMultilinearMap (HTCore.tprodL E)

theorem tp_update_add [DecidableEq ι] (x : ∀ i, E i) (i : ι) (a b : E i) :
    tp (Function.update x i (a + b)) = tp (Function.update x i a) + tp (Function.update x i b) :=
  (tpL E).map_update_add x i a b

theorem tp_update_smul [DecidableEq ι] (x : ∀ i, E i) (i : ι) (c : ℂ) (a : E i) :
    tp (Function.update x i (c • a)) = c • tp (Function.update x i a) :=
  (tpL E).map_update_smul x i c a

theorem continuous_tp : Continuous (tp : (∀ i, E i) → HT E) := (tpL E).cont

theorem dense_tp : (Submodule.span ℂ (Set.range (tp : (∀ i, E i) → HT E))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine (UniformSpace.Completion.denseRange_coe (α := ⨂[ℂ] i, E i)).mono ?_
  rintro _ ⟨X, rfl⟩
  obtain ⟨n, c, x, rfl⟩ := HTCore.exists_sum X
  have : ((∑ k, c k • PiTensorProduct.tprod ℂ (x k) : ⨂[ℂ] i, E i) : UniformSpace.Completion (⨂[ℂ] i, E i)) = ∑ k, c k • tp (x k) := by
    change coeL E _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x k, rfl⟩)

/-- Product vectors of vectors from dense subspaces are total. -/
theorem dense_tp_of (V : ∀ i, Submodule ℂ (E i)) (hV : ∀ i, (V i).topologicalClosure = ⊤) :
    (Submodule.span ℂ {v : HT E | ∃ x : ∀ i, E i, (∀ i, x i ∈ V i) ∧ v = tp x}).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← dense_tp]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ closure (Set.univ.pi fun i => (V i : Set (E i))) := by
    rw [closure_pi_set]
    intro i _
    have : x i ∈ (V i).topologicalClosure := by rw [hV i]; trivial
    exact this
  refine closure_mono ?_ (map_mem_closure continuous_tp hx (t := {v : HT E | ∃ x : ∀ i, E i, (∀ i, x i ∈ V i) ∧ v = tp x}) ?_)
  · exact Submodule.subset_span
  · exact fun y hy => ⟨y, fun i => hy i trivial, rfl⟩

theorem ext_clm {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {A B : HT E →L[ℂ] X} (h : ∀ x, A (tp x) = B (tp x)) : A = B :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 dense_tp) (by rintro _ ⟨x, rfl⟩; exact h x)

theorem denseRange_coeL : DenseRange (coeL E).toLinearMap :=
  UniformSpace.Completion.denseRange_coe

theorem map_bound (A : ∀ i, E i →L[ℂ] F i) (X : ⨂[ℂ] i, E i) :
    ‖((coeL F).toLinearMap ∘ₗ PiTensorProduct.map fun i => (A i).toLinearMap) X‖ ≤
      (∏ i, ‖A i‖) * ‖(coeL E).toLinearMap X‖ := by
  change ‖((PiTensorProduct.map (fun i => (A i).toLinearMap) X : ⨂[ℂ] i, F i) : UniformSpace.Completion (⨂[ℂ] i, F i))‖ ≤
    (∏ i, ‖A i‖) * ‖(X : UniformSpace.Completion (⨂[ℂ] i, E i))‖
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact HTCore.norm_map_le A X

/-- The tensor product of bounded operators. -/
noncomputable def map (A : ∀ i, E i →L[ℂ] F i) : HT E →L[ℂ] HT F :=
  ((coeL F).toLinearMap ∘ₗ PiTensorProduct.map fun i => (A i).toLinearMap).extendOfNorm
    (coeL E).toLinearMap

theorem map_tp (A : ∀ i, E i →L[ℂ] F i) (x : ∀ i, E i) : map A (tp x) = tp fun i => A i (x i) := by
  refine (LinearMap.extendOfNorm_eq denseRange_coeL ⟨_, map_bound A⟩ (PiTensorProduct.tprod ℂ x)).trans ?_
  rw [LinearMap.comp_apply, PiTensorProduct.map_tprod]
  rfl

theorem map_comp (B : ∀ i, F i →L[ℂ] G i) (A : ∀ i, E i →L[ℂ] F i) : (map B).comp (map A) = map fun i => (B i).comp (A i) :=
  ext_clm fun x => by simp [map_tp]

theorem map_id : map (fun i => ContinuousLinearMap.id ℂ (E i)) = ContinuousLinearMap.id ℂ (HT E) :=
  ext_clm fun x => by simp [map_tp]

theorem norm_map_le (A : ∀ i, E i →L[ℂ] F i) : ‖map A‖ ≤ ∏ i, ‖A i‖ :=
  LinearMap.opNorm_extendOfNorm_le denseRange_coeL (Finset.prod_nonneg fun _ _ => norm_nonneg _) (map_bound A)

/-- Two bounded operators agree if their matrix elements between product vectors agree. -/
theorem ext_inner {A B : HT E →L[ℂ] HT F} (h : ∀ x y, ⟪tp y, A (tp x)⟫_ℂ = ⟪tp y, B (tp x)⟫_ℂ) : A = B := by
  refine ext_clm fun x => ?_
  have h1 : innerSL ℂ (A (tp x)) = innerSL ℂ (B (tp x)) := ext_clm fun y => by
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_conj_symm, h x y, inner_conj_symm]
  exact innerSL_inj.1 h1

theorem adjoint_map [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] (A : ∀ i, E i →L[ℂ] F i) :
    ContinuousLinearMap.adjoint (map A) = map fun i => ContinuousLinearMap.adjoint (A i) :=
  ext_inner fun x y => by simp [ContinuousLinearMap.adjoint_inner_right, map_tp, inner_tp]

theorem norm_map_of_isometry (A : ∀ i, E i →L[ℂ] F i) (h : ∀ i x, ‖A i x‖ = ‖x‖) (x : HT E) : ‖map A x‖ = ‖x‖ := by
  have key : ∀ x y : HT E, ⟪map A x, map A y⟫_ℂ = ⟪x, y⟫_ℂ := by
    have hA : ∀ i (a b : E i), ⟪A i a, A i b⟫_ℂ = ⟪a, b⟫_ℂ := fun i =>
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (A i)).1 (h i)
    have h1 : ∀ x y, ⟪map A (tp x), map A y⟫_ℂ = ⟪tp x, y⟫_ℂ := fun x y => by
      have : (innerSL ℂ (map A (tp x))).comp (map A) = innerSL ℂ (tp x) := ext_clm fun y => by
        simp [map_tp, inner_tp, hA]
      simpa using congrArg (fun T => T y) this
    intro x y
    have : (innerSL ℂ (map A y)).comp (map A) = innerSL ℂ y := ext_clm fun x => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [← inner_conj_symm, h1, inner_conj_symm]
    rw [← inner_conj_symm, ← inner_conj_symm x]
    exact congrArg _ (by simpa using congrArg (fun T => T x) this)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), key, inner_self_eq_norm_sq]

theorem map_update_add [DecidableEq ι] (A : ∀ i, E i →L[ℂ] F i) (i : ι) (B C : E i →L[ℂ] F i) :
    map (Function.update A i (B + C)) = map (Function.update A i B) + map (Function.update A i C) :=
  ext_clm fun x => by
    have h : ∀ T : E i →L[ℂ] F i, (fun j => Function.update A i T j (x j)) = Function.update (fun j => A j (x j)) i (T (x i)) := fun T => by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [_root_.add_apply, map_tp, map_tp, map_tp, h, h, h, _root_.add_apply, tp_update_add]

theorem map_update_smul [DecidableEq ι] (A : ∀ i, E i →L[ℂ] F i) (i : ι) (c : ℂ) (B : E i →L[ℂ] F i) :
    map (Function.update A i (c • B)) = c • map (Function.update A i B) :=
  ext_clm fun x => by
    have h : ∀ T : E i →L[ℂ] F i, (fun j => Function.update A i T j (x j)) = Function.update (fun j => A j (x j)) i (T (x i)) := fun T => by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [_root_.smul_apply, map_tp, map_tp, h, h, _root_.smul_apply, tp_update_smul]

/-- `map` as a multilinear map of the operators. -/
noncomputable def mapMulti (E F : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (F i)] : MultilinearMap ℂ (fun i => E i →L[ℂ] F i) (HT E →L[ℂ] HT F) where
  toFun A := map A
  map_update_add' A i B C := map_update_add A i B C
  map_update_smul' A i c B := map_update_smul A i c B

theorem tendsto_aux {X : Type} {l : Filter X} (A : ∀ i, X → E i →L[ℂ] F i) (B : ∀ i, E i →L[ℂ] F i) (C : ℝ) (hC : ∀ i t, ‖A i t‖ ≤ C)
    (h : ∀ i x, Tendsto (fun t => A i t x) l (nhds (B i x))) (v : HT E) : Tendsto (fun t => map (fun i => A i t) v) l (nhds (map B v)) := by
  have hbd : ∀ t, ‖map fun i => A i t‖ ≤ |C| ^ Fintype.card ι := fun t => by
    refine (norm_map_le _).trans ((Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i t).trans (le_abs_self C)).trans ?_)
    simp
  have heq : Equicontinuous fun t => (map (fun i => A i t) : HT E → HT F) :=
    (_root_.LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (|C| ^ Fintype.card ι)) fun t =>
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (by
        rw [Real.coe_toNNReal _ (pow_nonneg (abs_nonneg C) _)]; exact hbd t)).equicontinuous
  let W : Submodule ℂ (HT E) :=
    { carrier := {v | Tendsto (fun t => map (fun i => A i t) v) l (nhds (map B v))}
      add_mem' := fun {v w} hv hw => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact hv.add hw
      zero_mem' := by simpa using tendsto_const_nhds
      smul_mem' := fun c v hv => by
        simp only [Set.mem_ofPred_eq, map_smul] at *
        exact hv.const_smul c }
  have hW : IsClosed (W : Set (HT E)) := heq.isClosed_setOfPred_tendsto (map B).continuous
  have htop : (⊤ : Submodule ℂ (HT E)) ≤ W := by
    rw [← dense_tp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hW
    rintro _ ⟨x, rfl⟩
    change Tendsto (fun t => map (fun i => A i t) (tp x)) l (nhds (map B (tp x)))
    simp only [map_tp]
    exact (continuous_tp.tendsto _).comp (tendsto_pi_nhds.2 fun i => h i (x i))
  exact htop (Submodule.mem_top (x := v))

/-- Strong continuity of the tensor product of bounded families. -/
theorem continuous_map_apply {X : Type} [TopologicalSpace X] (A : ∀ i, X → E i →L[ℂ] F i) (C : ℝ) (hC : ∀ i t, ‖A i t‖ ≤ C)
    (h : ∀ i x, Continuous fun t => A i t x) (v : HT E) : Continuous fun t => map (fun i => A i t) v :=
  continuous_iff_continuousAt.2 fun t => tendsto_aux A (fun i => A i t) C hC (fun i x => (h i x).tendsto t) v

theorem tendsto_map_apply {X : Type} {l : Filter X} (A : ∀ i, X → E i →L[ℂ] F i) (B : ∀ i, E i →L[ℂ] F i) (C : ℝ) (hC : ∀ i t, ‖A i t‖ ≤ C)
    (h : ∀ i x, Tendsto (fun t => A i t x) l (nhds (B i x))) (v : HT E) : Tendsto (fun t => map (fun i => A i t) v) l (nhds (map B v)) :=
  tendsto_aux A B C hC h v

theorem map_nonneg [∀ i, CompleteSpace (E i)] (A : ∀ i, E i →L[ℂ] E i) (h : ∀ i, (A i).IsPositive) : (map A).IsPositive := by
  choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (ContinuousLinearMap.nonneg_iff_isPositive.2 (h i))
  have h1 : map A = (ContinuousLinearMap.adjoint (map B)).comp (map B) := by
    rw [adjoint_map, map_comp]
    exact congrArg map (funext hB)
  rw [h1]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- Two total families with the same Gram matrix are related by one unitary. -/
theorem exists_unitary {α H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : α → H) (v : α → K) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) (h : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪u a, u b⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ a, U (u a) = v a := by
  have hd : ∀ {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] (w : α → M),
      (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤ → DenseRange (Finsupp.linearCombination ℂ w) := fun w hw => by
    rw [← Finsupp.range_linearCombination, ← Submodule.dense_iff_topologicalClosure_eq_top] at hw
    exact hw
  have hn : ∀ c : α →₀ ℂ, ‖Finsupp.linearCombination ℂ v (LinearEquiv.refl ℂ (α →₀ ℂ) c)‖ = ‖Finsupp.linearCombination ℂ u c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [LinearEquiv.refl_apply, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  refine ⟨(LinearEquiv.refl ℂ (α →₀ ℂ)).extendOfIsometry _ _ (hd u hu) (hd v hv) hn, fun a => ?_⟩
  have := (LinearEquiv.refl ℂ (α →₀ ℂ)).extendOfIsometry_eq _ _ (hd u hu) (hd v hv) hn (Finsupp.single a 1)
  simpa using this

theorem exists_unique [Unique ι] [∀ i, CompleteSpace (E i)] : ∃ U : HT E ≃ₗᵢ[ℂ] E default, ∀ x, U (tp x) = x default := by
  refine exists_unitary (tp : (∀ i, E i) → HT E) (fun x => x default) dense_tp ?_ fun x y => ?_
  · have : Set.range (fun x : ∀ i, E i => x default) = Set.univ := by
      classical
      exact Set.range_eq_univ.2 fun a => ⟨Function.update 0 default a, by simp⟩
    rw [this, Submodule.span_univ]
    exact top_unique (Submodule.le_topologicalClosure _)
  · rw [inner_tp, Fintype.prod_unique]

/-- One factor is the space itself. -/
noncomputable def unique [Unique ι] [∀ i, CompleteSpace (E i)] : HT E ≃ₗᵢ[ℂ] E default := exists_unique.choose

theorem unique_tp [Unique ι] [∀ i, CompleteSpace (E i)] (x : ∀ i, E i) : unique (tp x) = x default :=
  exists_unique.choose_spec x

theorem exists_reindex {κ : Type} [Fintype κ] (e : κ ≃ ι) : ∃ U : HT E ≃ₗᵢ[ℂ] HT fun j => E (e j), ∀ x, U (tp x) = tp fun j => x (e j) := by
  refine exists_unitary (tp : (∀ i, E i) → HT E) (fun x => tp fun j => x (e j)) dense_tp ?_ fun x y => ?_
  · have : Set.range (fun x : ∀ i, E i => (tp fun j => x (e j) : HT fun j => E (e j))) = Set.range (tp : (∀ j, E (e j)) → _) :=
      (Equiv.piCongrLeft E e).symm.surjective.range_comp (tp : (∀ j, E (e j)) → HT fun j => E (e j))
    rw [this, dense_tp]
  · rw [inner_tp, inner_tp]
    exact e.prod_comp fun i => ⟪x i, y i⟫_ℂ

/-- The names of the factors do not matter. -/
noncomputable def reindex {κ : Type} [Fintype κ] (e : κ ≃ ι) : HT E ≃ₗᵢ[ℂ] HT fun j => E (e j) := (exists_reindex e).choose

theorem reindex_tp {κ : Type} [Fintype κ] (e : κ ≃ ι) (x : ∀ i, E i) : reindex e (tp x) = tp fun j => x (e j) :=
  (exists_reindex e).choose_spec x

end HT
end

end IsingCompleteness
