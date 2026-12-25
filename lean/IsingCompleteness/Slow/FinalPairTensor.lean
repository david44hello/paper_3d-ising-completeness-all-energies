-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalLocFam
public import IsingCompleteness.Velocity.OutTensor

/-!
# The conditional expectation of a product of regions is a tensor product

`cell Em D` is the operator `V* E_D V` in one factor, `V` the embedding of the space of the theory. The form of the conditional expectation on a product of regions, one for every factor, is the form of the tensor product of the operators `cell Em (D i)`.
So sums over the lattice points of all factors are tensor products of sums in one factor, and inequalities between positive operators in one factor give inequalities for the tensor products.
-/

@[expose] public section

namespace IsingCompleteness.FPair
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter VelMain Emb
open Fin6 hiding vec

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### On the lattice -/

section
variable {S : ScalingSequence} {k : ℕ} {ι : Type} [Fintype ι]

theorem inner_prodF {F G : ι → Spins → ℂ} (hF : ∀ i, Measurable (F i)) (hFb : ∀ i, ∃ M : ℝ, ∀ σ, ‖F i σ‖ ≤ M) (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) :
    ⟪vec S k (prodF F), vec S k (prodF G)⟫_ℂ = ∏ i, ∫ σ, star (F i σ) * G i σ ∂(S.μ k) := by
  rw [inner_vec (memLp_of_bdd (prodF_measurable hF) (prodF_bdd hFb)) (memLp_of_bdd (prodF_measurable hG) (prodF_bdd hGb)), ← integral_prodF (S := S) (k := k) fun i σ => star (F i σ) * G i σ]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [prodF, star_prod, Finset.prod_mul_distrib]

/-- The form of the conditional expectation on a product of regions, for products of functions of one copy. -/
theorem inner_EB_prodF (D : ι → Set Plane) {F G : ι → Spins → ℂ} (hF : ∀ i, Measurable (F i)) (hFb : ∀ i, ∃ M : ℝ, ∀ σ, ‖F i σ‖ ≤ M) (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) :
    ⟪vec S k (prodF F), S.EB k (prodReg D) (vec S k (prodF G))⟫_ℂ = ∏ i, ⟪vec S k (prodF fun _ : Unit => F i), S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => G i))⟫_ℂ := by
  choose g hg hgb h using fun i => exists_mean (S := S) (k := k) (rowOn (S.R k) (D i)) (hG i) (hGb i)
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).mono (spins_le _) le_rfl
  rw [EB_prodF_reg D hG hGb hg hgb h, inner_prodF hF hFb hgm hgb]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [EB_prodF_reg (fun _ : Unit => D i) (fun _ => hG i) (fun _ => hGb i) (fun _ => hg i) (fun _ => hgb i) fun _ => h i,
    inner_prodF (fun _ : Unit => hF i) (fun _ => hFb i) (fun _ => hgm i) fun _ => hgb i, Fintype.prod_unique]

end

/-! ### The conditional expectations on the ultraproduct -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem KE_inner (B : Set (ι × Plane)) (f g : S.KK ω ι) : ⟪S.KE ω B f, g⟫_ℂ = ⟪f, S.KE ω B g⟫_ℂ := by
  conv_lhs => rw [← ContinuousLinearMap.isSelfAdjoint_iff'.1 (LimB.KE_selfAdjoint S B)]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem KE_left {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : S.KE ω A (S.KE ω B f) = S.KE ω A f := LimB.KE_apply S h f

theorem KE_right {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : S.KE ω B (S.KE ω A f) = S.KE ω A f := LimB.KE_apply' S h f

theorem KE_idem (B : Set (ι × Plane)) (f : S.KK ω ι) : S.KE ω B (S.KE ω B f) = S.KE ω B f := KE_left subset_rfl f

theorem KE_apply_le (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖S.KE ω B f‖ ≤ ‖f‖ := LimB.norm_KE_apply_le S B f

theorem KE_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : ‖S.KE ω A f‖ ≤ ‖S.KE ω B f‖ := by
  rw [← KE_left h]; exact KE_apply_le _ _

/-- The conditional expectation on the empty region vanishes on vectors orthogonal to the constants. -/
theorem KE_empty_zero (f : S.KK ω ι) (hf : ⟪Ultra.mk ω (S.oneN ι), f⟫_ℂ = 0) : S.KE ω (∅ : Set (ι × Plane)) f = 0 := by
  have hb1 : Ultra.Bdd (S.oneN ι) := ⟨1, fun k => by
    have h := RowsAux.inner_oneN_oneN S (ι := ι) k
    have h1 : ‖⟪S.oneN ι k, S.oneN ι k⟫_ℂ‖ = ‖S.oneN ι k‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h, norm_one] at h1
    nlinarith [norm_nonneg (S.oneN ι k)]⟩
  have key : ∀ f : S.KK ω ι, S.KE ω (∅ : Set (ι × Plane)) f = ⟪Ultra.mk ω (S.oneN ι), f⟫_ℂ • Ultra.mk ω (S.oneN ι) := by
    have hcl' : IsClosed {f : S.KK ω ι | S.KE ω (∅ : Set (ι × Plane)) f = ⟪Ultra.mk ω (S.oneN ι), f⟫_ℂ • Ultra.mk ω (S.oneN ι)} := isClosed_eq (ContinuousLinearMap.continuous _) (by fun_prop)
    refine fun f => Ultra.induction_mk hcl' (fun x hx => ?_) f
    have hcl : IsClosed {g : S.KK ω ι | ⟪g, S.KE ω (∅ : Set (ι × Plane)) (Ultra.mk ω x)⟫_ℂ = ⟪g, ⟪Ultra.mk ω (S.oneN ι), Ultra.mk ω x⟫_ℂ • Ultra.mk ω (S.oneN ι)⟫_ℂ} := isClosed_eq (by fun_prop) (by fun_prop)
    refine ext_inner_left ℂ fun g => Ultra.induction_mk hcl (fun y hy => ?_) g
    have hoE := VelMain.opBdd_EB (S := S) (∅ : Set (ι × Plane))
    unfold ScalingSequence.KE
    rw [Ultra.map_mk _ hoE x hx, inner_smul_right]
    refine tendsto_nhds_unique (Ultra.inner_mk y _ hy (hoE.apply hx)) ?_
    refine ((Ultra.inner_mk _ x hb1 hx).mul (Ultra.inner_mk y _ hy hb1)).congr fun k => ?_
    rw [EB_empty, inner_smul_right]
  rw [key, hf, zero_smul]

end

/-! ### In the limit -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]

theorem tendsto_inner_cop (E : Set (ι × Plane)) (A B : ι → LocalFunctional) :
    Tendsto (fun k => ⟪vec S k (prodF fun i => locF S (A i) k), S.EB k E (vec S k (prodF fun i => locF S (B i) k))⟫_ℂ) (ω : Filter ℕ)
      (nhds ⟪Em.emb ι (HT.tp fun i => T.vecOf (A i)), S.KE ω E (Em.emb ι (HT.tp fun i => T.vecOf (B i)))⟫_ℂ) := by
  have hoB : Ultra.OpBdd fun k => S.EB (ι := ι) k E := VelMain.opBdd_EB E
  have h1 : S.KE ω E (Em.emb ι (HT.tp fun i => T.vecOf (B i))) = Ultra.mk ω fun k => S.EB k E ((cop B).rowVec S k) := by
    rw [emb_tp_vecOf]
    exact Ultra.map_mk _ hoB _ (rowVec_bdd (cop B))
  have h2 := Ultra.inner_mk (ω := ω) _ _ (rowVec_bdd (S := S) (cop A)) (hoB.apply (rowVec_bdd (S := S) (cop B)))
  rw [← h1, ← emb_tp_vecOf Em A] at h2
  refine h2.congr fun k => ?_
  rw [EB_rowVec_cop, cop_rowVec]
  have h3 := (EB_comp_of_subset S (ι := ι) k E Set.univ (Set.subset_univ _)).2
  have h4 := congrArg (fun L : S.L2 ι k →L[ℂ] S.L2 ι k => L (vec S k (prodF fun i => locF S (B i) k))) h3
  have h5 : ∀ x y : S.L2 ι k, ⟪S.EB k Set.univ x, y⟫_ℂ = ⟪x, S.EB k Set.univ y⟫_ℂ := fun x y => (EB_isSelfAdjoint S k Set.univ).isSymmetric x y
  rw [h5]
  exact congrArg _ h4

/-- The form of the conditional expectation on a product of regions, for product vectors. -/
theorem inner_KE_tp (hω : (ω : Filter ℕ) ≤ atTop) (D : ι → Set Plane) (x y : ι → T.H) :
    ⟪Em.emb ι (HT.tp x), S.KE ω (prodReg D) (Em.emb ι (HT.tp y))⟫_ℂ = ∏ i, ⟪Em.emb Unit (up T (x i)), S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (y i)))⟫_ℂ := by
  have hd : DenseRange (Pi.map fun _ : ι => T.vecOf) := DenseRange.piMap fun _ => dense_vecOf T
  have hdd := hd.prodMap hd
  have h1 : Continuous fun p : (ι → T.H) × (ι → T.H) => ⟪Em.emb ι (HT.tp p.1), S.KE ω (prodReg D) (Em.emb ι (HT.tp p.2))⟫_ℂ :=
    ((Em.emb ι).continuous.comp (HT.continuous_tp.comp continuous_fst)).inner ((S.KE ω (prodReg D)).continuous.comp ((Em.emb ι).continuous.comp (HT.continuous_tp.comp continuous_snd)))
  have h2 : Continuous fun p : (ι → T.H) × (ι → T.H) => ∏ i, ⟪Em.emb Unit (up T (p.1 i)), S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (p.2 i)))⟫_ℂ :=
    continuous_finsetProd _ fun i _ => ((Em.emb Unit).continuous.comp ((up T).continuous.comp ((continuous_apply i).comp continuous_fst))).inner
      ((S.KE ω _).continuous.comp ((Em.emb Unit).continuous.comp ((up T).continuous.comp ((continuous_apply i).comp continuous_snd))))
  refine congrFun (Continuous.ext_on hdd h1 h2 ?_) (x, y)
  rintro _ ⟨⟨A, B⟩, rfl⟩
  have h3 := tendsto_inner_cop Em (prodReg D) A B
  have h4 : Tendsto (fun k => ∏ i, ⟪vec S k (prodF fun _ : Unit => locF S (A i) k), S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => locF S (B i) k))⟫_ℂ) (ω : Filter ℕ)
      (nhds (∏ i, ⟪Em.emb Unit (HT.tp fun _ : Unit => T.vecOf (A i)), S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (HT.tp fun _ : Unit => T.vecOf (B i)))⟫_ℂ)) :=
    tendsto_finsetProd _ fun i _ => tendsto_inner_cop Em (prodReg fun _ : Unit => D i) (fun _ => A i) fun _ => B i
  have h5 : ∀ᶠ k in (ω : Filter ℕ), ⟪vec S k (prodF fun i => locF S (A i) k), S.EB k (prodReg D) (vec S k (prodF fun i => locF S (B i) k))⟫_ℂ =
      ∏ i, ⟪vec S k (prodF fun _ : Unit => locF S (A i) k), S.EB k (prodReg fun _ : Unit => D i) (vec S k (prodF fun _ : Unit => locF S (B i) k))⟫_ℂ := by
    filter_upwards [hω (T.R_tendsto.eventually_ge_atTop 1)] with k hR
    exact inner_EB_prodF D (fun i => (locF_future (A i) hR).measurable) (fun i => (locF_future (A i) hR).bdd) (fun i => (locF_future (B i) hR).measurable) fun i => (locF_future (B i) hR).bdd
  have h6 := tendsto_nhds_unique (h3.congr' h5) h4
  change ⟪Em.emb ι (HT.tp fun i => T.vecOf (A i)), S.KE ω (prodReg D) (Em.emb ι (HT.tp fun i => T.vecOf (B i)))⟫_ℂ =
    ∏ i, ⟪Em.emb Unit (up T (T.vecOf (A i))), S.KE ω (prodReg fun _ : Unit => D i) (Em.emb Unit (up T (T.vecOf (B i))))⟫_ℂ
  rw [h6]
  exact Finset.prod_congr rfl fun i _ => by rw [up_eq, up_eq]

/-- A vector of one factor, seen in the region `D`. -/
noncomputable def look (D : Set Plane) : T.H →L[ℂ] S.KK ω Unit := (S.KE ω (prodReg fun _ : Unit => D)).comp ((Em.emb Unit).toContinuousLinearMap.comp (up T).toLinearIsometry.toContinuousLinearMap)

theorem look_apply (D : Set Plane) (x : T.H) : look Em D x = S.KE ω (prodReg fun _ : Unit => D) (Em.emb Unit (up T x)) := rfl

/-- The operator `V* E_D V` in one factor. -/
noncomputable def cell (D : Set Plane) : T.H →L[ℂ] T.H := (ContinuousLinearMap.adjoint (look Em D)).comp (look Em D)

theorem inner_cell (D : Set Plane) (x y : T.H) : ⟪x, cell Em D y⟫_ℂ = ⟪Em.emb Unit (up T x), S.KE ω (prodReg fun _ : Unit => D) (Em.emb Unit (up T y))⟫_ℂ := by
  rw [cell, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, look_apply, look_apply, KE_inner, KE_idem]

theorem qf_cell (D : Set Plane) (x : T.H) : qf (cell Em D) x = ‖look Em D x‖ ^ 2 := by
  rw [qf, cell, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_cast, Complex.ofReal_re]

/-- **The conditional expectation on a product of regions is a tensor product** on the limit theory. -/
theorem inner_KE_map (hω : (ω : Filter ℕ) ≤ atTop) (D : ι → Set Plane) (v w : T.HH ι) : ⟪Em.emb ι v, S.KE ω (prodReg D) (Em.emb ι w)⟫_ℂ = ⟪v, HT.map (fun i => cell Em (D i)) w⟫_ℂ := by
  let V : T.HH ι →L[ℂ] S.KK ω ι := (Em.emb ι).toContinuousLinearMap
  have h : (ContinuousLinearMap.adjoint V).comp ((S.KE ω (prodReg D)).comp V) = HT.map (fun i => cell Em (D i)) := HT.ext_inner fun x y => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, HT.map_tp, HT.inner_tp]
    exact (inner_KE_tp Em hω D y x).trans (Finset.prod_congr rfl fun i _ => (inner_cell Em (D i) (y i) (x i)).symm)
  rw [← h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem norm_KE_map (hω : (ω : Filter ℕ) ≤ atTop) (D : ι → Set Plane) (v : T.HH ι) : ‖S.KE ω (prodReg D) (Em.emb ι v)‖ ^ 2 = qf (HT.map fun i => cell Em (D i)) v := by
  rw [qf, ← inner_KE_map Em hω, ← KE_idem, ← KE_inner, inner_self_cast, Complex.ofReal_re, KE_idem]

end

/-! ### Sums and inequalities of tensor products -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The tensor product of positive operators is monotone. -/
theorem qf_map_mono {A B : ι → T.H →L[ℂ] T.H} (hA : ∀ i, (A i).IsPositive) (hB : ∀ i, (B i).IsPositive) (h : ∀ i x, qf (A i) x ≤ qf (B i) x) (v : T.HH ι) :
    qf (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) A) v ≤ qf (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) B) v := by
  classical
  have hAB : ∀ i, (B i - A i).IsPositive := fun i => by
    refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun x => ?_
    have e : ⟪(B i - A i) x, x⟫_ℂ = ((qf (B i) x - qf (A i) x : ℝ) : ℂ) := by
      rw [← inner_conj_symm, _root_.sub_apply, inner_sub_right, form_real (hB i), form_real (hA i), ← Complex.ofReal_sub, Complex.conj_ofReal]
    rw [e]
    exact ⟨by simp, by simpa using h i x⟩
  let C : Finset ι → ι → T.H →L[ℂ] T.H := fun s i => if i ∈ s then B i else A i
  have hC : ∀ s i, (C s i).IsPositive := fun s i => by simp only [C]; split_ifs; exacts [hB i, hA i]
  have key : ∀ s : Finset ι, qf (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) A) v ≤ qf (HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (C s)) v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact le_of_eq (by simp [C])
    | insert i s hi ih =>
      refine ih.trans ?_
      have e1 : C (insert i s) = Function.update (C s) i (A i + (B i - A i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [C]
        · rw [Function.update_of_ne hj]; simp [C, hj]
      have e2 : C s = Function.update (C s) i (A i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [C, hi]
        · rw [Function.update_of_ne hj]
      rw [e1, HT.map_update_add, ← e2, qf_add]
      refine le_add_of_nonneg_right (qf_nonneg (HT.map_nonneg _ fun j => ?_) v)
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hAB _
      · rw [Function.update_of_ne hj]; exact hC s j
  have := key Finset.univ
  simpa [C] using this

/-- A sum over the choices of one term in every factor is a tensor product of sums. -/
theorem sum_map_pi {Z : Type} [DecidableEq Z] (G : ι → Finset Z) (A : ι → Z → T.H →L[ℂ] T.H) :
    ∑ z ∈ Fintype.piFinset G, HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) (fun i => A i (z i)) = HT.map (E := fun _ : ι => T.H) (F := fun _ => T.H) fun i => ∑ g ∈ G i, A i g :=
  ((HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).map_sum_finset A G).symm

end

end IsingCompleteness.FPair
