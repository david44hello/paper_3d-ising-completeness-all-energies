-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingFields

/-!
# The vectors of functionals on the lattice

Norms of the conditional means, functionals with nearby tests, the approximation by products over the copies, and the convergence of expectations.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Localtrace

section vectors
variable {S : ScalingSequence} {ι : Type} [Fintype ι] {k : ℕ}

theorem vec_sub {X Y : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) (hY : MemLp Y 2 (S.lawN ι k)) :
    vec S k X - vec S k Y = vec S k fun σ => X σ - Y σ := by
  rw [vec_of hX, vec_of hY]
  exact ((vec_of (hX.sub hY)).trans (MemLp.toLp_sub hX hY)).symm

theorem vec_smul (c : ℂ) {X : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) : c • vec S k X = vec S k fun σ => c * X σ := by
  rw [vec_of hX, vec_of (hX.const_mul c)]
  exact (MemLp.toLp_const_smul c hX).symm

theorem vec_sum {α : Type} (J : Finset α) (a : α → ℂ) (Y : α → (ι → Spins) → ℂ) (hY : ∀ m, MemLp (Y m) 2 (S.lawN ι k)) :
    ∑ m ∈ J, a m • vec S k (Y m) = vec S k fun σ => ∑ m ∈ J, a m * Y m σ := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : MemLp (fun _ : ι → Spins => (0 : ℂ)) 2 (S.lawN ι k) := MemLp.zero'
    rw [vec_of h]
    exact (MemLp.toLp_zero h).symm
  | insert m J hm ih =>
    have h1 : MemLp (fun σ => ∑ m ∈ J, a m * Y m σ) 2 (S.lawN ι k) := memLp_finset_sum J fun m _ => (hY m).const_mul (a m)
    simp only [Finset.sum_insert hm]
    rw [ih, vec_smul _ (hY m), vec_of ((hY m).const_mul (a m)), vec_of h1]
    exact ((vec_of (((hY m).const_mul (a m)).add h1)).trans (MemLp.toLp_add _ _)).symm

theorem norm_vec_sq {X : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) : ‖vec S k X‖ ^ 2 = ∫ σ, ‖X σ‖ ^ 2 ∂(S.lawN ι k) := by
  have h := inner_vec hX hX
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∀ σ, star (X σ) * X σ = ((‖X σ‖ ^ 2 : ℝ) : ℂ) := fun σ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  refine Complex.ofReal_injective (Eq.trans ?_ h)
  push_cast
  rfl

theorem norm_vec_le {X : (ι → Spins) → ℂ} {M : ℝ} (hM : ∀ σ, ‖X σ‖ ≤ M) : ‖vec S k X‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM fun _ _ => true)
  by_cases hX : MemLp X 2 (S.lawN ι k)
  · refine abs_le_of_sq_le_sq' ?_ hM0 |>.2
    rw [norm_vec_sq hX]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun σ => sq_nonneg _) (integrable_const (M ^ 2)) (Eventually.of_forall fun σ =>
      pow_le_pow_left₀ (norm_nonneg _) (hM σ) 2)).trans ?_
    simp
  · have : vec S k X = 0 := by unfold vec; exact dite_eq_right hX
    rw [this, norm_zero]; exact hM0

theorem norm_EB_apply (B : Set (ι × Plane)) (f : S.L2 ι k) : ‖S.EB k B f‖ ≤ ‖f‖ := by
  have := (S.EB k B).le_opNorm f
  exact this.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_EB_le S k B))

theorem rowVec_bdd (A : CopyFunctional ι) : Ultra.Bdd (A.rowVec S) := by
  obtain ⟨C, hC⟩ := A.bounded
  exact ⟨C, fun k => by rw [rowVec_eq]; exact (norm_EB_apply _ _).trans (norm_vec_le fun σ => hC _)⟩

theorem integral_copy (i : ι) (φ : Spins → ℝ) (hφ : Measurable φ) : ∫ σ, φ (σ i) ∂(S.lawN ι k) = ∫ τ, φ τ ∂(S.μ k) := by
  have h := measurePreserving_eval (fun _ : ι => S.μ k) i
  have := integral_map (μ := S.lawN ι k) h.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [show (S.lawN ι k).map (Function.eval i) = S.μ k from h.map_eq] at this
  exact this.symm

theorem opBdd_heat (s : ∀ _ : ℕ, ι → ℕ) : Ultra.OpBdd fun k => S.heatN k (s k) := by
  refine ⟨1, fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_⟩
  rw [one_mul]
  have h : ∀ g : S.L2 ι k, ‖S.compL2 k (shiftTime (s k)) g‖ ≤ ‖g‖ := fun g => by
    unfold ScalingSequence.compL2
    split_ifs with h
    · exact (LinearIsometry.norm_map _ g).le
    · simp
  exact (norm_EB_apply _ _).trans ((h _).trans (norm_EB_apply _ _))

theorem opBdd_move (b : ∀ _ : ℕ, ι → ℤ × ℤ) : Ultra.OpBdd fun k => S.moveN k (b k) := by
  refine ⟨1, fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_⟩
  rw [one_mul]
  change ‖S.compL2 k (shiftSpace (b k)) f‖ ≤ ‖f‖
  unfold ScalingSequence.compL2
  split_ifs with h
  · exact (LinearIsometry.norm_map _ f).le
  · simp

theorem opBdd_EB (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB (ι := ι) k B := ⟨1, fun k => norm_EB_le S k B⟩

end vectors

/-! ### Functionals with nearby arguments -/

section near
variable {S : ScalingSequence} {ι : Type} [Fintype ι] {d : ℕ}

/-- A bounded measurable function of the spins of one copy. -/
def Nice (Y : Spins → ℝ) : Prop := Measurable Y ∧ ∃ M : ℝ, ∀ σ, |Y σ| ≤ M

theorem Nice.integrable_sq {Y : Spins → ℝ} (h : Nice Y) (k : ℕ) (i : ι) : Integrable (fun σ : ι → Spins => Y (σ i) ^ 2) (S.lawN ι k) := by
  obtain ⟨M, hM⟩ := h.2
  refine Integrable.of_bound ((h.1.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2

theorem Nice.sub {Y Y' : Spins → ℝ} (h : Nice Y) (h' : Nice Y') : Nice fun σ => Y σ - Y' σ := by
  obtain ⟨M, hM⟩ := h.2
  obtain ⟨M', hM'⟩ := h'.2
  exact ⟨h.1.sub h'.1, M + M', fun σ => (abs_sub _ _).trans (add_le_add (hM σ) (hM' σ))⟩

theorem nice_field {k : ℕ} {f : Vec3 → ℝ} (hf : IsPosTest f) (hR : 1 ≤ S.R k) : Nice (S.field k f) := ⟨field_measurable hf hR, field_bdd hf hR⟩

/-- A function that is bounded by squares of single fields has a small integral. -/
theorem integral_sum_sq {k : ℕ} (c : Fin d → ι) {X : (ι → Spins) → ℝ} (hX0 : ∀ σ, 0 ≤ X σ) {Y Z : Fin d → Spins → ℝ} (hY : ∀ l, Nice (Y l)) (hZ : ∀ l, Nice (Z l))
    {ε A B M₀ δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ σ, X σ ≤ ε + A * ∑ l, Y l (σ (c l)) ^ 2 + B * ∑ l, Z l (σ (c l)) ^ 2)
    (hYM : ∀ l, ∫ σ, Y l σ ^ 2 ∂(S.μ k) ≤ M₀) (hZδ : ∀ l, ∫ σ, Z l σ ^ 2 ∂(S.μ k) ≤ δ) :
    ∫ σ, X σ ∂(S.lawN ι k) ≤ ε + A * (d * M₀) + B * (d * δ) := by
  have iY : Integrable (fun σ : ι → Spins => ∑ l, Y l (σ (c l)) ^ 2) (S.lawN ι k) := integrable_finset_sum _ fun l _ => (hY l).integrable_sq k (c l)
  have iZ : Integrable (fun σ : ι → Spins => ∑ l, Z l (σ (c l)) ^ 2) (S.lawN ι k) := integrable_finset_sum _ fun l _ => (hZ l).integrable_sq k (c l)
  refine (integral_mono_of_nonneg (Eventually.of_forall hX0) (((integrable_const ε).add (iY.const_mul A)).add (iZ.const_mul B)) (Eventually.of_forall h)).trans ?_
  have hs : ∀ (V : Fin d → Spins → ℝ) (M : ℝ), (∀ l, Nice (V l)) → (∀ l, ∫ σ, V l σ ^ 2 ∂(S.μ k) ≤ M) →
      ∫ σ : ι → Spins, ∑ l, V l (σ (c l)) ^ 2 ∂(S.lawN ι k) ≤ d * M := by
    intro V M hV hVM
    rw [integral_finset_sum _ fun l _ => (hV l).integrable_sq k (c l)]
    refine (Finset.sum_le_sum fun l _ => ?_).trans_eq (b := ∑ _l : Fin d, M) (by simp)
    rw [integral_copy (c l) (fun τ => V l τ ^ 2) ((hV l).1.pow_const 2)]
    exact hVM l
  have e : ∫ σ : ι → Spins, (ε + A * ∑ l, Y l (σ (c l)) ^ 2 + B * ∑ l, Z l (σ (c l)) ^ 2) ∂(S.lawN ι k) =
      ε + A * ∫ σ : ι → Spins, ∑ l, Y l (σ (c l)) ^ 2 ∂(S.lawN ι k) + B * ∫ σ : ι → Spins, ∑ l, Z l (σ (c l)) ^ 2 ∂(S.lawN ι k) := by
    have i1 : Integrable (fun σ : ι → Spins => ε + A * ∑ l, Y l (σ (c l)) ^ 2) (S.lawN ι k) := (integrable_const ε).add (iY.const_mul A)
    rw [integral_add i1 (iZ.const_mul B), integral_add (integrable_const ε) (iY.const_mul A), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  refine e.le.trans ?_
  gcongr
  · exact hs Y M₀ hY hYM
  · exact hs Z δ hZ hZδ

/-- Continuity in mean square, uniformly in the scale. -/
theorem close_ms {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) (M₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (c : Fin d → ι) (Y Y' : Fin d → Spins → ℝ), (∀ l, Nice (Y l)) → (∀ l, Nice (Y' l)) → (∀ l, ∫ σ, Y l σ ^ 2 ∂(S.μ k) ≤ M₀) →
      (∀ l, ∫ σ, (Y l σ - Y' l σ) ^ 2 ∂(S.μ k) ≤ δ) →
        ∫ σ : ι → Spins, ‖F (fun l => Y l (σ (c l))) - F (fun l => Y' l (σ (c l)))‖ ^ 2 ∂(S.lawN ι k) ≤ ε := by
  obtain ⟨A, B, hA, hB, hAM, h⟩ := cont_pointwise hF hC (ε := ε / 3) (by positivity) (d * M₀)
  refine ⟨ε / (3 * (B * d + 1)), by positivity, fun k c Y Y' hY hY' hYM hδ => ?_⟩
  refine (integral_sum_sq c (fun σ => sq_nonneg _) hY (fun l => (hY l).sub (hY' l)) hA hB (fun σ => h _ _) hYM hδ).trans ?_
  have : B * (d * (ε / (3 * (B * d + 1)))) ≤ ε / 3 := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ B * d := by positivity
    nlinarith
  linarith

end near

/-! ### Functionals of one copy and their products -/

section functionals
variable (S : ScalingSequence) {ι : Type} [Fintype ι]

/-- The value of a local functional on the lattice. -/
noncomputable def locF (B : LocalFunctional) (k : ℕ) (σ : Spins) : ℂ := B.F fun l => S.field k (B.f l) σ

variable {S}

theorem locF_future (B : LocalFunctional) {k : ℕ} (hR : 1 ≤ S.R k) : Future (locF S B k) := by
  classical
  choose Λ hΛ0 hΛ using fun l => field_loc (S := S) (k := k) (B.test l) hR
  obtain ⟨M, hM⟩ := B.bounded
  refine ⟨⟨Finset.univ.biUnion Λ, fun x hx => ?_, fun σ τ h => ?_⟩, M, fun σ => hM _⟩
  · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hx
    exact hΛ0 l x hl
  · exact congrArg B.F (funext fun l => hΛ l σ τ fun x hx => h x (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hx⟩))

theorem polyGrowth_of_bdd {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : PolyGrowth F := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hF, C, 0, fun x => by rw [pow_zero, mul_one]; exact hC x⟩

/-- The product of one functional for every copy. -/
noncomputable def cop (B : ι → LocalFunctional) : CopyFunctional ι where
  d := Fintype.card (Σ i, Fin (B i).d)
  c l := ((Fintype.equivFin (Σ i, Fin (B i).d)).symm l).1
  f l := (B ((Fintype.equivFin (Σ i, Fin (B i).d)).symm l).1).f ((Fintype.equivFin (Σ i, Fin (B i).d)).symm l).2
  F x := ∏ i, (B i).F fun j => x (Fintype.equivFin (Σ i, Fin (B i).d) ⟨i, j⟩)
  test l := (B _).test _
  continuous := continuous_finset_prod _ fun i _ => (B i).continuous.comp (by fun_prop)
  bounded := by
    choose C hC using fun i => (B i).bounded
    exact ⟨∏ i, C i, fun x => by
      rw [norm_prod]; gcongr with i _; exact hC i _⟩

theorem cop_onLattice (B : ι → LocalFunctional) (k : ℕ) : (cop B).onLattice S k = prodF fun i => locF S (B i) k := by
  funext σ
  refine Finset.prod_congr rfl fun i _ => congrArg (B i).F (funext fun j => ?_)
  have h := (Fintype.equivFin (Σ i, Fin (B i).d)).symm_apply_apply ⟨i, j⟩
  change S.field k ((B ((Fintype.equivFin (Σ i, Fin (B i).d)).symm (Fintype.equivFin (Σ i, Fin (B i).d) ⟨i, j⟩)).1).f
    ((Fintype.equivFin (Σ i, Fin (B i).d)).symm (Fintype.equivFin (Σ i, Fin (B i).d) ⟨i, j⟩)).2)
    (σ ((Fintype.equivFin (Σ i, Fin (B i).d)).symm (Fintype.equivFin (Σ i, Fin (B i).d) ⟨i, j⟩)).1) = _
  rw [h]

theorem cop_rowVec (B : ι → LocalFunctional) (k : ℕ) : (cop B).rowVec S k = S.EB k Set.univ (vec S k (prodF fun i => locF S (B i) k)) := by
  rw [rowVec_eq, cop_onLattice]

theorem onLattice_measurable (A : CopyFunctional ι) {k : ℕ} (hR : 1 ≤ S.R k) : Measurable (A.onLattice S k) :=
  A.continuous.measurable.comp (measurable_pi_iff.2 fun l => (field_measurable (A.test l) hR).comp (measurable_pi_apply (A.c l)))

theorem onLattice_memLp (A : CopyFunctional ι) {k : ℕ} (hR : 1 ≤ S.R k) : MemLp (A.onLattice S k) 2 (S.lawN ι k) := by
  obtain ⟨C, hC⟩ := A.bounded
  exact memLp_of_bdd (onLattice_measurable A hR) ⟨C, fun σ => hC _⟩

open Classical in
/-- The factor of a monomial of cut off fields in the copy `i`. -/
noncomputable def monoL (A : CopyFunctional ι) {K : ℝ} (hK : 0 ≤ K) (m : Fin A.d →₀ ℕ) (i : ι) : LocalFunctional where
  d := A.d
  f := A.f
  F y := ((∏ l, if A.c l = i then clip K (y l) ^ m l else 1 : ℝ) : ℂ)
  test := A.test
  continuous := Complex.continuous_ofReal.comp (continuous_finset_prod _ fun l _ => by
    split_ifs
    · exact ((continuous_clip K).comp (continuous_apply l)).pow _
    · exact continuous_const)
  bounded := by
    refine ⟨∏ l, if A.c l = i then K ^ m l else 1, fun y => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
    split_ifs
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (clip_abs hK _) _
    · rw [abs_one]

theorem monoL_prod (A : CopyFunctional ι) {K : ℝ} (hK : 0 ≤ K) (m : Fin A.d →₀ ℕ) (k : ℕ) (σ : ι → Spins) :
    prodF (fun i => locF S (monoL A hK m i) k) σ = (monom K m (fun l => S.field k (A.f l) (σ (A.c l))) : ℂ) := by
  classical
  unfold prodF locF monoL monom
  simp only
  push_cast
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_eq_single (A.c l)]
  · simp
  · intro i _ hi; rw [if_neg (Ne.symm hi)]; simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The second moments of all fields of a functional have one bound. -/
theorem tests_moment (T : ScalingLimit S) {d : ℕ} (f : Fin d → Vec3 → ℝ) (hf : ∀ l, IsPosTest (f l)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ l, ∫ σ, S.field k (f l) σ ^ 2 ∂(S.μ k) ≤ M := by
  choose M hM0 hM using fun l => field_moment T (hf l)
  refine ⟨∑ l, M l, Finset.sum_nonneg fun l _ => hM0 l, ?_⟩
  filter_upwards [eventually_all.2 hM] with k hk l
  exact (hk l).trans (Finset.single_le_sum (f := M) (fun l _ => hM0 l) (Finset.mem_univ l))

/-- **Functionals are limits of sums of products**, uniformly in the scale. -/
theorem approx_products (T : ScalingLimit S) (A : CopyFunctional ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (Fin A.d →₀ ℕ)) (a : (Fin A.d →₀ ℕ) → ℂ) (K : ℝ) (hK : 0 ≤ K), ∀ᶠ k in atTop,
      ∫ σ, ‖A.onLattice S k σ - ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ‖ ^ 2 ∂(S.lawN ι k) ≤ ε := by
  obtain ⟨M₀, hM0, hM⟩ := tests_moment T A.f A.test
  obtain ⟨C, hC⟩ := A.bounded
  obtain ⟨J, a, K, B, hK, hB, hBM, h⟩ := product_pointwise A.continuous hC (ε := ε / 2) (by positivity) (A.d * M₀)
  refine ⟨J, a, K, hK, ?_⟩
  filter_upwards [hM, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
  simp only [monoL_prod]
  have h0 : Nice fun _ : Spins => (0 : ℝ) := ⟨measurable_const, 0, fun _ => by simp⟩
  refine (integral_sum_sq (S := S) (ε := ε / 2) (B := 0) (δ := 0) (Z := fun _ _ => 0) A.c (fun σ => sq_nonneg _) (fun l => nice_field (A.test l) hR) (fun _ => h0) hB le_rfl
    (fun σ => ?_) hk (fun l => by simp)).trans ?_
  · rw [zero_mul, add_zero]
    exact h fun l => S.field k (A.f l) (σ (A.c l))
  · linarith

/-- **The expectations of functionals of several copies converge.** -/
theorem mean_copy_tendsto (T : ScalingLimit S) (A : CopyFunctional ι) : ∃ L : ℂ, Tendsto (fun k => ∫ σ, A.onLattice S k σ ∂(S.lawN ι k)) atTop (nhds L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨J, a, K, hK, h⟩ := approx_products T A (ε := (ε / 5) ^ 2) (by positivity)
  -- the approximants converge
  have h1 : ∃ L : ℂ, Tendsto (fun k => ∑ m ∈ J, a m * ∏ i, ∫ σ, locF S (monoL A hK m i) k σ ∂(S.μ k)) atTop (nhds L) := by
    have h2 : ∀ m i, ∃ u : ℂ, Tendsto (fun k => ∫ σ, locF S (monoL A hK m i) k σ ∂(S.μ k)) atTop (nhds u) := fun m i =>
      ⟨_, mean_tendsto T _ (monoL A hK m i).f (monoL A hK m i).test (monoL A hK m i).F (polyGrowth_of_bdd (monoL A hK m i).continuous (monoL A hK m i).bounded)⟩
    choose u hu using h2
    exact ⟨_, tendsto_finset_sum J fun m _ => (tendsto_finset_prod Finset.univ fun i _ => hu m i).const_mul (a m)⟩
  obtain ⟨L, hL⟩ := h1
  have h2 := (Metric.tendsto_nhds.1 hL) (ε / 5) (by positivity)
  have h3 : ∀ᶠ k in atTop, dist (∫ σ, A.onLattice S k σ ∂(S.lawN ι k)) L < 2 * (ε / 5) + ε / 20 := by
    filter_upwards [h, h2, T.R_tendsto.eventually_ge_atTop 1] with k hk hk2 hR
    have hA := onLattice_memLp (S := S) A hR
    have hm : ∀ m, MemLp (prodF fun i => locF S (monoL A hK m i) k) 2 (S.lawN ι k) := fun m => Future.memLp fun i => locF_future _ hR
    have hs : MemLp (fun σ => ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ) 2 (S.lawN ι k) := memLp_finset_sum J fun m _ => (hm m).const_mul (a m)
    have e : ∑ m ∈ J, a m * ∏ i, ∫ σ, locF S (monoL A hK m i) k σ ∂(S.μ k) = ∫ σ, ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ ∂(S.lawN ι k) := by
      rw [integral_finset_sum _ fun m _ => ((hm m).integrable one_le_two).const_mul (a m)]
      exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, integral_prodF]
    have h4 : ‖∫ σ, A.onLattice S k σ ∂(S.lawN ι k) - ∑ m ∈ J, a m * ∏ i, ∫ σ, locF S (monoL A hK m i) k σ ∂(S.μ k)‖ ≤ ε / 5 := by
      rw [e, ← integral_sub (hA.integrable one_le_two) (hs.integrable one_le_two)]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (ReadingsAux.l1_le_l2 (S.lawN ι k) (fun σ => ‖A.onLattice S k σ - ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ‖)
        ((hA.sub hs).integrable one_le_two).norm ((memLp_two_iff_integrable_sq_norm (hA.sub hs).aestronglyMeasurable).1 (hA.sub hs)) |>.trans' ?_).trans ?_
      · exact (integral_congr_ae (Eventually.of_forall fun σ => (abs_of_nonneg (norm_nonneg _)).symm)).le
      · exact (Real.sqrt_le_sqrt hk).trans_eq (Real.sqrt_sq (by positivity))
    have h5 := dist_triangle (∫ σ, A.onLattice S k σ ∂(S.lawN ι k)) (∑ m ∈ J, a m * ∏ i, ∫ σ, locF S (monoL A hK m i) k σ ∂(S.μ k)) L
    rw [← dist_eq_norm] at h4
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  refine ⟨N, fun n hn => ?_⟩
  have a1 := hN n hn
  have a2 := hN N le_rfl
  have a3 := dist_triangle_right (∫ σ, A.onLattice S n σ ∂(S.lawN ι n)) (∫ σ, A.onLattice S N σ ∂(S.lawN ι N)) L
  linarith

end functionals

end IsingCompleteness.Emb
