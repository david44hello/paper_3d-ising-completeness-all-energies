-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingIso
public import IsingCompleteness.Limit.Inputs

/-!
# The embedding with its properties
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Localtrace

section main
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- A local functional with moved tests. -/
def moveL (B : LocalFunctional) (a : Vec3) (ha : 0 ≤ a.2.2) : LocalFunctional :=
  ⟨B.d, fun l => translate a (B.f l), B.F, fun l => isTest_translate (B.test l) a ha, B.continuous, B.bounded⟩

/-- The sequence of the conditional means of a product of local functionals. -/
noncomputable def rows {ι : Type} [Fintype ι] (B : ι → LocalFunctional) : ∀ k, S.L2 ι k := fun k => (cop B).rowVec S k

theorem rows_bdd {ι : Type} [Fintype ι] (B : ι → LocalFunctional) : Ultra.Bdd (rows (S := S) B) := rowVec_bdd _

/-- The scalar products converge to those of the limit theory. -/
theorem rows_inner (hIn : LatticeInputs T) {ι : Type} [Fintype ι] (B B' : ι → LocalFunctional) :
    Tendsto (fun k => ⟪rows (S := S) B k, rows B' k⟫_ℂ) atTop (nhds (∏ i, ⟪T.vecOf (B i), T.vecOf (B' i)⟫_ℂ)) := by
  have h1 : Tendsto (fun k => ∏ i, ∫ σ, star ((B i).F fun l => S.field k (fun x => (B i).f l (reflectTime x)) σ) * (B' i).F (fun l => S.field k ((B' i).f l) σ) ∂(S.μ k)) atTop
      (nhds (∏ i, ⟪T.vecOf (B i), T.vecOf (B' i)⟫_ℂ)) :=
    tendsto_finset_prod _ fun i _ => T.locVec_inner _ _ _ _ _ _ (B i).test (B' i).test (polyGrowth_of_bdd (B i).continuous (B i).bounded)
      (polyGrowth_of_bdd (B' i).continuous (B' i).bounded)
  refine h1.congr' ?_
  filter_upwards [markov_eventually T hIn, T.R_tendsto.eventually_ge_atTop 1] with k hM hR
  rw [rows, rows, cop_rowVec, cop_rowVec, inner_row hM (fun i => locF_future (B i) hR) fun i => locF_future (B' i) hR]
  refine Finset.prod_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [locF, field_refl]

/-- Product vectors of functionals are total in the tensor product. -/
theorem tp_total (ι : Type) [Fintype ι] : (Submodule.span ℂ (Set.range fun B : ι → LocalFunctional => (HT.tp fun i => T.vecOf (B i) : T.HH ι))).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← HT.dense_tp_of (fun _ : ι => Submodule.span ℂ (Set.range T.vecOf)) fun _ => vecOf_dense T]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine HTCore.multilinear_mem (HT.tpL fun _ : ι => T.H).toMultilinearMap (fun _ => Set.range T.vecOf)
    (Submodule.span ℂ (Set.range fun B : ι → LocalFunctional => (HT.tp fun i => T.vecOf (B i) : T.HH ι))) (fun y hy => ?_) x hx
  choose B hB using hy
  exact Submodule.subset_span ⟨B, congrArg HT.tp (funext hB)⟩

theorem exists_emb (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] :
    ∃ U : T.HH ι →ₗᵢ[ℂ] S.KK ω ι, ∀ B : ι → LocalFunctional, U (HT.tp fun i => T.vecOf (B i)) = Ultra.mk ω (rows B) := by
  refine exists_isometry _ _ (tp_total T ι) fun B B' => ?_
  rw [HT.inner_tp]
  exact tendsto_nhds_unique (Ultra.inner_mk _ _ (rows_bdd B) (rows_bdd B')) ((rows_inner T hIn B B').mono_left hω)

theorem rowVec_congr {ι : Type} [Fintype ι] (A A' : CopyFunctional ι) {k : ℕ} (h : ∀ σ, A.onLattice S k σ = A'.onLattice S k σ) : A.rowVec S k = A'.rowVec S k := by
  rw [rowVec_eq, rowVec_eq, funext h]

include T in
/-- The moved product functional on the lattice, with vectors that depend on the scale. -/
theorem rows_move_tendsto {ι : Type} [Fintype ι] (B : ι → LocalFunctional) (a : ι → Vec3) (ha : ∀ i, 0 ≤ (a i).2.2) (b : ℕ → ι → Vec3) (hb0 : ∀ k i, 0 ≤ (b k i).2.2)
    (hb : ∀ i, Tendsto (fun k => b k i) atTop (nhds (a i))) :
    Tendsto (fun k => ‖S.EB k Set.univ (vec S k (prodF fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k)) - rows (S := S) (fun i => moveL (B i) (a i) (ha i)) k‖)
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := (cop B).bounded
  obtain ⟨M₀, hM0, hM⟩ := tests_moment T (cop fun i => moveL (B i) (a i) (ha i)).f (cop fun i => moveL (B i) (a i) (ha i)).test
  have hY : ∀ l : Fin (cop B).d, Tendsto (fun k => ∫ σ, (S.field k (translate (a ((cop B).c l)) ((cop B).f l)) σ -
      S.field k (translate (b k ((cop B).c l)) ((cop B).f l)) σ) ^ 2 ∂(S.μ k)) atTop (nhds 0) := fun l => by
    refine (field_translate_tendsto T ((cop B).test l) (a ((cop B).c l)) (ha _) (fun k => b k ((cop B).c l)) (fun k => hb0 k _) (hb _)).congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := close_ms (S := S) (ι := ι) (cop B).continuous hC (ε := (ε / 2) ^ 2) (by positivity) M₀
  have h1 : ∀ᶠ k in atTop, ∀ l : Fin (cop B).d, ∫ σ, (S.field k (translate (a ((cop B).c l)) ((cop B).f l)) σ -
      S.field k (translate (b k ((cop B).c l)) ((cop B).f l)) σ) ^ 2 ∂(S.μ k) ≤ δ := eventually_all.2 fun l => (hY l).eventually_le_const hδ
  have key : ∀ᶠ k in atTop, dist ‖S.EB k Set.univ (vec S k (prodF fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k)) -
      rows (S := S) (fun i => moveL (B i) (a i) (ha i)) k‖ 0 < ε := by
    filter_upwards [h1, hM, T.R_tendsto.eventually_ge_atTop 1] with k hk hMk hR
    rw [dist_zero_right, norm_norm, rows, cop_rowVec, ← _root_.map_sub]
    refine (norm_EB_apply _ _).trans_lt ?_
    have hm1 : MemLp (prodF fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k) 2 (S.lawN ι k) := Future.memLp fun i => locF_future _ hR
    have hm2 : MemLp (prodF fun i => locF S (moveL (B i) (a i) (ha i)) k) 2 (S.lawN ι k) := Future.memLp fun i => locF_future _ hR
    rw [vec_sub hm1 hm2]
    have hm : MemLp (fun σ => prodF (fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k) σ - prodF (fun i => locF S (moveL (B i) (a i) (ha i)) k) σ) 2 (S.lawN ι k) := hm1.sub hm2
    have h2 := hclose k (cop B).c (fun l => S.field k (translate (a ((cop B).c l)) ((cop B).f l))) (fun l => S.field k (translate (b k ((cop B).c l)) ((cop B).f l)))
      (fun l => nice_field (isTest_translate ((cop B).test l) _ (ha _)) hR) (fun l => nice_field (isTest_translate ((cop B).test l) _ (hb0 k _)) hR) hMk hk
    have e : ∀ (a' : ι → Vec3) (ha' : ∀ i, 0 ≤ (a' i).2.2) (σ : ι → Spins), prodF (fun i => locF S (moveL (B i) (a' i) (ha' i)) k) σ =
        (cop B).F fun l => S.field k (translate (a' ((cop B).c l)) ((cop B).f l)) (σ ((cop B).c l)) := fun a' ha' σ => by
      rw [← cop_onLattice]
      rfl
    have h3 : ‖vec S k fun σ => prodF (fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k) σ - prodF (fun i => locF S (moveL (B i) (a i) (ha i)) k) σ‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [norm_vec_sq hm]
      refine le_trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)).le h2
      rw [e, e, norm_sub_rev]
    exact (abs_le_of_sq_le_sq h3 (by positivity) |> le_of_abs_le).trans_lt (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  exact ⟨N, fun n hn => hN n hn.le⟩

theorem locF_shift (B : LocalFunctional) (k : ℕ) (e : Site) (σ : Spins) (he : 0 ≤ ((e.2.2 : ℝ) / S.R k)) :
    locF S B k (shiftS e σ) = locF S (moveL B ((e.1 : ℝ) / S.R k, (e.2.1 : ℝ) / S.R k, (e.2.2 : ℝ) / S.R k) he) k σ := by
  unfold locF
  simp only [field_shift]
  rfl

theorem ceil_tendsto (T : ScalingLimit S) {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun k => (⌈t * S.R k⌉₊ : ℝ) / S.R k) atTop (nhds t) :=
  (tendsto_nat_ceil_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop.comp T.R_tendsto)

theorem floor_tendsto (T : ScalingLimit S) (t : ℝ) : Tendsto (fun k => (⌊t * S.R k⌋ : ℝ) / S.R k) atTop (nhds t) := by
  have h1 : Tendsto (fun k => 1 / (S.R k : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp T.R_tendsto)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [T.R_tendsto.eventually_ge_atTop 1] with k hR
  have hR0 : (0 : ℝ) < S.R k := by exact_mod_cast hR
  have h2 : (⌊t * S.R k⌋ : ℝ) / S.R k - t = (⌊t * S.R k⌋ - t * S.R k) / S.R k := by field_simp
  rw [h2, Real.norm_eq_abs, abs_div, abs_of_pos hR0]
  gcongr
  exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one (t * S.R k)], by linarith [Int.floor_le (t * S.R k)]⟩

/-- The transfer operator in the limit. -/
theorem rows_heat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (B : ι → LocalFunctional) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    S.Kheat ω t (Ultra.mk ω (rows B)) = Ultra.mk ω (rows fun i => moveL (B i) (0, 0, t i) (ht i)) := by
  have hB : Ultra.OpBdd fun k => S.heatN (ι := ι) k fun i => ⌈t i * S.R k⌉₊ := opBdd_heat fun k i => ⌈t i * S.R k⌉₊
  rw [ScalingSequence.Kheat, Ultra.map_mk _ hB _ (rows_bdd B)]
  refine Ultra.mk_congr _ _ (hB.apply (rows_bdd B)) (rows_bdd _) (Tendsto.mono_left ?_ hω)
  let b : ℕ → ι → Vec3 := fun k i => (0, 0, (⌈t i * S.R k⌉₊ : ℝ) / S.R k)
  have hb0 : ∀ k i, 0 ≤ (b k i).2.2 := fun k i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (rows_move_tendsto T B (fun i => (0, 0, t i)) ht b hb0 fun i => ?_).congr' ?_
  · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ceil_tendsto T (ht i)))
  · filter_upwards [markov_eventually T hIn, T.R_tendsto.eventually_ge_atTop 1] with k hM hR
    have e : S.heatN k (fun i => ⌈t i * S.R k⌉₊) (rows B k) = S.EB k Set.univ (vec S k (prodF fun i => locF S (moveL (B i) (b k i) (hb0 k i)) k)) := by
      rw [rows, cop_rowVec, heat_row hM _ fun i => locF_future (B i) hR]
      congr 2
      refine congrArg prodF (funext fun i => funext fun σ => ?_)
      rw [locF_shift (B i) k (0, 0, ((⌈t i * S.R k⌉₊ : ℕ) : ℤ)) σ (by push_cast; exact hb0 k i)]
      have : (((0 : ℤ) : ℝ) / S.R k, ((0 : ℤ) : ℝ) / S.R k, (((⌈t i * S.R k⌉₊ : ℕ) : ℤ) : ℝ) / S.R k) = b k i := by simp [b]
      unfold locF moveL
      simp only
      rw [this]
    rw [e]

/-- The translations in the limit. -/
theorem rows_move (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (B : ι → LocalFunctional) (y : ι → Plane) :
    S.Kmove ω y (Ultra.mk ω (rows B)) = Ultra.mk ω (rows fun i => moveL (B i) ((y i).1, (y i).2, 0) le_rfl) := by
  have hB : Ultra.OpBdd fun k => S.moveN (ι := ι) k fun i => (⌊(y i).1 * S.R k⌋, ⌊(y i).2 * S.R k⌋) := opBdd_move fun k i => (⌊(y i).1 * S.R k⌋, ⌊(y i).2 * S.R k⌋)
  rw [ScalingSequence.Kmove, Ultra.map_mk _ hB _ (rows_bdd B)]
  refine Ultra.mk_congr _ _ (hB.apply (rows_bdd B)) (rows_bdd _) (Tendsto.mono_left ?_ hω)
  let b : ℕ → ι → Vec3 := fun k i => ((⌊(y i).1 * S.R k⌋ : ℝ) / S.R k, (⌊(y i).2 * S.R k⌋ : ℝ) / S.R k, 0)
  refine (rows_move_tendsto T B (fun i => ((y i).1, (y i).2, 0)) (fun _ => le_rfl) b (fun _ _ => le_rfl) fun i => ?_).congr' ?_
  · exact (floor_tendsto T _).prodMk_nhds ((floor_tendsto T _).prodMk_nhds tendsto_const_nhds)
  · filter_upwards [markov_eventually T hIn, T.R_tendsto.eventually_ge_atTop 1] with k hM hR
    have e : S.moveN k (fun i => (⌊(y i).1 * S.R k⌋, ⌊(y i).2 * S.R k⌋)) (rows B k) = S.EB k Set.univ (vec S k (prodF fun i => locF S (moveL (B i) (b k i) le_rfl) k)) := by
      rw [rows, cop_rowVec, move_row hM _ fun i => locF_future (B i) hR]
      congr 2
      refine congrArg prodF (funext fun i => funext fun σ => ?_)
      rw [locF_shift (B i) k (⌊(y i).1 * S.R k⌋, ⌊(y i).2 * S.R k⌋, 0) σ (by simp)]
      have : ((⌊(y i).1 * S.R k⌋ : ℝ) / S.R k, (⌊(y i).2 * S.R k⌋ : ℝ) / S.R k, ((0 : ℤ) : ℝ) / S.R k) = b k i := by simp [b]
      unfold locF moveL
      simp only
      rw [this]
    rw [e]

theorem ext_total {ι : Type} [Fintype ι] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {E E' : T.HH ι →L[ℂ] Y}
    (h : ∀ B : ι → LocalFunctional, E (HT.tp fun i => T.vecOf (B i)) = E' (HT.tp fun i => T.vecOf (B i))) : E = E' :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (tp_total T ι)) (by rintro _ ⟨B, rfl⟩; exact h B)

theorem heat_vecOf (B : LocalFunctional) (t : ℝ) (ht : 0 ≤ t) : T.heat t (T.vecOf B) = T.vecOf (moveL B (0, 0, t) ht) :=
  T.heat_locVec t B.d B.f B.F ht B.test (polyGrowth_of_bdd B.continuous B.bounded)

theorem U_vecOf (B : LocalFunctional) (y : Plane) : T.U (y.1, y.2, 0) (T.vecOf B) = T.vecOf (moveL B (y.1, y.2, 0) le_rfl) :=
  T.U_locVec y B.d B.f B.F B.test (polyGrowth_of_bdd B.continuous B.bounded)

/-- The operator `e^{-H}` of the limit theory is positive. -/
theorem heat_positive (t : ℝ) (ht : 0 ≤ t) : (T.heat t).IsPositive := by
  have h : ∀ ψ, ⟪T.heat t ψ, ψ⟫_ℂ = ((∫ k, Real.exp (-(t * k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := fun ψ => by
    rw [← inner_conj_symm, T.spec_heat ψ t ht, Complex.conj_ofReal]
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  rw [h]
  exact ⟨by simp, by simpa using integral_nonneg fun k => (Real.exp_pos _).le⟩

/-- The vacuum functional. -/
noncomputable def oneL : LocalFunctional := ⟨0, fun l => l.elim0, fun _ => 1, fun l => l.elim0, continuous_const, 1, fun _ => by simp⟩

theorem vecOf_one : T.vecOf oneL = T.vac := T.locVec_one _

theorem rows_one {ι : Type} [Fintype ι] (k : ℕ) : rows (S := S) (fun _ : ι => oneL) k = S.oneN ι k := by
  have h : (prodF fun _ : ι => locF S oneL k) = fun _ => (1 : ℂ) := by
    funext σ
    exact Finset.prod_eq_one fun i _ => rfl
  rw [rows, cop_rowVec, h, vec_of (memLp_const 1)]
  have e : (memLp_const (1 : ℂ)).toLp (fun _ : ι → Spins => (1 : ℂ)) = S.oneN ι k := by
    refine Lp.ext ((memLp_const (1 : ℂ)).coeFn_toLp.trans ?_)
    refine EventuallyEq.trans ?_ (indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1 : ℂ))).symm
    rw [Set.indicator_univ]
  rw [e, EB_one]

/-- **The embedding.** -/
theorem exists_embedding_aux (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : Nonempty (T.Embedding ω) := by
  classical
  have hL := hIn.lattice
  choose U hU using fun (ι : Type) (_ : Fintype ι) => exists_emb T hL hω ι
  have hprod : ∀ (ι : Type) [Fintype ι] (A : CopyFunctional ι) (v : T.HH ι) (B : ι → LocalFunctional),
      v = HT.tp (fun i => T.vecOf (B i)) → (∀ k σ, A.onLattice S k σ = ∏ i, (B i).F fun l => S.field k ((B i).f l) (σ i)) →
      U ι inferInstance v = Ultra.mk ω (A.rowVec S) := by
    intro ι _ A v B hv hA
    rw [hv, hU]
    congr 1
    funext k
    exact rowVec_congr _ _ fun σ => by rw [hA k σ, cop_onLattice]; rfl
  have hheat : ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (v : T.HH ι), (∀ i, 0 ≤ t i) → U ι inferInstance (T.heatH t v) = S.Kheat ω t (U ι inferInstance v) := by
    intro ι _ t v ht
    have : (U ι inferInstance).toContinuousLinearMap.comp (T.heatH t) = (S.Kheat ω t).comp (U ι inferInstance).toContinuousLinearMap := by
      refine ext_total T fun B => ?_
      change U ι inferInstance (T.heatH t (HT.tp fun i => T.vecOf (B i))) = S.Kheat ω t (U ι inferInstance (HT.tp fun i => T.vecOf (B i)))
      rw [hU, rows_heat T hL hω B t ht, ← hU, ScalingLimit.heatH, HT.map_tp]
      congr 2
      exact funext fun i => heat_vecOf T (B i) (t i) (ht i)
    exact congrArg (fun E => E v) this
  refine ⟨⟨fun ι _ => U ι inferInstance, hprod, ?_, ?_, hheat, ?_, ?_⟩⟩
  · -- functionals
    intro ι _ A
    have hcl : IsClosed (Set.range (U ι inferInstance)) := (U ι inferInstance).isometry.isClosedEmbedding.isClosed_range
    have hmem : Ultra.mk ω (A.rowVec S) ∈ closure (Set.range (U ι inferInstance)) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨J, a, K, hK, h⟩ := approx_products T A (ε := (ε / 2) ^ 2) (by positivity)
      refine ⟨_, ⟨∑ m ∈ J, a m • HT.tp fun i => T.vecOf (monoL A hK m i), rfl⟩, ?_⟩
      have hsum : ∀ J : Finset (Fin A.d →₀ ℕ), Ultra.Bdd (fun k => ∑ m ∈ J, a m • rows (S := S) (monoL A hK m) k) ∧
          U ι inferInstance (∑ m ∈ J, a m • HT.tp fun i => T.vecOf (monoL A hK m i)) = Ultra.mk ω fun k => ∑ m ∈ J, a m • rows (monoL A hK m) k := by
        intro J
        induction J using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, _root_.map_zero]
          have h0 : Ultra.Bdd fun k => (0 : S.L2 ι k) := ⟨0, fun _ => by simp⟩
          refine ⟨h0, ?_⟩
          have h1 := Ultra.mk_smul (ω := ω) 0 _ h0
          simp only [zero_smul] at h1
          exact h1.symm
        | insert m J hm ih =>
          simp only [Finset.sum_insert hm]
          have h1 := (rows_bdd (S := S) (monoL A hK m)).smul (a m)
          refine ⟨h1.add ih.1, ?_⟩
          rw [Ultra.mk_add _ _ h1 ih.1, _root_.map_add, _root_.map_smul, hU, ih.2, Ultra.mk_smul _ _ (rows_bdd _)]
      obtain ⟨hb, he⟩ := hsum J
      rw [he, dist_eq_norm, ← Ultra.mk_sub _ _ (rowVec_bdd A) hb]
      refine lt_of_le_of_lt (le_of_tendsto (Ultra.norm_mk _ ((rowVec_bdd A).sub hb)) (hω ?_)) (half_lt_self hε)
      filter_upwards [h, T.R_tendsto.eventually_ge_atTop 1] with k hk hR
      have hm : ∀ m, MemLp (prodF fun i => locF S (monoL A hK m i) k) 2 (S.lawN ι k) := fun m => Future.memLp fun i => locF_future _ hR
      have hA := onLattice_memLp (S := S) A hR
      have hs : MemLp (fun σ => ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ) 2 (S.lawN ι k) := memLp_finset_sum J fun m _ => (hm m).const_mul (a m)
      have e : A.rowVec S k - ∑ m ∈ J, a m • rows (S := S) (monoL A hK m) k =
          S.EB k Set.univ (vec S k fun σ => A.onLattice S k σ - ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ) := by
        rw [← vec_sub hA hs, ← vec_sum J a _ hm, _root_.map_sub, _root_.map_sum, rowVec_eq]
        congr 1
        exact Finset.sum_congr rfl fun m _ => by rw [_root_.map_smul, rows, cop_rowVec]
      rw [e]
      refine (norm_EB_apply _ _).trans ?_
      have h3 : ‖vec S k fun σ => A.onLattice S k σ - ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have hAs : MemLp (fun σ => A.onLattice S k σ - ∑ m ∈ J, a m * prodF (fun i => locF S (monoL A hK m i) k) σ) 2 (S.lawN ι k) := hA.sub hs
        rw [norm_vec_sq hAs]; exact hk
      exact le_of_abs_le (abs_le_of_sq_le_sq h3 (by positivity))
    rw [hcl.closure_eq] at hmem
    exact hmem
  · -- the vacuum
    intro ι _
    have h := hU ι inferInstance fun _ => oneL
    rw [funext fun _ : ι => vecOf_one T] at h
    exact h.trans (congrArg (Ultra.mk ω) (funext rows_one))
  · -- functions of the energy
    intro ι _ F v hF hc hs
    have hA : IsSelfAdjoint (T.stepH ι) := (HT.map_nonneg _ fun _ => heat_positive T 1 zero_le_one).isSelfAdjoint
    have hK : IsSelfAdjoint (S.Kheat ω fun _ : ι => 1) := by
      obtain ⟨k₀, hk⟩ := row_facts T hL
      refine (Ultra.map_nonneg _ (opBdd_heat fun k _ => ⌈1 * (S.R k : ℝ)⌉₊) (hω ?_)).isSelfAdjoint
      filter_upwards [eventually_ge_atTop k₀] with k hk'
      exact (hk k hk' ι).heat_pos _
    exact cfc_intertwine (U ι inferInstance).toContinuousLinearMap _ _ hA hK (fun x => hheat ι (fun _ => 1) x fun _ => zero_le_one) _ (continuous_ofEnergy hF hc hs) v
  · -- translations
    intro ι _ b v
    have : (U ι inferInstance).toContinuousLinearMap.comp (T.moveH b) = (S.Kmove ω b).comp (U ι inferInstance).toContinuousLinearMap := by
      refine ext_total T fun B => ?_
      change U ι inferInstance (T.moveH b (HT.tp fun i => T.vecOf (B i))) = S.Kmove ω b (U ι inferInstance (HT.tp fun i => T.vecOf (B i)))
      rw [hU, rows_move T hL hω B b, ← hU, ScalingLimit.moveH, HT.map_tp]
      congr 2
      exact funext fun i => U_vecOf T (B i) (b i)
    exact congrArg (fun E => E v) this

end main

end IsingCompleteness.Emb
