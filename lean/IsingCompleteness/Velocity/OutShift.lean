-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.Out
public import IsingCompleteness.Velocity.MainMass

/-!
# Translations of outgoing states, and the outgoing states of no particle and of one particle

1. Local functionals with the same values on the lattice have the same vector. So the product of no functional gives the vacuum, and the product of one functional gives its vector.
2. A translation in space moves all tests, a translation in time by `s` replaces `A t` by `A (t - s)`. Both keep the supports over `t D` for large `t`, if the supports of `A t` lie over `t D₀` with the closure of `D₀` in `D`.
3. The second moments of translated functionals have the same limits, because the vacuum is invariant. So the translated family is one approximation of the translated states, and the limit does not depend on the approximation.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

namespace OutShift

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ}

/-! ### Values on the lattice determine the vector -/

/-- A local functional with the growth of its function. -/
noncomputable def lv (A : LocalFunctional) : TraceclassAux.LV := ⟨A.d, A.f, A.F, A.test, TraceclassAux.growth_bdd A.continuous A.bounded⟩

lemma vec_congr {u v : TraceclassAux.LV} (h : ∀ k σ, u.val S k σ = v.val S k σ) : u.vec T = v.vec T := by
  have h1 := TraceclassAux.LV.vec_lin T (u := v) (v := v) (w := u) 1 0 fun k σ => by rw [h, one_mul, zero_mul, add_zero]
  rwa [one_smul, zero_smul, add_zero] at h1

lemma product_val (A : Fin n → LocalFunctional) (k : ℕ) (σ : Spins) :
    (lv (LocalFunctional.product A)).val S k σ = ∏ i, (lv (A i)).val S k σ := by
  change (∏ i, (A i).F fun j => S.field k ((LocalFunctional.product A).f (finSigmaFinEquiv ⟨i, j⟩)) σ) = ∏ i, (A i).F fun j => S.field k ((A i).f j) σ
  refine Finset.prod_congr rfl fun i _ => congrArg (A i).F (funext fun j => ?_)
  change S.field k ((fun p : (Σ i, Fin (A i).d) => (A p.1).f p.2) (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩))) σ = _
  rw [Equiv.symm_apply_apply]

lemma vecOf_product_zero (A : Fin 0 → LocalFunctional) : T.vecOf (LocalFunctional.product A) = T.vac := by
  have h1 : (lv (LocalFunctional.product A)).vec T = TraceclassAux.LV.one.vec T := vec_congr fun k σ => by
    rw [product_val, Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  exact h1.trans (T.locVec_one _)

lemma vecOf_product_one (A : Fin 1 → LocalFunctional) : T.vecOf (LocalFunctional.product A) = T.vecOf (A 0) := by
  have h1 : (lv (LocalFunctional.product A)).vec T = (lv (A 0)).vec T := vec_congr fun k σ => by
    rw [product_val, Fin.prod_univ_one]
  exact h1

lemma time_cancel (t : ℝ) (v : T.H) : T.U (0, 0, t) (T.U (0, 0, -t) v) = v := by
  have h : ((0, 0, -t) : Vec3) = -(0, 0, t) := by ext <;> simp
  rw [h]
  exact HR.U_cancel_neg T _ v

/-! ### Translations of local functionals in space -/

/-- The functional with all tests translated in space. -/
noncomputable def shift (A : LocalFunctional) (b : ℝ × ℝ) : LocalFunctional where
  d := A.d
  f i := translate (b.1, b.2, 0) (A.f i)
  F := A.F
  test i := LimB.isPosTest_translate (A.test i) b
  continuous := A.continuous
  bounded := A.bounded

lemma vecOf_shift (A : LocalFunctional) (b : ℝ × ℝ) : T.vecOf (shift A b) = T.U (b.1, b.2, 0) (T.vecOf A) :=
  (T.U_locVec b A.d A.f A.F A.test (TraceclassAux.growth_bdd A.continuous A.bounded)).symm

lemma vecOf_product_shift (A : Fin n → LocalFunctional) (b : ℝ × ℝ) :
    T.vecOf (LocalFunctional.product fun i => shift (A i) b) = T.U (b.1, b.2, 0) (T.vecOf (LocalFunctional.product A)) :=
  vecOf_shift (LocalFunctional.product A) b

/-- The second moments converge, and the limit does not change under translations. -/
lemma moment_tendsto (T : ScalingLimit S) (A : LocalFunctional) : ∃ L : ℝ, ∀ b : ℝ × ℝ,
    Tendsto (fun k => ∫ σ, ‖A.F fun i => S.field k (translate (b.1, b.2, 0) (A.f i)) σ‖ ^ 2 ∂(S.μ k)) atTop (nhds L) := by
  let G : (Fin A.d → ℝ) → ℂ := fun x => ((‖A.F x‖ ^ 2 : ℝ) : ℂ)
  have hG : PolyGrowth G := by
    obtain ⟨M, hM⟩ := A.bounded
    refine TraceclassAux.growth_bdd (Complex.continuous_ofReal.comp (A.continuous.norm.pow 2)) ⟨M ^ 2, fun x => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  refine ⟨(⟪T.vac, T.locVec A.d A.f G⟫_ℂ).re, fun b => ?_⟩
  have h1 := Emb.mean_tendsto T A.d (fun i => translate (b.1, b.2, 0) (A.f i)) (fun i => LimB.isPosTest_translate (A.test i) b) G hG
  rw [T.locVec_one, ← T.U_locVec b A.d A.f G A.test hG] at h1
  have h2 : ⟪T.vac, T.U (b.1, b.2, 0) (T.locVec A.d A.f G)⟫_ℂ = ⟪T.vac, T.locVec A.d A.f G⟫_ℂ := by
    have h3 := HR.U_inner T (b.1, b.2, 0) T.vac (T.locVec A.d A.f G)
    rwa [HR.U_vac] at h3
  rw [h2] at h1
  refine ((Complex.continuous_re.tendsto _).comp h1).congr fun k => ?_
  have h4 : ∫ σ, G (fun i => S.field k (translate (b.1, b.2, 0) (A.f i)) σ) ∂(S.μ k) = ((∫ σ, ‖A.F fun i => S.field k (translate (b.1, b.2, 0) (A.f i)) σ‖ ^ 2 ∂(S.μ k) : ℝ) : ℂ) :=
    integral_complex_ofReal
  simp only [Function.comp]
  rw [h4, Complex.ofReal_re]

lemma moment_shift (T : ScalingLimit S) {A : LocalFunctional} {C C' : ℝ} (h : A.MomentLE S C) (hC : C < C') (b : ℝ × ℝ) : (shift A b).MomentLE S C' := by
  obtain ⟨L, hL⟩ := moment_tendsto T A
  have h1 := hL 0
  have e : ∀ f : Vec3 → ℝ, translate ((0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2, 0) f = f := fun f => by
    funext x
    change f (x - 0) = f x
    rw [sub_zero]
  simp only [e] at h1
  exact (hL b).eventually_le_const ((le_of_tendsto h1 h).trans_lt hC)

/-! ### The regions -/

lemma region_shift {D₀ D : Set (ℝ × ℝ)} (hD : IsOpen D) (hc : IsCompact (closure D₀)) (hs : closure D₀ ⊆ D) (b : ℝ × ℝ) (s : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ p : ℝ × ℝ, p - b ∈ (t - s) • D₀ → p ∈ t • D := by
  obtain ⟨δ, hδ, h1⟩ := hc.exists_thickening_subset_open hD hs
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop ((‖b‖ + |s| * R) / δ)] with t ht0 ht p hp
  obtain ⟨d, hd, e⟩ := Set.mem_smul_set.1 hp
  refine Set.mem_smul_set.2 ⟨t⁻¹ • p, h1 (Metric.mem_thickening_iff.2 ⟨d, subset_closure hd, ?_⟩), smul_inv_smul₀ ht0.ne' p⟩
  have e1 : p = (t - s) • d + b := by rw [e, sub_add_cancel]
  have e2 : t⁻¹ • p - d = t⁻¹ • (b - s • d) := by
    have e3 : t⁻¹ • (t • d) = d := inv_smul_smul₀ ht0.ne' d
    calc t⁻¹ • p - d = t⁻¹ • ((t - s) • d + b) - t⁻¹ • (t • d) := by rw [e3, ← e1]
      _ = t⁻¹ • (b - s • d) := by
        rw [← smul_sub, sub_smul]
        congr 1
        abel
  rw [dist_eq_norm, e2, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
  have h2 : ‖b - s • d‖ ≤ ‖b‖ + |s| * R := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR d (subset_closure hd)) (abs_nonneg _)))
  exact h2.trans_lt ((div_lt_iff₀ hδ).1 ht)

variable {x : Fin n → T.H}

lemma localizes_mono {l : Filter ℝ} {D₀ D : Fin n → Set (ℝ × ℝ)} (h : ∀ i, D₀ i ⊆ D i) {A : ℝ → Fin n → LocalFunctional} (hA : T.Localizes l D₀ x A) : T.Localizes l D x A := by
  obtain ⟨⟨h₀, h1⟩, h2, h3⟩ := hA
  refine ⟨⟨h₀, ?_⟩, h2, h3⟩
  filter_upwards [h1] with t ht i
  exact ⟨fun j y hy => Set.smul_set_mono (h i) ((ht i).1 j y hy), (ht i).2⟩

lemma tendsto_time (s : ℝ) : Tendsto (fun t : ℝ => t - s) atTop atTop := by
  simpa only [sub_eq_add_neg, id] using tendsto_atTop_add_const_right atTop (-s) (tendsto_id (α := ℝ) (x := atTop))

/-- The translated family is localized. -/
lemma localizes_shift {D₀ D : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i)) (hc : ∀ i, IsCompact (closure (D₀ i))) (hs : ∀ i, closure (D₀ i) ⊆ D i)
    {A : ℝ → Fin n → LocalFunctional} (hA : T.Localizes atTop D₀ x A) (a : Vec3) :
    T.Localizes atTop D (fun i => T.U a (x i)) fun t i => shift (A (t - a.2.2) i) (a.1, a.2.1) := by
  obtain ⟨⟨h₀, h1⟩, ⟨C, h2⟩, h3⟩ := hA
  have hτ := tendsto_time a.2.2
  refine ⟨⟨h₀, ?_⟩, ⟨C + 1, ?_⟩, fun i => ?_⟩
  · filter_upwards [hτ.eventually h1, eventually_all.2 fun i => region_shift (hD i) (hc i) (hs i) (a.1, a.2.1) a.2.2] with t b1 b2 i
    have key : ∀ (j : Fin (A (t - a.2.2) i).d) (y : Vec3), y ∈ tsupport (translate (a.1, a.2.1, 0) ((A (t - a.2.2) i).f j)) → y - (a.1, a.2.1, 0) ∈ tsupport ((A (t - a.2.2) i).f j) := fun j y hy => by
      rw [LimB.tsupport_translate'] at hy
      exact hy
    refine ⟨fun j y hy => b2 i (y.1, y.2.1) ((b1 i).1 j _ (key j y hy)), fun j y hy => ?_⟩
    have b3 : y.2.2 - 0 ≤ h₀ := (b1 i).2 j _ (key j y hy)
    rwa [sub_zero] at b3
  · filter_upwards [hτ.eventually h2] with t b1 i
    exact moment_shift T (b1 i) (lt_add_one C) _
  · refine ((h3 i).comp hτ).congr fun t => ?_
    have e : T.U (0, 0, -t) (T.U a (x i)) = T.U (a.1, a.2.1, 0) (T.U (0, 0, -(t - a.2.2)) (x i)) := by
      rw [← T.U_add, ← T.U_add]
      congr 2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change 0 + a.1 = a.1 + 0
        ring
      · change 0 + a.2.1 = a.2.1 + 0
        ring
      · change -t + a.2.2 = 0 + -(t - a.2.2)
        ring
    rw [e, vecOf_shift, ← map_sub, T.U_norm]
    rfl

end

end OutShift

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {w : T.H}

/-- The outgoing state of no particle is the vacuum. -/
theorem out_zero (hIn : LimitInputs T) {D : Fin 0 → Set (ℝ × ℝ)} {x : Fin 0 → T.H} (hw : IsOut T D x w) : w = T.vac := by
  have h1 := hw (fun _ i => i.elim0) ⟨⟨0, Eventually.of_forall fun t i => i.elim0⟩, ⟨0, Eventually.of_forall fun t i => i.elim0⟩, fun i => i.elim0⟩
  simp only [OutShift.vecOf_product_zero, HR.U_vac] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- The outgoing state of one particle is the state itself. -/
theorem out_one (hIn : LimitInputs T) {D K : Fin 1 → Set (ℝ × ℝ)} {x : Fin 1 → T.H} (h : Adapted T D K x) (hw : IsOut T D x w) : w = x 0 := by
  obtain ⟨A, hA⟩ := exists_localizes hIn h
  have h1 := hw A hA
  simp only [OutShift.vecOf_product_one] at h1
  refine tendsto_nhds_unique h1 (tendsto_iff_norm_sub_tendsto_zero.2 ((hA.approx 0).congr fun t => ?_))
  rw [← T.U_norm (0, 0, t), map_sub, OutShift.time_cancel]

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- Translations in space and time act on the factors. -/
theorem out_translate (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a : Vec3) (h : Adapted T D K x) (hw : IsOut T D x w) :
    Adapted T D K (fun i => T.U a (x i)) ∧ IsOut T D (fun i => T.U a (x i)) (T.U a w) := by
  have hU : Adapted T D K (fun i => T.U a (x i)) := ⟨fun i => U_particles a (h.particle i), h.region, h.disjoint, fun i => by
    have h1 := h.velocity i
    unfold ScalingLimit.VelocityIn at h1 ⊢
    rwa [HR.spec_U_eq]⟩
  refine ⟨hU, ?_⟩
  obtain ⟨w', hw', -⟩ := exists_out 𝒦 h𝒦 hIn hω hU
  -- smaller open sets
  choose D₀ hD₀ hK hcl hc using fun i => exists_open_between_and_isCompact_closure (h.velocity i).1 (h.region i).1 (h.region i).2.2
  have hsub : ∀ i, D₀ i ⊆ D i := fun i => subset_closure.trans (hcl i)
  have h₀ : Adapted T D₀ K x := ⟨h.particle, fun i => ⟨hD₀ i, (h.region i).2.1.subset (hsub i), hK i⟩,
    fun i j hij => (h.disjoint i j hij).mono (closure_mono (hsub i)) (closure_mono (hsub j)), h.velocity⟩
  obtain ⟨A, hA⟩ := exists_localizes hIn h₀
  have h1 := hw A (OutShift.localizes_mono hsub hA)
  have h2 := hw' _ (OutShift.localizes_shift (fun i => (h.region i).1) hc hcl hA a)
  have h3 : Tendsto (fun t : ℝ => T.U a (T.U (0, 0, t - a.2.2) (T.vecOf (LocalFunctional.product (A (t - a.2.2)))))) atTop (nhds (T.U a w)) :=
    ((T.U a).continuous.tendsto w).comp (h1.comp (OutShift.tendsto_time a.2.2))
  have h4 : w' = T.U a w := by
    refine tendsto_nhds_unique h2 (h3.congr fun t => ?_)
    rw [OutShift.vecOf_product_shift, ← T.U_add, ← T.U_add]
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change a.1 + 0 = 0 + a.1
      ring
    · change a.2.1 + 0 = 0 + a.2.1
      ring
    · change a.2.2 + (t - a.2.2) = t + 0
      ring
  rw [← h4]
  exact hw'

end

end IsingCompleteness.VelMain
