-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInnerCluster
public import IsingCompleteness.Velocity.Out
public import IsingCompleteness.Velocity.MainMass

/-!
# The outgoing state is linear in every particle

1. The particle states with velocities in a compact set and with bounded energies are a subspace.
2. Linear combinations of localized approximations are localized approximations.
3. The outgoing states are the values of a multilinear map.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutInner
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter Emb

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S}

/-! ### Particle states with velocities in a set -/

/-- The energies up to `y`. -/
def lowE (y : ℝ) : Set Vec3 := {k | k.2.2 ≤ y}

lemma measurable_lowE (y : ℝ) : MeasurableSet (lowE y) := measurableSet_le (by fun_prop) measurable_const

/-- The particle states with velocities in `K` and with bounded energies. -/
noncomputable def velP (T : ScalingLimit S) (K : Set (ℝ × ℝ)) : Submodule ℂ T.H where
  carrier := {x | x ∈ T.particles ∧ T.E (HR.vv ⁻¹' K) x = x ∧ ∃ y : ℝ, ∀ y' ≥ y, T.E (lowE y') x = x}
  zero_mem' := ⟨T.particles.zero_mem, map_zero _, 0, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨a1, a2, y, a3⟩ ⟨b1, b2, y', b3⟩
    exact ⟨T.particles.add_mem a1 b1, by rw [map_add, a2, b2], max y y', fun z hz => by
      rw [map_add, a3 z ((le_max_left _ _).trans hz), b3 z ((le_max_right _ _).trans hz)]⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, y, a3⟩
    exact ⟨T.particles.smul_mem c a1, by rw [map_smul, a2], y, fun z hz => by rw [map_smul, a3 z hz]⟩

lemma mem_velP {K : Set (ℝ × ℝ)} (hK : IsCompact K) (x : T.H) : x ∈ velP T K ↔ x ∈ T.particles ∧ T.VelocityIn x K := by
  have hm : MeasurableSet (HR.vv ⁻¹' K) := HR.measurable_vv hK.measurableSet
  constructor
  · rintro ⟨h1, h2, y, h3⟩
    refine ⟨h1, hK, HR.spec_null_of_fix T hm h2 (B := {k | velocityOf k ∉ K}) (Set.disjoint_left.2 fun k hk hk' => hk' hk), y, ?_⟩
    exact HR.spec_null_of_fix T (measurable_lowE y) (h3 y le_rfl) (Set.disjoint_left.2 fun k (hk : k.2.2 ≤ y) (hk' : y < k.2.2) => absurd hk (not_le.2 hk'))
  · rintro ⟨h1, -, h2, y, h3⟩
    refine ⟨h1, HR.E_fix T hm h2, y, fun y' hy => HR.E_fix T (measurable_lowE y') (measure_mono_null (fun k hk => ?_) h3)⟩
    exact lt_of_le_of_lt hy (not_le.1 hk)

/-- Particle states are invariant under the projections. -/
lemma E_particles {A : Set Vec3} (hA : MeasurableSet A) {x : T.H} (hx : x ∈ T.particles) : T.E A x ∈ T.particles := by
  have h1 : T.particles ≤ T.particles.comap (T.E A).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) ((Submodule.isClosed_topologicalClosure _).preimage (T.E A).continuous)
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_))
    change T.E A u ∈ T.massSpace {μ}
    rw [HR.mem_massSpace T (measurableSet_singleton μ), HR.E_comm T (HR.measurable_shell μ) hA, (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu]
  exact h1 hx

lemma E_velP {K L : Set (ℝ × ℝ)} (hL : MeasurableSet L) {x : T.H} (hx : x ∈ velP T K) : T.E (HR.vv ⁻¹' L) x ∈ velP T L := by
  have hm : MeasurableSet (HR.vv ⁻¹' L) := HR.measurable_vv hL
  obtain ⟨h1, -, y, h3⟩ := hx
  exact ⟨E_particles hm h1, by rw [← T.E_inter _ _ hm hm, Set.inter_self], y, fun y' hy => by rw [HR.E_comm T (measurable_lowE y') hm, h3 y' hy]⟩

lemma velP_mono {K L : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hL : MeasurableSet L) (h : K ⊆ L) : velP T K ≤ velP T L := by
  rintro x ⟨h1, h2, h3⟩
  have hm : MeasurableSet (HR.vv ⁻¹' K) := HR.measurable_vv hK
  have hm' : MeasurableSet (HR.vv ⁻¹' L) := HR.measurable_vv hL
  refine ⟨h1, ?_, h3⟩
  rw [← h2, ← T.E_inter _ _ hm' hm, Set.inter_eq_self_of_subset_right (Set.preimage_mono h)]

/-- Particle states are orthogonal to the vacuum. -/
lemma vac_particles {x : T.H} (hx : x ∈ T.particles) : ⟪T.vac, x⟫_ℂ = 0 := by
  have h1 : T.particles ≤ (ℂ ∙ T.vac)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h2 := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
    have h3 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine HR.E_eq_zero T (HR.measurable_shell μ) ?_
      rw [spec_vac, Measure.dirac_apply' _ (HR.measurable_shell μ), Set.indicator_of_notMem]
      intro h
      have h4 : mass 0 = μ := h
      rw [HR.mass_zero] at h4
      exact (ne_of_gt (show 0 < μ from hμ)) h4.symm
    rw [← h2, ← T.E_symm _ (HR.measurable_shell μ), h3, inner_zero_left]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx)

/-- Particle states with velocities in disjoint sets are orthogonal. -/
lemma velP_orth {K L : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hL : MeasurableSet L) (h : Disjoint K L) {x y : T.H} (hx : x ∈ velP T K) (hy : y ∈ velP T L) : ⟪x, y⟫_ℂ = 0 := by
  rw [← hx.2.1, ← hy.2.1]
  exact HR.E_orth T (HR.measurable_vv hK) (HR.measurable_vv hL) (Disjoint.preimage _ h) x y

/-! ### Linear combinations of functionals -/

/-- A linear combination of two functionals. -/
noncomputable def combL (A B : LocalFunctional) (c c' : ℂ) : LocalFunctional where
  d := A.d + B.d
  f := Fin.append A.f B.f
  F := fun x => c * A.F (fun i => x (Fin.castAdd _ i)) + c' * B.F (fun i => x (Fin.natAdd _ i))
  test := ((lv A).comb (lv B) c c').pos
  continuous := ((lv A).comb (lv B) c c').growth.1
  bounded := by
    obtain ⟨M, hM⟩ := A.bounded
    obtain ⟨N, hN⟩ := B.bounded
    refine ⟨‖c‖ * M + ‖c'‖ * N, fun x => (norm_add_le _ _).trans ?_⟩
    rw [norm_mul, norm_mul]
    gcongr
    · exact hM _
    · exact hN _

lemma val_comb (A B : LocalFunctional) (c c' : ℂ) (k : ℕ) (σ : Spins) : (lv (combL A B c c')).val S k σ = c * (lv A).val S k σ + c' * (lv B).val S k σ := by
  simp only [TraceclassAux.LV.val, lv, combL, Fin.append_left, Fin.append_right]

lemma vecOf_comb (A B : LocalFunctional) (c c' : ℂ) : T.vecOf (combL A B c c') = c • T.vecOf A + c' • T.vecOf B :=
  TraceclassAux.LV.vec_lin T (u := lv A) (v := lv B) (w := lv (combL A B c c')) c c' fun k σ => val_comb A B c c' k σ

lemma within_comb {A B : LocalFunctional} (c c' : ℂ) {E : Set (ℝ × ℝ)} {h h' : ℝ} (hA : Within A E h) (hB : Within B E h') : Within (combL A B c c') E (max h h') := by
  have key : ∀ i : Fin (A.d + B.d), ∀ x ∈ tsupport (Fin.append A.f B.f i), (x.1, x.2.1) ∈ E ∧ x.2.2 ≤ max h h' := by
    refine Fin.addCases (fun i x hx => ?_) (fun i x hx => ?_)
    · rw [Fin.append_left] at hx
      exact ⟨hA.1 i x hx, (hA.2 i x hx).trans (le_max_left _ _)⟩
    · rw [Fin.append_right] at hx
      exact ⟨hB.1 i x hx, (hB.2 i x hx).trans (le_max_right _ _)⟩
  exact ⟨fun i x hx => (key i x hx).1, fun i x hx => (key i x hx).2⟩

include T in
lemma moment_comb {A B : LocalFunctional} (c c' : ℂ) {M N : ℝ} (hA : A.MomentLE S M) (hB : B.MomentLE S N) :
    (combL A B c c').MomentLE S (2 * ‖c‖ ^ 2 * M + 2 * ‖c'‖ ^ 2 * N) := by
  filter_upwards [hA, hB, TraceclassAux.eventually_R T] with k h1 h2 hR
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  have i1 : ∀ D : LocalFunctional, Integrable (fun σ => ‖(lv D).val S k σ‖ ^ 2) (S.μ k) := fun D => by
    obtain ⟨hu, N, hN⟩ := (lv D).val_bdd S k hR
    exact Integrable.of_bound (hu.norm.pow_const 2).aestronglyMeasurable (N ^ 2) (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hN σ) 2)
  change ∫ σ, ‖(lv (combL A B c c')).val S k σ‖ ^ 2 ∂(S.μ k) ≤ _
  change ∫ σ, ‖(lv A).val S k σ‖ ^ 2 ∂(S.μ k) ≤ _ at h1
  change ∫ σ, ‖(lv B).val S k σ‖ ^ 2 ∂(S.μ k) ≤ _ at h2
  have h3 : ∫ σ, ‖(lv (combL A B c c')).val S k σ‖ ^ 2 ∂(S.μ k) ≤
      ∫ σ, (2 * ‖c‖ ^ 2 * ‖(lv A).val S k σ‖ ^ 2 + 2 * ‖c'‖ ^ 2 * ‖(lv B).val S k σ‖ ^ 2) ∂(S.μ k) := by
    refine integral_mono (i1 _) (((i1 A).const_mul _).add ((i1 B).const_mul _)) fun σ => ?_
    simp only [val_comb]
    have h4 := norm_add_le (c * (lv A).val S k σ) (c' * (lv B).val S k σ)
    rw [norm_mul, norm_mul] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖c‖ * ‖(lv A).val S k σ‖ - ‖c'‖ * ‖(lv B).val S k σ‖)]
  rw [integral_add ((i1 A).const_mul _) ((i1 B).const_mul _), integral_const_mul, integral_const_mul] at h3
  refine h3.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Localized approximations -/

section loc
variable {n : ℕ} {D : Fin n → Set (ℝ × ℝ)} {l : Filter ℝ}

lemma localizes_iff {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional} : T.Localizes l D x A ↔
    (∃ h M : ℝ, ∀ᶠ t in l, ∀ i, Within (A t i) (t • D i) h ∧ (A t i).MomentLE S M) ∧ ∀ i, Tendsto (fun t => ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖) l (nhds 0) := by
  constructor
  · rintro ⟨⟨h, h1⟩, ⟨M, h2⟩, h3⟩
    refine ⟨⟨h, M, ?_⟩, h3⟩
    filter_upwards [h1, h2] with t a b i
    exact ⟨a i, b i⟩
  · rintro ⟨⟨h, M, h1⟩, h3⟩
    exact ⟨⟨h, h1.mono fun t a i => (a i).1⟩, ⟨M, h1.mono fun t a i => (a i).2⟩, h3⟩

lemma within_mono {A : LocalFunctional} {E E' : Set (ℝ × ℝ)} {h h' : ℝ} (hA : Within A E h) (hE : E ⊆ E') (hh : h ≤ h') : Within A E' h' :=
  ⟨fun i x hx => hE (hA.1 i x hx), fun i x hx => (hA.2 i x hx).trans hh⟩

lemma moment_mono {A : LocalFunctional} {M M' : ℝ} (hA : A.MomentLE S M) (h : M ≤ M') : A.MomentLE S M' := hA.mono fun _ hk => hk.trans h

lemma localizes_mono {D' : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional} (hA : T.Localizes l D x A) (h : ∀ i, D i ⊆ D' i) :
    T.Localizes l D' x A := by
  rw [localizes_iff] at hA ⊢
  obtain ⟨⟨b, M, h1⟩, h2⟩ := hA
  exact ⟨⟨b, M, h1.mono fun t a i => ⟨within_mono (a i).1 (Set.smul_set_mono (h i)) le_rfl, (a i).2⟩⟩, h2⟩

/-- The functional number `i` is replaced. -/
lemma localizes_update {x : Fin n → T.H} (i : Fin n) {u v w : T.H} {A B : ℝ → Fin n → LocalFunctional} (hA : T.Localizes l D (Function.update x i u) A)
    (hB : T.Localizes l D (Function.update x i v) B) (c c' : ℂ) (hw : w = c • u + c' • v) :
    T.Localizes l D (Function.update x i w) fun t => Function.update (A t) i (combL (A t i) (B t i) c c') := by
  rw [localizes_iff] at hA hB ⊢
  obtain ⟨⟨h, M, a1⟩, a2⟩ := hA
  obtain ⟨⟨h', M', b1⟩, b2⟩ := hB
  refine ⟨⟨max h h', max M (2 * ‖c‖ ^ 2 * M + 2 * ‖c'‖ ^ 2 * M'), ?_⟩, fun j => ?_⟩
  · filter_upwards [a1, b1] with t a b j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact ⟨within_comb c c' (a j).1 (b j).1, moment_mono (moment_comb (T := T) c c' (a j).2 (b j).2) (le_max_right _ _)⟩
    · rw [Function.update_of_ne hj]
      exact ⟨within_mono (a j).1 subset_rfl (le_max_left _ _), moment_mono (a j).2 (le_max_left _ _)⟩
  · by_cases hj : j = i
    · subst hj
      have a3 := (a2 j).const_mul ‖c‖
      have b3 := (b2 j).const_mul ‖c'‖
      have h3 := a3.add b3
      simp only [mul_zero, add_zero, Function.update_self] at h3 ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h3
      have h4 : T.vecOf (combL (A t j) (B t j) c c') - T.U (0, 0, -t) w = c • (T.vecOf (A t j) - T.U (0, 0, -t) u) + c' • (T.vecOf (B t j) - T.U (0, 0, -t) v) := by
        rw [vecOf_comb, hw, map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
      rw [h4]
      exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    · have a3 := a2 j
      simp only [Function.update_of_ne hj] at a3 ⊢
      exact a3

/-- The product is linear in the functional number `i`. -/
lemma vecOf_product_comb (A : Fin n → LocalFunctional) (i : Fin n) (B : LocalFunctional) (c c' : ℂ) :
    T.vecOf (LocalFunctional.product (Function.update A i (combL (A i) B c c'))) =
      c • T.vecOf (LocalFunctional.product A) + c' • T.vecOf (LocalFunctional.product (Function.update A i (combL (A i) B 0 1))) := by
  refine TraceclassAux.LV.vec_lin T (u := lv (LocalFunctional.product A)) (v := lv (LocalFunctional.product (Function.update A i (combL (A i) B 0 1))))
    (w := lv (LocalFunctional.product (Function.update A i (combL (A i) B c c')))) c c' fun k σ => ?_
  have key : ∀ Z : LocalFunctional, ∏ j, (lv (Function.update A i Z j)).val S k σ = (lv Z).val S k σ * ∏ j ∈ Finset.univ.erase i, (lv (A j)).val S k σ := fun Z => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have key' : ∏ j, (lv (A j)).val S k σ = (lv (A i)).val S k σ * ∏ j ∈ Finset.univ.erase i, (lv (A j)).val S k σ := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [val_product, val_product, val_product, key, key, key', val_comb, val_comb]
  ring

end loc

/-! ### Outgoing states -/

section out
variable {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)}

lemma isOut_unique (hIn : LimitInputs T) {x : Fin n → T.H} (h : Adapted T D K x) {w w' : T.H} (hw : IsOut T D x w) (hw' : IsOut T D x w') : w = w' := by
  obtain ⟨A, hA⟩ := exists_localizes hIn h
  exact tendsto_nhds_unique (hw A hA) (hw' A hA)

/-- Outgoing states are linear in every particle. -/
lemma isOut_comb (hIn : LimitInputs T) {x : Fin n → T.H} (i : Fin n) {u v z : T.H} (hu : Adapted T D K (Function.update x i u)) (hv : Adapted T D K (Function.update x i v))
    {w₁ w₂ w : T.H} (h₁ : IsOut T D (Function.update x i u) w₁) (h₂ : IsOut T D (Function.update x i v) w₂) (c c' : ℂ) (hz : z = c • u + c' • v)
    (h : IsOut T D (Function.update x i z) w) : w = c • w₁ + c' • w₂ := by
  obtain ⟨A, hA⟩ := exists_localizes hIn hu
  obtain ⟨B, hB⟩ := exists_localizes hIn hv
  have h3 := h _ (localizes_update i hA hB c c' hz)
  have h4 := h₂ _ (localizes_update i hA hB 0 1 (by rw [zero_smul, one_smul, zero_add]))
  have h5 := h₁ A hA
  refine tendsto_nhds_unique h3 (((h5.const_smul c).add (h4.const_smul c')).congr fun t => ?_)
  rw [vecOf_product_comb (A t) i (B t i) c c', map_add, map_smul, map_smul]

lemma adapted_velP (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i) (hdisj : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j)))
    (hK : ∀ i, IsCompact (K i)) {x : Fin n → T.H} (hx : ∀ i, x i ∈ velP T (K i)) : Adapted T D K x :=
  ⟨fun i => (hx i).1, hD, hdisj, fun i => ((mem_velP (hK i) _).1 (hx i)).2⟩

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **The outgoing states as a multilinear map.** -/
theorem exists_outMap (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) (hK : ∀ i, IsCompact (K i)) :
    ∃ W : ContinuousMultilinearMap ℂ (fun i => velP T (K i)) T.H, ∀ x : ∀ i, velP T (K i), IsOut T D (fun i => (x i : T.H)) (W x) := by
  have had : ∀ x : ∀ i, velP T (K i), Adapted T D K fun i => (x i : T.H) := fun x => adapted_velP hD hdisj hK fun i => (x i).2
  choose W hW hn using fun x : ∀ i, velP T (K i) => exists_out 𝒦 h𝒦 hIn hω (had x)
  have hup : ∀ (x : ∀ i, velP T (K i)) (i : Fin n) (u : velP T (K i)), (fun j => ((Function.update x i u j : velP T (K j)) : T.H)) = Function.update (fun j => (x j : T.H)) i (u : T.H) := by
    intro x i u
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hlin : ∀ (x : ∀ i, velP T (K i)) (i : Fin n) (u v z : velP T (K i)) (c c' : ℂ), z = c • u + c' • v →
      W (Function.update x i z) = c • W (Function.update x i u) + c' • W (Function.update x i v) := by
    intro x i u v z c c' hz
    have a1 := had (Function.update x i u)
    have a2 := had (Function.update x i v)
    have b1 := hW (Function.update x i u)
    have b2 := hW (Function.update x i v)
    have b3 := hW (Function.update x i z)
    rw [hup] at a1 a2 b1 b2 b3
    exact isOut_comb hIn i a1 a2 b1 b2 c c' (by rw [hz]; rfl) b3
  let W' : MultilinearMap ℂ (fun i => velP T (K i)) T.H :=
    { toFun := W
      map_update_add' := by
        intro inst x i u v
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        have h := hlin x i u v (u + v) 1 1 (by rw [one_smul, one_smul])
        rwa [one_smul, one_smul] at h
      map_update_smul' := by
        intro inst x i c u
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        have h := hlin x i u u (c • u) c 0 (by rw [zero_smul, add_zero])
        rwa [zero_smul, add_zero] at h }
  exact ⟨W'.mkContinuous 1 fun x => by rw [one_mul]; exact (hn x).le, fun x => hW x⟩

end out

end IsingCompleteness.VelMain.OutInner
