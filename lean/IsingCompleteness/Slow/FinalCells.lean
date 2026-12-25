-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalWigner

/-!
# Means over the time, uniformly on finitely many cells of momenta

`fibOp X t` is the operator with the fibers `t p`. If the fibers are compact and norm continuous, the ball of the momenta is divided into finitely many cells `A i`, each with its
own number `N i` of times, such that the mean of the form of `F t F` over the times `j < N i` is small on the vectors with momenta in `A i`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T)

/-- The change of the form of an operator if the operator and the vector change. -/
theorem form_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : H →L[ℂ] H) (y z : H) (q η : ℝ) (hy : ‖y‖ ≤ q) (hz : ‖z‖ ≤ q) (h : ‖y - z‖ ≤ η * q) :
    ‖⟪y, A y⟫_ℂ‖ ≤ ‖⟪z, B z⟫_ℂ‖ + (‖A - B‖ + 2 * ‖B‖ * η) * q ^ 2 := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hy
  have e : ⟪y, A y⟫_ℂ = ⟪z, B z⟫_ℂ + (⟪y, (A - B) y⟫_ℂ + (⟪y, B (y - z)⟫_ℂ + ⟪y - z, B z⟫_ℂ)) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub, inner_sub_left, inner_sub_right]; ring
  have h1 : ‖⟪y, (A - B) y⟫_ℂ‖ ≤ ‖A - B‖ * q ^ 2 := by
    calc _ ≤ ‖y‖ * ‖(A - B) y‖ := norm_inner_le_norm _ _
      _ ≤ q * (‖A - B‖ * q) := by gcongr; exact ((A - B).le_opNorm y).trans (by gcongr)
      _ = _ := by ring
  have h2 : ‖⟪y, B (y - z)⟫_ℂ‖ ≤ ‖B‖ * η * q ^ 2 := by
    calc _ ≤ ‖y‖ * ‖B (y - z)‖ := norm_inner_le_norm _ _
      _ ≤ q * (‖B‖ * (η * q)) := by gcongr; exact (B.le_opNorm _).trans (by gcongr)
      _ = _ := by ring
  have h3 : ‖⟪y - z, B z⟫_ℂ‖ ≤ ‖B‖ * η * q ^ 2 := by
    calc _ ≤ ‖y - z‖ * ‖B z‖ := norm_inner_le_norm _ _
      _ ≤ (η * q) * (‖B‖ * q) := mul_le_mul h ((B.le_opNorm z).trans (by gcongr)) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
  have := norm_add_le (⟪y, B (y - z)⟫_ℂ) (⟪y - z, B z⟫_ℂ)
  nlinarith

/-- The mean over the time stays small near a momentum. -/
theorem fiber_mean_near {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hc : ∀ p, IsCompactOperator (t p)) (p₀ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : Finset ℝ, (∀ μ ∈ D₁, X.pr {μ} ≠ 0) ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ p in nhds p₀, ∀ D₂ : Finset ℝ, D₁ ⊆ D₂ → ∀ x,
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p j x, t p (cutPhase X D₂ p j x)⟫_ℂ‖ ≤ ε * ‖x‖ ^ 2 := by
  obtain ⟨D₁, hD₁, N, hN, h⟩ := fiber_mean X (hc p₀) p₀ (half_pos hε)
  refine ⟨D₁, hD₁, N, hN, ?_⟩
  let g : ℕ → ℝ × ℝ → ℝ := fun j p => ‖t p - t p₀‖ + 2 * ‖t p₀‖ * ‖X.phase (tm (-(j : ℝ))) p - X.phase (tm (-(j : ℝ))) p₀‖
  have hg : ∀ j, ∀ᶠ p in nhds p₀, g j p < ε / 2 := fun j => by
    have hcont : Continuous (g j) := by
      have := phase_continuous X (tm (-(j : ℝ)))
      fun_prop
    have h0 : g j p₀ = 0 := by simp [g]
    exact (hcont.tendsto p₀).eventually (gt_mem_nhds (by rw [h0]; positivity))
  filter_upwards [(Finset.range N).eventually_all.2 fun j _ => hg j] with p hp D₂ hD x
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p j x, t p (cutPhase X D₂ p j x)⟫_ℂ‖ ≤
      ‖⟪cutPhase X D₂ p₀ j x, t p₀ (cutPhase X D₂ p₀ j x)⟫_ℂ‖ + ε / 2 * ‖x‖ ^ 2 := fun j hj => by
    have h2 : ‖cutPhase X D₂ p j x - cutPhase X D₂ p₀ j x‖ ≤ ‖X.phase (tm (-(j : ℝ))) p - X.phase (tm (-(j : ℝ))) p₀‖ * ‖x‖ := by
      rw [cutPhase, cutPhase, ← map_sub, ← ContinuousLinearMap.sub_apply]
      exact (norm_pr_le X D₂.measurableSet.compl _).trans (ContinuousLinearMap.le_opNorm _ _)
    refine (form_change (t p) (t p₀) _ _ ‖x‖ _ (norm_cutPhase_le X _ _ _ _) (norm_cutPhase_le X _ _ _ _) h2).trans ?_
    gcongr
    exact (hp j hj).le
  calc _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (‖⟪cutPhase X D₂ p₀ j x, t p₀ (cutPhase X D₂ p₀ j x)⟫_ℂ‖ + ε / 2 * ‖x‖ ^ 2) := by
        gcongr with j hj; exact h1 j hj
    _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖⟪cutPhase X D₂ p₀ j x, t p₀ (cutPhase X D₂ p₀ j x)⟫_ℂ‖ + ε / 2 * ‖x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ ε / 2 * ‖x‖ ^ 2 + ε / 2 * ‖x‖ ^ 2 := add_le_add (h D₂ hD x) le_rfl
    _ = _ := by ring

/-- **The means on finitely many cells of momenta.** -/
theorem fiber_mean_cells {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hc : ∀ p, IsCompactOperator (t p)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : Finset ℝ, (∀ μ ∈ D₁, X.pr {μ} ≠ 0) ∧ ∃ (r : ℕ) (N : Fin r → ℕ) (A : Fin r → Set (ℝ × ℝ)), (∀ i, 1 ≤ N i) ∧ (∀ i, MeasurableSet (A i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ Metric.closedBall 0 R ⊆ ⋃ i, A i ∧ ∀ D₂ : Finset ℝ, D₁ ⊆ D₂ → ∀ i, ∀ p ∈ A i, ∀ x,
        (N i : ℝ)⁻¹ * ∑ j ∈ Finset.range (N i), ‖⟪cutPhase X D₂ p j x, t p (cutPhase X D₂ p j x)⟫_ℂ‖ ≤ ε * ‖x‖ ^ 2 := by
  classical
  choose D hD N hN h using fun p₀ => fiber_mean_near X ht hc p₀ hε
  choose U hUs hUo hUm using fun p₀ => mem_nhds_iff.1 (h p₀)
  obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).elim_nhds_subcover U fun p _ => (hUo p).mem_nhds (hUm p)
  let e := s.equivFin
  let q : Fin s.card → ℝ × ℝ := fun i => (e.symm i).1
  refine ⟨s.biUnion D, fun μ hμ => ?_, s.card, fun i => N (q i), fun i => U (q i) \ ⋃ j : Fin s.card, ⋃ _ : j < i, U (q j), fun i => hN _, fun i => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hμ; exact hD p μ hp
  · exact (hUo _).measurableSet.diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hUo _).measurableSet)
  · have key : ∀ i j : Fin s.card, i < j → Disjoint (U (q i) \ ⋃ l : Fin s.card, ⋃ _ : l < i, U (q l)) (U (q j) \ ⋃ l : Fin s.card, ⋃ _ : l < j, U (q l)) := by
      intro i j hij
      exact Set.disjoint_left.2 fun x hx hy => hy.2 (Set.mem_iUnion₂.2 ⟨i, hij, hx.1⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · exact (key j i h1).symm
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hs hx)
    have hne : (Finset.univ.filter fun i : Fin s.card => x ∈ U (q i)).Nonempty := ⟨e ⟨p, hp⟩, by simpa [q] using hxp⟩
    refine Set.mem_iUnion.2 ⟨(Finset.univ.filter fun i : Fin s.card => x ∈ U (q i)).min' hne, ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    · intro hx'
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx'
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩)) (not_le.2 hj)
  · intro D₂ hD₂ i p hp x
    exact hUs (q i) hp.1 D₂ ((Finset.subset_biUnion_of_mem D (e.symm i).2).trans hD₂) x

/-! ### The operators with given fibers -/

theorem vac_self : ⟪T.vac, T.vac⟫_ℂ = 1 := by rw [inner_self_cast, T.vac_norm]; simp

/-- The part of a vector that is orthogonal to the vacuum. -/
noncomputable def noVac (z : T.H) : T.H := z - ⟪T.vac, z⟫_ℂ • T.vac

theorem noVac_vac (z : T.H) : ⟪T.vac, noVac z⟫_ℂ = 0 := by rw [noVac, inner_sub_right, inner_smul_right, vac_self, mul_one, sub_self]

theorem toFun_noVac (z : T.H) : X.toFun (noVac z) = X.toFun z := by simp [noVac, X.vac]

theorem norm_noVac_le (z : T.H) : ‖noVac z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _) |> fun h => h
  have h : z = noVac z + ⟪T.vac, z⟫_ℂ • T.vac := by simp [noVac]
  have h0 : ⟪noVac z, T.vac⟫_ℂ = 0 := by rw [← inner_conj_symm, noVac_vac, map_zero]
  have h1 : ⟪noVac z, ⟪T.vac, z⟫_ℂ • T.vac⟫_ℂ = 0 := by rw [inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (noVac z) (⟪T.vac, z⟫_ℂ • T.vac) h1
  rw [← h] at h2
  nlinarith [mul_self_nonneg ‖⟪T.vac, z⟫_ℂ • T.vac‖]

theorem norm_toFun_le (z : T.H) : ‖X.toFun z‖ ≤ ‖z‖ := by
  rw [← toFun_noVac, X.isometry _ (noVac_vac z)]; exact norm_noVac_le z

theorem inner_toFun {x : T.H} (hx : ⟪T.vac, x⟫_ℂ = 0) (z : T.H) : ⟪X.toFun x, X.toFun z⟫_ℂ = ⟪x, z⟫_ℂ := by
  let K : Submodule ℂ T.H := (ℂ ∙ T.vac)ᗮ
  have hK : ∀ z, z ∈ K ↔ ⟪T.vac, z⟫_ℂ = 0 := fun z => Submodule.mem_orthogonal_singleton_iff_inner_right
  let W : K →ₗᵢ[ℂ] Lp X.h 2 (volume : Measure (ℝ × ℝ)) := ⟨(X.toFun.comp K.subtypeL).toLinearMap, fun z => X.isometry z ((hK z).1 z.2)⟩
  have h2 : ⟪x, z⟫_ℂ = ⟪x, noVac z⟫_ℂ := by
    have : ⟪x, T.vac⟫_ℂ = 0 := by rw [← inner_conj_symm, hx, map_zero]
    simp [noVac, inner_sub_right, inner_smul_right, this]
  rw [← toFun_noVac X z, h2]
  exact W.inner_map_map ⟨x, (hK x).2 hx⟩ ⟨noVac z, (hK _).2 (noVac_vac z)⟩

/-- A bounded continuous family of operators as a bounded function. -/
theorem memLp_fib {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) : MemLp t ∞ (volume : Measure (ℝ × ℝ)) :=
  memLp_top_of_bound ht.aestronglyMeasurable hb.choose (Eventually.of_forall hb.choose_spec)

/-- **The operator with the fibers `t p`**; it vanishes on the vacuum. -/
noncomputable def fibOp {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) : T.H →L[ℂ] T.H :=
  (ContinuousLinearMap.adjoint X.toFun).comp ((((ContinuousLinearMap.id ℂ (X.h →L[ℂ] X.h)).holderL (volume : Measure (ℝ × ℝ)) ∞ 2 2) (memLp_fib X ht hb).toLp).comp X.toFun)

theorem inner_fibOp {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (φ ψ : T.H) :
    ⟪φ, fibOp X ht hb ψ⟫_ℂ = ∫ p, ⟪X.toFun φ p, t p (X.toFun ψ p)⟫_ℂ := by
  rw [fibOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  have h1 := (ContinuousLinearMap.id ℂ (X.h →L[ℂ] X.h)).coeFn_holder (r := 2) (memLp_fib X ht hb).toLp (X.toFun ψ)
  filter_upwards [h1, (memLp_fib X ht hb).coeFn_toLp] with p h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply, h2, h3]
  rfl

theorem integrable_fibOp {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (φ ψ : T.H) :
    Integrable fun p => ⟪X.toFun φ p, t p (X.toFun ψ p)⟫_ℂ := by
  have h := L2.integrable_inner (𝕜 := ℂ) (X.toFun φ) ((ContinuousLinearMap.id ℂ (X.h →L[ℂ] X.h)).holder 2 (memLp_fib X ht hb).toLp (X.toFun ψ))
  refine h.congr ?_
  filter_upwards [(ContinuousLinearMap.id ℂ (X.h →L[ℂ] X.h)).coeFn_holder (r := 2) (memLp_fib X ht hb).toLp (X.toFun ψ), (memLp_fib X ht hb).coeFn_toLp] with p h2 h3
  rw [h2, h3]; rfl

theorem fibOp_nonneg {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (hp : ∀ p, (t p).IsPositive) : (fibOp X ht hb).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
  have h2 : ∀ p, ((⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ).re : ℂ) = ⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ ∧ 0 ≤ (⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ).re := fun p => by
    have := (ContinuousLinearMap.isPositive_iff_complex _).1 (hp p) (X.toFun ψ p)
    have h3 : ⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ = ⟪t p (X.toFun ψ p), X.toFun ψ p⟫_ℂ := by
      rw [← inner_conj_symm, ← this.1]; exact Complex.conj_ofReal _
    rw [h3]; exact this
  have h4 : ⟪ψ, fibOp X ht hb ψ⟫_ℂ = ((∫ p, (⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ).re : ℝ) : ℂ) := by
    rw [inner_fibOp, ← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun p => (h2 p).1.symm)
  have h5 : ⟪fibOp X ht hb ψ, ψ⟫_ℂ = ((∫ p, (⟪X.toFun ψ p, t p (X.toFun ψ p)⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← inner_conj_symm, h4, Complex.conj_ofReal]
  rw [h5]
  refine ⟨by simp, ?_⟩
  simpa using integral_nonneg fun p => (h2 p).2

/-! ### The law of the momentum -/

/-- The momentum of an energy-momentum vector. -/
def mom (k : Vec3) : ℝ × ℝ := (k.1, k.2.1)

theorem continuous_mom : Continuous mom := by unfold mom; fun_prop

theorem phase_space (a : ℝ × ℝ) (p : ℝ × ℝ) (e : X.h) : X.phase (a.1, a.2, 0) p e = ee (-(p.1 * a.1 + p.2 * a.2)) • e := by
  have : X.phase (a.1, a.2, 0) p = ee (-(p.1 * a.1 + p.2 * a.2)) • ContinuousLinearMap.id ℂ X.h := form_ext fun e => by
    have h : ∀ m, ee (tht (a.1, a.2, 0) p m) = ee (-(p.1 * a.1 + p.2 * a.2)) := fun m => by congr 1; simp [tht]; ring
    rw [phase_form, integral_congr_ae (Eventually.of_forall h), integral_const, nu_univ, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.id_apply, inner_self_cast]
    simp [mul_comm]
  rw [this]; rfl

/-- The law of the momentum in a vector is given by its wave function. -/
theorem spec_mom {ψ : T.H} (hψ : ⟪T.vac, ψ⟫_ℂ = 0) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (T.spec ψ).real {k | mom k ∈ A} = ∫ p in A, ‖X.toFun ψ p‖ ^ 2 := by
  let w : ℝ × ℝ → ℝ := fun p => ‖X.toFun ψ p‖ ^ 2
  have hw : Integrable w := by
    have := (Lp.memLp (X.toFun ψ)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa using this
  have hwm : AEMeasurable (fun p => ENNReal.ofReal (w p)) (volume : Measure (ℝ × ℝ)) := hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let σ : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal (w p)
  haveI : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hw.2
  let ι₁ : ℝ × ℝ → Vec3 := fun p => (p.1, p.2, 0)
  have hι : Continuous ι₁ := by fun_prop
  have hσ : ∀ g : ℝ × ℝ → ℂ, ∫ p, g p ∂σ = ∫ p, (w p : ℂ) * g p := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (show 0 ≤ w p by positivity)]
    exact Complex.real_smul
  have key : ((T.spec ψ).map mom).map ι₁ = σ.map ι₁ := by
    haveI : IsFiniteMeasure (T.spec ψ) := T.spec_finite ψ
    refine HR.measure_ext_mink fun a => ?_
    have hc : ∀ a, Continuous fun k : Vec3 => HR.ph (mink k a) := fun a => HR.continuous_ph.comp (HR.continuous_mink.comp (continuous_id.prodMk continuous_const))
    have e0 : ∫ x, HR.ph (mink (ι₁ x) a) ∂((T.spec ψ).map mom) = ∫ k, HR.ph (mink (ι₁ (mom k)) a) ∂(T.spec ψ) :=
      integral_map continuous_mom.aemeasurable ((hc a).comp hι).aestronglyMeasurable
    rw [integral_map hι.aemeasurable (hc a).aestronglyMeasurable, integral_map hι.aemeasurable (hc a).aestronglyMeasurable, e0, hσ]
    have e1 : ∀ k : Vec3, HR.ph (mink (ι₁ (mom k)) a) = HR.ph (mink k (a.1, a.2.1, 0)) := fun k => by congr 1; simp [mink, ι₁, mom]
    rw [integral_congr_ae (Eventually.of_forall e1), ← HR.spec_ph, ← inner_toFun X hψ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [X.U (a.1, a.2.1, 0) ψ] with p hp
    rw [hp, phase_space X (a.1, a.2.1), inner_smul_right, inner_self_cast, mul_comm]
    simp only [w]
    congr 1
    change ee _ = Complex.exp _
    simp only [ee, mink, ι₁]; congr 3; ring
  have h1 := congrArg (fun μ : Measure Vec3 => μ {k | mom k ∈ A}) key
  have hA' : MeasurableSet {k : Vec3 | mom k ∈ A} := continuous_mom.measurable hA
  simp only [Measure.map_apply hι.measurable hA'] at h1
  have h2 : ι₁ ⁻¹' {k | mom k ∈ A} = A := by ext p; simp [ι₁, mom]
  rw [h2, Measure.map_apply continuous_mom.measurable hA] at h1
  have h3 : (T.spec ψ).real {k | mom k ∈ A} = σ.real A := congrArg ENNReal.toReal h1
  rw [h3, measureReal_def, withDensity_apply _ hA, ← integral_toReal hwm.restrict (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun p => ENNReal.toReal_ofReal (by positivity))

theorem measurable_momSet {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : MeasurableSet {k : Vec3 | mom k ∈ A} := continuous_mom.measurable hA

/-- The projection to the momenta in `A` kills the wave function outside of `A`. -/
theorem toFun_E_mom {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (ψ : T.H) : ∀ᵐ p, p ∉ A → X.toFun (T.E {k | mom k ∈ A} ψ) p = 0 := by
  classical
  set φ := T.E {k | mom k ∈ A} ψ with hφ
  have h1 : (T.spec φ).real {k | mom k ∈ Aᶜ} = 0 := by
    have h : T.spec φ {k | mom k ∈ Aᶜ} = 0 := by
      rw [hφ, HR.spec_E_apply T (measurable_momSet hA) (measurable_momSet hA.compl)]
      have : {k : Vec3 | mom k ∈ Aᶜ} ∩ {k | mom k ∈ A} = ∅ := by ext k; simp
      rw [this, measure_empty]
    rw [measureReal_def, h, ENNReal.toReal_zero]
  -- the part without the vacuum has the same wave function
  have hv : T.spec (noVac φ) {k | mom k ∈ Aᶜ} = 0 := by
    have e0 : ∀ B, MeasurableSet B → T.E B T.vac = (if (0 : Vec3) ∈ B then (1 : ℂ) else 0) • T.vac := fun B hB => by
      have hs : T.spec T.vac = Measure.dirac 0 := by
        refine HR.measure_ext_mink fun a => ?_
        rw [← HR.spec_ph, HR.U_vac, vac_self, integral_dirac]
        simp [mink, HR.ph]
      by_cases h0 : (0 : Vec3) ∈ B
      · rw [if_pos h0, one_smul, HR.E_fix T hB]
        rw [hs, Measure.dirac_apply' _ hB.compl]; simp [h0]
      · rw [if_neg h0, zero_smul, HR.E_eq_zero T hB]
        rw [hs, Measure.dirac_apply' _ hB]; simp [h0]
    refine HR.spec_eq_zero T (measurable_momSet hA.compl) ?_
    have h2 : T.E {k | mom k ∈ Aᶜ} φ = 0 := by
      rw [hφ, ← T.E_inter _ _ (measurable_momSet hA.compl) (measurable_momSet hA)]
      have : {k : Vec3 | mom k ∈ Aᶜ} ∩ {k | mom k ∈ A} = ∅ := by ext k; simp
      rw [this, HR.E_empty]
    rw [noVac, map_sub, map_smul, h2, zero_sub, e0 _ (measurable_momSet hA.compl)]
    by_cases h0 : (0 : Vec3) ∈ {k : Vec3 | mom k ∈ Aᶜ}
    · have h3 : ⟪T.vac, φ⟫_ℂ = 0 := by
        rw [hφ, ← T.E_symm _ (measurable_momSet hA), e0 _ (measurable_momSet hA), if_neg, zero_smul, inner_zero_left]
        simpa using h0
      rw [h3]; simp
    · rw [if_neg h0]; simp
  have h2 := spec_mom X (noVac_vac φ) hA.compl
  rw [measureReal_def, hv, ENNReal.toReal_zero, toFun_noVac] at h2
  have hw : Integrable fun p => ‖X.toFun φ p‖ ^ 2 := by
    have := (Lp.memLp (X.toFun φ)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa using this
  have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun p => by positivity) hw.integrableOn).1 h2.symm
  filter_upwards [(ae_restrict_iff' hA.compl).1 h3] with p hp hpA
  have := hp hpA
  simpa using this

/-- The evolution over the time `j`. -/
noncomputable def ev (T : ScalingLimit S) (j : ℝ) : T.H →L[ℂ] T.H := T.U (tm (-j))

/-- The projection to the masses outside of the finite set `D`. -/
noncomputable def offMass (T : ScalingLimit S) (D : Finset ℝ) : T.H →L[ℂ] T.H := T.E {k | mass k ∈ (D : Set ℝ)ᶜ}

/-- The projection to the momenta in `A`. -/
noncomputable def onMom (T : ScalingLimit S) (A : Set (ℝ × ℝ)) : T.H →L[ℂ] T.H := T.E {k | mom k ∈ A}

/-- **The mean over the time of the form of `F t F` on a cell of momenta.** -/
theorem cell_mean {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) {D : Finset ℝ} {N : ℕ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ A, ∀ x, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖⟪cutPhase X D p j x, t p (cutPhase X D p j x)⟫_ℂ‖ ≤ ε * ‖x‖ ^ 2) (ψ : T.H) :
    (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (⟪offMass T D (ev T j (onMom T A ψ)), fibOp X ht hb (offMass T D (ev T j (onMom T A ψ)))⟫_ℂ).re ≤ ε * ‖onMom T A ψ‖ ^ 2 := by
  set φ := onMom T A ψ with hφ
  let y : ℕ → T.H := fun j => offMass T D (ev T j φ)
  have h1 : ∀ j, (⟪y j, fibOp X ht hb (y j)⟫_ℂ).re = ∫ p, (⟪X.toFun (y j) p, t p (X.toFun (y j) p)⟫_ℂ).re := fun j => by
    rw [inner_fibOp]; exact (integral_re (integrable_fibOp X ht hb _ _)).symm
  have hi : ∀ j, Integrable fun p => (⟪X.toFun (y j) p, t p (X.toFun (y j) p)⟫_ℂ).re := fun j => (integrable_fibOp X ht hb _ _).re
  have h2 : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (⟪y j, fibOp X ht hb (y j)⟫_ℂ).re = ∫ p, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (⟪X.toFun (y j) p, t p (X.toFun (y j) p)⟫_ℂ).re := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
    simp_rw [h1]
  have hw : Integrable fun p => ‖X.toFun φ p‖ ^ 2 := by
    have := (Lp.memLp (X.toFun φ)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa using this
  have h3 : ∀ j : ℕ, ∀ᵐ p, X.toFun (y j) p = cutPhase X D p j (X.toFun φ p) := fun j => by
    filter_upwards [X.mass (D : Set ℝ)ᶜ D.measurableSet.compl (ev T j φ), X.U (tm (-(j : ℝ))) φ] with p h4 h5
    change X.toFun (T.E {k | mass k ∈ (D : Set ℝ)ᶜ} (ev T j φ)) p = _
    rw [h4, cutPhase, ← h5]; rfl
  have h6 : ∀ᵐ p, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (⟪X.toFun (y j) p, t p (X.toFun (y j) p)⟫_ℂ).re ≤ ε * ‖X.toFun φ p‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 h3, toFun_E_mom X hA ψ] with p h4 h5
    by_cases hp : p ∈ A
    · refine le_trans ?_ (h p hp (X.toFun φ p))
      gcongr with j hj
      rw [h4 j]; exact Complex.re_le_norm _
    · have h7 : X.toFun φ p = 0 := h5 hp
      simp only [h4, h7, cutPhase, map_zero, inner_zero_left, Complex.zero_re, Finset.sum_const_zero, mul_zero, norm_zero]
      simp
  have h7 : ∫ p, ‖X.toFun φ p‖ ^ 2 = ‖X.toFun φ‖ ^ 2 := by
    have : ((‖X.toFun φ‖ ^ 2 : ℝ) : ℂ) = ((∫ p, ‖X.toFun φ p‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_cast, L2.inner_def, ← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun p => inner_self_cast _)
    exact_mod_cast this.symm
  calc _ = ∫ p, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (⟪X.toFun (y j) p, t p (X.toFun (y j) p)⟫_ℂ).re := h2
    _ ≤ ∫ p, ε * ‖X.toFun φ p‖ ^ 2 := integral_mono_ae ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (hw.const_mul _) h6
    _ = ε * ‖X.toFun φ‖ ^ 2 := by rw [integral_const_mul, h7]
    _ ≤ _ := by gcongr; exact norm_toFun_le X φ

end

end IsingCompleteness.Fin6
