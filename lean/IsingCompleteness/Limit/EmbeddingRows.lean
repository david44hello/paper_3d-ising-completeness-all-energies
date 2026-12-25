-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingMarkov
public import IsingCompleteness.Limit.Defs
public import IsingCompleteness.Rows.Basic

/-!
# Functions of independent copies, given the rows at time zero

The conditional mean of a product of functions of single copies is the product of the conditional means. With the Markov property this gives the scalar products of the
conditional means and the action of the transfer operator and of the translations.
-/

@[expose] public section

namespace IsingCompleteness.Emb
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter PinsAux ReadingsAux Localtrace

/-! ### Moving the sites -/

/-- Reading the configuration at the moved sites. -/
theorem measurable_move (φ : Site → Site) {A A' : Set Site} (h : ∀ x ∈ A, φ x ∈ A') :
    Measurable[spinsOn A', spinsOn A] fun σ : Spins => fun x => σ (φ x) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun x => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hx => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le (φ x) (h x hx) le_rfl

theorem eq_of_now {g : Spins → ℂ} (hg : Measurable[spinsOn now] g) {σ τ : Spins} (h : ∀ x : Site, x.2.2 = 0 → σ x = τ x) : g σ = g τ := by
  have h1 : Measurable[spinsOn now] fun σ => (g σ).re := Complex.measurable_re.comp hg
  have h2 : Measurable[spinsOn now] fun σ => (g σ).im := Complex.measurable_im.comp hg
  exact Complex.ext (eq_of_spinsOn h1 fun x hx => h x hx) (eq_of_spinsOn h2 fun x hx => h x hx)

theorem localOn_measurable_c {A : Finset Site} {F : Spins → ℂ} (hF : LocalOn A F) : Measurable[spinsOn (A : Set Site)] F := by
  have h1 := localOn_measurable (A := A) (F := fun σ => (F σ).re) fun σ τ h => by change (F σ).re = _; rw [hF σ τ h]
  have h2 := localOn_measurable (A := A) (F := fun σ => (F σ).im) fun σ τ h => by change (F σ).im = _; rw [hF σ τ h]
  have e : F = fun σ => ((F σ).re : ℂ) + (F σ).im * Complex.I := by funext σ; rw [Complex.re_add_im]
  rw [e]
  exact (Complex.measurable_ofReal.comp h1).add ((Complex.measurable_ofReal.comp h2).mul_const _)

theorem localOn_move {A : Finset Site} {F : Spins → ℂ} (hF : LocalOn A F) (φ : Site ≃ Site) : LocalOn (A.map φ.toEmbedding) fun σ => F fun x => σ (φ x) :=
  fun σ τ h => hF _ _ fun x hx => h (φ x) (Finset.mem_map_of_mem _ hx)

section one
variable {S : ScalingSequence} {k : ℕ}

theorem measurable_shift' (e : Site) : Measurable (shiftS e) := measurable_pi_iff.2 fun x => measurable_pi_apply (x + e)

theorem measurable_refl' : Measurable reflS := measurable_pi_iff.2 fun x : Site => measurable_pi_apply (x.1, x.2.1, -x.2.2)

theorem integral_shift' (e : Site) (F : Spins → ℂ) (hF : Measurable F) : ∫ σ, F (shiftS e σ) ∂(S.μ k) = ∫ σ, F σ ∂(S.μ k) := by
  have h := bulk_shift (S.β_mem k).1.le (S.bulk k) e
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]

theorem integral_refl' (F : Spins → ℂ) (hF : Measurable F) : ∫ σ, F (reflS σ) ∂(S.μ k) = ∫ σ, F σ ∂(S.μ k) := by
  have h := bulk_refl (S.β_mem k).1.le (S.bulk k)
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]

theorem shift_shift (e e' : Site) (σ : Spins) : shiftS e (shiftS e' σ) = shiftS (e + e') σ := by
  funext x; simp only [shiftS, add_assoc]

theorem shift_zero (σ : Spins) : shiftS 0 σ = σ := by funext x; simp [shiftS]

theorem IsMean.measurable {G g : Spins → ℂ} (h : IsMean (S.μ k) G g) : Measurable g := h.meas.mono (spinsOn_le' now) le_rfl

theorem now_past {g : Spins → ℂ} (h : Measurable[spinsOn now] g) : Measurable[spinsOn past] g := h.mono (spinsOn_mono' now_subset_past) le_rfl

theorem measurable_star' {m : MeasurableSpace Spins} {g : Spins → ℂ} (h : Measurable[m] g) : Measurable[m] fun σ => star (g σ) :=
  (continuous_star.measurable (α := ℂ)).comp h

/-- Scalar products of conditional means and the reflection. -/
theorem mean_inner {A : Finset Site} (hA : ∀ x ∈ A, 0 ≤ x.2.2) {G G' g g' : Spins → ℂ} (hGA : LocalOn A G) (h : IsMean (S.μ k) G g) (h' : IsMean (S.μ k) G' g')
    (hb : ∃ M : ℝ, ∀ σ, ‖G σ‖ ≤ M) :
    ∫ σ, star (g σ) * g' σ ∂(S.μ k) = ∫ σ, star (G (reflS σ)) * G' σ ∂(S.μ k) := by
  have hGm : Measurable G := (localOn_measurable_c hGA).mono (spinsOn_le' _) le_rfl
  have h1 : Measurable[spinsOn past] fun σ => star (G (reflS σ)) := by
    refine measurable_star' ?_
    exact (localOn_measurable_c hGA).comp (measurable_move (fun x : Site => (x.1, x.2.1, -x.2.2)) (A := (A : Set Site)) (A' := past) fun x hx => by
      have := hA x hx; change -x.2.2 ≤ 0; omega)
  obtain ⟨M, hM⟩ := hb
  have e1 := h'.eq _ h1 ⟨M, fun σ => by rw [norm_star]; exact hM _⟩
  obtain ⟨M', hM'⟩ := h'.bdd
  have e2 := h.eq _ (measurable_star' (now_past h'.meas)) ⟨M', fun σ => by rw [norm_star]; exact hM' _⟩
  have e3 : ∫ σ, star (G (reflS σ)) * g' σ ∂(S.μ k) = ∫ σ, star (G σ) * g' σ ∂(S.μ k) := by
    rw [← integral_refl' (S := S) (k := k) (fun σ => star (G σ) * g' σ) ((measurable_star' hGm).mul h'.measurable)]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change _ = star (G (reflS σ)) * g' (reflS σ)
    rw [eq_of_now h'.meas (σ := reflS σ) (τ := σ) fun x hx => by simp only [reflS, hx, neg_zero]; rw [← hx]]
  have e4 : ∀ F : Spins → ℂ, ∫ σ, star (F σ) * g' σ ∂(S.μ k) = star (∫ σ, F σ * star (g' σ) ∂(S.μ k)) := fun F => by
    rw [Complex.star_def, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp)
  calc _ = ∫ σ, star (G σ) * g' σ ∂(S.μ k) := by rw [e4, e4, e2]
    _ = ∫ σ, star (G (reflS σ)) * g' σ ∂(S.μ k) := e3.symm
    _ = ∫ σ, g' σ * star (G (reflS σ)) ∂(S.μ k) := integral_congr_ae (Eventually.of_forall fun σ => mul_comm _ _)
    _ = ∫ σ, G' σ * star (G (reflS σ)) ∂(S.μ k) := e1.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun σ => mul_comm _ _)

/-- The conditional mean of the function at a later time. -/
theorem mean_heat (s : ℕ) {G g g' : Spins → ℂ} (hG : Measurable G) (h : IsMean (S.μ k) G g) (h' : IsMean (S.μ k) (fun σ => G (shiftS (0, 0, (s : ℤ)) σ)) g')
    (u : Spins → ℂ) (hu : Measurable[spinsOn now] u) (hub : ∃ M : ℝ, ∀ σ, ‖u σ‖ ≤ M) :
    ∫ σ, g (shiftS (0, 0, (s : ℤ)) σ) * u σ ∂(S.μ k) = ∫ σ, g' σ * u σ ∂(S.μ k) := by
  obtain ⟨M, hM⟩ := hub
  have hum : Measurable u := hu.mono (spinsOn_le' _) le_rfl
  rw [← h'.eq u (now_past hu) ⟨M, hM⟩]
  have hback : ∀ F : Spins → ℂ, Measurable F → ∫ σ, F (shiftS (0, 0, (s : ℤ)) σ) * u σ ∂(S.μ k) = ∫ σ, F σ * u (shiftS (0, 0, -(s : ℤ)) σ) ∂(S.μ k) := by
    intro F hF
    rw [← integral_shift' (S := S) (k := k) (0, 0, (s : ℤ)) (fun σ => F σ * u (shiftS (0, 0, -(s : ℤ)) σ)) (hF.mul (hum.comp (measurable_shift' _)))]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change _ = F _ * u (shiftS _ (shiftS _ σ))
    rw [shift_shift]
    have : ((0, 0, -(s : ℤ)) : Site) + (0, 0, (s : ℤ)) = 0 := by ext <;> simp
    rw [this, shift_zero]
  rw [hback g h.measurable, hback G hG]
  refine (h.eq _ ?_ ⟨M, fun σ => hM _⟩).symm
  exact hu.comp (measurable_move (fun x : Site => x + (0, 0, -(s : ℤ))) (A := now) (A' := past) fun x hx => by
    have hx' : x.2.2 = 0 := hx
    change x.2.2 + -(s : ℤ) ≤ 0; omega)

/-- The conditional mean of the function moved in space. -/
theorem mean_move (b : ℤ × ℤ) {G g : Spins → ℂ} (hG : Measurable G) (h : IsMean (S.μ k) G g) :
    IsMean (S.μ k) (fun σ => G (shiftS (b.1, b.2, 0) σ)) fun σ => g (shiftS (b.1, b.2, 0) σ) := by
  refine ⟨?_, ?_, fun u hu hub => ?_⟩
  · exact h.meas.comp (measurable_move (fun x : Site => x + (b.1, b.2, 0)) (A := now) (A' := now) fun x hx => by
      have hx' : x.2.2 = 0 := hx
      change x.2.2 + 0 = 0; omega)
  · obtain ⟨M, hM⟩ := h.bdd
    exact ⟨M, fun σ => hM _⟩
  · obtain ⟨M, hM⟩ := hub
    have hum : Measurable u := hu.mono (spinsOn_le' _) le_rfl
    have hback : ∀ F : Spins → ℂ, Measurable F → ∫ σ, F (shiftS (b.1, b.2, 0) σ) * u σ ∂(S.μ k) = ∫ σ, F σ * u (shiftS (-b.1, -b.2, 0) σ) ∂(S.μ k) := by
      intro F hF
      rw [← integral_shift' (S := S) (k := k) (b.1, b.2, 0) (fun σ => F σ * u (shiftS (-b.1, -b.2, 0) σ)) (hF.mul (hum.comp (measurable_shift' _)))]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      change _ = F _ * u (shiftS _ (shiftS _ σ))
      rw [shift_shift]
      have : ((-b.1, -b.2, 0) : Site) + (b.1, b.2, 0) = 0 := by ext <;> simp
      rw [this, shift_zero]
    rw [hback G hG, hback g h.measurable]
    refine h.eq _ ?_ ⟨M, fun σ => hM _⟩
    exact hu.comp (measurable_move (fun x : Site => x + (-b.1, -b.2, 0)) (A := past) (A' := past) fun x hx => by
      have hx' : x.2.2 ≤ 0 := hx
      change x.2.2 + 0 ≤ 0; omega)

end one

section copies
variable {S : ScalingSequence} {ι : Type} [Fintype ι] {k : ℕ}

/-- The product of one function for every copy. -/
def prodF (G : ι → Spins → ℂ) (σ : ι → Spins) : ℂ := ∏ i, G i (σ i)

/-- The sigma-algebra of the rows of all copies. -/
theorem copyAlg_now (R : ℕ) : copyAlg (onRow R (Set.univ : Set (ι × Plane))) = @MeasurableSpace.pi ι (fun _ => Spins) fun _ => spinsOn now := by
  unfold copyAlg MeasurableSpace.pi
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup_le fun i => ?_)
  · refine le_iSup_of_le z.1 ?_
    rw [show (fun σ : ι → Spins => σ z.1 z.2) = (fun τ : Spins => τ z.2) ∘ fun σ : ι → Spins => σ z.1 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup₂_of_le z.2 hz.1 le_rfl)
  · unfold spinsOn
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hx => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (i, x) ⟨hx, trivial⟩ le_rfl

theorem prodF_measurable {G : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) : Measurable (prodF G) :=
  Finset.measurable_prod _ fun i _ => (hG i).comp (measurable_pi_apply i)

theorem prodF_bdd {G : ι → Spins → ℂ} (hG : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) : ∃ M : ℝ, ∀ σ, ‖prodF G σ‖ ≤ M := by
  choose M hM using hG
  exact ⟨∏ i, M i, fun σ => by rw [prodF, norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hM i _⟩

theorem memLp_of_bdd {X : (ι → Spins) → ℂ} (hm : Measurable X) (hb : ∃ M : ℝ, ∀ σ, ‖X σ‖ ≤ M) : MemLp X 2 (S.lawN ι k) := by
  obtain ⟨M, hM⟩ := hb
  exact MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hM)

variable (S k) in
/-- A function as a vector; zero if it is not square integrable. -/
noncomputable def vec (X : (ι → Spins) → ℂ) : S.L2 ι k := by
  classical exact if h : MemLp X 2 (S.lawN ι k) then h.toLp X else 0

theorem vec_of {X : (ι → Spins) → ℂ} (h : MemLp X 2 (S.lawN ι k)) : vec S k X = h.toLp X := by unfold vec; exact dite_eq_left h

theorem coe_vec {X : (ι → Spins) → ℂ} (h : MemLp X 2 (S.lawN ι k)) : vec S k X =ᵐ[S.lawN ι k] X := by rw [vec_of h]; exact h.coeFn_toLp

theorem rowVec_eq (A : CopyFunctional ι) : A.rowVec S k = S.EB k Set.univ (vec S k (A.onLattice S k)) := by
  unfold CopyFunctional.rowVec vec
  split_ifs with h
  · rfl
  · rw [_root_.map_zero]

theorem inner_vec {X Y : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) (hY : MemLp Y 2 (S.lawN ι k)) :
    ⟪vec S k X, vec S k Y⟫_ℂ = ∫ σ, star (X σ) * Y σ ∂(S.lawN ι k) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_vec hX, coe_vec hY] with σ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  rfl

theorem integral_prodF (G : ι → Spins → ℂ) : ∫ σ, prodF G σ ∂(S.lawN ι k) = ∏ i, ∫ σ, G i σ ∂(S.μ k) :=
  integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ : ι => Spins) (fun i => G i) (μ := fun _ => S.μ k)

/-- The conditional mean of a product is the product of the conditional means. -/
theorem EB_prodF {G g : ι → Spins → ℂ} (hG : ∀ i, Measurable (G i)) (hGb : ∀ i, ∃ M : ℝ, ∀ σ, ‖G i σ‖ ≤ M) (hg : ∀ i, Measurable[spinsOn now] (g i))
    (hgb : ∀ i, ∃ M : ℝ, ∀ σ, ‖g i σ‖ ≤ M)
    (h : ∀ i, ∀ u : Spins → ℂ, Measurable[spinsOn now] u → (∃ M : ℝ, ∀ σ, ‖u σ‖ ≤ M) → ∫ σ, G i σ * u σ ∂(S.μ k) = ∫ σ, g i σ * u σ ∂(S.μ k)) :
    S.EB k Set.univ (vec S k (prodF G)) = vec S k (prodF g) := by
  classical
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).mono (spinsOn_le' _) le_rfl
  have hX := memLp_of_bdd (S := S) (k := k) (prodF_measurable hG) (prodF_bdd hGb)
  have hY := memLp_of_bdd (S := S) (k := k) (prodF_measurable hgm) (prodF_bdd hgb)
  have hXi : Integrable (prodF G) (S.lawN ι k) := hX.integrable one_le_two
  have hYi : Integrable (prodF g) (S.lawN ι k) := hY.integrable one_le_two
  have hle := copyAlg_le (onRow (S.R k) (Set.univ : Set (ι × Plane)))
  have hm := copyAlg_now (ι := ι) (S.R k)
  -- the integrals over boxes and over all sets of the sigma-algebra
  have hset : ∀ s, MeasurableSet[copyAlg (onRow (S.R k) (Set.univ : Set (ι × Plane)))] s → ∫ σ in s, prodF g σ ∂(S.lawN ι k) = ∫ σ in s, prodF G σ ∂(S.lawN ι k) := by
    have hbox : ∀ t : ι → Set Spins, (∀ i, MeasurableSet[spinsOn now] (t i)) →
        ∫ σ in Set.univ.pi t, prodF g σ ∂(S.lawN ι k) = ∫ σ in Set.univ.pi t, prodF G σ ∂(S.lawN ι k) := by
      intro t ht
      have ht' : ∀ i, MeasurableSet (t i) := fun i => spinsOn_le' _ _ (ht i)
      have hb : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht'
      have e : ∀ F : ι → Spins → ℂ, Set.indicator (Set.univ.pi t) (prodF F) = prodF fun i σ => F i σ * Set.indicator (t i) (1 : Spins → ℂ) σ := by
        intro F
        funext σ
        by_cases hσ : σ ∈ Set.univ.pi t
        · rw [Set.indicator_of_mem hσ]
          exact Finset.prod_congr rfl fun i _ => by beta_reduce; rw [Set.indicator_of_mem (hσ i trivial), Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hσ]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hσ
          obtain ⟨i, hi⟩ := hσ
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by beta_reduce; rw [Set.indicator_of_notMem hi, mul_zero])).symm
      rw [← integral_indicator hb, ← integral_indicator hb, e, e, integral_prodF, integral_prodF]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine (h i _ (Measurable.indicator (@measurable_const _ _ _ (spinsOn now) (1 : ℂ)) (ht i)) ⟨1, fun σ => ?_⟩).symm
      by_cases hσ : σ ∈ t i <;> simp [hσ]
    rw [hm]
    have hle' : (@MeasurableSpace.pi ι (fun _ => Spins) fun _ => spinsOn now) ≤ (inferInstance : MeasurableSpace (ι → Spins)) := hm ▸ hle
    refine MeasurableSpace.induction_on_inter (m := @MeasurableSpace.pi ι (fun _ => Spins) fun _ => spinsOn now)
      (C := fun s _ => ∫ σ in s, prodF g σ ∂(S.lawN ι k) = ∫ σ in s, prodF G σ ∂(S.lawN ι k))
      (@generateFrom_pi ι (fun _ => Spins) _ fun _ => spinsOn now).symm (@isPiSystem_pi ι (fun _ => Spins) fun _ => spinsOn now) ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact hbox t fun i => ht i trivial
    · intro t ht iht
      have h1 := integral_add_compl (hle' _ ht) hYi
      have h2 := integral_add_compl (hle' _ ht) hXi
      have h3 := hbox (fun _ => Set.univ) fun _ => MeasurableSet.univ
      rw [Set.pi_univ, Measure.restrict_univ] at h3
      rw [iht] at h1
      have : (∫ σ in t, prodF G σ ∂(S.lawN ι k)) + ∫ σ in tᶜ, prodF g σ ∂(S.lawN ι k) = (∫ σ in t, prodF G σ ∂(S.lawN ι k)) + ∫ σ in tᶜ, prodF G σ ∂(S.lawN ι k) := by
        rw [h1, h2, h3]
      exact add_left_cancel this
    · intro f hd hf ihf
      rw [integral_iUnion (fun i => hle' _ (hf i)) hd hYi.integrableOn, integral_iUnion (fun i => hle' _ (hf i)) hd hXi.integrableOn]
      exact tsum_congr ihf
  have hYm : Measurable[copyAlg (onRow (S.R k) (Set.univ : Set (ι × Plane)))] (prodF g) := by
    rw [hm]
    refine @Finset.measurable_prod _ _ _ _ _ _ (_) _ _ fun i _ => ?_
    exact (hg i).comp (@measurable_pi_apply ι (fun _ => Spins) (fun _ => spinsOn now) i)
  have h1 := ae_eq_condExp_of_forall_setIntegral_eq hle hXi (fun s _ _ => hYi.integrableOn) (fun s hs _ => hset s hs) hYm.stronglyMeasurable.aestronglyMeasurable
  refine Lp.ext ?_
  have h2 : S.EB k Set.univ (vec S k (prodF G)) =ᵐ[S.lawN ι k] (S.lawN ι k)[prodF G | copyAlg (onRow (S.R k) (Set.univ : Set (ι × Plane)))] := by
    rw [vec_of hX]
    exact MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) hle hX
  exact h2.trans (h1.symm.trans (coe_vec hY).symm)

theorem prodF_star_mul (G G' : ι → Spins → ℂ) (σ : ι → Spins) : star (prodF G σ) * prodF G' σ = prodF (fun i τ => star (G i τ) * G' i τ) σ := by
  simp only [prodF, star_prod, Finset.prod_mul_distrib]

/-- A function of finitely many spins at positive times, or at time zero. -/
structure Future (G : Spins → ℂ) : Prop where
  loc : ∃ A : Finset Site, (∀ x ∈ A, 0 ≤ x.2.2) ∧ LocalOn A G
  bdd : ∃ M : ℝ, ∀ σ, ‖G σ‖ ≤ M

theorem Future.measurable {G : Spins → ℂ} (h : Future G) : Measurable G := by
  obtain ⟨A, -, hA⟩ := h.loc
  exact (localOn_measurable_c hA).mono (spinsOn_le' _) le_rfl

theorem Future.memLp {G : ι → Spins → ℂ} (h : ∀ i, Future (G i)) : MemLp (prodF G) 2 (S.lawN ι k) :=
  memLp_of_bdd (prodF_measurable fun i => (h i).measurable) (prodF_bdd fun i => (h i).bdd)

/-- **The scalar product of two conditional means** is the product of the expectations with one reflected factor. -/
theorem inner_row (hM : MarkovAt S k) {G G' : ι → Spins → ℂ} (hG : ∀ i, Future (G i)) (hG' : ∀ i, Future (G' i)) :
    ⟪S.EB k Set.univ (vec S k (prodF G)), S.EB k Set.univ (vec S k (prodF G'))⟫_ℂ = ∏ i, ∫ σ, star (G i (reflS σ)) * G' i σ ∂(S.μ k) := by
  choose A hA hAG using fun i => (hG i).loc
  choose A' hA' hAG' using fun i => (hG' i).loc
  choose g hg using fun i => hM (A i) (hA i) (G i) (hAG i)
  choose g' hg' using fun i => hM (A' i) (hA' i) (G' i) (hAG' i)
  rw [EB_prodF (fun i => (hG i).measurable) (fun i => (hG i).bdd) (fun i => (hg i).meas) (fun i => (hg i).bdd) fun i u hu hub => (hg i).eq u (now_past hu) hub,
    EB_prodF (fun i => (hG' i).measurable) (fun i => (hG' i).bdd) (fun i => (hg' i).meas) (fun i => (hg' i).bdd) fun i u hu hub => (hg' i).eq u (now_past hu) hub,
    inner_vec (memLp_of_bdd (prodF_measurable fun i => (hg i).measurable) (prodF_bdd fun i => (hg i).bdd))
      (memLp_of_bdd (prodF_measurable fun i => (hg' i).measurable) (prodF_bdd fun i => (hg' i).bdd))]
  simp only [prodF_star_mul]
  rw [integral_prodF]
  exact Finset.prod_congr rfl fun i _ => mean_inner (hA i) (hAG i) (hg i) (hg' i) (hG i).bdd

theorem lawN_map {φ : ι → Spins → Spins} (h : ∀ i, MeasurePreserving (φ i) (S.μ k) (S.μ k)) :
    MeasurePreserving (fun (σ : ι → Spins) i => φ i (σ i)) (S.lawN ι k) (S.lawN ι k) :=
  measurePreserving_pi (fun _ => S.μ k) (fun _ => S.μ k) h

theorem compL2_vec {φ : (ι → Spins) → ι → Spins} (h : MeasurePreserving φ (S.lawN ι k) (S.lawN ι k)) {X : (ι → Spins) → ℂ} (hX : MemLp X 2 (S.lawN ι k)) :
    S.compL2 k φ (vec S k X) = vec S k (X ∘ φ) := by
  rw [vec_of hX, vec_of (hX.comp_measurePreserving h)]
  unfold ScalingSequence.compL2
  rw [dite_eq_left h]
  exact Lp.toLp_compMeasurePreserving hX h

theorem shiftTime_mp (s : ι → ℕ) : MeasurePreserving (shiftTime s) (S.lawN ι k) (S.lawN ι k) := by
  have h := lawN_map (S := S) (k := k) (φ := fun i => shiftS (0, 0, (s i : ℤ))) fun i => bulk_shift (S.β_mem k).1.le (S.bulk k) _
  have e : (fun (σ : ι → Spins) i => shiftS (0, 0, (s i : ℤ)) (σ i)) = shiftTime s := by
    funext σ i x
    change σ i (x.1 + 0, x.2.1 + 0, x.2.2 + s i) = σ i (x.1, x.2.1, x.2.2 + s i)
    rw [add_zero, add_zero]
  rwa [e] at h

theorem shiftSpace_mp (b : ι → ℤ × ℤ) : MeasurePreserving (shiftSpace b) (S.lawN ι k) (S.lawN ι k) := by
  have h := lawN_map (S := S) (k := k) (φ := fun i => shiftS ((b i).1, (b i).2, 0)) fun i => bulk_shift (S.β_mem k).1.le (S.bulk k) _
  have e : (fun (σ : ι → Spins) i => shiftS ((b i).1, (b i).2, 0) (σ i)) = shiftSpace b := by
    funext σ i x
    change σ i (x.1 + (b i).1, x.2.1 + (b i).2, x.2.2 + 0) = σ i (x.1 + (b i).1, x.2.1 + (b i).2, x.2.2)
    rw [add_zero]
  rwa [e] at h

theorem prodF_shiftTime (s : ι → ℕ) (G : ι → Spins → ℂ) : prodF G ∘ shiftTime s = prodF fun i σ => G i (shiftS (0, 0, (s i : ℤ)) σ) := by
  funext σ
  refine Finset.prod_congr rfl fun i _ => congrArg (G i) ?_
  funext x
  change σ i (x.1, x.2.1, x.2.2 + s i) = σ i (x.1 + 0, x.2.1 + 0, x.2.2 + s i)
  rw [add_zero, add_zero]

theorem prodF_shiftSpace (b : ι → ℤ × ℤ) (G : ι → Spins → ℂ) : prodF G ∘ shiftSpace b = prodF fun i σ => G i (shiftS ((b i).1, (b i).2, 0) σ) := by
  funext σ
  refine Finset.prod_congr rfl fun i _ => congrArg (G i) ?_
  funext x
  change σ i (x.1 + (b i).1, x.2.1 + (b i).2, x.2.2) = σ i (x.1 + (b i).1, x.2.1 + (b i).2, x.2.2 + 0)
  rw [add_zero]

theorem Future.shift {G : Spins → ℂ} (h : Future G) (e : Site) (he : 0 ≤ e.2.2) : Future fun σ => G (shiftS e σ) := by
  obtain ⟨A, hA, hAG⟩ := h.loc
  obtain ⟨M, hM⟩ := h.bdd
  refine ⟨⟨A.map (Equiv.addRight e).toEmbedding, fun x hx => ?_, localOn_move hAG (Equiv.addRight e)⟩, M, fun σ => hM _⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  have := hA y hy
  change 0 ≤ y.2.2 + e.2.2
  omega

theorem EB_idem (B : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k B (S.EB k B f) = S.EB k B f :=
  congrArg (fun T => T f) (EB_comp_of_subset S k B B subset_rfl).1

/-- **The transfer operator** moves the function in time. -/
theorem heat_row (hM : MarkovAt S k) (s : ι → ℕ) {G : ι → Spins → ℂ} (hG : ∀ i, Future (G i)) :
    S.heatN k s (S.EB k Set.univ (vec S k (prodF G))) = S.EB k Set.univ (vec S k (prodF fun i σ => G i (shiftS (0, 0, (s i : ℤ)) σ))) := by
  have hGs : ∀ i, Future fun σ => G i (shiftS (0, 0, (s i : ℤ)) σ) := fun i => (hG i).shift _ (Int.natCast_nonneg _)
  choose A hA hAG using fun i => (hG i).loc
  choose A' hA' hAG' using fun i => (hGs i).loc
  choose g hg using fun i => hM (A i) (hA i) (G i) (hAG i)
  choose g' hg' using fun i => hM (A' i) (hA' i) _ (hAG' i)
  change S.EB k Set.univ (S.compL2 k (shiftTime s) (S.EB k Set.univ (S.EB k Set.univ (vec S k (prodF G))))) = _
  rw [EB_idem, EB_prodF (fun i => (hG i).measurable) (fun i => (hG i).bdd) (fun i => (hg i).meas) (fun i => (hg i).bdd) fun i u hu hub => (hg i).eq u (now_past hu) hub,
    compL2_vec (shiftTime_mp s) (memLp_of_bdd (prodF_measurable fun i => (hg i).measurable) (prodF_bdd fun i => (hg i).bdd)), prodF_shiftTime,
    EB_prodF (fun i => (hGs i).measurable) (fun i => (hGs i).bdd) (fun i => (hg' i).meas) (fun i => (hg' i).bdd) fun i u hu hub => (hg' i).eq u (now_past hu) hub]
  refine EB_prodF (fun i => (hg i).measurable.comp (measurable_shift' _)) (fun i => ?_) (fun i => (hg' i).meas) (fun i => (hg' i).bdd) fun i u hu hub =>
    mean_heat (s i) (hG i).measurable (hg i) (hg' i) u hu hub
  obtain ⟨M, hM⟩ := (hg i).bdd
  exact ⟨M, fun σ => hM _⟩

/-- **The translations** move the function in space: `moveN b` reads the spins at the sites moved by `b`. -/
theorem move_row (hM : MarkovAt S k) (b : ι → ℤ × ℤ) {G : ι → Spins → ℂ} (hG : ∀ i, Future (G i)) :
    S.moveN k b (S.EB k Set.univ (vec S k (prodF G))) = S.EB k Set.univ (vec S k (prodF fun i σ => G i (shiftS ((b i).1, (b i).2, 0) σ))) := by
  have hGs : ∀ i, Future fun σ => G i (shiftS ((b i).1, (b i).2, 0) σ) := fun i => (hG i).shift _ le_rfl
  choose A hA hAG using fun i => (hG i).loc
  choose g hg using fun i => hM (A i) (hA i) (G i) (hAG i)
  have hg' := fun i => mean_move (b i) (hG i).measurable (hg i)
  unfold ScalingSequence.moveN
  rw [EB_prodF (fun i => (hG i).measurable) (fun i => (hG i).bdd) (fun i => (hg i).meas) (fun i => (hg i).bdd) fun i u hu hub => (hg i).eq u (now_past hu) hub,
    compL2_vec (shiftSpace_mp b) (memLp_of_bdd (prodF_measurable fun i => (hg i).measurable) (prodF_bdd fun i => (hg i).bdd)), prodF_shiftSpace,
    EB_prodF (fun i => (hGs i).measurable) (fun i => (hGs i).bdd) (fun i => (hg' i).meas) (fun i => (hg' i).bdd) fun i u hu hub => (hg' i).eq u (now_past hu) hub]

end copies

end IsingCompleteness.Emb
