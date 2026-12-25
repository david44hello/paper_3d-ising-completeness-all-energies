-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsEnds

/-!
# Product maps and functions of the energy on the ultraproduct

The results of Section 3 for the rows pass to the ultraproduct: product maps are almost isometric, they intertwine the heat operators, the conditional expectations and the functions of the energy, and all of them are local.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section ultra
variable {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)] {ω : Ultrafilter ℕ}

theorem opBdd_of_large {A : ∀ k, E k →L[ℂ] F k} {k₀ : ℕ} {C : ℝ} (h : ∀ k ≥ k₀, ‖A k‖ ≤ C) : Ultra.OpBdd A := by
  refine ⟨|C| + ∑ k ∈ Finset.range k₀, ‖A k‖, fun k => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact (h k hk).trans ((le_abs_self C).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  · exact (Finset.single_le_sum (f := fun k => ‖A k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (not_le.1 hk))).trans (le_add_of_nonneg_left (abs_nonneg C))

theorem mk_norm_le {x : ∀ k, E k} {y : ∀ k, F k} (hx : Ultra.Bdd x) (hy : Ultra.Bdd y) {e : ℝ} (h : ∀ᶠ k in (ω : Filter ℕ), ‖y k‖ ≤ e * ‖x k‖) : ‖Ultra.mk ω y‖ ≤ e * ‖Ultra.mk ω x‖ :=
  le_of_tendsto_of_tendsto (Ultra.norm_mk y hy) ((Ultra.norm_mk x hx).const_mul e) h

theorem mk_eq_of_ev {x y : ∀ k, E k} (hx : Ultra.Bdd x) (hy : Ultra.Bdd y) (h : ∀ᶠ k in (ω : Filter ℕ), x k = y k) : Ultra.mk ω x = Ultra.mk ω y := by
  refine Ultra.mk_congr x y hx hy (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with k hk
  rw [hk, sub_self, norm_zero]

end ultra

section funs
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- `e^{-H}` on the ultraproduct. -/
noncomputable abbrev KH1 (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] : S.KK ω ι →L[ℂ] S.KK ω ι := S.Kheat ω fun _ : ι => 1

theorem KH1_eq : KH1 S ω ι = Ultra.map ω fun k => S.step1 ι k := by
  unfold KH1 ScalingSequence.Kheat ScalingSequence.step1
  congr 1; funext k; congr 1; funext i; rw [one_mul, Nat.ceil_natCast]

/-- Functions of the energy are the ultraproducts of the functions of the energies of the rows. -/
theorem funOf_KH1 (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) :
    (Ultra.OpBdd fun k => funOf F (S.step1 ι k)) ∧ funOf F (KH1 S ω ι) = Ultra.map ω fun k => funOf F (S.step1 ι k) := by
  classical
  obtain ⟨k₀, h⟩ := row_facts T hIn
  let A : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k := fun k => if k₀ ≤ k then S.step1 ι k else 0
  have hAk : ∀ k ≥ k₀, A k = S.step1 ι k := fun k hk => ite_eq_left hk
  have hA1 : ∀ k, ‖A k‖ ≤ 1 := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact (h k hk ι).heat_norm _
    · have : A k = 0 := ite_eq_right hk
      rw [this, norm_zero]; exact zero_le_one
  have hAs : ∀ k, IsSelfAdjoint (A k) := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact ((h k hk ι).heat_pos _).isSelfAdjoint
    · have : A k = 0 := ite_eq_right hk
      rw [this, ContinuousLinearMap.isSelfAdjoint_iff', map_zero]
  have hAB : Ultra.OpBdd A := ⟨1, hA1⟩
  have hev : ∀ᶠ k in (ω : Filter ℕ), k₀ ≤ k := hω (eventually_ge_atTop k₀)
  have hstep : Ultra.OpBdd fun k => S.step1 ι k := opBdd_of_large (C := 1) (k₀ := k₀) fun k hk => (h k hk ι).heat_norm _
  have congr : ∀ {B B' : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k}, Ultra.OpBdd B → Ultra.OpBdd B' → (∀ k ≥ k₀, B k = B' k) → Ultra.map ω B = Ultra.map ω B' := fun {B B'} hB hB' he => by
    refine Ultra.map_congr B B' hB hB' (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with k hk
    rw [he k hk, sub_self, norm_zero]
  have e1 : KH1 S ω ι = Ultra.map ω A := by rw [KH1_eq]; exact congr hstep hAB fun k hk => (hAk k hk).symm
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy F) hF 1
  have hF1 : Ultra.OpBdd fun k => funOf F (A k) := ⟨D, fun k => hD _ (A k) (hA1 k)⟩
  have hF2 : Ultra.OpBdd fun k => funOf F (S.step1 ι k) := opBdd_of_large (C := D) (k₀ := k₀) fun k hk => by rw [← hAk k hk]; exact hD _ (A k) (hA1 k)
  refine ⟨hF2, ?_⟩
  rw [e1]
  unfold funOf
  rw [Ultra.map_cfc A hAB hAs 1 hA1 (ofEnergy F) hF]
  exact congr hF1 hF2 fun k hk => by change cfc _ (A k) = cfc _ _; rw [hAk k hk]

/-- **Locality of conditional expectations** on the ultraproduct. -/
theorem K_cut (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A X X' : Set (ι × Plane)), d₀ ≤ s → Covered p A → X' ⊆ X →
    (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) → ∀ f : S.KK ω ι, ‖S.KE ω X (S.KE ω A f) - S.KE ω X' (S.KE ω A f)‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) * ‖f‖ := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.ql T hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A X X' hs hA hX hfar f => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have hE := fun B : Set (ι × Plane) => opBdd_EB S (ι := ι) B
  unfold ScalingSequence.KE
  rw [Ultra.map_mk _ (hE A) x hx, Ultra.map_mk _ (hE X) _ ((hE A).apply hx), Ultra.map_mk _ (hE X') _ ((hE A).apply hx), ← Ultra.mk_sub _ _ ((hE X).apply ((hE A).apply hx)) ((hE X').apply ((hE A).apply hx))]
  refine mk_norm_le hx (((hE X).apply ((hE A).apply hx)).sub ((hE X').apply ((hE A).apply hx))) ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  refine (((h k hk).2 ι p s A hs hA).1 X X' hX hfar (S.EB k A (x k)) ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact congrArg (fun B : S.L2 ι k →L[ℂ] S.L2 ι k => B (x k)) (EB_comp_of_subset S k A A subset_rfl).1
  · simpa using (S.EB k A).le_of_opNorm_le (norm_EB_le S k A) (x k)

/-- **Locality of functions of the energy** on the ultraproduct. -/
theorem K_fun_local (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)),
    d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p A → ∀ f : S.KK ω ι,
      ‖funOf F (KH1 S ω ι) (S.KE ω A f) - S.KE ω (nbhd s A) (funOf F (KH1 S ω ι) (S.KE ω A f))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) * ‖f‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := lem_ql_fun T hIn a b ha hab
  refine ⟨C, c, d₀, hC, hc, fun ι _ p s Λ F A hs hΛ hF hA f => ?_⟩
  obtain ⟨hB, e⟩ := funOf_KH1 (ω := ω) hIn hω ι (Clus.continuous_ofEnergy ha hF)
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have hE := fun B : Set (ι × Plane) => opBdd_EB S (ι := ι) B
  rw [e]
  unfold ScalingSequence.KE
  rw [Ultra.map_mk _ (hE A) x hx, Ultra.map_mk _ hB _ ((hE A).apply hx), Ultra.map_mk _ (hE _) _ (hB.apply ((hE A).apply hx)), ← Ultra.mk_sub _ _ (hB.apply ((hE A).apply hx)) ((hE _).apply (hB.apply ((hE A).apply hx)))]
  refine mk_norm_le hx ((hB.apply ((hE A).apply hx)).sub ((hE _).apply (hB.apply ((hE A).apply hx)))) ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  exact ContinuousLinearMap.le_of_opNorm_le _ (h k hk ι p s Λ F A hs hΛ hF hA) (x k)

end funs

/-! ### Product maps -/

section reads
variable (S : ScalingSequence) (ω : Ultrafilter ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- What product maps satisfy on the ultraproduct, up to the error `e`; the pieces of `B` have distance at least `D`. -/
structure ReadFacts (β : ι → κ) (B : Set (ι × Plane)) (D e : ℝ) : Prop where
  norm : ∀ f, ‖S.Kread ω β B f‖ ≤ 2 * ‖f‖
  sub : ∀ B₁ ⊆ B, ∀ f, S.Kread ω β B (S.KE ω B₁ f) = S.Kread ω β B₁ f
  inner : ∀ f g, ‖⟪S.Kread ω β B f, S.Kread ω β B g⟫_ℂ - ⟪S.KE ω B f, S.KE ω B g⟫_ℂ‖ ≤ e * ‖f‖ * ‖g‖
  heat : ∀ (t : κ → ℝ) f, ‖S.Kheat ω t (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.Kheat ω (t ∘ β) (S.KE ω B f))‖ ≤ e * ‖f‖
  reg : ∀ X f, ‖S.KE ω X (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.KE ω (liftReg β X) (S.KE ω B f))‖ ≤ e * ‖f‖

variable {S ω}

theorem separated_nbhd {β : ι → κ} {D : ℝ} {B : Set (ι × Plane)} (h : SeparatedBy β D B) : SeparatedBy β (D / 3) (nbhd (D / 3) B) := by
  rintro x ⟨x', hx, hxd⟩ y ⟨y', hy, hyd⟩ hne hβ
  have h1 := h _ hx _ hy hne hβ
  simp only at h1
  have h2 := dist_triangle4 x' x.2 y.2 y'
  rw [dist_comm x' x.2] at h2
  linarith

/-- **Product maps on the ultraproduct.** -/
theorem K_read {T : ScalingLimit S} (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)),
    d₀ ≤ D → Covered p B → SeparatedBy β D B → C * (p * (2 * ⌈D / 3⌉₊ + 1) ^ 2) * Real.exp (-(T.m / 18 * D)) ≤ 1 / 2 → ReadFacts S ω β B D (C * p * Real.exp (-(T.m / 6 * D))) := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := prop_products T hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, 3 * d₀, hC, by linarith, fun ι κ _ _ β p D B hD hB hs hp => ?_⟩
  have hD0 : 0 < D := by linarith
  have hm18 : 0 < T.m / 18 * D := by positivity
  set p' : ℕ := p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 with hp'
  have hp'c : (p' : ℝ) = p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 := by rw [hp']; push_cast; ring
  have hpp : (p : ℝ) ≤ p' := by
    rw [hp'c]
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ?_)
    have : (0 : ℝ) ≤ ⌈D / 3⌉₊ := Nat.cast_nonneg _
    linarith
  have hcov' : Covered p' (nbhd (D / 3) B) := Clus.Covered.nbhd' hB (Nat.le_ceil _)
  have ee : T.m / 2 * (D / 3) = T.m / 6 * D := by ring
  have ee' : T.m / 2 * (D / 3 / 3) = T.m / 18 * D := by ring
  have h1 : C * p * Real.exp (-(T.m / 2 * (D / 3))) ≤ 1 / 2 := by
    refine le_trans ?_ hp
    rw [ee, ← hp'c]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hpp hC.le) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  have h2 : C * p' * Real.exp (-(T.m / 2 * (D / 3 / 3))) ≤ 1 / 2 := by rw [ee', hp'c]; exact hp
  have hB' : ∀ k ≥ k₀, _ := fun k hk => h k hk ι κ β p D B (by linarith) hB hs h1
  have hN' : ∀ k ≥ k₀, _ := fun k hk => h k hk ι κ β p' (D / 3) (nbhd (D / 3) B) (by linarith) hcov' (separated_nbhd hs) h2
  have bJ : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (hB' k hk).2.1
  have bN : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (hN' k hk).2.1
  have bE := fun B : Set (ι × Plane) => opBdd_EB S (ι := ι) B
  have bE' := fun B : Set (κ × Plane) => opBdd_EB S (ι := κ) B
  have hev : ∀ᶠ k in (ω : Filter ℕ), k₀ ≤ k := hω (eventually_ge_atTop k₀)
  rw [ee] at hB'
  refine ⟨fun f => ?_, fun B₁ hB₁ f => ?_, fun f g => ?_, fun t f => ?_, fun X f => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    unfold ScalingSequence.Kread
    rw [Ultra.map_mk _ bJ x hx]
    refine mk_norm_le hx (bJ.apply hx) ?_
    filter_upwards [hev] with k hk
    exact (S.readN k β B).le_of_opNorm_le (hB' k hk).2.1 (x k)
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    have hrd : ∀ k ≥ k₀, S.readN k β B₁ = (S.readN k β B).comp (S.EB k B₁) := fun k hk => by
      refine Clus.readN_eq ⟨?_, fun g hg hb f hf => ?_⟩
      · rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k B₁ B₁ subset_rfl).1]
      · have h3 : S.EB k B₁ f = f := (EB_eq_self_iff S k B₁ f).2 ⟨g, hg, hf⟩
        rw [ContinuousLinearMap.comp_apply, h3]
        exact (hB' k hk).1.2 g (hg.mono (copyAlg_mono fun z hz => ⟨hz.1, hB₁ hz.2⟩) le_rfl) hb f hf
    have b₁ : Ultra.OpBdd fun k => S.readN k β B₁ := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => by
      rw [hrd k hk]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (hB' k hk).2.1 (norm_EB_le S k B₁) (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    unfold ScalingSequence.Kread ScalingSequence.KE
    rw [Ultra.map_mk _ (bE B₁) x hx, Ultra.map_mk _ bJ _ ((bE B₁).apply hx), Ultra.map_mk _ b₁ x hx]
    refine mk_eq_of_ev (bJ.apply ((bE B₁).apply hx)) (b₁.apply hx) ?_
    filter_upwards [hev] with k hk
    rw [hrd k hk]; rfl
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    obtain ⟨y, hy, rfl⟩ := Ultra.exists_mk hω g
    unfold ScalingSequence.Kread ScalingSequence.KE
    rw [Ultra.map_mk _ bJ x hx, Ultra.map_mk _ bJ y hy, Ultra.map_mk _ (bE B) x hx, Ultra.map_mk _ (bE B) y hy]
    refine le_of_tendsto_of_tendsto ((Ultra.inner_mk _ _ (bJ.apply hx) (bJ.apply hy)).sub (Ultra.inner_mk _ _ ((bE B).apply hx) ((bE B).apply hy))).norm
      (((Ultra.norm_mk x hx).const_mul (C * p * Real.exp (-(T.m / 6 * D)))).mul (Ultra.norm_mk y hy)) ?_
    filter_upwards [hev] with k hk
    exact (hB' k hk).2.2.1 (x k) (y k)
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    have bH := opBdd_heat S (ι := κ) fun k i => ⌈t i * S.R k⌉₊
    have bH' := opBdd_heat S (ι := ι) fun k i => ⌈(t ∘ β) i * S.R k⌉₊
    unfold ScalingSequence.Kread ScalingSequence.KE ScalingSequence.Kheat
    rw [Ultra.map_mk _ bJ x hx, Ultra.map_mk _ bH _ (bJ.apply hx), Ultra.map_mk _ (bE B) x hx, Ultra.map_mk _ bH' _ ((bE B).apply hx), Ultra.map_mk _ bN _ (bH'.apply ((bE B).apply hx)),
      ← Ultra.mk_sub _ _ (bH.apply (bJ.apply hx)) (bN.apply (bH'.apply ((bE B).apply hx)))]
    refine mk_norm_le hx ((bH.apply (bJ.apply hx)).sub (bN.apply (bH'.apply ((bE B).apply hx)))) ?_
    filter_upwards [hev] with k hk
    exact (hB' k hk).2.2.2.1 (fun i => ⌈t i * S.R k⌉₊) (x k)
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    unfold ScalingSequence.Kread ScalingSequence.KE
    rw [Ultra.map_mk _ bJ x hx, Ultra.map_mk _ (bE' X) _ (bJ.apply hx), Ultra.map_mk _ (bE B) x hx, Ultra.map_mk _ (bE _) _ ((bE B).apply hx), Ultra.map_mk _ bN _ ((bE _).apply ((bE B).apply hx)),
      ← Ultra.mk_sub _ _ ((bE' X).apply (bJ.apply hx)) (bN.apply ((bE _).apply ((bE B).apply hx)))]
    refine mk_norm_le hx (((bE' X).apply (bJ.apply hx)).sub (bN.apply ((bE _).apply ((bE B).apply hx)))) ?_
    filter_upwards [hev] with k hk
    exact (hB' k hk).2.2.2.2 X (x k)

/-- **Product maps and functions of the energy** on the ultraproduct. -/
theorem K_read_fun {T : ScalingLimit S} (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ)
    (p : ℕ) (D Λ : ℝ) (F : ℝ → ℝ) (B : Set (ι × Plane)), d₀ ≤ D → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p B → SeparatedBy β D B → C * (p * (2 * ⌈D / 3⌉₊ + 1) ^ 2) * Real.exp (-(c * D)) ≤ 1 / 2 → ∀ f : S.KK ω ι,
      ‖funOf F (KH1 S ω κ) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (funOf F (KH1 S ω ι) (S.KE ω B f))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (D / Λ))) * ‖f‖ := by
  have hm := T.m_pos
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := prop_products T hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨C₂, c₂, d₂, k₂, hC₂, hc₂, h₂⟩ := Clus.prop_products_fun' T hIn a b ha hab
  set c := min c₂ (T.m / 18) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max C₁ C₂, c, max (3 * d₁) d₂, by positivity, hc0, le_max_of_le_left (by linarith), fun ι κ _ _ β p D Λ F B hD hΛ hF hB hs hp f => ?_⟩
  have hD1 : 3 * d₁ ≤ D := (le_max_left _ _).trans hD
  have hD0 : 0 < D := by linarith
  set p' : ℕ := p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 with hp'
  have hp'c : (p' : ℝ) = p * (2 * ⌈D / 3⌉₊ + 1) ^ 2 := by rw [hp']; push_cast; ring
  have hpp : (p : ℝ) ≤ p' := by
    rw [hp'c]
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ?_)
    have : (0 : ℝ) ≤ ⌈D / 3⌉₊ := Nat.cast_nonneg _
    linarith
  have hcov' : Covered p' (nbhd (D / 3) B) := Clus.Covered.nbhd' hB (Nat.le_ceil _)
  rw [← hp'c] at hp
  have gen : ∀ (C' : ℝ) (q : ℕ) (r : ℝ), 0 ≤ C' → C' ≤ max C₁ C₂ → (q : ℝ) ≤ p' → c * D ≤ r → C' * q * Real.exp (-r) ≤ 1 / 2 := fun C' q r h0 hC' hq hr => by
    refine le_trans ?_ hp
    exact mul_le_mul (mul_le_mul hC' hq (Nat.cast_nonneg _) (h0.trans hC')) (Real.exp_le_exp.2 (neg_le_neg hr)) (Real.exp_pos _).le (mul_nonneg (h0.trans hC') (Nat.cast_nonneg _))
  have hcm : c ≤ T.m / 18 := min_le_right _ _
  have hB' : ∀ k ≥ k₁, _ := fun k hk => h₁ k hk ι κ β p D B (by linarith) hB hs (gen C₁ p _ hC₁.le (le_max_left _ _) hpp (by nlinarith))
  have hN' : ∀ k ≥ k₁, _ := fun k hk => h₁ k hk ι κ β p' (D / 3) (nbhd (D / 3) B) (by linarith) hcov' (separated_nbhd hs) (gen C₁ p' _ hC₁.le (le_max_left _ _) le_rfl (by nlinarith))
  have bJ : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_large (C := 2) (k₀ := k₁) fun k hk => (hB' k hk).2.1
  have bN : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := opBdd_of_large (C := 2) (k₀ := k₁) fun k hk => (hN' k hk).2.1
  have bE := opBdd_EB S (ι := ι) B
  obtain ⟨bF, e1⟩ := funOf_KH1 (ω := ω) hIn hω ι (Clus.continuous_ofEnergy ha hF)
  obtain ⟨bF', e2⟩ := funOf_KH1 (ω := ω) hIn hω κ (Clus.continuous_ofEnergy ha hF)
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  rw [e1, e2]
  unfold ScalingSequence.Kread ScalingSequence.KE
  rw [Ultra.map_mk _ bJ x hx, Ultra.map_mk _ bF' _ (bJ.apply hx), Ultra.map_mk _ bE x hx, Ultra.map_mk _ bF _ (bE.apply hx), Ultra.map_mk _ bN _ (bF.apply (bE.apply hx)),
    ← Ultra.mk_sub _ _ (bF'.apply (bJ.apply hx)) (bN.apply (bF.apply (bE.apply hx)))]
  refine mk_norm_le hx ((bF'.apply (bJ.apply hx)).sub (bN.apply (bF.apply (bE.apply hx)))) ?_
  filter_upwards [hω (eventually_ge_atTop k₂)] with k hk
  refine (h₂ k hk ι κ β p D Λ F B ((le_max_right _ _).trans hD) hΛ hF hB hs ((gen C₂ p _ hC₂.le (le_max_right _ _) hpp (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)).trans (by norm_num)) (x k)).trans ?_
  have hΛ0 : 0 < Λ := by linarith
  have h3 : Real.exp (-(c₂ * Real.sqrt (D / Λ))) ≤ Real.exp (-(c * Real.sqrt (D / Λ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
  gcongr
  exact le_max_right _ _

end reads

end Steps
end IsingCompleteness
