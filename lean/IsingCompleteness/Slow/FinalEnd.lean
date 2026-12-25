-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinetic

/-!
# The end of the proof: the mass is carried by the sums of masses of particles

`TowerOutput` is the list of what the towers of splitting maps give for a sequence of vectors `u n`: curves `w` in families of tensor products that nearly follow the evolution, with factors of a fixed size, with small
kinetic energies of the factors relative to each other, and with the same function of the total mass as `u n`. `end_sum` is the conclusion: up to `ε` the mass of `u n` is near finitely many sums of masses of particles.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-! ### Functions of the energies and momenta as operators on families -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] {k : ℕ}

theorem multOp_integrable (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) : Integrable fun a : Fin k → Vec3 => h a • motN T (fun i => a (e i)) v := by
  have hc : Continuous fun a : Fin k → Vec3 => motN T (fun i => a (e i)) v :=
    HT.continuous_map_apply (fun i (a : Fin k → Vec3) => T.U (a (e i))) 1 (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [T.U_norm, one_mul])
      (fun i x => (T.U_cont x).comp (continuous_apply (e i))) v
  refine (h.integrable.norm.mul_const ‖v‖).mono' (h.continuous.smul hc).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [norm_smul, motN_norm]

/-- The operator `∫ h(a) ⨂ U(a_i) da`. -/
noncomputable def multOp (T : ScalingLimit S) (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) : T.HH ι →L[ℂ] T.HH ι :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ a : Fin k → Vec3, h a • motN T (fun i => a (e i)) v
      map_add' := fun v v' => by
        rw [← integral_add (multOp_integrable e h v) (multOp_integrable e h v')]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_add, smul_add])
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun a => by simp only [map_smul]; exact smul_comm _ _ _) }
    (∫ a, ‖h a‖) fun v => by
      change ‖∫ a : Fin k → Vec3, h a • motN T (fun i => a (e i)) v‖ ≤ _
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (h.integrable.norm.mul_const _) (Eventually.of_forall fun a => by rw [norm_smul, motN_norm])

theorem norm_multOp_le (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) : ‖multOp T e h‖ ≤ ∫ a, ‖h a‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

theorem qf_multOp (e : ι ≃ Fin k) (h : 𝓢(Fin k → Vec3, ℂ)) (v : T.HH ι) : qf (multOp T e h) v = (formF e h v).re := by
  rw [qf, formF]
  congr 1
  change ⟪v, ∫ a : Fin k → Vec3, h a • motN T (fun i => a (e i)) v⟫_ℂ = _
  rw [← integral_inner (multOp_integrable e h v)]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [inner_smul_right])

end

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- A bound for finitely many Schwartz functions. -/
noncomputable def hBound (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) : ℝ := ∑ k ∈ Finset.range (k₀ + 1), ∫ a, ‖h k a‖

theorem hBound_nonneg (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) : 0 ≤ hBound k₀ h := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

/-- The components of `famOp`. -/
noncomputable def famOpC (T : ScalingLimit S) (J : Idx) (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (j : J.W) : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j) :=
  if 1 ≤ Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀ then multOp T (Fintype.equivFin (J.ι j)) (h (Fintype.card (J.ι j))) else 0

theorem norm_famOpC_le (J : Idx) (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (j : J.W) : ‖famOpC T J k₀ h j‖ ≤ hBound k₀ h := by
  unfold famOpC
  split_ifs with hj
  · exact (norm_multOp_le _ _).trans (Finset.single_le_sum (f := fun k => ∫ a, ‖h k a‖) (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
  · rw [norm_zero]; exact hBound_nonneg _ _

/-- **Functions of the energies and momenta of the factors** on a family: the component with `k` factors, `1 ≤ k ≤ k₀`, gets the function that belongs to `h k`. -/
noncomputable def famOp (T : ScalingLimit S) (J : Idx) (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) : T.Fam J →L[ℂ] T.Fam J :=
  lp.mapCLM 2 (famOpC T J k₀ h) (hBound_nonneg k₀ h) (norm_famOpC_le J k₀ h)

theorem norm_famOp_le (J : Idx) (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) : ‖famOp T J k₀ h‖ ≤ hBound k₀ h := lp.norm_mapCLM_le _ _ _ _

theorem famOp_hasSum (J : Idx) (k₀ : ℕ) (h : ∀ k, 𝓢(Fin k → Vec3, ℂ)) (v : T.Fam J) : HasSum (fun j => qf (famOpC T J k₀ h j) (v j)) (qf (famOp T J k₀ h) v) :=
  Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) v (famOp T J k₀ h v))

/-- The components of `cardProj`. -/
noncomputable def cardProjC (T : ScalingLimit S) (J : Idx) (n : ℕ) (j : J.W) : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j) := if Fintype.card (J.ι j) = n then ContinuousLinearMap.id ℂ _ else 0

theorem norm_cardProjC_le (J : Idx) (n : ℕ) (j : J.W) : ‖cardProjC T J n j‖ ≤ 1 := by
  unfold cardProjC
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · rw [norm_zero]; exact zero_le_one

/-- The projection to the components with exactly `n` factors. -/
noncomputable def cardProj (T : ScalingLimit S) (J : Idx) (n : ℕ) : T.Fam J →L[ℂ] T.Fam J := lp.mapCLM 2 (cardProjC T J n) zero_le_one (norm_cardProjC_le J n)

theorem norm_cardProj_le (J : Idx) (n : ℕ) : ‖cardProj T J n‖ ≤ 1 := lp.norm_mapCLM_le _ _ _ _

theorem cardProj_hasSum (J : Idx) (n : ℕ) (v : T.Fam J) : HasSum (fun j => qf (cardProjC T J n j) (v j)) (qf (cardProj T J n) v) :=
  Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) v (cardProj T J n v))

theorem norm_factorRep_le (J : Idx) (k₀ : ℕ) (A : T.H →L[ℂ] T.H) : ‖(factorRep T J k₀).Φ A‖ ≤ k₀ * ‖A‖ :=
  lp.norm_mapCLM_le 2 (famSum J k₀ A) (by positivity) (norm_famSum_le J k₀ A)

/-! ### What the towers give -/

/-- A vector of a family with regular components: every component that is not zero has at least one and at most `k₀` factors, and in every factor the energies and momenta are those of a cluster with the energy at most `Y`. -/
def RegFam {J : Idx} (Y : ℝ) (k₀ : ℕ) (v : T.Fam J) : Prop := ∀ j, Regular Y (v j) ∧ (v j ≠ 0 → 1 ≤ Fintype.card (J.ι j) ∧ Fintype.card (J.ι j) ≤ k₀)

/-- A curve in a family that nearly follows the evolution for the times `0, …, N₁`, up to the error `η`, and is nearly regular. -/
structure TowerCurve {J : Idx} (Y : ℝ) (k₀ N₁ : ℕ) (η t₀ : ℝ) (w : ℝ → T.Fam J) : Prop where
  pos : 0 < t₀
  cont : Continuous w
  long : N₁ / t₀ ≤ η
  bound : ∀ s ∈ Set.Icc 0 (t₀ + N₁), ‖w s‖ ≤ 2
  evol : ∀ j : ℕ, j ≤ N₁ → ∀ s ∈ Set.Icc 0 t₀, ‖T.evolF J j (w s) - w (s + j)‖ ≤ η
  near : ∀ s ∈ Set.Icc 0 t₀, ∃ w' : T.Fam J, ‖w s - w'‖ ≤ η ∧ RegFam Y k₀ w'

/-- **What the towers of splitting maps give** for the vectors `u n`. `C₁` is an absolute constant. For every `ε` there is one operator with compact fibers that bounds the factors up to `ε`; then the curves exist for all late `n`, with errors `η` as small as we like.
If `P₁` holds, the components with only one factor are small too. "Late" refers to a filter `𝒰`, which will be an ultrafilter: the scale at which the number of the factors does not change any more is the limit of scales that depend on `n`. -/
def TowerOutput (X : Wigner T) (𝒰 : Filter ℕ) (u : ℕ → T.H) (Y : ℝ) (k₀ : ℕ) (C₁ : ℝ) (P₁ : Prop) : Prop :=
  ∀ ε > 0, ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
    ∀ (N₁ : ℕ) (η : ℝ) (g : ℝ → ℝ) (hG hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)), 0 < η → ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∀ k, ∀ κ ∈ goods k T.m Y, hat (hG k) κ = (g (mass (∑ j, κ j)) : ℂ)) → (∀ k, ∀ κ ∈ goods k T.m Y, hat (hK k) κ = (kinF κ : ℂ)) →
        ∀ᶠ n in 𝒰, ∃ (J : Idx) (w : ℝ → T.Fam J) (t₀ : ℝ), TowerCurve Y k₀ N₁ η t₀ w ∧
          (mean t₀ fun s => qf (famOp T J k₀ hK) (w s)) ≤ η ∧ |(mean t₀ fun s => qf (famOp T J k₀ hG) (w s)) - ∫ κ, g (mass κ) ∂(T.spec (u n))| ≤ η ∧
          (P₁ → (mean t₀ fun s => qf (cardProj T J 1) (w s)) ≤ ε) ∧
          ∀ D : Finset ℝ, (mean t₀ fun s => qf ((factorRep T J k₀).Φ (offMass T D)) (w s)) ≤
            C₁ * Real.sqrt (mean t₀ fun s => qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (w s)) + ε

/-! ### The masses -/

/-- The numbers `μ` with `pr {μ} ≠ 0` are the masses of particles. -/
theorem isMass_of_pr (X : Wigner T) {μ : ℝ} (h : X.pr {μ} ≠ 0) : T.IsMass μ := by
  obtain ⟨e, he⟩ : ∃ e, X.pr {μ} e ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (ContinuousLinearMap.ext h')
  have hm := measurable_mass (measurableSet_singleton μ)
  have hx : ∃ x, ⟪T.vac, x⟫_ℂ = 0 ∧ T.E {k | mass k ∈ ({μ} : Set ℝ)} x ≠ 0 := by
    by_contra h'
    push Not at h'
    refine he ((rest_ext X (A := X.pr {μ}) (B := 0) (fun x hx => ?_) e).trans rfl)
    filter_upwards [X.mass {μ} (measurableSet_singleton μ) x, Lp.coeFn_zero X.h 2 (volume : Measure (ℝ × ℝ))] with p h1 h2
    rw [← h1, h' x hx, map_zero, h2]; rfl
  obtain ⟨x, hx, hne⟩ := hx
  refine ⟨?_, fun h0 => hne ?_⟩
  · by_contra hμ
    refine hne (HR.E_eq_zero T hm (measure_mono_null (fun κ hκ => ?_) (T.gap x hx)))
    have : mass κ = μ := hκ
    change mass κ < T.m
    rw [this]; exact lt_of_le_of_lt (not_lt.1 hμ) T.m_pos
  · have : T.E {k | mass k ∈ ({μ} : Set ℝ)} x ∈ T.massSpace {μ} := ⟨x, rfl⟩
    rw [h0] at this; exact (Submodule.mem_bot ℂ).1 this

/-- The projection to large momenta vanishes on regular vectors. -/
theorem regular_onMom {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ℝ} {v : T.HH ι} (h : Regular Y v) (i : ι) : atF i (onMom T (Metric.closedBall 0 Y)ᶜ) v = 0 := by
  have hG : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
  have hB : MeasurableSet {k : Vec3 | mom k ∈ (Metric.closedBall (0 : ℝ × ℝ) Y)ᶜ} := measurable_momSet measurableSet_closedBall.compl
  have hsub : {k : Vec3 | mom k ∈ (Metric.closedBall (0 : ℝ × ℝ) Y)ᶜ} ⊆ (goodSet T.m Y)ᶜ := fun κ hκ hg => hκ (by
    rw [mem_closedBall_zero_iff]
    refine le_trans (max_le ?_ ?_) (goodSet_norm hg)
    · exact norm_fst_le κ
    · exact (norm_fst_le κ.2).trans (norm_snd_le κ))
  have h1 : (atF i (onMom T (Metric.closedBall 0 Y)ᶜ)).comp (atF i (T.E (goodSet T.m Y)ᶜ)) = (atF i (onMom T (Metric.closedBall 0 Y)ᶜ) : T.HH ι →L[ℂ] T.HH ι) := by
    rw [atF_comp, onMom, E_comp hB hG, Set.inter_eq_left.2 hsub]
  rw [← h1, ContinuousLinearMap.comp_apply, h i, map_zero]

/-- **The end of the proof of Theorem 6.15 and of Corollary 6.16.** Up to `ε` the masses of the vectors `u n` are near finitely many sums of masses of particles, and these are sums of at least two masses if the components with one factor are small. -/
theorem end_sum (X : Wigner T) (𝒰 : Filter ℕ) (u : ℕ → T.H) (Y : ℝ) (k₀ : ℕ) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (P₁ : Prop) (hT : TowerOutput X 𝒰 u Y k₀ C₁ P₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, (∀ μ ∈ F, ∃ s : Multiset ℝ, 1 ≤ Multiset.card s ∧ (P₁ → 2 ≤ Multiset.card s) ∧ (∀ m ∈ s, T.IsMass m) ∧ μ = s.sum) ∧
      ∀ (g : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → IsOpen V → (F : Set ℝ) ⊆ V → (∀ x ∈ V, g x = 0) →
        ∀ᶠ n in 𝒰, ∫ κ, g (mass κ) ∂(T.spec (u n)) ≤ ε := by
  classical
  obtain ⟨t, ht, hb, hcp, hout⟩ := hT (ε / 8) (by positivity)
  obtain ⟨D, hD, N₁, η₁, hη₁, hmean⟩ := end_one X ht hb (fun p => (hcp p).1) (fun p => (hcp p).2) Y k₀ (Nat.cast_nonneg _) (ε := (ε / (8 * (C₁ + 1))) ^ 2) (by positivity)
  -- the sums
  let Ks : Finset ℕ := (Finset.range (k₀ + 1)).filter fun k => 1 ≤ k ∧ (P₁ → 2 ≤ k)
  let F : Finset ℝ := Ks.biUnion fun k => (Fintype.piFinset fun _ : Fin k => D).image fun c => ∑ j, c j
  refine ⟨F, fun μ hμ => ?_, fun g V hg hg01 hV hFV hgV => ?_⟩
  · obtain ⟨k, hk, hμ⟩ := Finset.mem_biUnion.1 hμ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hμ
    have hk' := (Finset.mem_filter.1 hk).2
    refine ⟨Finset.univ.val.map c, by simpa using hk'.1, fun h => by simpa using hk'.2 h, fun m hm => ?_, rfl⟩
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hm
    exact isMass_of_pr X (hD _ (Fintype.mem_piFinset.1 hc j))
  -- the Schwartz functions
  choose hG hhG using fun k => exists_hat_mass (k := k) (Y := Y) T.m_pos hg
  choose hK hhK using fun k => exists_hat_kin (k := k) (Y := Y) T.m_pos
  -- the constant
  have hCk : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ (k ∈ Ks → ∀ κ ∈ goods k T.m Y, (∀ j, mass (κ j) ∈ D) → g (mass (∑ j, κ j)) ≤ C * kinF κ) := fun k => by
    by_cases hk : k ∈ Ks
    · have hk1 := (Finset.mem_filter.1 hk).2.1
      obtain ⟨C, hC, h⟩ := kinF_bound (Y := Y) hk1 T.m_pos D hV fun c hc => hFV (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 hc, rfl⟩⟩))
      refine ⟨C, hC, fun _ κ hκ hm => ?_⟩
      by_cases hv : mass (∑ j, κ j) ∈ V
      · rw [hgV _ hv]; exact mul_nonneg hC (kinF_nonneg fun j => (hκ j).2.1)
      · exact (hg01 _).2.trans (h κ hκ hm hv)
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose Ck hCk0 hCk using hCk
  let C : ℝ := ∑ k ∈ Finset.range (k₀ + 1), Ck k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => hCk0 k
  have hCle : ∀ k ≤ k₀, Ck k ≤ C := fun k hk => Finset.single_le_sum (f := Ck) (fun k _ => hCk0 k) (Finset.mem_range.2 (by omega))
  set LG := hBound k₀ hG with hLG
  set LK := hBound k₀ hK with hLK
  have hLG0 : 0 ≤ LG := hBound_nonneg _ _
  have hLK0 : 0 ≤ LK := hBound_nonneg _ _
  let W : ℝ := 5 * LG + 5 * C * LK + 5 * k₀ + C + 7
  have hW : 0 < W := by positivity
  let η : ℝ := min 1 (min η₁ (min (η₁ / (5 * k₀ + 1)) (ε / (8 * W))))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η * (5 * k₀) ≤ η₁ := by
    have h1 : η ≤ η₁ / (5 * k₀ + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hη4 : η * W ≤ ε / 8 := by
    have h1 : η ≤ ε / (8 * W) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [hout N₁ η g hG hK hη hg hg01 hhG hhK] with n hn
  obtain ⟨J, w, t₀, hw, hkin, hGn, hone, htight⟩ := hn
  have ht₀ := hw.pos
  let ρ := factorRep T J k₀
  have hcont : ∀ P : T.Fam J →L[ℂ] T.Fam J, Continuous fun s => qf P (w s) := fun P => (qf_continuous P).comp hw.cont
  have hw2 : ∀ s ∈ Set.Icc 0 t₀, ‖w s‖ ≤ 2 := fun s hs => hw.bound s ⟨hs.1, hs.2.trans (by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])⟩
  -- replacing `w s` by a regular vector
  have hrep : ∀ s ∈ Set.Icc 0 t₀, ∀ w' : T.Fam J, ‖w s - w'‖ ≤ η → ‖w'‖ ≤ 3 ∧ ∀ (P : T.Fam J →L[ℂ] T.Fam J) (L : ℝ), ‖P‖ ≤ L → |qf P (w s) - qf P w'| ≤ 5 * L * η := by
    intro s hs w' hw'
    have h1 : ‖w'‖ ≤ 3 := by
      calc ‖w'‖ = ‖w s - (w s - w')‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w s‖ + ‖w s - w'‖ := norm_sub_le _ _
        _ ≤ 2 + 1 := add_le_add (hw2 s hs) (hw'.trans hη1)
        _ = 3 := by norm_num
    refine ⟨h1, fun P L hL => (qf_diff P _ _).trans ?_⟩
    have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
    calc _ ≤ L * (2 + 3) * η := by gcongr; exact hw2 s hs
      _ = _ := by ring
  -- the large momenta
  have hmom : (mean t₀ fun s => qf (ρ.Φ (onMom T (Metric.closedBall 0 Y)ᶜ)) (w s)) ≤ η₁ := by
    refine (mean_mono ht₀ (hcont _) continuous_const fun s hs => ?_).trans_eq (mean_const ht₀ η₁)
    obtain ⟨w', hw', hreg⟩ := hw.near s hs
    have hN : ‖ρ.Φ (onMom T (Metric.closedBall 0 Y)ᶜ)‖ ≤ k₀ := by
      refine (norm_factorRep_le J k₀ _).trans ?_
      calc (k₀ : ℝ) * ‖onMom T (Metric.closedBall 0 Y)ᶜ‖ ≤ k₀ * 1 := by gcongr; exact norm_E_op_le (measurable_momSet measurableSet_closedBall.compl)
        _ = k₀ := mul_one _
    have h1 := (hrep s hs w' hw').2 _ _ hN
    have h2 : qf (ρ.Φ (onMom T (Metric.closedBall 0 Y)ᶜ)) w' = 0 := by
      refine (factorRep_hasSum J k₀ (onMom T (Metric.closedBall 0 Y)ᶜ) w').unique ?_
      convert hasSum_zero with j
      unfold famSum
      split_ifs
      · rw [qf_sumAt]
        exact Finset.sum_eq_zero fun i _ => by rw [qf, regular_onMom (hreg j).1 i, inner_zero_right, Complex.zero_re]
      · simp [qf]
    rw [h2, sub_zero] at h1
    calc _ ≤ 5 * k₀ * η := (le_abs_self _).trans h1
      _ ≤ η₁ := by linarith
  -- the compact operators
  have hcut := hmean (T.Fam J) ρ (factorRep_id_le J k₀) w t₀ ht₀ hw.cont (hw.long.trans hη2) hw.bound (fun j hj s hs => (hw.evol j hj s hs).trans hη2) hmom D (Finset.Subset.refl _)
  have hoff : (mean t₀ fun s => qf (ρ.Φ (offMass T D)) (w s)) ≤ ε / 4 := by
    refine (htight D).trans ?_
    have h1 : Real.sqrt (mean t₀ fun s => qf (ρ.Φ (cutOp X ht hb D)) (w s)) ≤ ε / (8 * (C₁ + 1)) := Real.sqrt_le_iff.2 ⟨by positivity, hcut⟩
    have h2 : C₁ * (ε / (8 * (C₁ + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc _ ≤ C₁ * (ε / (8 * (C₁ + 1))) + ε / 8 := by gcongr
      _ ≤ _ := by linarith
  -- the comparison at one time, for regular vectors
  have hcomp : ∀ w' : T.Fam J, RegFam Y k₀ w' →
      qf (famOp T J k₀ hG) w' ≤ C * qf (famOp T J k₀ hK) w' + qf (ρ.Φ (offMass T D)) w' + (if P₁ then qf (cardProj T J 1) w' else 0) + ε / 144 * ‖w'‖ ^ 2 := by
    intro w' hreg
    have hs1 : HasSum (fun j => if P₁ then qf (cardProjC T J 1 j) (w' j) else 0) (if P₁ then qf (cardProj T J 1) w' else 0) := by
      split_ifs
      · exact cardProj_hasSum J 1 w'
      · exact hasSum_zero
    refine hasSum_le (fun j => ?_) (famOp_hasSum J k₀ hG w') (((((famOp_hasSum J k₀ hK w').mul_left C).add (factorRep_hasSum J k₀ (offMass T D) w')).add hs1).add ((fam_norm_sq w').mul_left (ε / 144)))
    by_cases hj : w' j = 0
    · rw [hj]; simp [qf]
    obtain ⟨hj1, hj2⟩ := (hreg j).2 hj
    have hr := (hreg j).1
    set k := Fintype.card (J.ι j) with hk
    have e1 : ∀ h, famOpC T J k₀ h j = multOp T (Fintype.equivFin (J.ι j)) (h k) := fun h => by unfold famOpC; rw [if_pos ⟨hj1, hj2⟩]
    have e2 : famSum J k₀ (offMass T D) j = sumAt (J.ι j) (offMass T D) := by unfold famSum; rw [if_pos hj2]
    rw [e1, e1, e2, qf_multOp, qf_multOp]
    have h0 : ∀ κ : Fin k → Vec3, (∀ j, κ j ∈ goodSet T.m Y) → 0 ≤ (hat (hK k) κ).re := fun κ hκ => by
      rw [hhK k κ hκ, Complex.ofReal_re]; exact kinF_nonneg fun j => (hκ j).2.1
    have h1 : ∀ κ : Fin k → Vec3, (∀ j, κ j ∈ goodSet T.m Y) → (hat (hG k) κ).re ≤ 1 := fun κ hκ => by
      rw [hhG k κ hκ, Complex.ofReal_re]; exact (hg01 _).2
    have hoffpos : 0 ≤ qf (sumAt (J.ι j) (offMass T D)) (w' j) := qf_nonneg (sumAt_pos (E_isPositive (measurable_off D))) _
    by_cases hPk : P₁ ∧ k = 1
    · -- one factor
      have h2 := total_le (T := T) (hG k) (hK k) Y ∅ hC0 (δ' := ε / 144) (by positivity) h0 h1 (fun κ _ hm => absurd (hm ⟨0, hj1⟩) (Finset.notMem_empty _)) (J.ι j) (Fintype.equivFin (J.ι j)) (w' j) hr
      have h3 : qf (sumAt (J.ι j) (offMass T ∅)) (w' j) = ‖w' j‖ ^ 2 := by
        have : offMass T ∅ = ContinuousLinearMap.id ℂ T.H := by
          ext ψ; rw [offMass]
          have h4 : {κ : Vec3 | mass κ ∈ ((∅ : Finset ℝ) : Set ℝ)ᶜ} = Set.univ := by ext κ; simp
          rw [h4, HR.E_univ]; rfl
        rw [this, qf_sumAt]
        simp only [atF_id, qf_id, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk, hPk.2]; simp
      have h5 : qf (cardProjC T J 1 j) (w' j) = ‖w' j‖ ^ 2 := by unfold cardProjC; rw [if_pos (by rw [← hk]; exact hPk.2), qf_id]
      rw [if_pos hPk.1, h5]
      rw [h3] at h2
      linarith
    · have hkK : k ∈ Ks := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj1, fun hP => by
        have : k ≠ 1 := fun h => hPk ⟨hP, h⟩
        omega⟩
      have h2 := total_le (T := T) (hG k) (hK k) Y D hC0 (δ' := ε / 144) (by positivity) h0 h1 (fun κ hκ hm => by
        rw [hhG k κ hκ, hhK k κ hκ, Complex.ofReal_re, Complex.ofReal_re]
        exact (hCk k hkK κ hκ hm).trans (mul_le_mul_of_nonneg_right (hCle k hj2) (kinF_nonneg fun j => (hκ j).2.1))) (J.ι j) (Fintype.equivFin (J.ι j)) (w' j) hr
      have h3 : 0 ≤ if P₁ then qf (cardProjC T J 1 j) (w' j) else 0 := by
        split_ifs
        · unfold cardProjC
          split_ifs
          · rw [qf_id]; positivity
          · simp [qf]
        · exact le_rfl
      linarith
  -- the comparison in the mean
  have hmeanG : (mean t₀ fun s => qf (famOp T J k₀ hG) (w s)) ≤ C * (mean t₀ fun s => qf (famOp T J k₀ hK) (w s)) + (mean t₀ fun s => qf (ρ.Φ (offMass T D)) (w s)) +
      (if P₁ then (mean t₀ fun s => qf (cardProj T J 1) (w s)) else 0) + (ε / 16 + η * (5 * LG + 5 * C * LK + 5 * k₀ + 5)) := by
    have hR : (C * (mean t₀ fun s => qf (famOp T J k₀ hK) (w s)) + (mean t₀ fun s => qf (ρ.Φ (offMass T D)) (w s)) + (if P₁ then (mean t₀ fun s => qf (cardProj T J 1) (w s)) else 0) +
        (ε / 16 + η * (5 * LG + 5 * C * LK + 5 * k₀ + 5))) = mean t₀ fun s => C * qf (famOp T J k₀ hK) (w s) + qf (ρ.Φ (offMass T D)) (w s) + (if P₁ then qf (cardProj T J 1) (w s) else 0) +
          (ε / 16 + η * (5 * LG + 5 * C * LK + 5 * k₀ + 5)) := by
      have c1 : Continuous fun s => if P₁ then qf (cardProj T J 1) (w s) else 0 := by split_ifs; exacts [hcont _, continuous_const]
      have c2 : (mean t₀ fun s => if P₁ then qf (cardProj T J 1) (w s) else 0) = if P₁ then (mean t₀ fun s => qf (cardProj T J 1) (w s)) else 0 := by
        split_ifs
        · rfl
        · exact mean_const ht₀ 0
      have cK : Continuous fun s => C * qf (famOp T J k₀ hK) (w s) := continuous_const.mul (hcont _)
      have cO := hcont (ρ.Φ (offMass T D))
      have m1 := mean_add (t := t₀) (f := fun s => C * qf (famOp T J k₀ hK) (w s)) (g := fun s => qf (ρ.Φ (offMass T D)) (w s)) cK cO
      have m2 := mean_add (t := t₀) (f := fun s => C * qf (famOp T J k₀ hK) (w s) + qf (ρ.Φ (offMass T D)) (w s)) (g := fun s => if P₁ then qf (cardProj T J 1) (w s) else 0) (cK.add cO) c1
      have m3 := mean_add (t := t₀) (f := fun s => C * qf (famOp T J k₀ hK) (w s) + qf (ρ.Φ (offMass T D)) (w s) + if P₁ then qf (cardProj T J 1) (w s) else 0)
        (g := fun _ => ε / 16 + η * (5 * LG + 5 * C * LK + 5 * k₀ + 5)) ((cK.add cO).add c1) continuous_const
      rw [m3, m2, m1, mean_const_mul, c2, mean_const ht₀]
    rw [hR]
    have c1 : Continuous fun s => if P₁ then qf (cardProj T J 1) (w s) else 0 := by split_ifs; exacts [hcont _, continuous_const]
    refine mean_mono ht₀ (hcont _) ((((continuous_const.mul (hcont _)).add (hcont _)).add c1).add continuous_const) fun s hs => ?_
    obtain ⟨w', hw', hreg⟩ := hw.near s hs
    obtain ⟨hn3, hq⟩ := hrep s hs w' hw'
    have h1 := hcomp w' hreg
    have a1 := (abs_le.1 (hq _ _ (norm_famOp_le J k₀ hG))).2
    have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (hq _ _ (norm_famOp_le J k₀ hK))).1 hC0
    have hN : ‖ρ.Φ (offMass T D)‖ ≤ k₀ := by
      refine (norm_factorRep_le J k₀ _).trans ?_
      calc (k₀ : ℝ) * ‖offMass T D‖ ≤ k₀ * 1 := by gcongr; exact norm_E_op_le (measurable_off D)
        _ = k₀ := mul_one _
    have a3 := (abs_le.1 (hq _ _ hN)).1
    have a4 : (if P₁ then qf (cardProj T J 1) w' else 0) ≤ (if P₁ then qf (cardProj T J 1) (w s) else 0) + 5 * η := by
      split_ifs
      · have := (abs_le.1 (hq _ _ (norm_cardProj_le J 1))).1; linarith
      · positivity
    have a5 : ε / 144 * ‖w'‖ ^ 2 ≤ ε / 16 := by
      calc _ ≤ ε / 144 * 3 ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith
  have hone' : (if P₁ then (mean t₀ fun s => qf (cardProj T J 1) (w s)) else 0) ≤ ε / 8 := by
    split_ifs with h
    · exact hone h
    · positivity
  have hkin' := mul_le_mul_of_nonneg_left hkin hC0
  have h1 := (abs_le.1 hGn).1
  have h2 : η * (5 * LG + 5 * C * LK + 5 * k₀ + 5) + C * η + η ≤ ε / 8 := by
    refine le_trans ?_ hη4
    simp only [W]; nlinarith
  linarith

end

end IsingCompleteness.Fin6
