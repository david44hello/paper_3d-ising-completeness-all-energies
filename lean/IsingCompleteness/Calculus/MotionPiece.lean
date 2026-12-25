-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionHoeff

/-!
# One part of a localized state

A vector of the ultraproduct in the copies `e 1, …, e n`, occupied in each of them, is after a cutoff of the energy the image of a vector of the limit theory with `n` factors.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Fewer copies need fewer balls. -/
theorem Cov.lift {ν κ : Type} {e : ν → κ} (he : Function.Injective e) {P : ℝ} {B : Set (κ × Plane)} (hB : Cov P B) : Cov P (liftReg e B) := by
  classical
  obtain ⟨hP, p, hp, z, hz⟩ := hB
  rcases isEmpty_or_nonempty ν with hν | hν
  · exact ⟨hP, 0, by rw [Nat.cast_zero]; linarith, fun j => j.elim0, fun x _ => isEmptyElim x.1⟩
  · refine ⟨hP, p, hp, fun j => (Function.invFun e (z j).1, (z j).2), fun x hx => ?_⟩
    obtain ⟨j, hj, hd⟩ := hz (e x.1, x.2) hx
    refine ⟨j, ?_, hd⟩
    change Function.invFun e (z j).1 = x.1
    rw [hj]
    exact Function.leftInverse_invFun he x.1

theorem KOcc.fun (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ν : Type} [Fintype ν] {f : S.KK ω ν} (h : KOcc f) (F : ℝ → ℝ) : KOcc (funOf F (S.Kheat ω fun _ : ν => 1) f) := fun a => by
  have h1 := fc_commute (A := S.Kheat ω fun _ : ν => 1) (B := S.KE ω (copyReg {a}ᶜ)) (fun v => (KE_heat_comm hIn hω {a}ᶜ (fun _ => 1) v).symm) (ofEnergy F) f
  rw [h a, map_zero] at h1
  exact h1.symm

set_option maxHeartbeats 800000 in
-- several estimates in one statement
theorem piece (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) {C₀ d₀ : ℝ} (hC₀ : 0 < C₀) (H : ReadAll T ω C₀ d₀) : ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
    ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (e : ν → κ) (P Λ r : ℝ) (F : ℝ → ℝ) (B : Set (κ × Plane)) (h : S.KK ω κ), Function.Injective e → r₀ ≤ r → 1 ≤ Λ → F ∈ Gevrey Λ a b → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → Cov P B → C * P * Real.exp (-(c * r)) ≤ 1 →
      S.KE ω B h = h → S.KE ω (copyReg (Set.range e)) h = h → (∀ i, S.KE ω (copyReg {e i}ᶜ) h = 0) →
        ∃ y : T.HH ν, T.Occupied y ∧ EnergiesIn (T.stepH ν) (Set.Icc a b) y ∧ ‖y‖ ≤ ‖h‖ ∧
          ‖funOf F (S.Kheat ω fun _ : κ => 1) h - S.Kread ω e (nbhd r (liftReg e B)) (Em.emb ν y)‖ ≤ C * P * Λ ^ 3 * Real.exp (-(c * Real.sqrt (r / Λ))) * ‖h‖ ∧
          ‖Em.emb ν y - S.KE ω (nbhd r (liftReg e B)) (Em.emb ν y)‖ ≤ C * P * Λ ^ 3 * Real.exp (-(c * Real.sqrt (r / Λ))) * ‖h‖ ∧
          (y = 0 → funOf F (S.Kheat ω fun _ : κ => 1) h = 0) := by
  have hlat := hIn.lattice
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, H1⟩ := Kread_fun (T := T) (ω := ω) hlat hω a b ha hab
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, H2⟩ := Kql_fun (S := S) (ω := ω) hlat hω a b ha hab
  refine ⟨max C₁ C₂, min c₁ c₂, max 1 (max d₁ d₂), lt_max_of_lt_left hC₁, lt_min hc₁ hc₂, lt_max_of_lt_left one_pos, fun ν κ _ _ e P Λ r F B h he hr hΛ hF h01 hB hsm h1 h2 h3 => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrd₁ : d₁ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrd₂ : d₂ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 ≤ r := by linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hB.1
  have hΛ0 : 0 < Λ := by linarith
  set B' := liftReg e B with hB'
  have hcov : Cov P B' := hB.lift he
  obtain ⟨G, hG, hGh, hGn, hGo⟩ := inj_pull hω hC₀ H he hcov h h1 h2 h3
  obtain ⟨y, hy, hyE, hyn⟩ := fun_range Em hIn hω ha hF h01 hcov G hG
  obtain ⟨D₁, -, hK, -, -, -⟩ := inj_kread (T := T) (ω := ω) hC₀ H he hcov 1 one_pos
  have hmain : ∀ D ≥ r, ‖funOf F (S.Kheat ω fun _ : κ => 1) h - S.Kread ω e (nbhd (D / 3) B') (Em.emb ν y)‖ ≤ C₁ * P * Λ ^ 3 * Real.exp (-(c₁ * Real.sqrt (D / Λ))) * ‖h‖ := by
    intro D hD
    have hD0 : 0 ≤ D := hr0.trans hD
    obtain ⟨D₂, -, hK2, -, -, -⟩ := inj_kread (T := T) (ω := ω) hC₀ H he (hcov.nbhd (D / 3) (by positivity)) 1 one_pos
    have h4 := H1 C₀ ν κ e P D Λ _ _ _ _ F B' (hrd₁.trans hD) hΛ hF hcov (sep_inj he D B') ?_ hK hK2 G
    · rw [hGh, hG, ← hy, hGn] at h4
      exact h4
    · refine le_trans ?_ hsm
      gcongr
      · exact le_max_left _ _
      · exact min_le_left _ _
  refine ⟨y, ?_, hyE, hyn.trans_eq hGn, ?_, ?_, fun hy0 => ?_⟩
  · refine occ_of_kocc Em hω ?_
    rw [hy]
    exact hGo.fun hlat hω F
  · have h4 := hmain (3 * r) (by linarith)
    rw [show 3 * r / 3 = r by ring] at h4
    refine h4.trans ?_
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
    · linarith
  · have h4 := H2 ν P r Λ F B' hrd₂ hΛ hF hcov G
    simp only at h4
    rw [hG, ← hy, hGn] at h4
    refine h4.trans ?_
    gcongr
    · exact le_max_right _ _
    · exact min_le_right _ _
  · subst hy0
    refine norm_le_zero_iff.1 ?_
    have hlim : Tendsto (fun D : ℝ => C₁ * P * Λ ^ 3 * Real.exp (-(c₁ * Real.sqrt (D / Λ))) * ‖h‖) atTop (nhds (C₁ * P * Λ ^ 3 * 0 * ‖h‖)) := by
      refine Tendsto.mul_const _ (Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_))
      exact (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hΛ0)).const_mul_atTop hc₁
    rw [mul_zero, zero_mul] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop r] with D hD
    have h4 := hmain D hD
    rwa [map_zero, map_zero, sub_zero] at h4

/-! ### Sums over names and sums over sets of cells -/

variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ}

open scoped Classical in
/-- The cells of a name, as a set of cells. -/
noncomputable def nset (s : Nm 𝒯 ι 𝒩 n₀) : Finset 𝒩 := Finset.univ.image (Names.sub s.2)

open scoped Classical in
theorem coe_nset (s : Nm 𝒯 ι 𝒩 n₀) : ((nset s : Finset 𝒩) : Set 𝒩) = Set.range (Names.sub s.2) := by simp [nset]

open scoped Classical in
theorem card_nset (s : Nm 𝒯 ι 𝒩 n₀) : (nset s).card = s.1 := by
  unfold nset
  rw [Finset.card_image_of_injective _ (Names.sub_inj s.2), Finset.card_univ, Fintype.card_fin]

open scoped Classical in
theorem nset_eq_iff (s t : Nm 𝒯 ι 𝒩 n₀) : nset s = nset t ↔ SameCells s t := by
  have key : ∀ s : Nm 𝒯 ι 𝒩 n₀, Set.range s.2.1 = Subtype.val '' Set.range (Names.sub s.2) := fun s => by
    rw [← Set.range_comp]
    rfl
  unfold SameCells
  rw [← Finset.coe_inj, coe_nset, coe_nset, key s, key t]
  exact (Set.image_injective.2 Subtype.val_injective).eq_iff.symm

open scoped Classical in
/-- Every set of at most `n₀` cells has a name. -/
theorem exists_name (A : Finset 𝒩) (hA : A.card ≤ n₀) : ∃ s : Nm 𝒯 ι 𝒩 n₀, nset s = A := by
  let e : Fin A.card → 𝒩 := fun i => (A.equivFin.symm i).1
  have he : Function.Injective e := Subtype.val_injective.comp A.equivFin.symm.injective
  let p : Names 𝒯 (ι := ι) 𝒩 A.card := ⟨fun i => (e i).1, Subtype.val_injective.comp he, fun i => (e i).2⟩
  refine ⟨⟨⟨A.card, Nat.lt_succ_of_le hA⟩, p⟩, ?_⟩
  unfold nset
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (A.equivFin.symm i).2
  · intro hx
    refine ⟨A.equivFin ⟨x, hx⟩, Subtype.ext ?_⟩
    change ((A.equivFin.symm (A.equivFin ⟨x, hx⟩)).1 : 𝒩).1 = x.1
    rw [Equiv.symm_apply_apply]

open scoped Classical in
/-- **Sums over sets of cells are weighted sums over names.** -/
theorem sum_sets [Fintype ι] {X : Type} [AddCommGroup X] [Module ℂ X] (g : Finset 𝒩 → X) (hg : ∀ A : Finset 𝒩, n₀ < A.card → g A = 0) :
    ∑ A : Finset 𝒩, g A = ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • g (nset s) := by
  have h1 : ∀ A : Finset 𝒩, g A = ∑ s : Nm 𝒯 ι 𝒩 n₀, if nset s = A then (wgt s : ℂ) • g A else 0 := by
    intro A
    by_cases hA : A.card ≤ n₀
    · obtain ⟨s, rfl⟩ := exists_name A hA
      have h2 := sum_same_eq s
      have h3 : ∑ t : Nm 𝒯 ι 𝒩 n₀, (if nset t = nset s then (wgt t : ℂ) • g (nset s) else 0) = ((∑ t : Nm 𝒯 ι 𝒩 n₀, if SameCells t s then wgt t else 0 : ℝ) : ℂ) • g (nset s) := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : SameCells t s
        · rw [if_pos ht, if_pos ((nset_eq_iff t s).2 ht)]
        · rw [if_neg ht, if_neg fun h => ht ((nset_eq_iff t s).1 h), Complex.ofReal_zero, zero_smul]
      rw [h3, h2, Complex.ofReal_one, one_smul]
    · rw [hg A (not_le.1 hA)]
      simp
  rw [Finset.sum_congr rfl fun A _ => h1 A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

end

end IsingCompleteness.Mot
