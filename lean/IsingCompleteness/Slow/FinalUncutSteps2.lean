-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutSteps1

/-!
# Steps (1), (2) and region-margin replacement for `uncut_localized`

Part 2 of the proof of `uncut_localized`:
- `uncut_step_nil`: Case 1 (`ρs = []`), replacing each component by a single atom of radius `C₃ * max M X₀`.
- `uncut_step_singleton`: Case 2 (`ρs = [ρ]`), localizing `S_ρ v` with a margin, pulling back along `unProj`, applying `Calculus.localize` to `Sym.diag (fd Z ρ I)` and closing via `exists_glue_exp_wide`.
- `uncut_region_margin`: replacing `splitReg C₃ ρ I` by `adjReg B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ` inside `uncutVec 𝒞 Z C₃ (σ₁ :: rest')` via `op_reg_eq_of_support`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter
open IsingCompleteness.Fin6.Tight

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Helper: `SupLE` for `Sym.diag (fd Z ρ I)`, `state_sub_compP_le'` and `state_sub_atomF_le` -/

theorem supLE_diag_fd (P : CalcParam) (Z : Cut) {ρ : ℝ} (hρ : 0 < ρ) (I : Idx) :
    (Sym.diag (fd Z ρ I)).SupLE P 1 := by
  classical
  refine ⟨zero_le_one, fun n l _ X X' a => ?_⟩
  rw [one_pow, one_mul]
  have hterm : ∀ z : (un I).W, ∀ t : Fin n → (un I).ι z,
      ‖∑ w ∈ X, ∑ o, Sym.diag (fd Z ρ I) w z n o t l * a w o‖ ^ 2 ≤
      if z ∈ X then ‖a z t‖ ^ 2 else 0 := fun z t => by
    by_cases hz : z ∈ X
    · simp only [hz, ↓reduceIte]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single t]
        · by_cases ho : Function.Surjective t
          · rw [diag_self _ z t ho l, norm_mul, mul_pow]
            have hfd_le : ‖fd Z ρ I z n t l‖ ^ 2 ≤ 1 := by
              change ‖Z.splitSym ρ I z.1 (unW z) n t (fun c => unE z (t c)) l‖ ^ 2 ≤ 1
              have hsum := sum_splitSym_le Z hρ z.1 t l {unW z}
              rw [Finset.sum_singleton] at hsum
              exact (Finset.single_le_sum (f := fun t' => ‖Z.splitSym ρ I z.1 (unW z) n t t' l‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans hsum
            exact mul_le_of_le_one_left (sq_nonneg _) hfd_le
          · have h0 : Sym.diag (fd Z ρ I) z z n t t l = 0 := by
              unfold Sym.diag; rw [dite_eq_left rfl]; simp [ho]
            rw [h0, zero_mul, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        · intro o _ hot
          have h0 : Sym.diag (fd Z ρ I) z z n o t l = 0 := by
            unfold Sym.diag; rw [dite_eq_left rfl]; simp [hot]
          rw [h0, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro w _ hwz
        refine Finset.sum_eq_zero fun o _ => ?_
        have h0 : Sym.diag (fd Z ρ I) w z n o t l = 0 := by unfold Sym.diag; exact dite_eq_right hwz
        rw [h0, zero_mul]
      · exact fun h => absurd hz h
    · simp only [hz, ↓reduceIte]
      have h0 : ∑ w ∈ X, ∑ o, Sym.diag (fd Z ρ I) w z n o t l * a w o = 0 :=
        Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun o _ => by
          have hwz : w ≠ z := fun e => hz (e ▸ hw)
          have e0 : Sym.diag (fd Z ρ I) w z n o t l = 0 := by unfold Sym.diag; exact dite_eq_right hwz
          rw [e0, zero_mul]
      rw [h0, norm_zero, zero_pow two_ne_zero]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hterm z t).trans ?_
  calc ∑ z ∈ X', ∑ t : Fin n → (un I).ι z, (if z ∈ X then ‖a z t‖ ^ 2 else 0)
      = ∑ z ∈ X' with z ∈ X, ∑ t, ‖a z t‖ ^ 2 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
    _ ≤ ∑ w ∈ X, ∑ o, ‖a w o‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.1 hz).2)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Variant of `state_sub_compP_le` allowing `v w = 0` on excluded components (e.g. when `IsEmpty (I.ι w)`). -/
theorem state_sub_compP_le' (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {I : Idx} {r L Y' q : ℝ} {B : Reg I} {v : T.Fam I}
    (hv : IsState Em r L Y' q B v) (hY : Y' < P.Y) (p : I.W → Prop)
    (hp : ∀ w, ¬ p w → v w = 0 ∨ maxF P < Fintype.card (I.ι w) ∨ ∃ i : I.ι w, ∀ pt : Plane, (i, pt) ∉ B w) :
    ‖v - compP T I p v‖ ≤ 2 * q * Real.exp (-(r * L ^ (1 / 20 : ℝ))) := by
  have heq : v - compP T I p v = v - compP T I (fun w => p w ∨ v w = 0) v := lp.ext (funext fun w => by
    change v w - compP T I p v w = v w - compP T I (fun w => p w ∨ v w = 0) v w
    by_cases hw : p w
    · rw [compP_pos hw, compP_pos (Or.inl hw)]
    · rw [compP_neg hw]
      by_cases hv0 : v w = 0
      · rw [compP_pos (Or.inr hv0), hv0]
      · rw [compP_neg (fun h => h.elim hw hv0)])
  rw [heq]
  exact state_sub_compP_le hω hm hv hY _ fun w hnw => by
    rcases hp w (fun h => hnw (Or.inl h)) with hv0 | h1 | h2
    · exact absurd (Or.inr hv0) hnw
    · exact Or.inl h1
    · exact Or.inr h2

/-- Family-level approximation of a state `D₁` on `un I` supported on `N` by `atomF`. -/
theorem state_sub_atomF_le {Y₁ b Λ K σ r L Y' q : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ)
    {I : Idx} {B_D : Reg (un I)} {D₁ : T.Fam (un I)} (hD₁ : IsState Em r L Y' q B_D D₁)
    (hY : Y' ≤ Y₁) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ))
    (hD0 : ∀ w a, a ∉ N w → D₁ ⟨w, a⟩ = 0)
    (hne : ∀ w, (N w).Nonempty → Nonempty (I.ι w))
    (hsub : ∀ w, ∀ a ∈ N w, B_D ⟨w, a⟩ ⊆ cellB K σ a)
    {G : KFam S ω (un I)} (hG : ∀ x : (un I).W, G x = Em.emb (I.ι x.1) (D₁ x)) :
    ‖D₁ - atomF Em hφ K σ I G‖ ≤ 4 * q * Real.exp (-(r * L ^ (1 / 20 : ℝ))) := by
  have hq0 : 0 ≤ q := (norm_nonneg D₁).trans hD₁.norm
  obtain ⟨u, hu, hu'⟩ := hD₁.energy
  refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
  have hpt : ∀ x : (un I).W,
      ‖(D₁ - atomF Em hφ K σ I G) x‖ ^ 2 ≤
      8 * ‖(D₁ - u) x‖ ^ 2 + 2 * ‖Em.emb _ (D₁ x) - S.KE ω (B_D x) (Em.emb _ (D₁ x))‖ ^ 2 := fun ⟨w, a⟩ => by
    change ‖D₁ ⟨w, a⟩ - atomF Em hφ K σ I G ⟨w, a⟩‖ ^ 2 ≤ 8 * ‖D₁ ⟨w, a⟩ - u ⟨w, a⟩‖ ^ 2 + _
    by_cases ha : a ∈ N w
    · rw [atomF_apply, hG ⟨w, a⟩]
      have h1 := atom_approx_one (Em := Em) hφ (hne w ⟨a, ha⟩) a (hsub w a ha) (hD₁.occupied ⟨w, a⟩)
        (Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hY) (hu ⟨w, a⟩))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (2 * ‖D₁ ⟨w, a⟩ - u ⟨w, a⟩‖ - ‖Em.emb _ (D₁ ⟨w, a⟩) - S.KE ω (B_D ⟨w, a⟩) (Em.emb _ (D₁ ⟨w, a⟩))‖)]
    · rw [atomF_apply, hG ⟨w, a⟩, hD0 w a ha, map_zero, map_zero, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ha : ∑ x ∈ s, ‖(D₁ - u) x‖ ^ 2 ≤ (q * Real.exp (-(r * L ^ (1 / 20 : ℝ)))) ^ 2 :=
    ((OG.sqLe_norm (D₁ - u)).2 s).trans (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
  have hb : ∑ x ∈ s, ‖Em.emb _ (D₁ x) - S.KE ω (B_D x) (Em.emb _ (D₁ x))‖ ^ 2 ≤ (q * Real.exp (-(r * L ^ (1 / 20 : ℝ)))) ^ 2 :=
    (hD₁.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans hD₁.tail
  nlinarith [sq_nonneg (q * Real.exp (-(r * L ^ (1 / 20 : ℝ))))]

/-! ### Step (1): No cuts (`ρs = []`) -/

/-- **Step (1) (`ρs = []`)**: replace each component `v w` by one atom of radius `C₃ * max M X₀`. -/
theorem uncut_step_nil (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    (Z : Cut) {C₃ : ℝ} (hC₃4 : 4 ≤ C₃)
    {b₁ Λ₁ : ℝ} {φ₁ : ℝ → ℝ} (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) :
    ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ (I : Idx) (B : Reg I) (X₀ : ℝ),
      InBalls X₀ B → Adm C₃ M [] X₀ →
      ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Y' ≤ P.Y / 2 →
        (∀ w, IsEmpty (I.ι w) → v w = 0) →
        IsState Em 1 M Y' q B v →
          ∃ (σ : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
            M ≤ σ ∧ σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) ∧
            (∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
            (∀ w z, z ∉ N w → G ⟨w, z⟩ = 0) ∧
            ‖G‖ ≤ q ∧
            IsSum N (atomF Em hφ₁ C₃ σ I G) F ∧
            ‖uncutVec 𝒞 Z C₃ [] I B v - F‖ ≤ 4 * Real.exp (-(M ^ (1 / 20 : ℝ))) * q := by
  classical
  obtain ⟨A_bes, R₀_bes, hA_bes, hR₀_bes, hbes⟩ := exists_atoms_le Em hIn hω hφ₁ (by linarith : (0 : ℝ) ≤ C₃)
  obtain ⟨Lr, hLr3, hroom⟩ := exists_room 1
  refine ⟨max Lr R₀_bes, hLr3.trans (le_max_left _ _), fun M hM I B X₀ hB hadm v Y' q _ hY' hv_emp hv => ?_⟩
  have br : Lr ≤ M := (le_max_left _ _).trans hM
  have b_bes : R₀_bes ≤ M := (le_max_right _ _).trans hM
  have hM3 : 3 ≤ M := hLr3.trans br
  set σ : ℝ := max M X₀
  have hMσ : M ≤ σ := le_max_left _ _
  have hXσ : X₀ ≤ σ := le_max_right _ _
  have hσ0 : 0 < σ := by linarith
  have hσ_exp : σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) := max_le (hroom M br).1 hadm
  choose ζ hζ using hB
  let z₀ : ∀ w : I.W, I.ι w → ℤ × ℤ := fun w i => (⌊(ζ w i).1 / σ⌋, ⌊(ζ w i).2 / σ⌋)
  have hz₀_dist : ∀ w i, dist (ζ w i) (gridPt σ (z₀ w i)) ≤ σ := fun w i => by
    have hfl : ∀ t : ℝ, |t - σ * (⌊t / σ⌋ : ℝ)| ≤ σ := fun t => by
      have h1 := Int.floor_le (t / σ)
      have h2 := (Int.lt_floor_add_one (t / σ)).le
      have h3 : (⌊t / σ⌋ : ℝ) * σ ≤ t := (le_div_iff₀ hσ0).1 h1
      have h4 : t ≤ ((⌊t / σ⌋ : ℝ) + 1) * σ := (div_le_iff₀ hσ0).1 h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    unfold gridPt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hfl (ζ w i).1) (hfl (ζ w i).2)
  have hB_sub : ∀ w, B w ⊆ cellB C₃ σ (z₀ w) := fun w ⟨i, pt⟩ hpt => by
    have h1 : dist pt (ζ w i) ≤ σ := (show dist pt (ζ w i) ≤ X₀ from hζ w hpt).trans hXσ
    exact (dist_triangle pt (ζ w i) _).trans ((add_le_add h1 (hz₀_dist w i)).trans (by nlinarith))
  let p_good : I.W → Prop := fun w => Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P
  let N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) := fun w => if p_good w then {z₀ w} else ∅
  have hNk : ∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P := fun w hne => by
    by_contra hng
    simp only [N, p_good, hng, ↓reduceIte, Finset.not_nonempty_empty] at hne
  let g_fn : ∀ x : (un I).W, S.KK ω (I.ι x.1) := fun x => if x.2 ∈ N x.1 then Em.emb (I.ι x.1) (v x.1) else 0
  have hg_sq : OG.SqLe (fun x => ‖g_fn x‖) ‖v‖ := by
    refine ⟨norm_nonneg v, fun s => ?_⟩
    let f_inj : I.W ↪ (un I).W := ⟨fun w => ⟨w, z₀ w⟩, fun w₁ w₂ h => (Sigma.mk.inj_iff.1 h).1⟩
    let W_s : Finset I.W := s.image Sigma.fst
    have hsub : ∀ x ∈ s, x ∉ W_s.map f_inj → ‖g_fn x‖ ^ 2 = 0 := fun ⟨w, z⟩ hxs hxnot => by
      have hz : z ∉ N w := fun hzN => hxnot (Finset.mem_map.2 ⟨w, Finset.mem_image_of_mem Sigma.fst hxs, by
        by_cases hpg : p_good w
        · simp only [N, hpg, ↓reduceIte, Finset.mem_singleton] at hzN
          subst hzN; rfl
        · simp only [N, hpg, ↓reduceIte, Finset.notMem_empty] at hzN⟩)
      simp only [g_fn, hz, ↓reduceIte, norm_zero, sq, mul_zero]
    calc ∑ x ∈ s, ‖g_fn x‖ ^ 2
        = ∑ x ∈ s with x ∈ W_s.map f_inj, ‖g_fn x‖ ^ 2 :=
            (Finset.sum_filter_of_ne fun x hx h0 => by_contra fun hn => h0 (hsub x hx hn)).symm
      _ ≤ ∑ x ∈ W_s.map f_inj, ‖g_fn x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2) fun _ _ _ => sq_nonneg _
      _ = ∑ w ∈ W_s, ‖g_fn (f_inj w)‖ ^ 2 := Finset.sum_map _ _ _
      _ ≤ ∑ w ∈ W_s, ‖v w‖ ^ 2 := Finset.sum_le_sum fun w _ => by
            change ‖if z₀ w ∈ N w then Em.emb (I.ι w) (v w) else 0‖ ^ 2 ≤ ‖v w‖ ^ 2
            split_ifs
            · rw [(Em.emb _).norm_map]
            · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      _ ≤ ‖v‖ ^ 2 := (OG.sqLe_norm v).2 W_s
  obtain ⟨G, hG⟩ := OG.exists_fam g_fn hg_sq
  have hGq : ‖G‖ ≤ q := (OG.norm_le_of_sqLe (hg_sq.mono (fun x => ⟨norm_nonneg _, by rw [hG x]⟩) le_rfl)).trans hv.norm
  obtain ⟨F, hF, -⟩ := exists_sum Em hφ₁ (by linarith : 0 ≤ A_bes) (fun ι _ => hbes ι σ (b_bes.trans hMσ)) N G
  refine ⟨σ, N, G, F, hMσ, hσ_exp, hNk, fun w z hz => by rw [hG]; simp [g_fn, hz], hGq, hF, ?_⟩
  rw [uncutVec_nil]
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨u, hu, hu'⟩ := hv.energy
  rw [one_mul] at hu'
  have hY9 : Y' ≤ 9 / 16 * P.Y := by linarith [P.m_pos.trans_le P.Y_large]
  have hpt : ∀ w : I.W, ‖(v - F) w‖ ^ 2 ≤ 8 * ‖(v - u) w‖ ^ 2 + 2 * ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w => by
    change ‖v w - F w‖ ^ 2 ≤ 8 * ‖v w - u w‖ ^ 2 + _
    by_cases hpg : p_good w
    · have hNw : N w = {z₀ w} := by simp [N, hpg]
      have hFw : F w = atom Em φ₁ C₃ σ (z₀ w) (Em.emb _ (v w)) := by
        rw [hF w, hNw, Finset.sum_singleton, atomF_apply, hG ⟨w, z₀ w⟩]
        simp [g_fn, hNw]
      rw [hFw]
      have h1 := atom_approx_one (Em := Em) hφ₁ hpg.1 (z₀ w) (hB_sub w) (hv.occupied w)
        (Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hY9) (hu w))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (2 * ‖v w - u w‖ - ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖)]
    · have hNw : N w = ∅ := by simp [N, hpg]
      have hFw : F w = 0 := by rw [hF w, hNw, Finset.sum_empty]
      rw [hFw, sub_zero]
      by_cases hemp : IsEmpty (I.ι w)
      · rw [hv_emp w hemp, norm_zero, zero_pow two_ne_zero]; positivity
      · have hne : Nonempty (I.ι w) := not_isEmpty_iff.1 hemp
        have hcard : maxF P < Fintype.card (I.ι w) := not_le.1 fun hle => hpg ⟨hne, hle⟩
        have hu_occ : T.Occupied (T.occ (u w)) := occ_idem (u w)
        have hu_en : EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') (T.occ (u w)) :=
          energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ (hu w)
        have hlt : Y' < Fintype.card (I.ι w) * T.m := by
          have c1 : (maxF P : ℝ) + 1 ≤ Fintype.card (I.ι w) := by exact_mod_cast Nat.succ_le_of_lt hcard
          have c2 : P.Y ≤ maxF P * T.m := by rw [← hm, ← div_le_iff₀ P.m_pos]; exact Nat.le_ceil _
          have c3 : 0 < P.Y := P.m_pos.trans_le P.Y_large
          have c4 : 0 < T.m := T.m_pos
          nlinarith
        have h0 : T.occ (u w) = 0 := Steps.eq_zero_of_energies hu_occ hu_en hlt
        have hv_occ : (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (v w) = v w := hv.occupied w
        have hv_eq : (v w : T.HH (I.ι w)) = (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) ((v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w))) := by
          rw [map_sub, hv_occ, h0, sub_zero]
        have hle : ‖(v w : T.HH (I.ι w))‖ ^ 2 ≤ ‖(v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w))‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((le_of_eq (congrArg norm hv_eq)).trans (norm_occ_le ((v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w))))) 2
        nlinarith [sq_nonneg ‖v w - u w‖, sq_nonneg ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖]
  refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
  have hs1 := Finset.sum_le_sum fun w (_ : w ∈ s) => hpt w
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs1
  have ha : ∑ w ∈ s, ‖(v - u) w‖ ^ 2 ≤ (q * Real.exp (-(M ^ (1 / 20 : ℝ)))) ^ 2 :=
    ((OG.sqLe_norm (v - u)).2 s).trans (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
  have hb : ∑ w ∈ s, ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 ≤ (q * Real.exp (-(M ^ (1 / 20 : ℝ)))) ^ 2 := by
    have htail := hv.tail
    rw [one_mul] at htail
    exact (hv.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans htail
  nlinarith [sq_nonneg (q * Real.exp (-(M ^ (1 / 20 : ℝ))))]

/-! ### Step (2): Singleton list (`ρs = [ρ]`) -/

/-- Finite box of candidate `ρ`-lattice tuples around `ζ w`. -/
noncomputable def candBox {I : Idx} (P : CalcParam) (C₃ ρ X₁ : ℝ) (ζ : ∀ w : I.W, I.ι w → Plane) (B₁_un : Reg (un I)) (w : I.W) :
    Finset (I.ι w → ℤ × ℤ) := by
  classical
  exact if Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P then
    let m : ℕ := ⌈(X₁ + 2 * C₃ * ρ) / ρ⌉₊
    (Fintype.piFinset fun i : I.ι w => nearZ m ((ζ w i).1 / ρ) ×ˢ nearZ m ((ζ w i).2 / ρ)).filter
      fun p => ∀ i : I.ι w, ∃ pt : Plane, (i, pt) ∈ B₁_un ⟨w, p⟩
  else ∅

theorem mem_candBox_iff {I : Idx} (P : CalcParam) {C r₀ C₃ ρ X X₁ : ℝ} (hρ0 : 0 < ρ) (hC : 0 ≤ C) (_hr0 : 0 < r₀) (hr1 : r₀ ≤ 1)
    (hC₃ : C + 3 ≤ C₃) (hXX₁ : X ≤ X₁) {B : Reg I} {ζ : ∀ w : I.W, I.ι w → Plane}
    (hζ : ∀ w, B w ⊆ {x | dist x.2 (ζ w x.1) ≤ X}) (w : I.W) (p : I.ι w → ℤ × ℤ) :
    p ∈ candBox P C₃ ρ X₁ ζ (adjRegUn B (4 / 3 * (r₀ * ρ)) (C + 2 + r₀) ρ) w ↔
      (Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
      ∀ i : I.ι w, ∃ pt : Plane, (i, pt) ∈ adjRegUn B (4 / 3 * (r₀ * ρ)) (C + 2 + r₀) ρ ⟨w, p⟩ := by
  classical
  unfold candBox
  by_cases hpg : Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P
  · simp only [hpg, ↓reduceIte, Finset.mem_filter, true_and]
    refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.2 fun i => ?_, h⟩⟩
    obtain ⟨pt, hpt1, y, hyB, hpty⟩ := h i
    have hd1 : dist pt (gridPt ρ (p i)) ≤ (C + 2 + r₀) * ρ := hpt1
    have hd2 : dist y (ζ w i) ≤ X₁ := (show dist y (ζ w i) ≤ X from hζ w hyB).trans hXX₁
    have hd : dist (gridPt ρ (p i)) (ζ w i) ≤ X₁ + 2 * C₃ * ρ := by
      have t1 := dist_triangle (gridPt ρ (p i)) pt y
      have t2 := dist_triangle (gridPt ρ (p i)) y (ζ w i)
      rw [dist_comm pt (gridPt ρ (p i))] at hd1
      nlinarith
    set m : ℕ := ⌈(X₁ + 2 * C₃ * ρ) / ρ⌉₊
    unfold gridPt at hd
    rw [Prod.dist_eq] at hd
    have c1 : |(ζ w i).1 / ρ - (p i).1| ≤ m := by
      have e1 : (ζ w i).1 / ρ - (p i).1 = ((ζ w i).1 - ρ * (p i).1) / ρ := by field_simp
      rw [e1, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
      have d1 : |(ζ w i).1 - ρ * (p i).1| ≤ X₁ + 2 * C₃ * ρ := by rw [← Real.dist_eq, dist_comm]; exact (le_max_left _ _).trans hd
      exact d1.trans ((div_le_iff₀ hρ0).1 (Nat.le_ceil _))
    have c2 : |(ζ w i).2 / ρ - (p i).2| ≤ m := by
      have e2 : (ζ w i).2 / ρ - (p i).2 = ((ζ w i).2 - ρ * (p i).2) / ρ := by field_simp
      rw [e2, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
      have d2 : |(ζ w i).2 - ρ * (p i).2| ≤ X₁ + 2 * C₃ * ρ := by rw [← Real.dist_eq, dist_comm]; exact (le_max_right _ _).trans hd
      exact d2.trans ((div_le_iff₀ hρ0).1 (Nat.le_ceil _))
    exact Finset.mem_product.2 ⟨mem_nearZ c1, mem_nearZ c2⟩
  · simp only [hpg, ↓reduceIte, Finset.notMem_empty, false_and]

set_option maxHeartbeats 800000 in
/-- **Step (2) (`ρs = [ρ]`)**: last cut at scale `ρ`, localized into `ρ`-atoms via `scale_loc_margin`, `Calculus.localize` and `exists_glue_exp_wide`. -/
theorem uncut_step_singleton (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃)
    {b₁ Λ₁ : ℝ} {φ₁ : ℝ → ℝ} (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) (hb₁ : b₁ ≤ 5 / 8 * P.Y) :
    ∃ (C_sng D_sng M₀ : ℝ), 0 ≤ C_sng ∧ 0 ≤ D_sng ∧ 3 ≤ M₀ ∧ ∀ M ≥ M₀,
      ∀ (ρ : ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ),
        InBalls X₀ B → Adm C₃ M [ρ] X₀ →
        ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (logS [ρ]) * Y' ≤ P.Y / 2 →
          (∀ w, IsEmpty (I.ι w) → v w = 0) →
          IsState Em 1 (topS M [ρ]) Y' q B v →
            ∃ (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
              (∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
              (∀ w, ∀ z ∈ N w, cellB C₃ ρ z ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w)) ∧
              (∀ w z, z ∉ N w → G ⟨w, z⟩ = 0) ∧
              ‖G‖ ≤ Real.exp (D_sng * errS (P.δ / 4) [ρ]) * q ∧
              IsSum N (atomF Em hφ₁ C₃ ρ I G) F ∧
              ‖uncutVec 𝒞 Z C₃ [ρ] I B v - F‖ ≤ C_sng * ρ ^ (-(P.δ / 20)) * q := by
  classical
  have hr0 := 𝒞.r₀_pos
  have h3r0 : 3 * 𝒞.r₀ ≤ 1 := by linarith only [𝒞.r₀_small, P.ε₀_small, hZ.sep, hZ.c_le]
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith only [hr0, h3r0]
  have hC0 : 0 ≤ C := by linarith only [hZ.C_ge]
  have hC₃1 : 1 ≤ C₃ := by linarith only [hZ.C_ge, hC₃]
  have hb₁34 : b₁ ≤ 3 / 4 * P.Y := hb₁.trans (by linarith [P.m_pos.trans_le P.Y_large])
  obtain ⟨L_cons, hL_cons3, hcons⟩ := uncut_cons_eq 𝒞 hZ C₃
  obtain ⟨L_sc, _, hsplit_cl⟩ := split_cutLike 𝒞 hZ
  obtain ⟨D_m, r_m, L_m, hD_m, hr_m, _, hmargin⟩ := scale_loc_margin 𝒞 hZ hC₃
  obtain ⟨D_cb, L_cb, hD_cb, _, hcb⟩ := exists_cutBack 𝒞 hZ hC₃
  obtain ⟨D_bu, L_bu, hD_bu, _, hbu⟩ := back_un_eq 𝒞 hω hm hZ hC₃ hr_m
  obtain ⟨K_one, hK_one⟩ := exists_one_consts hZ
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K_one r_m hr_m 1
  obtain ⟨r_loc, hr_loc, hloc_all⟩ := 𝒞.localize K_one r_m hr_m
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc_all 1
  obtain ⟨C_nrm, L_nrm, hnrm⟩ := 𝒞.norm_le K_one
  obtain ⟨L_td, htdiag⟩ := Tame.diag P 𝒞.r₀ hr0.le
  obtain ⟨L_to, _, htone⟩ := tame_oneS_adj (Z := Z) 𝒞 C₃
  obtain ⟨L_op, hloc_op⟩ := op_local 𝒞 K_one
  obtain ⟨Cg, L_gl, hCg, _, hglue⟩ := exists_glue_exp_wide 𝒞 hIn hω hm hZ hC₃ hr_m hφ₁ hb₁34 C₃ hC₃1 (maxF P)
  obtain ⟨A_bes, R₀_bes, hA_bes, _, hbes⟩ := exists_atoms_le Em hIn hω hφ₁ (by linarith only [hC₃1] : (0 : ℝ) ≤ C₃)
  obtain ⟨L_box, _, hbox_exp⟩ := card_box_le_exp (maxF P) (2 * C₃)
  obtain ⟨L_rm, _, hroom⟩ := exists_room 1
  obtain ⟨L_asy1, h_asy1⟩ := eventually_atTop.1 (Spc.asy_neg 0 1 hr_m (show (0 : ℝ) < 1 / 20 by norm_num))
  obtain ⟨L_asy2, h_asy2⟩ := eventually_atTop.1 (Spc.asy_neg 0 1 hr_loc (show (0 : ℝ) < 1 / 20 by norm_num))
  let D_sng : ℝ := D_m + |C_nrm| + |C_reg| + |C_loc| + 1
  have hD_small_ev : ∀ᶠ ρ : ℝ in atTop, D_sng * ρ ^ (-(P.δ / 4)) ≤ 1 / 2 := by
    have h1 : Tendsto (fun ρ : ℝ => D_sng * ρ ^ (-(P.δ / 4))) atTop (nhds (D_sng * 0)) :=
      (tendsto_rpow_neg_atTop (by have := P.δ_pos; positivity)).const_mul D_sng
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨L_Dsm, hL_Dsm⟩ := eventually_atTop.1 hD_small_ev
  let C_eta : ℝ := |C_reg| + |C_loc| + 4 * |C_loc|
  let C_sng : ℝ := (1 + D_cb) * D_m + 2 * D_bu + 4 * (|K_one 0| + |C_nrm| + 1) + 2 * Cg * (C_eta + 1) + 1
  let L_group1 := max (max L_cons L_sc) (max L_m (max L_cb L_bu))
  let L_group2 := max (max L_reg L_loc) (max L_nrm (max L_td (max L_to L_op)))
  let L_group3 := max (max L_gl R₀_bes) (max L_box (max L_rm |C₃|))
  let L_group4 := max (max L_asy1 L_asy2) (max L_Dsm (Real.exp 8))
  let M₀ : ℝ := max (max L_group1 L_group2) (max L_group3 L_group4)
  have hM₀3 : 3 ≤ M₀ :=
    hL_cons3.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨C_sng, D_sng, M₀, by positivity, by positivity, hM₀3,
    fun M hM ρ I B X₀ hB hadm v Y' q hY'0 hY' hv_emp hv => ?_⟩
  obtain ⟨hMρ, hrest_sq, hX₀e, hadm_nil⟩ := hadm
  have hM3 : 3 ≤ M := hM₀3.trans hM
  have hM1 : 1 ≤ M := by linarith only [hM3]
  have hρM : M ≤ ρ := (le_self_pow₀ hM1 (by norm_num)).trans hMρ
  have hM0_ρ : M₀ ≤ ρ := hM.trans hρM
  have g1 : L_group1 ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM0_ρ
  have g2 : L_group2 ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM0_ρ
  have g3 : L_group3 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM0_ρ
  have g4 : L_group4 ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM0_ρ
  have hρ1 : 1 ≤ ρ := hM1.trans hρM
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hPY_pos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hδ_pos := P.δ_pos
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
      linarith only [h11]
    nlinarith only [h8, h9, hδ_pos]
  have hlog_eq : logS [ρ] = 1 / Real.log ρ := by simp [logS]
  have herr_eq : errS (P.δ / 4) [ρ] = ρ ^ (-(P.δ / 4)) := by simp [errS]
  change IsState Em 1 ρ Y' q B v at hv
  -- 1. `uncut_cons_eq` + `scale_loc_margin`
  have h_eq1 : uncutVec 𝒞 Z C₃ [ρ] I B v =
      𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj
        (compP T I.split (fun x => x ∈ Set.range unW) (𝒞.op ρ B (Z.splitSym ρ I) v)) := by
    have b_cons : L_cons ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
    rw [hcons M b_cons ρ [] I B X₀ hB ⟨hMρ, hrest_sq, hX₀e, hadm_nil⟩ v, uncutVec_nil]
  set Y₁ : ℝ := Real.exp (1 / Real.log ρ) * Y'
  have hY₁_le : Y₁ ≤ P.Y / 2 := by simp only [Y₁, ← hlog_eq]; exact hY'
  have hY₁0 : 0 ≤ Y₁ := mul_nonneg (Real.exp_pos _).le hY'0
  obtain ⟨u₀, hu₀_st, hu₀_err⟩ := hmargin ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g1)
    I B X₀ hB hX₀e v Y' q hY'0 (hY₁_le.trans (by linarith only [hPY_pos])) hv
  set q₁ : ℝ := (1 + D_m * ρ ^ (-(P.δ / 4))) * q
  set q_glue : ℝ := Real.exp (D_sng * errS (P.δ / 4) [ρ]) * q
  have hq₁_le_qglue : q₁ ≤ q_glue := by
    simp only [q_glue, herr_eq]
    refine mul_le_mul_of_nonneg_right ?_ hq0
    have h1 : 1 + D_m * ρ ^ (-(P.δ / 4)) ≤ 1 + D_sng * ρ ^ (-(P.δ / 4)) := by
      have : D_m ≤ D_sng := by simp only [D_sng]; linarith [abs_nonneg C_nrm, abs_nonneg C_reg, abs_nonneg C_loc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hρ0.le _))
    exact h1.trans (by linarith [Real.add_one_le_exp (D_sng * ρ ^ (-(P.δ / 4)))])
  have hqglue_le_2q : q_glue ≤ 2 * q := by
    simp only [q_glue, herr_eq]
    exact mul_le_mul_of_nonneg_right (exp_half_le (hL_Dsm ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g4))) hq0
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hqglue0 : 0 ≤ q_glue := by positivity
  set u₁ : T.Fam I.split := compP T I.split (fun x => Nonempty (I.split.ι x)) u₀
  have hSv_ne : compP T I.split (fun x => Nonempty (I.split.ι x)) (𝒞.op ρ B (Z.splitSym ρ I) v) = 𝒞.op ρ B (Z.splitSym ρ I) v := by
    have hcl := hsplit_cl ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g1) I B X₀ hB hX₀e
    refine lp.ext (funext fun x => ?_)
    by_cases hx : Nonempty (I.split.ι x)
    · exact compP_pos hx _
    · rw [compP_neg hx]
      have hemp : IsEmpty (I.split.ι x) := not_nonempty_iff.1 hx
      by_cases hx1 : IsEmpty (I.ι x.1)
      · exact (hcl.zero v x (hv_emp x.1 hx1)).symm
      · by_contra hne0
        obtain ⟨i⟩ := not_isEmpty_iff.1 hx1
        obtain ⟨f, -⟩ := hcl.surj v x (Ne.symm hne0) i
        exact hemp.false f
  have hu₁_err : ‖𝒞.op ρ B (Z.splitSym ρ I) v - u₁‖ ≤ D_m * ρ ^ (-(P.δ / 4)) * q := by
    rw [← hSv_ne, ← map_sub]; exact (norm_compP_le _).trans hu₀_err
  set B₁ : Reg I.split := adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ
  have hu₁_st : IsState Em r_m ρ Y₁ q₁ B₁ u₁ := IsState.compP hu₀_st _
  -- 2. `back_un_eq`
  set y : T.Fam I.split := compP T I.split (fun j => j ∈ Set.range unW) u₁
  have hy_st : IsState Em r_m ρ Y₁ q₁ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) y :=
    IsState.widen (IsState.compP hu₁_st _) (fun x _ ⟨h1, h2⟩ =>
      ⟨le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, hr1, hC₃, hρ0]),
        OG.nbhd_mono (by linarith [mul_pos hr0 hρ0]) subset_rfl h2⟩) (norm_compP_le _ |>.trans hu₁_st.norm) le_rfl
  have hcb_ρ := hcb ρ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1) I B X₀ hB hX₀e
  have hx_le1 : ρ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith only [hδ_pos])
  have hSadj_norm : ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj‖ ≤ 1 + D_cb :=
    hcb_ρ.norm.trans (by nlinarith only [hD_cb, hx_le1])
  have herr_step1 : ‖uncutVec 𝒞 Z C₃ [ρ] I B v - 𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y‖ ≤
      (1 + D_cb) * D_m * ρ ^ (-(P.δ / 4)) * q := by
    rw [h_eq1, ← map_sub, ← map_sub]
    calc ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj (compP T I.split _ (𝒞.op ρ B (Z.splitSym ρ I) v - u₁))‖
        ≤ (1 + D_cb) * ‖compP T I.split (fun x => x ∈ Set.range unW) (𝒞.op ρ B (Z.splitSym ρ I) v - u₁)‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ hSadj_norm _
      _ ≤ (1 + D_cb) * (D_m * ρ ^ (-(P.δ / 4)) * q) :=
          mul_le_mul_of_nonneg_left ((norm_compP_le _).trans hu₁_err) (by positivity)
      _ = _ := by ring
  set U₀ : T.Fam (un I) := Tight.unProj T I y
  have herr_step2 : ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y -
      𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U₀‖ ≤ D_bu * q₁ * ρ ^ (-(1 / 2 : ℝ)) :=
    hbu ρ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1)
      I B X₀ hB hX₀e y Y₁ q₁ hY₁0 (hY₁_le.trans (by linarith only [hPY_pos]))
      (fun j hj => compP_neg hj u₁) hy_st
  -- 3. Restrict `U₀` to finite box `N_ρ`
  set B₁_un : Reg (un I) := adjRegUn B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ
  have hU₀_st : IsState Em r_m ρ Y₁ q₁ B₁_un U₀ := IsState.unProj hω (IsState.compP hu₁_st _)
  obtain ⟨e_rm1, e_rm2, -⟩ := hroom ρ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g3)
  have hC₃e : C₃ * ρ ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by
    have bC₃ : |C₃| ≤ ρ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g3
    have e3 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    exact mul_le_mul (((le_abs_self _).trans bC₃).trans e_rm1) e_rm1 hρ0.le (Real.exp_pos _).le
  have hB_cell : IsCell ρ B := hB.isCell (hX₀e.trans (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)]))
  set X₁ : ℝ := max X₀ 0
  choose ζ hζ using hB
  obtain ⟨N_ρ, hNρ_def⟩ : ∃ N_ρ : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ),
      N_ρ = candBox P C₃ ρ X₁ ζ B₁_un := ⟨_, rfl⟩
  have hNρ_iff : ∀ w p, p ∈ N_ρ w ↔ (Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
      ∀ i : I.ι w, ∃ pt : Plane, (i, pt) ∈ B₁_un ⟨w, p⟩ := fun w p => by
    rw [hNρ_def]; exact mem_candBox_iff P hρ0 hC0 hr0 hr1 hC₃ (le_max_left _ _) hζ w p
  have hNρ_k : ∀ w, (N_ρ w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P := fun w ⟨p, hp⟩ =>
    ((hNρ_iff w p).1 hp).1
  have hNρ_dist : ∀ w, ∀ p ∈ N_ρ w, ∀ i, ∃ y_pt, (i, y_pt) ∈ B w ∧ dist (gridPt ρ (p i)) y_pt ≤ (C₃ + 1) * ρ := fun w p hp i => by
    obtain ⟨pt, hpt1, y_pt, hyB, hpty⟩ := ((hNρ_iff w p).1 hp).2 i
    refine ⟨y_pt, hyB, (dist_triangle _ pt _).trans ?_⟩
    rw [dist_comm (gridPt ρ (p i)) pt]
    have d1 : dist pt (gridPt ρ (p i)) ≤ (C + 2 + 𝒞.r₀) * ρ := hpt1
    nlinarith only [d1, hpty, hr0, h3r0, hC₃, hρ0]
  have hNρ_nbhd : ∀ w, ∀ p ∈ N_ρ w, cellB C₃ ρ p ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w) := fun w p hp ⟨i, pt⟩ hpt => by
    obtain ⟨y_pt, hyB, hdy⟩ := hNρ_dist w p hp i
    exact ⟨y_pt, hyB, (dist_triangle pt (gridPt ρ (p i)) y_pt).trans ((add_le_add (show dist pt (gridPt ρ (p i)) ≤ C₃ * ρ from hpt) hdy).trans_eq (by ring))⟩
  have hNρ_card : ∀ w, ((N_ρ w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := fun w => by
    by_cases hne : (N_ρ w).Nonempty
    · have hk := (hNρ_k w hne).2
      have h1 := card_cells_inBalls hk hρ0 (by positivity : 0 ≤ X₁ + 2 * C₃ * ρ) (ζ w) (N_ρ w) fun p hp i => by
        obtain ⟨y_pt, hyB, hdy⟩ := hNρ_dist w p hp i
        have hyζ : dist y_pt (ζ w i) ≤ X₁ := (show dist y_pt (ζ w i) ≤ X₀ from hζ w hyB).trans (le_max_left _ _)
        exact (dist_triangle _ y_pt _).trans ((add_le_add hdy hyζ).trans (by nlinarith only [hC₃1, hρ0]))
      refine (Nat.cast_le.2 h1).trans (hbox_exp ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g3) _ ?_)
      have hm_le : (⌈(X₁ + 2 * C₃ * ρ) / ρ⌉₊ : ℝ) ≤ (X₁ + 2 * C₃ * ρ) / ρ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv : (X₁ + 2 * C₃ * ρ) / ρ = X₁ / ρ + 2 * C₃ := by field_simp
      have hXdiv : X₁ / ρ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) :=
        (div_le_self (le_max_right _ _) hρ1).trans (max_le hX₀e (Real.exp_pos _).le)
      linarith only [hm_le, hdiv, hXdiv]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
  set U : T.Fam (un I) := compP T (un I) (fun x => x.2 ∈ N_ρ x.1) U₀
  have hU_sub : ‖U₀ - U‖ ≤ 2 * q₁ * ρ ^ (-(1 : ℝ)) := by
    have hU₀_emp : ∀ x : (un I).W, IsEmpty (I.ι x.1) → U₀ x = 0 := fun x hemp => by
      have hemp' : IsEmpty (I.split.ι (unW x)) := (unE x).symm.isEmpty
      have hy0 : y (unW x) = 0 := by
        change compP T I.split _ (compP T I.split (fun z => Nonempty (I.split.ι z)) u₀) (unW x) = 0
        rw [compP_pos ⟨x, rfl⟩, compP_neg (not_nonempty_iff.2 hemp')]
      rw [unProj_apply, hy0, map_zero]
    have h1 := state_sub_compP_le' hω hm hU₀_st (hY₁_le.trans_lt (by linarith only [hPY_pos])) (fun x => x.2 ∈ N_ρ x.1) fun ⟨w, p⟩ hnp => by
      by_cases hemp : IsEmpty (I.ι w)
      · exact Or.inl (hU₀_emp ⟨w, p⟩ hemp)
      · by_cases hk : Fintype.card (I.ι w) ≤ maxF P
        · refine Or.inr (Or.inr ?_)
          by_contra! hall
          exact hnp ((hNρ_iff w p).2 ⟨⟨not_isEmpty_iff.1 hemp, hk⟩, hall⟩)
        · exact Or.inr (Or.inl (not_le.1 hk))
    have hasy := h_asy1 ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g4)
    rw [Real.rpow_zero, one_mul] at hasy
    exact h1.trans (mul_le_mul_of_nonneg_left hasy (by positivity))
  set R_un : Reg (un I) := adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  have hRun_cell : IsCell ρ R_un := isCell_adjRegUn B _ C₃ ρ hC₃e
  have hB1un_cell : IsCell ρ B₁_un := hRun_cell.mono fun x _ ⟨h1, h2⟩ =>
    ⟨le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, hr1, hC₃, hρ0]),
      OG.nbhd_mono (by linarith [mul_pos hr0 hρ0]) subset_rfl h2⟩
  obtain ⟨-, -, -, hone_adj, -, hfd_sym, -⟩ := hK_one ρ ρ I hρ1 le_rfl
  have hto_Run := htone ρ (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans g2) B hB_cell
  have hone_norm : ‖𝒞.op ρ R_un (oneS Z ρ I).adj‖ ≤ |K_one 0| + |C_nrm| + 1 := by
    have hn := hnrm ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g2) (un I) I (oneS Z ρ I).adj 1 (|K_one 0| * 1) R_un hone_adj hRun_cell hto_Run hone_adj.supLE
    have hc : C_nrm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nrm| := by
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hρ0.le _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) hx_le1)
    linarith only [hn, hc]
  have herr_step3 : ‖𝒞.op ρ R_un (oneS Z ρ I).adj U₀ - 𝒞.op ρ R_un (oneS Z ρ I).adj U‖ ≤
      2 * (|K_one 0| + |C_nrm| + 1) * q₁ * ρ ^ (-(1 : ℝ)) := by
    rw [← map_sub]
    calc ‖𝒞.op ρ R_un (oneS Z ρ I).adj (U₀ - U)‖ ≤ (|K_one 0| + |C_nrm| + 1) * ‖U₀ - U‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ hone_norm _
      _ ≤ (|K_one 0| + |C_nrm| + 1) * (2 * q₁ * ρ ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hU_sub (by positivity)
      _ = _ := by ring
  -- 4. Localize `D_vec := 𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U`
  have hU_st_B1 : IsState Em r_m ρ Y₁ q₁ B₁_un U := IsState.compP hU₀_st _
  have hU_st_Run : IsState Em r_m ρ Y₁ q₁ R_un U :=
    IsState.widen hU_st_B1 (fun x _ ⟨h1, h2⟩ =>
      ⟨le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, hr1, hC₃, hρ0]),
        OG.nbhd_mono (by linarith [mul_pos hr0 hρ0]) subset_rfl h2⟩) hU_st_B1.norm le_rfl
  have htd_Run := htdiag ρ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2) (un I) R_un (fd Z ρ I) hRun_cell
  have htd_B1 := htdiag ρ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2) (un I) B₁_un (fd Z ρ I) hB1un_cell
  set D_vec : T.Fam (un I) := 𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U
  have hDvec_norm : ‖D_vec‖ ≤ (1 + |C_nrm| * ρ ^ (-(P.δ / 4))) * q₁ := by
    have hn := hnrm ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g2) (un I) (un I) (Sym.diag (fd Z ρ I)) 1 1 R_un hfd_sym hRun_cell htd_Run (supLE_diag_fd P Z hρ0 I)
    have hn' : ‖𝒞.op ρ R_un (Sym.diag (fd Z ρ I))‖ ≤ 1 + |C_nrm| * ρ ^ (-(P.δ / 4)) :=
      hn.trans (add_le_add le_rfl (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hρ0.le _)))
    exact (ContinuousLinearMap.le_of_opNorm_le _ hn' U).trans (mul_le_mul_of_nonneg_left hU_st_B1.norm (by positivity))
  have hreg_D := hreg ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g2) (un I) (un I) (Sym.diag (fd Z ρ I)) 1
    R_un B₁_un U Y₁ q₁ hfd_sym hRun_cell hB1un_cell htd_Run htd_B1 (hY₁_le.trans (by linarith only [hPY_pos])) hU_st_Run hU_st_B1
  have hnbhd_B1_cell : IsCell ρ (Reg.nbhd (𝒞.r₀ * ρ) B₁_un) := fun x =>
    ⟨fun i => gridPt ρ (x.2 i), fun ⟨i, pt⟩ ⟨y_pt, hy, hdy⟩ => by
      have d1 : dist y_pt (gridPt ρ (x.2 i)) ≤ (C + 2 + 𝒞.r₀) * ρ := hy.1
      exact (dist_triangle pt y_pt _).trans ((add_le_add hdy d1).trans (le_trans (by nlinarith only [hr0, h3r0, hC₃, hρ0] : 𝒞.r₀ * ρ + (C + 2 + 𝒞.r₀) * ρ ≤ C₃ * ρ) hC₃e))⟩
  obtain ⟨D₀, hD₀_st, hD₀_err⟩ := hloc ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g2) (un I) (un I) (Sym.diag (fd Z ρ I)) 1
    B₁_un (Reg.nbhd (𝒞.r₀ * ρ) B₁_un) U Y₁ q₁ hfd_sym hB1un_cell hnbhd_B1_cell (hY₁_le.trans (by linarith only [hPY_pos])) hU_st_B1
    (fun w z _ o t l _ h0 hin => by
      obtain ⟨heq, -⟩ := IsingCompleteness.diag_ne h0
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq h1
      exact hin)
  have hp1_le_x : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 4)) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have hD_diff : ‖D_vec - D₀‖ ≤ (|C_reg| + |C_loc|) * q₁ * ρ ^ (-(1 : ℝ)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (𝒞.op ρ B₁_un (Sym.diag (fd Z ρ I)) U) _).trans ((add_le_add hreg_D hD₀_err).trans ?_)
    rw [Nat.cast_one]
    have a1 : C_reg * 1 * q₁ * ρ ^ (-(1 : ℝ)) ≤ |C_reg| * q₁ * ρ ^ (-(1 : ℝ)) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq₁0) (Real.rpow_nonneg hρ0.le _)
    have a2 : C_loc * 1 * q₁ * ρ ^ (-(1 : ℝ)) ≤ |C_loc| * q₁ * ρ ^ (-(1 : ℝ)) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq₁0) (Real.rpow_nonneg hρ0.le _)
    exact (add_le_add a1 a2).trans_eq (by ring)
  have hD₀_norm : ‖D₀‖ ≤ q_glue := by
    have h1 : ‖D₀‖ ≤ ‖D_vec‖ + ‖D_vec - D₀‖ := by
      have := norm_sub_le D_vec (D_vec - D₀)
      rwa [sub_sub_cancel] at this
    have h2 : (|C_reg| + |C_loc|) * q₁ * ρ ^ (-(1 : ℝ)) ≤ (|C_reg| + |C_loc|) * ρ ^ (-(P.δ / 4)) * q₁ := by
      calc (|C_reg| + |C_loc|) * q₁ * ρ ^ (-(1 : ℝ)) = (|C_reg| + |C_loc|) * ρ ^ (-(1 : ℝ)) * q₁ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le_x (by positivity)) hq₁0
    have h3 : ‖D₀‖ ≤ (1 + (|C_nrm| + |C_reg| + |C_loc|) * ρ ^ (-(P.δ / 4))) * q₁ :=
      h1.trans ((add_le_add hDvec_norm (hD_diff.trans h2)).trans_eq (by ring))
    refine h3.trans ?_
    simp only [q_glue, herr_eq]
    have e_exp : Real.exp (D_sng * ρ ^ (-(P.δ / 4))) * q =
        Real.exp ((|C_nrm| + |C_reg| + |C_loc| + 1) * ρ ^ (-(P.δ / 4))) * (Real.exp (D_m * ρ ^ (-(P.δ / 4))) * q) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; simp only [D_sng]; ring
    rw [e_exp]
    refine mul_le_mul ?_ ?_ hq₁0 (Real.exp_pos _).le
    · have : (|C_nrm| + |C_reg| + |C_loc|) * ρ ^ (-(P.δ / 4)) ≤ (|C_nrm| + |C_reg| + |C_loc| + 1) * ρ ^ (-(P.δ / 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ0.le _)
      linarith [Real.add_one_le_exp ((|C_nrm| + |C_reg| + |C_loc| + 1) * ρ ^ (-(P.δ / 4)))]
    · exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (D_m * ρ ^ (-(P.δ / 4)))]) hq0
  -- project `D₀` to `N_ρ`
  set D₁ : T.Fam (un I) := compP T (un I) (fun x => x.2 ∈ N_ρ x.1) D₀
  have hDvec_supp : compP T (un I) (fun x => x.2 ∈ N_ρ x.1) D_vec = D_vec := lp.ext (funext fun x => by
    by_cases hx : x.2 ∈ N_ρ x.1
    · exact compP_pos hx _
    · rw [compP_neg hx]
      have h0 := hloc_op ρ (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans g2)
        R_un (Sym.diag (fd Z ρ I)) 1 hfd_sym hRun_cell htd_Run x U 0 fun y => by
        by_cases hy : y = x
        · subst hy; left; exact compP_neg hx U₀
        · right; intro n o t l; unfold Sym.diag; exact dite_eq_right hy
      exact (h0.trans (by rw [map_zero]; rfl)).symm)
  have hD₁_diff : ‖D_vec - D₁‖ ≤ (|C_reg| + |C_loc|) * q₁ * ρ ^ (-(1 : ℝ)) := by
    rw [← hDvec_supp, ← map_sub]
    exact (norm_compP_le _).trans hD_diff
  -- 5. Atom approximation of `D₁` and `exists_glue_exp_wide`
  obtain ⟨G, hG_def⟩ : ∃ G : KFam S ω (un I),
      G = lp.mapCLM 2 (fun x : (un I).W => (Em.emb (I.ι x.1)).toContinuousLinearMap)
        zero_le_one (fun x => (Em.emb (I.ι x.1)).norm_toContinuousLinearMap_le) D₁ := ⟨_, rfl⟩
  have hG_apply : ∀ x : (un I).W, G x = Em.emb (I.ι x.1) (D₁ x) := fun x => by rw [hG_def]; rfl
  have hG_norm : ‖G‖ ≤ q_glue := by
    rw [hG_def]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (lp.norm_mapCLM_le _ _ _ _) D₁).trans
      (by rw [one_mul]; exact (norm_compP_le _).trans hD₀_norm)
  have hY_D₁ : (1 + 1 / Real.log ρ) * Y₁ ≤ 9 / 16 * P.Y := by
    have hexp8 : Real.exp 8 ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans g4
    have hlog8 : 8 ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).2 hexp8
    have h1 : 1 + 1 / Real.log ρ ≤ 9 / 8 := by
      have : 1 / Real.log ρ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hlog8
      linarith only [this]
    calc (1 + 1 / Real.log ρ) * Y₁ ≤ (9 / 8) * (P.Y / 2) := mul_le_mul h1 hY₁_le hY₁0 (by norm_num)
      _ = 9 / 16 * P.Y := by ring
  have hD₁_sub_cell : ∀ w, ∀ p ∈ N_ρ w, Reg.nbhd (𝒞.r₀ * ρ) (Reg.nbhd (𝒞.r₀ * ρ) B₁_un) ⟨w, p⟩ ⊆ cellB C₃ ρ p :=
    fun w p _ ⟨i, pt⟩ ⟨y₁, ⟨y₂, hy₂, hd12⟩, hd01⟩ => by
      have d2 : dist y₂ (gridPt ρ (p i)) ≤ (C + 2 + 𝒞.r₀) * ρ := hy₂.1
      exact (dist_triangle4 pt y₁ y₂ _).trans ((add_le_add (add_le_add hd01 hd12) d2).trans
        (by nlinarith only [hr0, h3r0, hC₃, hρ0]))
  have hD₁_atom : ‖D₁ - atomF Em hφ₁ C₃ ρ I G‖ ≤ 4 * |C_loc| * q₁ * ρ ^ (-(1 : ℝ)) := by
    have h1 := state_sub_atomF_le hφ₁ (IsState.compP hD₀_st _) hY_D₁ N_ρ
      (fun w a ha => compP_neg ha D₀) (fun w hne => (hNρ_k w hne).1) hD₁_sub_cell hG_apply
    have hCloc_q0 : 0 ≤ C_loc * 1 * q₁ := (norm_nonneg D₀).trans hD₀_st.norm
    have hasy := h_asy2 ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g4)
    rw [Real.rpow_zero, one_mul] at hasy
    refine h1.trans ?_
    calc 4 * (C_loc * 1 * q₁) * Real.exp (-(r_loc * ρ ^ (1 / 20 : ℝ)))
        ≤ 4 * (C_loc * 1 * q₁) * ρ ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hasy (by positivity)
      _ ≤ 4 * (|C_loc| * 1 * q₁) * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by rw [mul_one, mul_one]; exact le_abs_self _) hq₁0) (by norm_num)) (Real.rpow_nonneg hρ0.le _)
      _ = 4 * |C_loc| * q₁ * ρ ^ (-(1 : ℝ)) := by ring
  have hD_tot : ‖D_vec - atomF Em hφ₁ C₃ ρ I G‖ ≤ (C_eta * ρ ^ (-(1 : ℝ))) * q_glue := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ D₁ _).trans ((add_le_add hD₁_diff hD₁_atom).trans ?_)
    calc (|C_reg| + |C_loc|) * q₁ * ρ ^ (-(1 : ℝ)) + 4 * |C_loc| * q₁ * ρ ^ (-(1 : ℝ))
        = (C_eta * ρ ^ (-(1 : ℝ))) * q₁ := by simp only [C_eta]; ring
      _ ≤ (C_eta * ρ ^ (-(1 : ℝ))) * q_glue := mul_le_mul_of_nonneg_left hq₁_le_qglue (by positivity)
  obtain ⟨F, hF, -⟩ := exists_sum Em hφ₁ (by linarith only [hA_bes] : 0 ≤ A_bes)
    (fun ι _ => hbes ι ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g3)) N_ρ G
  have hglue_res := hglue ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g3) I B X₀ (fun w => ⟨ζ w, hζ w⟩) hX₀e
    U Y₁ q_glue (C_eta * ρ ^ (-(1 : ℝ))) N_ρ G F hY₁0 (hY₁_le.trans (by linarith only [hPY_pos])) (by positivity)
    (IsState.relax hU_st_Run le_rfl hq₁_le_qglue le_rfl)
    (fun w a ha => compP_neg ha U₀) (fun w hne => (hNρ_k w hne).2) hNρ_card
    (fun w p hp i => by
      obtain ⟨y_pt, hyB, hdy⟩ := hNρ_dist w p hp i
      exact ⟨y_pt, hyB, hdy.trans (by nlinarith only [hC₃1, hρ0])⟩)
    (fun w a ha => by rw [hG_apply, compP_neg ha D₀, map_zero]) hG_norm hF hD_tot
  refine ⟨N_ρ, G, F, hNρ_k, hNρ_nbhd, fun w a ha => by rw [hG_apply, compP_neg ha D₀, map_zero], hG_norm, hF, ?_⟩
  -- combine the 4 error steps
  have htri : ‖uncutVec 𝒞 Z C₃ [ρ] I B v - F‖ ≤
      ‖uncutVec 𝒞 Z C₃ [ρ] I B v - 𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y‖ +
      ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y - 𝒞.op ρ R_un (oneS Z ρ I).adj U₀‖ +
      ‖𝒞.op ρ R_un (oneS Z ρ I).adj U₀ - 𝒞.op ρ R_un (oneS Z ρ I).adj U‖ +
      ‖𝒞.op ρ R_un (oneS Z ρ I).adj U - F‖ := by
    have e1 := norm_sub_le_norm_sub_add_norm_sub (uncutVec 𝒞 Z C₃ [ρ] I B v) (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y) F
    have e2 := norm_sub_le_norm_sub_add_norm_sub (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y) (𝒞.op ρ R_un (oneS Z ρ I).adj U₀) F
    have e3 := norm_sub_le_norm_sub_add_norm_sub (𝒞.op ρ R_un (oneS Z ρ I).adj U₀) (𝒞.op ρ R_un (oneS Z ρ I).adj U) F
    linarith only [e1, e2, e3]
  set p20 : ℝ := ρ ^ (-(P.δ / 20))
  have hp20_0 : 0 ≤ p20 := Real.rpow_nonneg hρ0.le _
  have p_d4 : ρ ^ (-(P.δ / 4)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  have p_12 : ρ ^ (-(1 / 2 : ℝ)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have p_1 : ρ ^ (-(1 : ℝ)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have p_d16 : ρ ^ (-(P.δ / 16)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  have p_gl : ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ)) ≤ p20 := by
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have hq₁_le_2q : q₁ ≤ 2 * q := hq₁_le_qglue.trans hqglue_le_2q
  have b_e1 : (1 + D_cb) * D_m * ρ ^ (-(P.δ / 4)) * q ≤ (1 + D_cb) * D_m * p20 * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p_d4 (by positivity)) hq0
  have b_e2 : D_bu * q₁ * ρ ^ (-(1 / 2 : ℝ)) ≤ 2 * D_bu * p20 * q := by
    calc D_bu * q₁ * ρ ^ (-(1 / 2 : ℝ)) ≤ D_bu * (2 * q) * p20 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq₁_le_2q hD_bu) p_12 (Real.rpow_nonneg hρ0.le _) (by positivity)
      _ = 2 * D_bu * p20 * q := by ring
  have b_e3 : 2 * (|K_one 0| + |C_nrm| + 1) * q₁ * ρ ^ (-(1 : ℝ)) ≤ 4 * (|K_one 0| + |C_nrm| + 1) * p20 * q := by
    calc 2 * (|K_one 0| + |C_nrm| + 1) * q₁ * ρ ^ (-(1 : ℝ)) ≤ 2 * (|K_one 0| + |C_nrm| + 1) * (2 * q) * p20 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq₁_le_2q (by positivity)) p_1 (Real.rpow_nonneg hρ0.le _) (by positivity)
      _ = 4 * (|K_one 0| + |C_nrm| + 1) * p20 * q := by ring
  have b_e4 : Cg * (ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16))) * q_glue ≤
      2 * Cg * (C_eta + 1) * p20 * q := by
    have m1 : ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16)) ≤ (C_eta + 1) * p20 := by
      have e_c : ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(1 : ℝ))) = C_eta * (ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ))) := by ring
      rw [e_c]
      calc C_eta * (ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16))
          ≤ C_eta * p20 + p20 := add_le_add (mul_le_mul_of_nonneg_left p_gl (by positivity)) p_d16
        _ = (C_eta + 1) * p20 := by ring
    calc Cg * (ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16))) * q_glue
        ≤ Cg * ((C_eta + 1) * p20) * (2 * q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left m1 hCg) hqglue_le_2q hqglue0 (by positivity)
      _ = 2 * Cg * (C_eta + 1) * p20 * q := by ring
  refine htri.trans ((add_le_add (add_le_add (add_le_add (herr_step1.trans b_e1) (herr_step2.trans b_e2)) (herr_step3.trans b_e3)) (hglue_res.trans b_e4)).trans ?_)
  have hextra : 0 ≤ p20 * q := mul_nonneg hp20_0 hq0
  calc (1 + D_cb) * D_m * p20 * q + 2 * D_bu * p20 * q + 4 * (|K_one 0| + |C_nrm| + 1) * p20 * q + 2 * Cg * (C_eta + 1) * p20 * q
      ≤ (1 + D_cb) * D_m * p20 * q + 2 * D_bu * p20 * q + 4 * (|K_one 0| + |C_nrm| + 1) * p20 * q + 2 * Cg * (C_eta + 1) * p20 * q + p20 * q :=
        le_add_of_nonneg_right hextra
    _ = C_sng * p20 * q := by simp only [C_sng]; ring

/-! ### Region-margin replacement at step `σ₁` -/

set_option maxHeartbeats 400000 in
/-- **Region-margin replacement**: replacing `splitReg C₃ ρ I` by `adjReg B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ` in `uncutVec 𝒞 Z C₃ (σ₁ :: rest')` on a state localized in `adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ` costs `O(σ₁ ^ (-(P.δ / 4)))`. -/
theorem uncut_region_margin (𝒞 : Calculus Em P) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) :
    ∃ (C_mrg M₀ : ℝ), 0 ≤ C_mrg ∧ 3 ≤ M₀ ∧ ∀ M ≥ M₀,
      ∀ (ρ σ₁ : ℝ) (rest' : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ),
        InBalls X₀ B → Adm C₃ M (ρ :: σ₁ :: rest') X₀ →
        ∀ (u₁ : T.Fam I.split) (Y₁ q₁ : ℝ),
          0 ≤ Y₁ → Real.exp (logS (σ₁ :: rest')) * Y₁ ≤ P.Y / 2 →
          (∀ x, IsEmpty (I.split.ι x) → u₁ x = 0) →
          IsState Em 1 σ₁ Y₁ q₁ (adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ) u₁ →
            ‖uncutVec 𝒞 Z C₃ (σ₁ :: rest') I.split (splitReg C₃ ρ I) u₁ -
              uncutVec 𝒞 Z C₃ (σ₁ :: rest') I.split (adjReg B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ) u₁‖ ≤
                C_mrg * σ₁ ^ (-(P.δ / 4)) * q₁ := by
  classical
  have hr0 := 𝒞.r₀_pos
  have h3r0 : 3 * 𝒞.r₀ ≤ 1 := by linarith only [𝒞.r₀_small, P.ε₀_small, hZ.sep, hZ.c_le]
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith only [hr0, h3r0]
  have hC₃0 : 0 ≤ C₃ := by linarith only [hZ.C_ge, hC₃]
  obtain ⟨L_cons, hL_cons3, hcons⟩ := uncut_cons_eq 𝒞 hZ C₃
  obtain ⟨L_uf, _, huf⟩ := uncutVec_facts 𝒞 hZ hC₃
  obtain ⟨L_sc, _, hsplit_cl⟩ := split_cutLike 𝒞 hZ
  obtain ⟨D_m, r_m, L_m, hD_m, hr_m, _, hmargin⟩ := scale_loc_margin 𝒞 hZ hC₃
  obtain ⟨D_cb, L_cb, hD_cb, _, hcb⟩ := exists_cutBack 𝒞 hZ hC₃
  obtain ⟨K_sp, hK_sp⟩ := splitSym_isSym hZ
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K_sp 1 one_pos 1
  obtain ⟨L_tm, htm⟩ := splitSym_tame hZ 𝒞.r₀ hr0.le
  obtain ⟨L_eqs, heqs⟩ := op_reg_eq_of_support 𝒞 K_sp
  obtain ⟨L_el, hLe1, hLe⟩ := exists_scale_le_exp (3 * |𝒞.r₀| + 1)
  obtain ⟨L_rm, _, hroom⟩ := exists_room 1
  obtain ⟨L_lg, _, hlog⟩ := logS_le
  obtain ⟨L_asy, h_asy⟩ := eventually_atTop.1 (Spc.asy_neg 0 1 hr_m (show (0 : ℝ) < 1 / 20 by norm_num))
  let L_rad : ℝ := ((6 * C₃ + 9) / 𝒞.r₀) ^ 2
  let C_mrg : ℝ := 4 * (1 + D_cb) * (2 * |C_reg| + 2 * D_m + 4 * (1 + D_m)) + 1
  let G1 := max (max L_cons L_uf) (max L_sc (max L_m L_cb))
  let G2 := max (max L_reg L_tm) (max L_eqs (max L_el L_rm))
  let G3 := max (max L_lg L_asy) (max L_rad |C₃|)
  let M₀ : ℝ := max (max G1 G2) G3
  have hM₀3 : 3 ≤ M₀ := hL_cons3.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨C_mrg, M₀, by positivity, hM₀3, fun M hM ρ σ₁ rest' I B X₀ _ hadm u₁ Y₁ q₁ hY₁0 hY₁ hu₁_emp hu₁_st => ?_⟩
  obtain ⟨hMρ, hrest_sq, -, hadm_r⟩ := hadm
  have hσ₁_sq : σ₁ ^ 2 ≤ ρ := hrest_sq σ₁ List.mem_cons_self
  have hMσ₁ := hadm_r.1
  have hC₃ρ_e := hadm_r.2.2.1
  have hadm_r' := hadm_r.2.2.2
  have hM1 : 1 ≤ M := by linarith only [hM₀3.trans hM]
  have hσ₁M : M ≤ σ₁ := (le_self_pow₀ hM1 (by norm_num)).trans hMσ₁
  have hM0_σ : M₀ ≤ σ₁ := hM.trans hσ₁M
  have g1 : G1 ≤ σ₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM0_σ
  have g2 : G2 ≤ σ₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM0_σ
  have g3 : G3 ≤ σ₁ := (le_max_right _ _).trans hM0_σ
  have hσ₁1 : 1 ≤ σ₁ := hM1.trans hσ₁M
  have hσ₁0 : 0 < σ₁ := by linarith only [hσ₁1]
  have hρM : M ≤ ρ := (le_self_pow₀ hM1 (by norm_num)).trans hMρ
  have hρ0 : 0 < ρ := by linarith only [hM1, hρM]
  have hq₁0 : 0 ≤ q₁ := (norm_nonneg u₁).trans hu₁_st.norm
  have hPY_pos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hδ_pos := P.δ_pos
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
      linarith only [h11]
    nlinarith only [h8, h9, hδ_pos]
  -- three regions on `I.split`
  set B₁ : Reg I.split := adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ
  set B₁' : Reg I.split := adjReg B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ
  set B_sp : Reg I.split := splitReg C₃ ρ I
  have hsub_1_1' : ∀ x, B₁ x ⊆ B₁' x := by
    rintro x _ ⟨h1, h2⟩
    exact ⟨le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, hρ0]),
      OG.nbhd_mono (by linarith [mul_pos hr0 hρ0]) subset_rfl h2⟩
  have hsub_1'_sp : ∀ x, B₁' x ⊆ B_sp x := by
    rintro x _ ⟨h1, _⟩
    exact le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, h3r0, hC₃, hρ0])
  have hBalls_sp : InBalls (C₃ * ρ) B_sp := inBalls_split C₃ ρ I
  have hBalls_1' : InBalls (C₃ * ρ) B₁' := fun x => ⟨(hBalls_sp x).choose, (hsub_1'_sp x).trans (hBalls_sp x).choose_spec⟩
  have hBalls_1 : InBalls (C₃ * ρ) B₁ := fun x => ⟨(hBalls_1' x).choose, (hsub_1_1' x).trans (hBalls_1' x).choose_spec⟩
  -- apply `uncut_cons_eq` at `σ₁ :: rest'` for both `B_sp` and `B₁'`
  have b_cons : L_cons ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
  rw [hcons M b_cons σ₁ rest' I.split B_sp (C₃ * ρ) hBalls_sp hadm_r u₁,
      hcons M b_cons σ₁ rest' I.split B₁' (C₃ * ρ) hBalls_1' hadm_r u₁]
  set U_op := 𝒞.op σ₁ (adjReg B_sp (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) (Z.splitSym σ₁ I.split).adj
  set V_op := 𝒞.op σ₁ (adjReg B₁' (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) (Z.splitSym σ₁ I.split).adj
  -- operator `L_rest'` is linear, norm `≤ 4`, and component-local
  have b_uf : L_uf ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
  obtain ⟨huf_norm, huf_loc⟩ := huf M b_uf rest' I.split.split (splitReg C₃ σ₁ I.split) (C₃ * σ₁) (inBalls_split C₃ σ₁ I.split) hadm_r'
  let L_rest' : T.Fam I.split.split → T.Fam I.split.split := fun z =>
    compP T I.split.split (fun y => y ∈ Set.range unW) (uncutVec 𝒞 Z C₃ rest' I.split.split (splitReg C₃ σ₁ I.split) z)
  have hL_sub : ∀ z₁ z₂, ‖L_rest' z₁ - L_rest' z₂‖ ≤ 4 * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have e : L_rest' z₁ - L_rest' z₂ = L_rest' (z₁ - z₂) := by
      simp only [L_rest', uncutVec, ← map_sub]
    rw [e]
    exact (norm_compP_le _).trans (huf_norm _)
  have hx_le1 : σ₁ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hσ₁1 (by linarith only [hδ_pos])
  have b_cb : L_cb ≤ σ₁ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1
  have hUop_norm : ‖U_op‖ ≤ 1 + D_cb :=
    (hcb σ₁ b_cb I.split B_sp (C₃ * ρ) hBalls_sp hC₃ρ_e).norm.trans (by nlinarith only [hD_cb, hx_le1])
  have hVop_norm : ‖V_op‖ ≤ 1 + D_cb :=
    (hcb σ₁ b_cb I.split B₁' (C₃ * ρ) hBalls_1' hC₃ρ_e).norm.trans (by nlinarith only [hD_cb, hx_le1])
  -- Step A: `𝒞.region` at scale `σ₁` for `S_{σ₁}(B_sp) u₁`, `S_{σ₁}(B₁') u₁` vs `S_{σ₁}(B₁) u₁`
  obtain ⟨e_rm1, e_rm2, -⟩ := hroom σ₁ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2)
  have hCell_sp : IsCell σ₁ B_sp := hBalls_sp.isCell (hC₃ρ_e.trans (by linarith [Real.rpow_nonneg hσ₁0.le (1 / 4)]))
  have hCell_1' : IsCell σ₁ B₁' := hCell_sp.mono hsub_1'_sp
  have hCell_1 : IsCell σ₁ B₁ := hCell_1'.mono hsub_1_1'
  obtain ⟨hsym_σ₁, hsyma_σ₁, -, -⟩ := hK_sp σ₁ σ₁ I.split hσ₁1 le_rfl
  have b_tm : L_tm ≤ σ₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans g2
  have htm_sp := (htm σ₁ b_tm σ₁ I.split B_sp le_rfl e_rm1 hCell_sp).1
  have htm_1' := (htm σ₁ b_tm σ₁ I.split B₁' le_rfl e_rm1 hCell_1').1
  have htm_1 := (htm σ₁ b_tm σ₁ I.split B₁ le_rfl e_rm1 hCell_1).1
  have hu₁_st_1' : IsState Em 1 σ₁ Y₁ q₁ B₁' u₁ := IsState.widen hu₁_st hsub_1_1' hu₁_st.norm le_rfl
  have hu₁_st_sp : IsState Em 1 σ₁ Y₁ q₁ B_sp u₁ := IsState.widen hu₁_st_1' hsub_1'_sp hu₁_st.norm le_rfl
  have b_lg : L_lg ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM)
  have hlog_ge0 : 0 ≤ logS (σ₁ :: rest') := (hlog b_lg hadm_r).1
  have hlog_r'_ge0 : 0 ≤ logS rest' := (hlog b_lg hadm_r').1
  have hY₁_le : Y₁ ≤ P.Y / 2 := (le_mul_of_one_le_left hY₁0 (Real.one_le_exp hlog_ge0)).trans hY₁
  have b_reg : L_reg ≤ σ₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans g2
  have hreg_sp := hreg σ₁ b_reg I.split I.split.split (Z.splitSym σ₁ I.split) 1 B_sp B₁ u₁ Y₁ q₁
    hsym_σ₁ hCell_sp hCell_1 htm_sp htm_1 (hY₁_le.trans (by linarith only [hPY_pos])) hu₁_st_sp hu₁_st
  have hreg_1' := hreg σ₁ b_reg I.split I.split.split (Z.splitSym σ₁ I.split) 1 B₁' B₁ u₁ Y₁ q₁
    hsym_σ₁ hCell_1' hCell_1 htm_1' htm_1 (hY₁_le.trans (by linarith only [hPY_pos])) hu₁_st_1' hu₁_st
  -- Step B: `scale_loc_margin` at scale `σ₁` on `B₁`
  have hY₂_le : Real.exp (1 / Real.log σ₁) * Y₁ ≤ P.Y / 2 := by
    have hlog_cons : logS (σ₁ :: rest') = 1 / Real.log σ₁ + logS rest' := by simp [logS]
    have hle_exp : Real.exp (1 / Real.log σ₁) ≤ Real.exp (logS (σ₁ :: rest')) :=
      Real.exp_le_exp.2 (by rw [hlog_cons]; linarith only [hlog_r'_ge0])
    exact (mul_le_mul_of_nonneg_right hle_exp hY₁0).trans hY₁
  obtain ⟨u₂_raw, hu₂_raw_st, hu₂_raw_err⟩ := hmargin σ₁ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1)
    I.split B₁ (C₃ * ρ) hBalls_1 hC₃ρ_e u₁ Y₁ q₁ hY₁0 (hY₂_le.trans (by linarith only [hPY_pos])) hu₁_st
  set B₂ : Reg I.split.split := adjReg B₁ (4 / 3 * (𝒞.r₀ * σ₁)) (C + 2 + 𝒞.r₀) σ₁
  set q₂ : ℝ := (1 + D_m * σ₁ ^ (-(P.δ / 4))) * q₁
  have hq₂_le : q₂ ≤ (1 + D_m) * q₁ :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right hD_m hx_le1)) hq₁0
  set u₂ : T.Fam I.split.split := compP T I.split.split (fun y => Nonempty (I.split.split.ι y)) u₂_raw
  have hSσ₁_ne : compP T I.split.split (fun y => Nonempty (I.split.split.ι y)) (𝒞.op σ₁ B₁ (Z.splitSym σ₁ I.split) u₁) =
      𝒞.op σ₁ B₁ (Z.splitSym σ₁ I.split) u₁ := by
    have hcl := hsplit_cl σ₁ (((le_max_left _ _).trans (le_max_right _ _)).trans g1) I.split B₁ (C₃ * ρ) hBalls_1 hC₃ρ_e
    refine lp.ext (funext fun y => ?_)
    by_cases hy : Nonempty (I.split.split.ι y)
    · exact compP_pos hy _
    · rw [compP_neg hy]
      have hemp : IsEmpty (I.split.split.ι y) := not_nonempty_iff.1 hy
      by_cases hy1 : IsEmpty (I.split.ι y.1)
      · exact (hcl.zero u₁ y (hu₁_emp y.1 hy1)).symm
      · by_contra hne0
        obtain ⟨f⟩ := not_isEmpty_iff.1 hy1
        obtain ⟨g, -⟩ := hcl.surj u₁ y (Ne.symm hne0) f
        exact hemp.false g
  have hu₂_err : ‖𝒞.op σ₁ B₁ (Z.splitSym σ₁ I.split) u₁ - u₂‖ ≤ D_m * σ₁ ^ (-(P.δ / 4)) * q₁ := by
    rw [← hSσ₁_ne, ← map_sub]; exact (norm_compP_le _).trans hu₂_raw_err
  have hu₂_st : IsState Em r_m σ₁ (Real.exp (1 / Real.log σ₁) * Y₁) q₂ B₂ u₂ := IsState.compP hu₂_raw_st _
  -- Step C: restrict `u₂` to `nearB₁`
  let nearB₁ : I.split.split.W → Prop := fun y =>
    Nonempty (I.split.split.ι y) ∧ Fintype.card (I.split.split.ι y) ≤ maxF P ∧
    ∀ f : I.split.split.ι y, ∃ pt : Plane, (f, pt) ∈ B₂ y
  set u₂_near : T.Fam I.split.split := compP T I.split.split nearB₁ u₂
  have hu₂_sub : ‖u₂ - u₂_near‖ ≤ 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)) := by
    have h1 := state_sub_compP_le' hω hm hu₂_st (hY₂_le.trans_lt (by linarith only [hPY_pos])) nearB₁ fun y hny => by
      by_cases hemp : IsEmpty (I.split.split.ι y)
      · exact Or.inl (compP_neg (not_nonempty_iff.2 hemp) u₂_raw)
      · by_cases hk : Fintype.card (I.split.split.ι y) ≤ maxF P
        · refine Or.inr (Or.inr ?_)
          by_contra! hall
          exact hny ⟨not_isEmpty_iff.1 hemp, hk, hall⟩
        · exact Or.inr (Or.inl (not_le.1 hk))
    have hasy := h_asy σ₁ (((le_max_right _ _).trans (le_max_left _ _)).trans g3)
    rw [Real.rpow_zero, one_mul] at hasy
    calc ‖u₂ - u₂_near‖ ≤ 2 * q₂ * Real.exp (-(r_m * σ₁ ^ (1 / 20 : ℝ))) := h1
      _ ≤ 2 * ((1 + D_m) * q₁) * σ₁ ^ (-(1 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq₂_le zero_le_two) hasy (Real.exp_pos _).le (by positivity)
      _ = 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)) := by ring
  -- Step D: on `L_rest' u₂_near`, `U_op` and `V_op` agree identically!
  have hCell_σ₁ : IsCell σ₁ (splitReg C₃ σ₁ I.split) := (inBalls_split C₃ σ₁ I.split).isCell (by
    have bC₃ : |C₃| ≤ σ₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans g3
    have e3 : Real.exp (2 * σ₁ ^ (1 / 100 : ℝ)) = Real.exp (σ₁ ^ (1 / 100 : ℝ)) * Real.exp (σ₁ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    exact mul_le_mul (((le_abs_self _).trans bC₃).trans e_rm1) e_rm1 hσ₁0.le (Real.exp_pos _).le)
  have hR_U_cell : IsCell σ₁ (adjReg B_sp (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) := hCell_σ₁.mono fun _ => Set.inter_subset_left
  have hR_V_cell : IsCell σ₁ (adjReg B₁' (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) := hCell_σ₁.mono fun _ => Set.inter_subset_left
  have hroom_adj : 𝒞.r₀ * σ₁ + 2 * (𝒞.r₀ * σ₁) + Real.exp (2 * σ₁ ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * σ₁ ^ (1 / 100 : ℝ)) := by
    have h2 := hLe σ₁ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2)
    rw [abs_of_pos hr0] at h2
    exact cell_room hσ₁1 h2
  have ht_U : Tame P 𝒞.r₀ σ₁ (adjReg B_sp (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) (Z.splitSym σ₁ I.split).adj :=
    tame_adj (fun _ _ _ _ _ _ h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B_sp hCell_sp hroom_adj _ fun _ => Set.inter_subset_right
  have ht_V : Tame P 𝒞.r₀ σ₁ (adjReg B₁' (2 * (𝒞.r₀ * σ₁)) C₃ σ₁) (Z.splitSym σ₁ I.split).adj :=
    tame_adj (fun _ _ _ _ _ _ h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B₁' hCell_1' hroom_adj _ fun _ => Set.inter_subset_right
  have hUV_eq : U_op (L_rest' u₂_near) = V_op (L_rest' u₂_near) := by
    refine heqs σ₁ (((le_max_left _ _).trans (le_max_right _ _)).trans g2) _ _ (Z.splitSym σ₁ I.split).adj 1 (L_rest' u₂_near)
      hsyma_σ₁ hR_U_cell hR_V_cell ht_U ht_V fun y hzy => ?_
    have hny : nearB₁ y := by_contra fun hny => hzy (by
      simp only [L_rest']
      by_cases hu : y ∈ Set.range (unW (I := I.split))
      · rw [compP_pos hu]
        have hloc0 := huf_loc u₂_near 0 y (compP_neg hny u₂)
        have h0_u : uncutVec 𝒞 Z C₃ rest' I.split.split (splitReg C₃ σ₁ I.split) 0 = 0 := by simp [uncutVec]
        rw [h0_u] at hloc0
        exact hloc0
      · exact compP_neg hu _)
    -- show `splitReg C₃ σ₁ I.split y ⊆ {q | (q.1.1, q.2) ∈ B₁' y.1}`
    have h_rad : (2 * C₃ + 3) * σ₁ ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
      have b_rad : L_rad ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans g3).trans
        ((le_self_pow₀ hσ₁1 (by norm_num)).trans hσ₁_sq)
      have hsq1 : (6 * C₃ + 9) / 𝒞.r₀ ≤ Real.sqrt ρ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (6 * C₃ + 9) / 𝒞.r₀)]
        exact Real.sqrt_le_sqrt b_rad
      have hσ_sqrt : σ₁ ≤ Real.sqrt ρ := (Real.le_sqrt hσ₁0.le hρ0.le).2 hσ₁_sq
      have h2 : (6 * C₃ + 9) * σ₁ ≤ 𝒞.r₀ * ρ := by
        have h3 : (6 * C₃ + 9) ≤ 𝒞.r₀ * Real.sqrt ρ := by
          have := (div_le_iff₀ hr0).1 hsq1
          linarith only [this]
        calc (6 * C₃ + 9) * σ₁ ≤ (𝒞.r₀ * Real.sqrt ρ) * Real.sqrt ρ :=
              mul_le_mul h3 hσ_sqrt hσ₁0.le (mul_nonneg hr0.le (Real.sqrt_nonneg _))
          _ = 𝒞.r₀ * ρ := by rw [mul_assoc, Real.mul_self_sqrt hρ0.le]
      linarith only [h2]
    have hsub_y : splitReg C₃ σ₁ I.split y ⊆ {q | ((⟨q.1.1, q.2⟩ : I.split.ι y.1 × Plane)) ∈ B₁' y.1} := fun ⟨f, pt⟩ hpt => by
      obtain ⟨pt₀, hpt₀1, pt₁, hpt₁_B1, hd01⟩ := hny.2.2 f
      have d_pt : dist pt (gridPt σ₁ (y.2.2 f)) ≤ C₃ * σ₁ := hpt
      have d_pt₀ : dist pt₀ (gridPt σ₁ (y.2.2 f)) ≤ (C + 2 + 𝒞.r₀) * σ₁ := hpt₀1
      have d_pt_pt₁ : dist pt pt₁ ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
        refine (dist_triangle4 pt (gridPt σ₁ (y.2.2 f)) pt₀ pt₁).trans ?_
        rw [dist_comm (gridPt σ₁ (y.2.2 f)) pt₀]
        have : C₃ * σ₁ + (C + 2 + 𝒞.r₀) * σ₁ + 4 / 3 * (𝒞.r₀ * σ₁) ≤ (2 * C₃ + 3) * σ₁ := by
          nlinarith only [hr0, hr1, hC₃, hσ₁0]
        linarith only [d_pt, d_pt₀, hd01, this, h_rad]
      obtain ⟨hpt₁_sp, pt₂, hpt₂_B, hd12⟩ := hpt₁_B1
      have d_pt₁_ρ : dist pt₁ (gridPt ρ (y.1.2.2 f.1)) ≤ (C + 2 + 𝒞.r₀) * ρ := hpt₁_sp
      refine ⟨(dist_triangle pt pt₁ _).trans ((add_le_add d_pt_pt₁ d_pt₁_ρ).trans (by nlinarith only [hr0, hρ0])),
        pt₂, hpt₂_B, (dist_triangle pt pt₁ pt₂).trans ((add_le_add d_pt_pt₁ hd12).trans (by linarith))⟩
    have heq_V : adjReg B₁' (2 * (𝒞.r₀ * σ₁)) C₃ σ₁ y = splitReg C₃ σ₁ I.split y :=
      Set.inter_eq_left.2 (hsub_y.trans fun ⟨f, pt⟩ h => ⟨pt, h, by rw [dist_self]; positivity⟩)
    have heq_U : adjReg B_sp (2 * (𝒞.r₀ * σ₁)) C₃ σ₁ y = splitReg C₃ σ₁ I.split y :=
      Set.inter_eq_left.2 (hsub_y.trans fun ⟨f, pt⟩ h => ⟨pt, hsub_1'_sp y.1 h, by rw [dist_self]; positivity⟩)
    rw [heq_U, heq_V]
  -- combine everything!
  set z_sp := 𝒞.op σ₁ B_sp (Z.splitSym σ₁ I.split) u₁
  set z_1' := 𝒞.op σ₁ B₁' (Z.splitSym σ₁ I.split) u₁
  set z_1 := 𝒞.op σ₁ B₁ (Z.splitSym σ₁ I.split) u₁
  have hdiff_U : ‖U_op (L_rest' z_sp) - U_op (L_rest' u₂_near)‖ ≤
      4 * (1 + D_cb) * (|C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * σ₁ ^ (-(P.δ / 4)) * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ))) := by
    rw [← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hUop_norm _).trans ?_
    refine ((mul_le_mul_of_nonneg_left (hL_sub z_sp u₂_near) (by positivity)).trans ?_)
    have d1 : ‖z_sp - u₂_near‖ ≤ ‖z_sp - z_1‖ + ‖z_1 - u₂‖ + ‖u₂ - u₂_near‖ := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub z_sp z_1 u₂_near
      have e2 := norm_sub_le_norm_sub_add_norm_sub z_1 u₂ u₂_near
      linarith only [e1, e2]
    have r1 : ‖z_sp - z_1‖ ≤ |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) := by
      refine hreg_sp.trans ?_
      rw [Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq₁0) (Real.rpow_nonneg hσ₁0.le _)
    calc (1 + D_cb) * (4 * ‖z_sp - u₂_near‖) = 4 * (1 + D_cb) * ‖z_sp - u₂_near‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (d1.trans (add_le_add (add_le_add r1 hu₂_err) hu₂_sub)) (by positivity)
  have hdiff_V : ‖V_op (L_rest' u₂_near) - V_op (L_rest' z_1')‖ ≤
      4 * (1 + D_cb) * (|C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * σ₁ ^ (-(P.δ / 4)) * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ))) := by
    rw [← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hVop_norm _).trans ?_
    refine ((mul_le_mul_of_nonneg_left (hL_sub u₂_near z_1') (by positivity)).trans ?_)
    rw [norm_sub_rev u₂_near z_1']
    have d1 : ‖z_1' - u₂_near‖ ≤ ‖z_1' - z_1‖ + ‖z_1 - u₂‖ + ‖u₂ - u₂_near‖ := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub z_1' z_1 u₂_near
      have e2 := norm_sub_le_norm_sub_add_norm_sub z_1 u₂ u₂_near
      linarith only [e1, e2]
    have r1 : ‖z_1' - z_1‖ ≤ |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) := by
      refine hreg_1'.trans ?_
      rw [Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq₁0) (Real.rpow_nonneg hσ₁0.le _)
    calc (1 + D_cb) * (4 * ‖z_1' - u₂_near‖) = 4 * (1 + D_cb) * ‖z_1' - u₂_near‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (d1.trans (add_le_add (add_le_add r1 hu₂_err) hu₂_sub)) (by positivity)
  have htri : ‖U_op (L_rest' z_sp) - V_op (L_rest' z_1')‖ ≤
      ‖U_op (L_rest' z_sp) - U_op (L_rest' u₂_near)‖ + ‖V_op (L_rest' u₂_near) - V_op (L_rest' z_1')‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (U_op (L_rest' z_sp)) (U_op (L_rest' u₂_near)) (V_op (L_rest' z_1'))
    exact h1.trans_eq (by congr 2; rw [hUV_eq])
  have hp1_x : σ₁ ^ (-(1 : ℝ)) ≤ σ₁ ^ (-(P.δ / 4)) := Real.rpow_le_rpow_of_exponent_le hσ₁1 (by linarith only [hδ_pos, hδ1])
  refine htri.trans ((add_le_add hdiff_U hdiff_V).trans ?_)
  set x_σ := σ₁ ^ (-(P.δ / 4))
  have hx0 : 0 ≤ x_σ := Real.rpow_nonneg hσ₁0.le _
  have h_inner : |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * x_σ * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)) ≤
      (|C_reg| + D_m + 2 * (1 + D_m)) * x_σ * q₁ := by
    have m1 : |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) ≤ |C_reg| * x_σ * q₁ := by
      calc |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) = |C_reg| * σ₁ ^ (-(1 : ℝ)) * q₁ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_x (abs_nonneg _)) hq₁0
    have m2 : 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)) ≤ 2 * (1 + D_m) * x_σ * q₁ := by
      calc 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)) = 2 * (1 + D_m) * σ₁ ^ (-(1 : ℝ)) * q₁ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_x (by positivity)) hq₁0
    calc |C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * x_σ * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ))
        ≤ |C_reg| * x_σ * q₁ + D_m * x_σ * q₁ + 2 * (1 + D_m) * x_σ * q₁ := add_le_add (add_le_add m1 le_rfl) m2
      _ = (|C_reg| + D_m + 2 * (1 + D_m)) * x_σ * q₁ := by ring
  have h2sum := mul_le_mul_of_nonneg_left h_inner (show 0 ≤ 4 * (1 + D_cb) by positivity)
  calc 4 * (1 + D_cb) * (|C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * x_σ * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ))) +
        4 * (1 + D_cb) * (|C_reg| * q₁ * σ₁ ^ (-(1 : ℝ)) + D_m * x_σ * q₁ + 2 * (1 + D_m) * q₁ * σ₁ ^ (-(1 : ℝ)))
      ≤ 4 * (1 + D_cb) * ((|C_reg| + D_m + 2 * (1 + D_m)) * x_σ * q₁) +
          4 * (1 + D_cb) * ((|C_reg| + D_m + 2 * (1 + D_m)) * x_σ * q₁) + x_σ * q₁ :=
        (add_le_add h2sum h2sum).trans (le_add_of_nonneg_right (mul_nonneg hx0 hq₁0))
    _ = C_mrg * x_σ * q₁ := by simp only [C_mrg]; ring

end

end IsingCompleteness.Fin6
