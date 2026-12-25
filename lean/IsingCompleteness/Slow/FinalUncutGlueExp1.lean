-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutGlueLE

/-!
# Tools for `exists_glue_exp` (Part 1): coarse cells, counting, relocalization, and pullback
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### 1. Atom family state on `cellR` and factor-count restriction -/

/-- `atomF` is a state on `cellR (K₂ + 1) ρ N` when `G` vanishes outside `N`. -/
theorem exists_atomF_state_cellR (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) {K₂ : ℝ} (hK₂ : 1 ≤ K₂) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ))
      (G : KFam S ω (un I)) (q : ℝ),
      (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) → ‖G‖ ≤ q →
        IsState Em 1 ρ b q (cellR (K₂ + 1) ρ N) (atomF Em hφ K₂ ρ I G) := by
  obtain ⟨L₁, _, htail⟩ := exists_atom_tail Em hIn hω hφ K₂
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    (Spc.rpow_small 1 one_pos (show (1 / 20 : ℝ) < 1 / 10 by norm_num))
  let L₀ : ℝ := max (max 1 K₂) (max L₁ L₂)
  refine ⟨L₀, (le_max_left _ _).trans (le_max_left _ _), fun ρ hρ I N G q hG_out hGq => ?_⟩
  have hρ1 : 1 ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have hρK₂ : K₂ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have hρL₁ : L₁ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρL₂ : L₂ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hq0 : 0 ≤ q := (norm_nonneg G).trans hGq
  have hKρ : ρ ≤ K₂ * ρ := le_mul_of_one_le_left hρ0.le hK₂
  have hsqrt : (K₂ * ρ) ^ (1 / 2 : ℝ) ≤ ρ := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left hρ0.le).2 (by calc K₂ * ρ ≤ ρ * ρ := mul_le_mul_of_nonneg_right hρK₂ hρ0.le
      _ = ρ ^ 2 := (sq ρ).symm)
  have hexp_le : Real.exp (-((K₂ * ρ) ^ (1 / 10 : ℝ))) ≤ Real.exp (-(1 * ρ ^ (1 / 20 : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e1 := hL₂ ρ hρL₂
    rw [one_mul, one_mul] at e1
    rw [one_mul]
    exact e1.trans (Real.rpow_le_rpow hρ0.le hKρ (by norm_num))
  set V := atomF Em hφ K₂ ρ I G
  refine (OG.isState_iff Em).2 ⟨fun x => atom_occupied Em x.2 (G x),
    ⟨V, fun x => atom_energies Em hφ x.2 (G x), ?_⟩,
    (OG.sqLe_norm V).mono (fun _ => ⟨norm_nonneg _, le_rfl⟩) ((atomF_norm_le Em hφ K₂ ρ I G).trans hGq), ?_⟩
  · refine (OG.SqLe.zero (by positivity : 0 ≤ q * Real.exp (-(1 * ρ ^ (1 / 20 : ℝ))))).mono
      (fun x => ⟨norm_nonneg _, by rw [sub_self, norm_zero]⟩) le_rfl
  · refine ((OG.sqLe_norm G).smul (Real.exp_pos (-(1 * ρ ^ (1 / 20 : ℝ)))).le).mono
      (fun ⟨w, a⟩ => ⟨OG.out_nonneg _ _, ?_⟩)
      (by calc Real.exp (-(1 * ρ ^ (1 / 20 : ℝ))) * ‖G‖ ≤ Real.exp (-(1 * ρ ^ (1 / 20 : ℝ))) * q :=
              mul_le_mul_of_nonneg_left hGq (Real.exp_pos _).le
            _ = q * Real.exp (-(1 * ρ ^ (1 / 20 : ℝ))) := mul_comm _ _)
    classical
    unfold OG.out cellR
    by_cases ha : a ∈ N w
    · dsimp only
      rw [ite_eq_left ha]
      have hsub : nbhd ((K₂ * ρ) ^ (1 / 2 : ℝ)) (cellB K₂ ρ a) ⊆ cellB (K₂ + 1) ρ a := by
        rintro ⟨i, y⟩ ⟨y', hy', hdy⟩
        have hy'_d : dist y' (gridPt ρ (a i)) ≤ K₂ * ρ := hy'
        change dist y (gridPt ρ (a i)) ≤ (K₂ + 1) * ρ
        refine (dist_triangle y y' _).trans ((add_le_add hdy hy'_d).trans ?_)
        linarith only [hsqrt]
      refine (norm_sub_KE_le hsub _).trans
        ((htail (K₂ * ρ) (hρL₁.trans hKρ) (I.ι w) ρ le_rfl a (G ⟨w, a⟩)).trans ?_)
      exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    · have h0 : V ⟨w, a⟩ = 0 := by
        change atom Em φ K₂ ρ a (G ⟨w, a⟩) = 0
        rw [hG_out w a ha, map_zero]
      rw [h0, map_zero, map_zero, sub_zero, norm_zero]
      positivity

/-- Restrict `N` and `G` to components with at most `⌈P.Y / T.m⌉₊` factors, without changing `atomF` or `F`. -/
theorem exists_restrict_N (Em : T.Embedding ω) {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ)
    (hb : b ≤ 3 / 4 * P.Y) (_hm : P.m = T.m) (K₂ ρ : ℝ) {I : Idx}
    (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I) {q : ℝ}
    (hG_out : ∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) (hG_norm : ‖G‖ ≤ q)
    (hF_sum : IsSum N (atomF Em hφ K₂ ρ I G) F) :
    ∃ (N' : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G' : KFam S ω (un I)),
      (∀ w, (N' w).Nonempty → Fintype.card (I.ι w) ≤ ⌈P.Y / T.m⌉₊) ∧
      (∀ w, N' w ⊆ N w) ∧
      (∀ w a, a ∉ N' w → G' ⟨w, a⟩ = 0) ∧
      ‖G'‖ ≤ q ∧
      atomF Em hφ K₂ ρ I G' = atomF Em hφ K₂ ρ I G ∧
      IsSum N' (atomF Em hφ K₂ ρ I G') F := by
  set n₀ : ℕ := ⌈P.Y / T.m⌉₊
  let N' : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) := fun w =>
    if Fintype.card (I.ι w) ≤ n₀ then N w else ∅
  let g' : ∀ x : (un I).W, S.KK ω ((un I).ι x) := fun x =>
    if Fintype.card (I.ι x.1) ≤ n₀ then G x else 0
  have hg'_le : ∀ x, ‖g' x‖ ≤ ‖G x‖ := fun x => by
    dsimp only [g']; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsq : OG.SqLe (fun x => ‖g' x‖) ‖G‖ :=
    (OG.sqLe_norm G).mono (fun x => ⟨norm_nonneg _, hg'_le x⟩) le_rfl
  obtain ⟨G', hG'⟩ := OG.exists_fam g' hsq
  have hG'_norm : ‖G'‖ ≤ q :=
    (OG.norm_le_of_sqLe (hsq.mono (fun x => ⟨norm_nonneg _, by rw [hG' x]⟩) le_rfl)).trans hG_norm
  have hatom_vanish : ∀ w : I.W, ¬ Fintype.card (I.ι w) ≤ n₀ →
      ∀ (a : I.ι w → ℤ × ℤ) (g : S.KK ω (I.ι w)), atom Em φ K₂ ρ a g = 0 := fun w hnot a g => by
    have htm : 0 < T.m := T.m_pos
    have hPY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
    have h1 : P.Y / T.m < Fintype.card (I.ι w) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast not_le.1 hnot)
    have h2 : P.Y < Fintype.card (I.ι w) * T.m := (div_lt_iff₀ htm).1 h1
    exact atom_zero Em hφ (by linarith only [hb, hPY0, h2]) a g
  have hatomF_eq : atomF Em hφ K₂ ρ I G' = atomF Em hφ K₂ ρ I G := by
    refine lp.ext (funext fun ⟨w, a⟩ => ?_)
    change atom Em φ K₂ ρ a (G' ⟨w, a⟩) = atom Em φ K₂ ρ a (G ⟨w, a⟩)
    rw [hG']
    dsimp only [g']
    split_ifs with hc
    · rfl
    · rw [map_zero, hatom_vanish w hc a (G ⟨w, a⟩)]
  refine ⟨N', G', fun w hne => ?_, fun w => ?_, fun w a ha => ?_, hG'_norm, hatomF_eq, fun w => ?_⟩
  · by_contra hnot
    dsimp only [N'] at hne
    rw [ite_eq_right hnot] at hne
    exact Finset.not_nonempty_empty hne
  · dsimp only [N']; split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
  · rw [hG']
    dsimp only [g', N'] at ha ⊢
    split_ifs with hc
    · rw [ite_eq_left hc] at ha
      exact hG_out w a ha
    · rfl
  · rw [hatomF_eq]
    dsimp only [N']
    split_ifs with hc
    · exact hF_sum w
    · rw [Finset.sum_empty, hF_sum w]
      exact Finset.sum_eq_zero fun a _ => hatom_vanish w hc a (G ⟨w, a⟩)

/-! ### 2. Coarse cells and lattice-point counting in balls -/

/-- Coarse `L₁`-lattice coordinates of a fine `ρ`-lattice point `a`. -/
noncomputable def coarse (L₁ ρ : ℝ) {ι : Type} (a : ι → ℤ × ℤ) : ι → ℤ × ℤ :=
  fun i => (⌊(ρ / L₁) * (a i).1⌋, ⌊(ρ / L₁) * (a i).2⌋)

theorem dist_gridPt_coarse_le {L₁ ρ : ℝ} (hL₁ : 0 < L₁) {ι : Type} (a : ι → ℤ × ℤ) (i : ι) :
    dist (gridPt ρ (a i)) (gridPt L₁ (coarse L₁ ρ a i)) ≤ L₁ := by
  have coord : ∀ z : ℤ, dist (ρ * (z : ℝ)) (L₁ * (⌊(ρ / L₁) * (z : ℝ)⌋ : ℝ)) ≤ L₁ := fun z => by
    set t : ℝ := (ρ / L₁) * (z : ℝ)
    have e1 : ρ * (z : ℝ) = L₁ * t := by dsimp only [t]; field_simp
    have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have h2 : t - 1 ≤ (⌊t⌋ : ℝ) := (Int.sub_one_lt_floor t).le
    have h3 : |t - (⌊t⌋ : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
    rw [Real.dist_eq, e1, ← mul_sub, abs_mul, abs_of_pos hL₁]
    exact mul_le_of_le_one_right hL₁.le h3
  unfold gridPt coarse
  rw [Prod.dist_eq]
  exact max_le (coord (a i).1) (coord (a i).2)

theorem norm_ptZ_coarse_le (L₁ ρ : ℝ) {ι : Type} (a : ι → ℤ × ℤ) (i : ι) :
    ‖(ρ / L₁) • ptZ (a i) - ptZ (coarse L₁ ρ a i)‖ ≤ 2 := by
  refine (norm_le_two_dist _ _).trans ?_
  have coord : ∀ z : ℤ, dist ((ρ / L₁) * (z : ℝ)) (⌊(ρ / L₁) * (z : ℝ)⌋ : ℝ) ≤ 1 := fun z => by
    set t : ℝ := (ρ / L₁) * (z : ℝ)
    have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have h2 : t - 1 ≤ (⌊t⌋ : ℝ) := (Int.sub_one_lt_floor t).le
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
  have h1 : dist (toPlane ((ρ / L₁) • ptZ (a i))) (toPlane (ptZ (coarse L₁ ρ a i))) ≤ 1 := by
    simp only [toPlane, ptZ, coarse, Prod.dist_eq]
    exact max_le (by simpa using coord (a i).1) (by simpa using coord (a i).2)
  linarith only [h1]

/-- Number of `L`-lattice tuples in balls of radius `R`, for `Fintype.card ι ≤ n₀`. -/
theorem card_grid_inBall_le {ι : Type} [Fintype ι] {n₀ : ℕ} (hn : Fintype.card ι ≤ n₀)
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (z : ι → Plane) (S : Finset (ι → ℤ × ℤ))
    (hS : ∀ a ∈ S, ∀ i : ι, dist (gridPt L (a i)) (z i) ≤ R) :
    (S.card : ℝ) ≤ (2 * (R / L) + 3) ^ (2 * n₀) := by
  classical
  set M : ℕ := ⌈R / L⌉₊
  have hRL_M : R / L ≤ (M : ℝ) := Nat.le_ceil _
  have hM_RL : (M : ℝ) ≤ R / L + 1 := (Nat.ceil_lt_add_one (div_nonneg hR hL.le)).le
  let Box : Finset (ι → ℤ × ℤ) := Fintype.piFinset fun i => nearZ M ((z i).1 / L) ×ˢ nearZ M ((z i).2 / L)
  have hsub : S ⊆ Box := fun a ha => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have hd := hS a ha i
    unfold gridPt at hd
    rw [Prod.dist_eq] at hd
    have coord : ∀ (p : ℝ) (k : ℤ), dist (L * (k : ℝ)) p ≤ R → k ∈ nearZ M (p / L) := fun p k h => by
      refine mem_nearZ ?_
      have e : p / L - (k : ℝ) = (p - L * (k : ℝ)) / L := by field_simp
      rw [e, abs_div, abs_of_pos hL, ← Real.dist_eq, dist_comm]
      exact (div_le_div_of_nonneg_right h hL.le).trans hRL_M
    exact Finset.mem_product.2 ⟨coord (z i).1 (a i).1 ((le_max_left _ _).trans hd),
      coord (z i).2 (a i).2 ((le_max_right _ _).trans hd)⟩
  have hcard_nat : S.card ≤ (2 * M + 1) ^ (2 * n₀) := by
    refine (Finset.card_le_card hsub).trans ?_
    dsimp only [Box]
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card Finset.univ _ ((2 * M + 1) ^ 2) fun i _ => ?_).trans ?_
    · rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (card_nearZ M _) (card_nearZ M _)
    · rw [Finset.card_univ, ← pow_mul]
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 2 hn)
  have hcard_real : (S.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ (2 * n₀) := by exact_mod_cast hcard_nat
  exact hcard_real.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hM_RL]) _)

/-- Counting fine `ρ`-cells when `X ≤ ρ ^ D` (`D ≥ 2`). -/
theorem card_fine_cells_le {I : Idx} {B : Reg I} {N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)}
    {X K₂ ρ : ℝ} {D n₀ : ℕ} (hD : 2 ≤ D) (hK₂ : 1 ≤ K₂) (hρ : 2 * K₂ + 11 ≤ ρ)
    (hX0 : 0 ≤ X) (hX : X ≤ ρ ^ D) (hB : InBalls X B)
    (hcard : ∀ w, (N w).Nonempty → Fintype.card (I.ι w) ≤ n₀)
    (hN_sub : ∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) (w : I.W) :
    ((N w).card : ℝ) ≤ ρ ^ (2 * D * n₀) := by
  have hρ1 : 1 ≤ ρ := by linarith only [hK₂, hρ]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  by_cases hne : (N w).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨z, hz⟩ := hB w
  have hdist : ∀ a ∈ N w, ∀ i : I.ι w, dist (gridPt ρ (a i)) (z i) ≤ X + (K₂ + 3) * ρ := fun a ha i => by
    have hmem : (i, gridPt ρ (a i)) ∈ cellB K₂ ρ a := by
      change dist (gridPt ρ (a i)) (gridPt ρ (a i)) ≤ K₂ * ρ
      rw [dist_self]; positivity
    obtain ⟨y, hyB, hdy⟩ := hN_sub w a ha hmem
    have hyz : dist y (z i) ≤ X := hz hyB
    exact (dist_triangle _ y _).trans ((add_le_add hdy hyz).trans (le_of_eq (by ring)))
  refine (card_grid_inBall_le (hcard w hne) hρ0 (by positivity) z (N w) hdist).trans ?_
  have hbase : 2 * ((X + (K₂ + 3) * ρ) / ρ) + 3 ≤ ρ ^ D := by
    have hD1 : D = (D - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ D)).symm
    have hpow : ρ ^ D = ρ ^ (D - 1) * ρ := by conv_lhs => rw [hD1, pow_succ]
    have hp1 : 1 ≤ ρ ^ (D - 1) := one_le_pow₀ hρ1
    have hdiv : (X + (K₂ + 3) * ρ) / ρ ≤ ρ ^ (D - 1) + K₂ + 3 := by
      calc (X + (K₂ + 3) * ρ) / ρ ≤ (ρ ^ D + (K₂ + 3) * ρ) / ρ :=
            div_le_div_of_nonneg_right (add_le_add hX le_rfl) hρ0.le
        _ = ρ ^ (D - 1) + K₂ + 3 := by rw [hpow]; field_simp; ring
    calc 2 * ((X + (K₂ + 3) * ρ) / ρ) + 3
        ≤ 2 * (ρ ^ (D - 1) + K₂ + 3) + 3 := by linarith only [hdiv]
      _ = 2 * ρ ^ (D - 1) + (2 * K₂ + 9) * 1 := by ring
      _ ≤ 2 * ρ ^ (D - 1) + (2 * K₂ + 9) * ρ ^ (D - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hp1 (by positivity))
      _ = (2 * K₂ + 11) * ρ ^ (D - 1) := by ring
      _ ≤ ρ * ρ ^ (D - 1) := mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = ρ ^ D := by rw [hpow, mul_comm]
  calc (2 * ((X + (K₂ + 3) * ρ) / ρ) + 3) ^ (2 * n₀)
      ≤ (ρ ^ D) ^ (2 * n₀) := pow_le_pow_left₀ (by positivity) hbase _
    _ = ρ ^ (2 * D * n₀) := by rw [← pow_mul]; congr 1; ring

/-- Counting coarse `L₁`-cells when `X ≤ (2 * L₁) ^ D` (`D ≥ 2`). -/
theorem card_coarse_cells_le {I : Idx} {B : Reg I} {N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)}
    {X K₂ ρ L₁ : ℝ} {D n₀ : ℕ} (hD : 2 ≤ D) (hK₂ : 1 ≤ K₂) (hρ0 : 0 < ρ)
    (hKρL : (K₂ + 3) * ρ ≤ L₁) (hL₁_bd : (2 : ℝ) ^ (D + 1) + 7 ≤ L₁)
    (hX0 : 0 ≤ X) (hX : X ≤ (2 * L₁) ^ D) (hB : InBalls X B)
    (hcard : ∀ w, (N w).Nonempty → Fintype.card (I.ι w) ≤ n₀)
    (hN_sub : ∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) (w : I.W) :
    (((N w).image (coarse L₁ ρ)).card : ℝ) ≤ L₁ ^ (2 * D * n₀) := by
  have hL₁1 : 1 ≤ L₁ := by
    have : (0 : ℝ) ≤ 2 ^ (D + 1) := by positivity
    linarith only [this, hL₁_bd]
  have hL₁0 : 0 < L₁ := by linarith only [hL₁1]
  by_cases hne : (N w).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨z, hz⟩ := hB w
  have hdist : ∀ b ∈ (N w).image (coarse L₁ ρ), ∀ i : I.ι w, dist (gridPt L₁ (b i)) (z i) ≤ X + 2 * L₁ := by
    intro b hb i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hmem : (i, gridPt ρ (a i)) ∈ cellB K₂ ρ a := by
      change dist (gridPt ρ (a i)) (gridPt ρ (a i)) ≤ K₂ * ρ
      rw [dist_self]; positivity
    obtain ⟨y, hyB, hdy⟩ := hN_sub w a ha hmem
    have hyz : dist y (z i) ≤ X := hz hyB
    have hbc : dist (gridPt L₁ (coarse L₁ ρ a i)) (gridPt ρ (a i)) ≤ L₁ := by
      rw [dist_comm]; exact dist_gridPt_coarse_le hL₁0 a i
    refine (dist_triangle4 _ (gridPt ρ (a i)) y _).trans ?_
    linarith only [hbc, hdy, hyz, hKρL]
  refine (card_grid_inBall_le (hcard w hne) hL₁0 (by positivity) z _ hdist).trans ?_
  have hbase : 2 * ((X + 2 * L₁) / L₁) + 3 ≤ L₁ ^ D := by
    have hD1 : D = (D - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ D)).symm
    have hpow : L₁ ^ D = L₁ ^ (D - 1) * L₁ := by conv_lhs => rw [hD1, pow_succ]
    have hp1 : 1 ≤ L₁ ^ (D - 1) := one_le_pow₀ hL₁1
    have hdiv : (X + 2 * L₁) / L₁ ≤ 2 ^ D * L₁ ^ (D - 1) + 2 := by
      calc (X + 2 * L₁) / L₁ ≤ ((2 * L₁) ^ D + 2 * L₁) / L₁ :=
            div_le_div_of_nonneg_right (add_le_add hX le_rfl) hL₁0.le
        _ = 2 ^ D * L₁ ^ (D - 1) + 2 := by rw [mul_pow, hpow]; field_simp
    have h2pow : 2 * (2 : ℝ) ^ D = 2 ^ (D + 1) := by rw [pow_succ, mul_comm]
    calc 2 * ((X + 2 * L₁) / L₁) + 3
        ≤ 2 * (2 ^ D * L₁ ^ (D - 1) + 2) + 3 := by linarith only [hdiv]
      _ = (2 * 2 ^ D) * L₁ ^ (D - 1) + 7 * 1 := by ring
      _ ≤ 2 ^ (D + 1) * L₁ ^ (D - 1) + 7 * L₁ ^ (D - 1) := by
          rw [h2pow]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp1 (by norm_num))
      _ = (2 ^ (D + 1) + 7) * L₁ ^ (D - 1) := by ring
      _ ≤ L₁ * L₁ ^ (D - 1) := mul_le_mul_of_nonneg_right hL₁_bd (by positivity)
      _ = L₁ ^ D := by rw [hpow, mul_comm]
  calc (2 * ((X + 2 * L₁) / L₁) + 3) ^ (2 * n₀)
      ≤ (L₁ ^ D) ^ (2 * n₀) := pow_le_pow_left₀ (by positivity) hbase _
    _ = L₁ ^ (2 * D * n₀) := by rw [← pow_mul]; congr 1; ring

/-! ### 3. Relocalizing a scale-`ρ` state to scale `L₁` -/

theorem exists_cutoff_13_16 (T : ScalingLimit S) (hm : P.m = T.m) :
    ∃ (b_θ Λ_θ : ℝ) (θ : ℝ → ℝ), Cutoff T (13 / 16 * P.Y) b_θ Λ_θ θ ∧ b_θ ≤ 15 / 16 * P.Y := by
  have hm_pos := T.m_pos
  have hPY : T.m ≤ P.Y := hm ▸ P.Y_large
  obtain ⟨A₀, hA₀, hsh⟩ := Steps.exists_sharp T.m hm_pos
  by_cases h1 : T.m ≤ 13 / 16 * P.Y
  · obtain ⟨θ, hθ, h01, hone⟩ := hsh (13 / 16 * P.Y) (1 / 16) h1 (by norm_num) (by norm_num)
    refine ⟨_, _, θ, ⟨hθ, ?_, by linarith, h01, fun ι _ hne y hy hE => ?_⟩, by linarith⟩
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · exact Steps.funOf_id (by positivity) hθ hone hy hE
  · refine ⟨15 / 16 * P.Y, 1, fun _ => 0,
      ⟨⟨contDiff_const, ?_, fun k x => ?_⟩, le_rfl, by linarith, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun ι _ _ y hy hE => ?_⟩, le_rfl⟩
    · have : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := by simp [tsupport]
      rw [this]; exact Set.empty_subset _
    · have h2 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by simp
      rw [h2, abs_zero]; positivity
    · have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      have h3 : y = 0 := Steps.eq_zero_of_energies hy hE (by nlinarith)
      rw [h3, map_zero]

set_option maxHeartbeats 600000 in
/-- Upgrade a state at scale `ρ` on `B_small` (`InBalls ((3 * L₁) ^ D) B_small`) to a state at scale `L₁ ≥ ρ` on `B_big`. -/
theorem exists_relocalize_state (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop)
    (hm : P.m = T.m) {r₁ : ℝ} (_hr₁ : 0 < r₁) (D : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ L₁ ≥ ρ, ∀ {I : Idx} (B_small B_big : Reg I) (u₁ : T.Fam I) (Y₁' q₁ : ℝ),
      Y₁' ≤ 13 / 16 * P.Y →
      InBalls ((3 * L₁) ^ D) B_small →
      (∀ w, nbhd (L₁ ^ (1 / 2 : ℝ)) (B_small w) ⊆ B_big w) →
      IsState Em r₁ ρ Y₁' q₁ B_small u₁ →
        ∃ u₃ : T.Fam I,
          IsState Em 1 L₁ (15 / 16 * P.Y) q₁ B_big u₃ ∧
          ‖u₁ - u₃‖ ≤ 3 * q₁ * Real.exp (-(r₁ * ρ ^ (1 / 20 : ℝ))) := by
  have hm_pos := T.m_pos
  obtain ⟨b_θ, Λ_θ, θ, hθ, hb_θ⟩ := exists_cutoff_13_16 (P := P) T hm
  obtain ⟨C₁, d₁, hC₁, _, hocc_loc⟩ := Steps.occ_local Em hIn hω
  obtain ⟨C₂, c_f, d₂, hC₂, hc_f, hfun_loc⟩ :=
    Steps.K_fun_local (ω := ω) hIn.lattice hω (T.m / 4) b_θ (by positivity) hθ.lt
  have hΛ := hθ.one_le
  set k₀ : ℕ := ⌈b_θ / T.m⌉₊
  have a1 := poly_exp (2 ^ k₀ * C₁ * (1600 * k₀ * 3 ^ (2 * D))) ((2 * D + 2 : ℕ) : ℝ)
    (show 0 < T.m / 4 by positivity) (show (1 / 10 : ℝ) < 1 / 2 by norm_num)
  have a2 := poly_exp (2 ^ k₀ * C₂ * (100 * k₀ * 3 ^ (2 * D)) * Λ_θ ^ 3) ((2 * D : ℕ) : ℝ)
    (show 0 < c_f / Real.sqrt (2 * Λ_θ) by positivity) (show (1 / 10 : ℝ) < 1 / 4 by norm_num)
  have a3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (2 * max d₁ d₂)
  have a4 := Spc.rpow_small 1 one_pos (show (1 / 20 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨L_ev, hL_ev⟩ := eventually_atTop.1 (a1.and (a2.and (a3.and a4)))
  refine ⟨max 1 L_ev, le_max_left _ _, fun ρ hρ L₁ hL₁ρ I B_small B_big u₁ Y₁' q₁ hY₁' hBs hsub_big hu₁ => ?_⟩
  have hL₁1 : 1 ≤ L₁ := ((le_max_left _ _).trans hρ).trans hL₁ρ
  have hL₁0 : 0 < L₁ := by linarith only [hL₁1]
  obtain ⟨b1, b2, b3, b4⟩ := hL_ev L₁ (((le_max_right _ _).trans hρ).trans hL₁ρ)
  rw [Real.rpow_natCast] at b1 b2
  rw [one_mul] at b4
  obtain ⟨hu₁_occ, ⟨uE, huE_en, huE_diff⟩, hu₁_norm, hu₁_out⟩ := (OG.isState_iff Em).1 hu₁
  have hq₁0 : 0 ≤ q₁ := hu₁_norm.1
  classical
  let raw : ∀ w : I.W, T.HH (I.ι w) := fun w =>
    if Nonempty (I.ι w) then
      T.occ (funOf θ (T.stepH (I.ι w)) (Em.back (I.ι w) (S.KE ω (B_small w) (Em.emb (I.ι w) (u₁ w)))))
    else u₁ w
  have hraw_le : ∀ w, ‖raw w‖ ≤ ‖u₁ w‖ := fun w => by
    dsimp only [raw]; split_ifs
    · exact (norm_occ_le _).trans ((funOf_norm_le hθ.mem _ _).trans
        ((Spc.norm_back_le Em _).trans ((OG.KE_apply_le _ _).trans (le_of_eq ((Em.emb _).norm_map _)))))
    · exact le_rfl
  obtain ⟨u₃, hu₃⟩ := OG.exists_fam raw (hu₁_norm.mono (fun w => ⟨norm_nonneg _, hraw_le w⟩) le_rfl)
  -- Closeness ‖u₁ - u₃‖
  have hdiff_w : ∀ w, ‖(u₁ - u₃) w‖ ≤ 2 * ‖u₁ w - uE w‖ + OG.out (B_small w) (Em.emb _ (u₁ w)) := fun w => by
    change ‖u₁ w - u₃ w‖ ≤ _
    rw [hu₃ w]
    dsimp only [raw]
    split_ifs with hne
    · set u₂w := T.occ (uE w)
      have hu₂_en : EnergiesIn (T.stepH (I.ι w)) (Set.Iic (13 / 16 * P.Y)) u₂w :=
        Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hY₁') (Steps.occ_energies (huE_en w))
      have hu₂_fix : T.occ (funOf θ (T.stepH (I.ι w)) (Em.back (I.ι w) (Em.emb (I.ι w) u₂w))) = u₂w := by
        rw [Spc.back_emb, hθ.id (I.ι w) hne u₂w (occ_idem _) hu₂_en]; exact occ_idem _
      have d1 : ‖u₁ w - u₂w‖ ≤ ‖u₁ w - uE w‖ := by
        have e : u₁ w - u₂w = T.occ (u₁ w - uE w) := by dsimp only [u₂w]; rw [map_sub, hu₁_occ w]
        rw [e]; exact norm_occ_le _
      have d2 : ‖u₂w - T.occ (funOf θ (T.stepH (I.ι w)) (Em.back (I.ι w) (S.KE ω (B_small w) (Em.emb (I.ι w) (u₁ w)))))‖ ≤
          ‖u₁ w - u₂w‖ + OG.out (B_small w) (Em.emb _ (u₁ w)) := by
        conv_lhs => rw [← hu₂_fix]
        rw [← map_sub, ← map_sub, ← map_sub]
        refine ((norm_occ_le _).trans ((funOf_norm_le hθ.mem _ _).trans (Spc.norm_back_le Em _))).trans ?_
        calc ‖Em.emb (I.ι w) u₂w - S.KE ω (B_small w) (Em.emb (I.ι w) (u₁ w))‖
            ≤ ‖Em.emb (I.ι w) u₂w - Em.emb (I.ι w) (u₁ w)‖ +
              ‖Em.emb (I.ι w) (u₁ w) - S.KE ω (B_small w) (Em.emb (I.ι w) (u₁ w))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖u₁ w - u₂w‖ + OG.out (B_small w) (Em.emb _ (u₁ w)) := by
              rw [← map_sub, (Em.emb _).norm_map, norm_sub_rev]; rfl
      refine (norm_sub_le_norm_sub_add_norm_sub (u₁ w) u₂w _).trans ?_
      linarith only [d1, d2]
    · rw [sub_self, norm_zero]
      exact add_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (OG.out_nonneg _ _)
  have hdiff_norm : ‖u₁ - u₃‖ ≤ 3 * q₁ * Real.exp (-(r₁ * ρ ^ (1 / 20 : ℝ))) := by
    have hsq : OG.SqLe (fun w => ‖(u₁ - u₃) w‖) (3 * q₁ * Real.exp (-(r₁ * ρ ^ (1 / 20 : ℝ)))) :=
      ((huE_diff.smul zero_le_two).add hu₁_out).mono
        (fun w => ⟨norm_nonneg _, hdiff_w w⟩) (le_of_eq (by ring))
    exact OG.norm_le_of_sqLe hsq
  -- Spatial tail of u₃ at scale L₁
  have hu₃_occ : ∀ w, T.Occupied (u₃ w) := fun w => by
    rw [hu₃ w]; dsimp only [raw]; split_ifs
    · exact occ_idem _
    · exact hu₁_occ w
  have hu₃_en : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic (15 / 16 * P.Y)) (u₃ w) := fun w => by
    rw [hu₃ w]; dsimp only [raw]; split_ifs with hne
    · exact Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hb_θ)
        (Steps.occ_energies (Steps.funOf_energies (by positivity) hθ.gev _))
    · have : IsEmpty (I.ι w) := not_nonempty_iff.1 hne
      exact Steps.empty_energies (by have := P.m_pos.trans_le P.Y_large; positivity) _
  have hout_w : ∀ w, OG.out (B_big w) (Em.emb _ (u₃ w)) ≤
      Real.exp (-(1 * L₁ ^ (1 / 20 : ℝ))) * ‖u₁ w‖ := fun w => by
    unfold OG.out
    rw [hu₃ w]; dsimp only [raw]
    split_ifs with hne
    · by_cases hcard : Fintype.card (I.ι w) ≤ k₀
      swap
      · have hlt : b_θ < Fintype.card (I.ι w) * T.m := by
          rw [← div_lt_iff₀ hm_pos]; exact (Nat.le_ceil _).trans_lt (by exact_mod_cast not_le.1 hcard)
        have hz0 : T.occ (funOf θ (T.stepH (I.ι w)) (Em.back (I.ι w) (S.KE ω (B_small w) (Em.emb (I.ι w) (u₁ w))))) = 0 :=
          Steps.eq_zero_of_energies (occ_idem _) (Steps.occ_energies (Steps.funOf_energies (by positivity) hθ.gev _)) hlt
        rw [hz0, map_zero, map_zero, sub_zero, norm_zero]; positivity
      obtain ⟨z_w, hz_w⟩ := hBs w
      set R : ℝ := (3 * L₁) ^ D
      have hR1 : 1 ≤ R := one_le_pow₀ (by linarith only [hL₁1])
      obtain ⟨p, hp_ball, hpc⟩ := LimB.covered_balls z_w R hR1
      have hp : Covered p (B_small w) := by
        obtain ⟨zf, hzf⟩ := hp_ball
        exact ⟨zf, fun x hx => hzf x (hz_w hx)⟩
      set s : ℝ := L₁ ^ (1 / 2 : ℝ) / 2 with hs
      have hs1 : d₁ ≤ s := by rw [hs]; linarith [le_max_left d₁ d₂]
      have hs2 : d₂ ≤ s := by rw [hs]; linarith [le_max_right d₁ d₂]
      have hs0 : 0 ≤ s := by positivity
      have hsL : s ≤ L₁ / 2 := by
        have : L₁ ^ (1 / 2 : ℝ) ≤ L₁ :=
          (Real.rpow_le_rpow_of_exponent_le hL₁1 (by norm_num)).trans_eq (Real.rpow_one L₁)
        rw [hs]; linarith only [this]
      have hp' := Clus.Covered.nbhd' hp (Nat.le_ceil s)
      set p' : ℕ := p * (2 * ⌈s⌉₊ + 1) ^ 2 with hp'def
      have hcR : (Fintype.card (I.ι w) : ℝ) ≤ k₀ := by exact_mod_cast hcard
      have hR2 : R ^ 2 = 3 ^ (2 * D) * L₁ ^ (2 * D) := by
        dsimp only [R]; rw [← pow_mul, Nat.mul_comm D 2, mul_pow]
      have hpk : (p : ℝ) ≤ 100 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D) := by
        have h1 : 25 * (1 + R) ^ 2 ≤ 100 * R ^ 2 := by nlinarith only [hR1]
        calc (p : ℝ) ≤ 25 * (1 + R) ^ 2 * Fintype.card (I.ι w) := hpc
          _ ≤ (100 * R ^ 2) * k₀ := mul_le_mul h1 hcR (Nat.cast_nonneg _) (by positivity)
          _ = 100 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D) := by rw [hR2]; ring
      have hpk' : (p' : ℝ) ≤ 1600 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D + 2) := by
        have e1 : (2 * (⌈s⌉₊ : ℝ) + 1) ≤ 4 * L₁ := by linarith [(Nat.ceil_lt_add_one hs0).le]
        calc (p' : ℝ) = p * (2 * (⌈s⌉₊ : ℝ) + 1) ^ 2 := by rw [hp'def]; push_cast; ring
          _ ≤ (100 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D)) * (4 * L₁) ^ 2 := by gcongr
          _ = 1600 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D + 2) := by rw [pow_add]; ring
      set gw := Em.emb (I.ι w) (u₁ w)
      have hgwn : ‖gw‖ = ‖u₁ w‖ := (Em.emb _).norm_map _
      set yw := funOf θ (T.stepH (I.ι w)) (Em.back (I.ι w) (S.KE ω (B_small w) gw))
      have hywn : ‖yw‖ ≤ ‖gw‖ :=
        (funOf_norm_le hθ.mem _ _).trans ((Spc.norm_back_le Em _).trans (OG.KE_apply_le _ gw))
      have hywe : Em.emb (I.ι w) yw = funOf θ (Steps.KH1 S ω (I.ι w)) (S.KE ω (B_small w) gw) :=
        Spc.emb_funOf_back Em hIn hω (by positivity) hθ.lt hθ.gev hp (OG.KE_idem _ gw)
      have t1 := hfun_loc (I.ι w) p s Λ_θ θ (B_small w) hs2 hΛ hθ.gev hp gw
      rw [← hywe] at t1
      have t2 := hocc_loc (I.ι w) p' s (nbhd s (B_small w)) yw hs1 hp'
      have hsub_s : nbhd s (nbhd s (B_small w)) ⊆ B_big w := by
        refine Set.Subset.trans (fun x ⟨y₁, ⟨y₂, h3, h4⟩, h5⟩ => ?_) (hsub_big w)
        exact ⟨y₂, h3, (dist_triangle _ _ _).trans ((add_le_add h5 h4).trans (le_of_eq (by rw [hs]; ring)))⟩
      have e1 : T.m / 2 * s = T.m / 4 * L₁ ^ (1 / 2 : ℝ) := by rw [hs]; ring
      have e2 : c_f * Real.sqrt (s / Λ_θ) = c_f / Real.sqrt (2 * Λ_θ) * L₁ ^ (1 / 4 : ℝ) := by
        have e3 : s / Λ_θ = L₁ ^ (1 / 2 : ℝ) / (2 * Λ_θ) := by rw [hs, div_div]
        have e4 : Real.sqrt (L₁ ^ (1 / 2 : ℝ)) = L₁ ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL₁0.le]; norm_num
        rw [e3, Real.sqrt_div (by positivity), e4]; ring
      rw [e1] at t2
      rw [e2] at t1
      have h2k : (2 : ℝ) ^ Fintype.card (I.ι w) ≤ 2 ^ k₀ := pow_le_pow_right₀ one_le_two hcard
      have f1 : 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖yw‖) ≤
          Real.exp (-(L₁ ^ (1 / 10 : ℝ))) / 2 * ‖gw‖ := by
        calc _ ≤ 2 ^ k₀ * (C₁ * (1600 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D + 2)) *
              Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖gw‖) := by gcongr
          _ = 2 ^ k₀ * C₁ * (1600 * k₀ * 3 ^ (2 * D)) * L₁ ^ (2 * D + 2) *
              Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖gw‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right b1 (norm_nonneg gw)
      have f2 : 2 ^ k₀ * (C₂ * p * Λ_θ ^ 3 * Real.exp (-(c_f / Real.sqrt (2 * Λ_θ) * L₁ ^ (1 / 4 : ℝ))) * ‖gw‖) ≤
          Real.exp (-(L₁ ^ (1 / 10 : ℝ))) / 2 * ‖gw‖ := by
        calc _ ≤ 2 ^ k₀ * (C₂ * (100 * k₀ * 3 ^ (2 * D) * L₁ ^ (2 * D)) * Λ_θ ^ 3 *
              Real.exp (-(c_f / Real.sqrt (2 * Λ_θ) * L₁ ^ (1 / 4 : ℝ))) * ‖gw‖) := by gcongr
          _ = 2 ^ k₀ * C₂ * (100 * k₀ * 3 ^ (2 * D)) * Λ_θ ^ 3 * L₁ ^ (2 * D) *
              Real.exp (-(c_f / Real.sqrt (2 * Λ_θ) * L₁ ^ (1 / 4 : ℝ))) * ‖gw‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right b2 (norm_nonneg gw)
      have f3 : 0 ≤ C₁ * p' * Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖yw‖ := by positivity
      refine (norm_sub_KE_le hsub_s _).trans (t2.trans ?_)
      have f4 : 2 ^ Fintype.card (I.ι w) * (C₁ * p' * Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖yw‖ +
          ‖funOf θ (Steps.KH1 S ω (I.ι w)) (S.KE ω (B_small w) gw) -
            S.KE ω (nbhd s (B_small w)) (funOf θ (Steps.KH1 S ω (I.ι w)) (S.KE ω (B_small w) gw))‖) ≤
          Real.exp (-(L₁ ^ (1 / 10 : ℝ))) * ‖gw‖ := by
        calc _ ≤ 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 4 * L₁ ^ (1 / 2 : ℝ))) * ‖yw‖ +
              C₂ * p * Λ_θ ^ 3 * Real.exp (-(c_f / Real.sqrt (2 * Λ_θ) * L₁ ^ (1 / 4 : ℝ))) * ‖gw‖) :=
              mul_le_mul h2k (add_le_add le_rfl (by rwa [hywe] at t1)) (add_nonneg f3 (norm_nonneg _)) (by positivity)
          _ ≤ Real.exp (-(L₁ ^ (1 / 10 : ℝ))) * ‖gw‖ := by rw [mul_add]; linarith only [f1, f2]
      rw [hywe]
      refine f4.trans ?_
      rw [hgwn]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by rw [one_mul]; linarith only [b4])) (norm_nonneg _)
    · have : IsEmpty (I.ι w) := not_nonempty_iff.1 hne
      rw [Steps.empty_local, sub_self, norm_zero]; positivity
  refine ⟨u₃, (OG.isState_iff Em).2 ⟨hu₃_occ, ⟨u₃, hu₃_en, ?_⟩,
    hu₁_norm.mono (fun w => ⟨norm_nonneg _, by rw [hu₃ w]; exact hraw_le w⟩) le_rfl, ?_⟩, hdiff_norm⟩
  · exact (OG.SqLe.zero (by positivity : 0 ≤ q₁ * Real.exp (-(1 * L₁ ^ (1 / 20 : ℝ))))).mono
      (fun w => ⟨norm_nonneg _, by rw [sub_self, norm_zero]⟩) le_rfl
  · exact (hu₁_norm.smul (Real.exp_pos (-(1 * L₁ ^ (1 / 20 : ℝ)))).le).mono
      (fun w => ⟨OG.out_nonneg _ _, hout_w w⟩)
      (le_of_eq (mul_comm _ _))

/-! ### 4. Coarse embedding `embCoarse` and operator pullback -/

/-- Embed `(w, a) : (un I).W` into `((w, coarse L₁ ρ a), a) : (un (un I)).W`. -/
noncomputable abbrev embCoarse (L₁ ρ : ℝ) {I : Idx} (x : (un I).W) : (un (un I)).W :=
  ⟨⟨x.1, coarse L₁ ρ x.2⟩, x.2⟩

theorem embCoarse_injective (L₁ ρ : ℝ) {I : Idx} : Function.Injective (embCoarse L₁ ρ (I := I)) := by
  rintro ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ h
  have h1 : w₁ = w₂ := congrArg (fun z : (un (un I)).W => z.1.1) h
  subst h1
  have h2 : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  subst h2
  rfl

theorem sqLe_liftCoarse (L₁ ρ : ℝ) {I : Idx} {f : (un I).W → ℝ} {a : ℝ} (hf : OG.SqLe f a) :
    OG.SqLe (fun z : (un (un I)).W => open Classical in if z.1.2 = coarse L₁ ρ z.2 then f ⟨z.1.1, z.2⟩ else 0) a := by
  classical
  refine ⟨hf.1, fun s => ?_⟩
  let s' : Finset (un (un I)).W := s.filter fun z => z.1.2 = coarse L₁ ρ z.2
  have heq : (∑ z ∈ s, (if z.1.2 = coarse L₁ ρ z.2 then f ⟨z.1.1, z.2⟩ else 0) ^ 2) =
      ∑ z ∈ s', f ⟨z.1.1, z.2⟩ ^ 2 := by
    rw [← Finset.sum_subset (s.filter_subset fun z => z.1.2 = coarse L₁ ρ z.2)]
    · exact Finset.sum_congr rfl fun z hz => by rw [ite_eq_left (Finset.mem_filter.1 hz).2]
    · intro z hzs hzns
      have hne : z.1.2 ≠ coarse L₁ ρ z.2 := fun h => hzns (Finset.mem_filter.2 ⟨hzs, h⟩)
      rw [ite_eq_right hne, zero_pow two_ne_zero]
  rw [heq, ← Finset.sum_coe_sort s']
  let g : s' → (un I).W := fun z => ⟨z.1.1.1, z.1.2⟩
  have hginj : Function.Injective g := by
    rintro ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ h
    refine Subtype.ext ?_
    change z₁ = z₂
    have hb₁ : z₁ = embCoarse L₁ ρ (g ⟨z₁, h₁⟩) := by
      have e := (Finset.mem_filter.1 h₁).2
      rcases z₁ with ⟨⟨w, b⟩, a₀⟩; dsimp only [g, embCoarse] at e ⊢; rw [e]
    have hb₂ : z₂ = embCoarse L₁ ρ (g ⟨z₂, h₂⟩) := by
      have e := (Finset.mem_filter.1 h₂).2
      rcases z₂ with ⟨⟨w, b⟩, a₀⟩; dsimp only [g, embCoarse] at e ⊢; rw [e]
    rw [hb₁, hb₂]
    exact congrArg (embCoarse L₁ ρ) h
  have hmap := hf.2 ((Finset.univ : Finset s').map ⟨g, hginj⟩)
  rwa [Finset.sum_map] at hmap

/-- Lift a family `U : T.Fam (un I)` along `embCoarse L₁ ρ` into `T.Fam (un (un I))`. -/
theorem exists_liftCoarse_state (L₁ ρ : ℝ) {I : Idx} {r L Y' q : ℝ} {B₁ : Reg (un I)} {B₂ : Reg (un (un I))}
    (hB : ∀ x, B₁ x ⊆ B₂ (embCoarse L₁ ρ x)) {U : T.Fam (un I)} (hU : IsState Em r L Y' q B₁ U) :
    ∃ U₁ : T.Fam (un (un I)),
      (∀ z : (un (un I)).W, U₁ z = open Classical in if z.1.2 = coarse L₁ ρ z.2 then U ⟨z.1.1, z.2⟩ else 0) ∧
      (∀ x, U₁ (embCoarse L₁ ρ x) = U x) ∧
      (∀ z, z ∉ Set.range (embCoarse L₁ ρ (I := I)) → U₁ z = 0) ∧
      IsState Em r L Y' q B₂ U₁ := by
  classical
  obtain ⟨ho, ⟨uE, he, hd⟩, hn, ht⟩ := (OG.isState_iff Em).1 hU
  obtain ⟨U₁, hU₁⟩ := OG.exists_fam
    (fun z : (un (un I)).W => if z.1.2 = coarse L₁ ρ z.2 then U ⟨z.1.1, z.2⟩ else 0)
    ((sqLe_liftCoarse L₁ ρ hn).mono (fun z => ⟨norm_nonneg _, by split_ifs <;> simp⟩) le_rfl)
  obtain ⟨uE₁, huE₁⟩ := OG.exists_fam
    (fun z : (un (un I)).W => if z.1.2 = coarse L₁ ρ z.2 then uE ⟨z.1.1, z.2⟩ else 0)
    ((sqLe_liftCoarse L₁ ρ (OG.sqLe_norm uE)).mono (fun z => ⟨norm_nonneg _, by split_ifs <;> simp⟩) le_rfl)
  refine ⟨U₁, hU₁, fun ⟨w, a⟩ => by rw [hU₁]; exact ite_eq_left rfl, fun z hnr => ?_,
    (OG.isState_iff Em).2 ⟨fun z => ?_, ⟨uE₁, fun z => ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hU₁]
    exact ite_eq_right fun hb => hnr ⟨⟨z.1.1, z.2⟩, by
      rcases z with ⟨⟨w, b⟩, a⟩; dsimp only [embCoarse] at hb ⊢; rw [hb]⟩
  · change T.occ (U₁ z) = U₁ z
    rw [hU₁]; split_ifs
    · exact ho ⟨z.1.1, z.2⟩
    · exact map_zero _
  · rw [huE₁]; intro g hg h0; split_ifs
    · exact he ⟨z.1.1, z.2⟩ g hg h0
    · exact map_zero _
  · refine (sqLe_liftCoarse L₁ ρ hd).mono (fun z => ⟨norm_nonneg _, ?_⟩) le_rfl
    rw [hU₁, huE₁]; split_ifs
    · exact le_rfl
    · rw [sub_zero, norm_zero]
  · refine (sqLe_liftCoarse L₁ ρ hn).mono (fun z => ⟨norm_nonneg _, ?_⟩) le_rfl
    rw [hU₁]; split_ifs
    · exact le_rfl
    · rw [norm_zero]
  · refine (sqLe_liftCoarse L₁ ρ ht).mono (fun z => ⟨OG.out_nonneg _ _, ?_⟩) le_rfl
    unfold OG.out
    rw [hU₁]
    split_ifs with hb
    · have hz : z = embCoarse L₁ ρ ⟨z.1.1, z.2⟩ := by
        rcases z with ⟨⟨w, b⟩, a⟩; dsimp only [embCoarse] at hb ⊢; rw [hb]
      have hsub_z : B₁ ⟨z.1.1, z.2⟩ ⊆ B₂ z := by rw [hz]; exact hB ⟨z.1.1, z.2⟩
      exact norm_sub_KE_le hsub_z _
    · rw [map_zero, map_zero, sub_zero, norm_zero]

/-- Lift `G : KFam S ω (un I)` along `embCoarse L₁ ρ` into `KFam S ω (un (un I))`. -/
theorem exists_liftCoarse_KFam (L₁ ρ : ℝ) {I : Idx} (G : KFam S ω (un I)) :
    ∃ G₁ : KFam S ω (un (un I)),
      (∀ z : (un (un I)).W, G₁ z = open Classical in if z.1.2 = coarse L₁ ρ z.2 then G ⟨z.1.1, z.2⟩ else 0) ∧
      ‖G₁‖ ≤ ‖G‖ := by
  classical
  let g₁ : ∀ z : (un (un I)).W, S.KK ω ((un (un I)).ι z) := fun z =>
    if z.1.2 = coarse L₁ ρ z.2 then G ⟨z.1.1, z.2⟩ else 0
  have hsq : OG.SqLe (fun z => ‖g₁ z‖) ‖G‖ :=
    (sqLe_liftCoarse L₁ ρ (OG.sqLe_norm G)).mono
      (fun z => ⟨norm_nonneg _, by dsimp only [g₁]; split_ifs <;> simp only [norm_zero, le_refl]⟩) le_rfl
  obtain ⟨G₁, hG₁⟩ := OG.exists_fam g₁ hsq
  exact ⟨G₁, hG₁, OG.norm_le_of_sqLe (hsq.mono (fun z => ⟨norm_nonneg _, by rw [hG₁ z]⟩) le_rfl)⟩

/-- Operator pullback identity along `embCoarse L₁ ρ`. -/
theorem exists_op_pullS_embCoarse (𝒞 : Calculus Em P) (K : ℕ → ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (L₁ ρ : ℝ) {I J : Idx} (B₁ : Reg (un I)) (B₂ : Reg (un (un I)))
      (Θ : Sym (un (un I)) J) (A : ℝ) (v₁ : T.Fam (un I)) (v₂ : T.Fam (un (un I))),
      (∀ x, B₂ (embCoarse L₁ ρ x) = B₁ x) →
      (∀ x, v₂ (embCoarse L₁ ρ x) = v₁ x) →
      (∀ z, z ∉ Set.range (embCoarse L₁ ρ (I := I)) → v₂ z = 0) →
      IsSym P K L A Θ → IsCell L B₁ → IsCell L B₂ →
      Tame P 𝒞.r₀ L B₁ (pullS (embCoarse L₁ ρ) (fun _ => Equiv.refl _) Θ) →
      Tame P 𝒞.r₀ L B₂ Θ →
        𝒞.op L B₂ Θ v₂ = 𝒞.op L B₁ (pullS (embCoarse L₁ ρ) (fun _ => Equiv.refl _) Θ) v₁ := by
  obtain ⟨L₀, hcp⟩ := 𝒞.component K
  refine ⟨L₀, fun L hL L₁ ρ I J B₁ B₂ Θ A v₁ v₂ hB_eq hv_eq hv_out hΘ hB₁ hB₂ ht₁ ht₂ => ?_⟩
  set Θ₁ : Sym (un I) J := pullS (embCoarse L₁ ρ) (fun _ => Equiv.refl _) Θ
  have hΘ₁ : IsSym P K L A Θ₁ := isSym_pullS hΘ (embCoarse_injective L₁ ρ) (fun _ => Equiv.refl _)
  refine lp.ext (funext fun y => ?_)
  have hs1 := ((famSingle_hasSum v₁).mapL (𝒞.op L B₁ Θ₁)).mapL (evalF J y)
  have hs2_raw := ((famSingle_hasSum v₂).mapL (𝒞.op L B₂ Θ)).mapL (evalF J y)
  have hs2 := ((embCoarse_injective L₁ ρ (I := I)).hasSum_iff fun z hnr => by
    change 𝒞.op L B₂ Θ (T.famSingle (un (un I)) z (v₂ z)) y = 0
    rw [hv_out z hnr, map_zero, map_zero]; rfl).2 hs2_raw
  refine hs2.unique (hs1.congr_fun fun x => ?_)
  change 𝒞.op L B₂ Θ (T.famSingle (un (un I)) (embCoarse L₁ ρ x) (v₂ (embCoarse L₁ ρ x))) y =
    𝒞.op L B₁ Θ₁ (T.famSingle (un I) x (v₁ x)) y
  rw [hv_eq x,
    hcp L hL B₂ Θ A (embCoarse L₁ ρ x) y (v₁ x) hΘ hB₂ ht₂,
    hcp L hL B₁ Θ₁ A x y (v₁ x) hΘ₁ hB₁ ht₁,
    hB_eq x]
  rfl

/-- `fd` on `un (un I)` agrees with `fd` on `un I` ignoring the middle coarse coordinate. -/
theorem fd_un_eq (Z : Cut) (ρ : ℝ) {I : Idx} (z : (un (un I)).W) (n : ℕ)
    (o : Fin n → I.ι z.1.1) (l : Fin n → Pt) :
    fd Z ρ (un I) z n o l = fd Z ρ I ⟨z.1.1, z.2⟩ n o l := by
  unfold fd oneS pull
  by_cases ho : Function.Surjective o
  · have h1 : Lab z.1 (unW (I := un I) z) o (fun c => unE z (o c)) :=
      ⟨rfl, fun _ => rfl, (unE z).surjective.comp ho, ho⟩
    have h2 : Lab z.1.1 (unW (I := I) ⟨z.1.1, z.2⟩) o (fun c => unE (I := I) ⟨z.1.1, z.2⟩ (o c)) :=
      ⟨rfl, fun _ => rfl, (unE (I := I) ⟨z.1.1, z.2⟩).surjective.comp ho, ho⟩
    rw [splitSym_of_lab h1, splitSym_of_lab h2]
    rfl
  · rw [splitSym_of_not (I := un I) fun h => ho h.choose_spec.2.2,
        splitSym_of_not (I := I) fun h => ho h.choose_spec.2.2]

/-- Componentwise norm comparison for `Sym.diag (fd Z ρ (un I))` on the lifted coarse family. -/
theorem exists_op_fd_coarse_le (𝒞 : Calculus Em P) (K : ℕ → ℝ) :
    ∃ L₀ : ℝ, ∀ ρ ≥ L₀, ∀ (L₁ K₂ : ℝ) {Z : Cut} {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ)
      {I : Idx} (B₁ : Reg (un I)) (B₂ : Reg (un (un I)))
      (U : T.Fam (un I)) (U₁ : T.Fam (un (un I)))
      (G : KFam S ω (un I)) (G₁ : KFam S ω (un (un I))),
      (∀ x, B₂ (embCoarse L₁ ρ x) = B₁ x) →
      (∀ z : (un (un I)).W, U₁ z = open Classical in if z.1.2 = coarse L₁ ρ z.2 then U ⟨z.1.1, z.2⟩ else 0) →
      (∀ z : (un (un I)).W, G₁ z = open Classical in if z.1.2 = coarse L₁ ρ z.2 then G ⟨z.1.1, z.2⟩ else 0) →
      IsSym P K ρ 1 (Sym.diag (fd Z ρ I)) →
      IsSym P K ρ 1 (Sym.diag (fd Z ρ (un I))) →
      IsCell ρ B₁ → IsCell ρ B₂ →
      Tame P 𝒞.r₀ ρ B₁ (Sym.diag (fd Z ρ I)) →
      Tame P 𝒞.r₀ ρ B₂ (Sym.diag (fd Z ρ (un I))) →
        ‖𝒞.op ρ B₂ (Sym.diag (fd Z ρ (un I))) U₁ - atomF Em hφ K₂ ρ (un I) G₁‖ ≤
          ‖𝒞.op ρ B₁ (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ := by
  obtain ⟨L₁', h1⟩ := op_local 𝒞 K
  obtain ⟨L₂', h2⟩ := 𝒞.component K
  refine ⟨max L₁' L₂', fun ρ hρ L₁ K₂ Z Y₁ b Λ φ hφ I B₁ B₂ U U₁ G G₁ hB_eq hU₁ hG₁ hsym₁ hsym₂ hB₁ hB₂ ht₁ ht₂ => ?_⟩
  have hρ1' : L₁' ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2' : L₂' ≤ ρ := (le_max_right _ _).trans hρ
  set d₁ := 𝒞.op ρ B₁ (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G
  set d₂ := 𝒞.op ρ B₂ (Sym.diag (fd Z ρ (un I))) U₁ - atomF Em hφ K₂ ρ (un I) G₁
  have hloc_diag : ∀ {J : Idx} (B : Reg J) (f : ∀ (w : J.W) (n : ℕ), (Fin n → J.ι w) → (Fin n → Pt) → ℂ)
      (v : T.Fam J) (z : J.W),
      IsSym P K ρ 1 (Sym.diag f) → IsCell ρ B → Tame P 𝒞.r₀ ρ B (Sym.diag f) →
      𝒞.op ρ B (Sym.diag f) v z = 𝒞.op ρ B (Sym.diag f) (T.famSingle J z (v z)) z := by
    intro J B f v z hΨ hB ht
    classical
    exact h1 ρ hρ1' B (Sym.diag f) 1 hΨ hB ht z v (T.famSingle J z (v z)) fun w => by
      by_cases hw : w = z
      · subst hw
        exact Or.inl (lp.single_apply_self (E := fun w : J.W => T.HH (J.ι w)) 2 w (v w)).symm
      · exact Or.inr fun n o t l => by unfold Sym.diag; exact dite_eq_right hw
  have h_on_emb : ∀ x : (un I).W, ‖d₂ (embCoarse L₁ ρ x)‖ ≤ ‖d₁ x‖ := by
    rintro ⟨w, a⟩
    have hU_eq : U₁ (embCoarse L₁ ρ ⟨w, a⟩) = U ⟨w, a⟩ := by
      rw [hU₁ (embCoarse L₁ ρ ⟨w, a⟩)]
      exact ite_eq_left rfl
    have hG_eq : G₁ (embCoarse L₁ ρ ⟨w, a⟩) = G ⟨w, a⟩ := by
      rw [hG₁ (embCoarse L₁ ρ ⟨w, a⟩)]
      exact ite_eq_left rfl
    have hcomp_eq : (Sym.diag (fd Z ρ (un I))).component (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩) =
        (Sym.diag (fd Z ρ I)).component ⟨w, a⟩ ⟨w, a⟩ := by
      funext u₁ u₂ n o t l
      change Sym.diag (fd Z ρ (un I)) (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩) n o t l =
        Sym.diag (fd Z ρ I) ⟨w, a⟩ ⟨w, a⟩ n o t l
      by_cases h5 : o = t ∧ Function.Surjective o
      · obtain ⟨rfl, ho⟩ := h5
        exact (diag_self (fd Z ρ (un I)) (embCoarse L₁ ρ ⟨w, a⟩) o ho l).trans
          ((fd_un_eq Z ρ (embCoarse L₁ ρ ⟨w, a⟩) n o l).trans
            (diag_self (fd Z ρ I) ⟨w, a⟩ o ho l).symm)
      · have e1 : Sym.diag (fd Z ρ (un I)) (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩) n o t l = 0 := by
          by_contra hne
          obtain ⟨h6, h7⟩ := diag_ne hne
          exact h5 ⟨eq_of_heq (Sigma.mk.inj_iff.1 h6).2, h7⟩
        have e2 : Sym.diag (fd Z ρ I) ⟨w, a⟩ ⟨w, a⟩ n o t l = 0 := by
          by_contra hne
          obtain ⟨h6, h7⟩ := diag_ne hne
          exact h5 ⟨eq_of_heq (Sigma.mk.inj_iff.1 h6).2, h7⟩
        exact e1.trans e2.symm
    have hB_fn : (fun _ : (Idx.single (I.ι w)).W => B₂ (embCoarse L₁ ρ ⟨w, a⟩)) =
        (fun _ : (Idx.single (I.ι w)).W => B₁ ⟨w, a⟩) := funext fun _ => hB_eq ⟨w, a⟩
    have hU_fn : T.famSingle (Idx.single (I.ι w)) () (U₁ (embCoarse L₁ ρ ⟨w, a⟩)) =
        T.famSingle (Idx.single (I.ι w)) () (U ⟨w, a⟩) :=
      congrArg (T.famSingle (Idx.single (I.ι w)) ()) hU_eq
    have hop_mid :
        𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w))
          (fun _ => B₂ (embCoarse L₁ ρ ⟨w, a⟩))
          ((Sym.diag (fd Z ρ (un I))).component (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩))
          (T.famSingle (Idx.single (I.ι w)) () (U₁ (embCoarse L₁ ρ ⟨w, a⟩))) () =
        𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w))
          (fun _ => B₁ ⟨w, a⟩)
          ((Sym.diag (fd Z ρ I)).component ⟨w, a⟩ ⟨w, a⟩)
          (T.famSingle (Idx.single (I.ι w)) () (U ⟨w, a⟩)) () :=
      (congrArg (fun B' => 𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w)) B'
          ((Sym.diag (fd Z ρ (un I))).component (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩))
          (T.famSingle (Idx.single (I.ι w)) () (U₁ (embCoarse L₁ ρ ⟨w, a⟩))) ()) hB_fn).trans
        ((congrArg (fun Ψ' => 𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w)) (fun _ => B₁ ⟨w, a⟩) Ψ'
            (T.famSingle (Idx.single (I.ι w)) () (U₁ (embCoarse L₁ ρ ⟨w, a⟩))) ()) hcomp_eq).trans
          (congrArg (fun v' => 𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w)) (fun _ => B₁ ⟨w, a⟩)
            ((Sym.diag (fd Z ρ I)).component ⟨w, a⟩ ⟨w, a⟩) v' ()) hU_fn))
    have hop_lhs : 𝒞.op ρ B₂ (Sym.diag (fd Z ρ (un I))) U₁ (embCoarse L₁ ρ ⟨w, a⟩) =
        𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w))
          (fun _ => B₂ (embCoarse L₁ ρ ⟨w, a⟩))
          ((Sym.diag (fd Z ρ (un I))).component (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩))
          (T.famSingle (Idx.single (I.ι w)) () (U₁ (embCoarse L₁ ρ ⟨w, a⟩))) () :=
      (hloc_diag B₂ (fd Z ρ (un I)) U₁ (embCoarse L₁ ρ ⟨w, a⟩) hsym₂ hB₂ ht₂).trans
        (h2 ρ hρ2' B₂ (Sym.diag (fd Z ρ (un I))) 1 (embCoarse L₁ ρ ⟨w, a⟩) (embCoarse L₁ ρ ⟨w, a⟩)
          (U₁ (embCoarse L₁ ρ ⟨w, a⟩)) hsym₂ hB₂ ht₂)
    have hop_rhs : 𝒞.op ρ B₁ (Sym.diag (fd Z ρ I)) U ⟨w, a⟩ =
        𝒞.op ρ (I := Idx.single (I.ι w)) (J := Idx.single (I.ι w))
          (fun _ => B₁ ⟨w, a⟩)
          ((Sym.diag (fd Z ρ I)).component ⟨w, a⟩ ⟨w, a⟩)
          (T.famSingle (Idx.single (I.ι w)) () (U ⟨w, a⟩)) () :=
      (hloc_diag B₁ (fd Z ρ I) U ⟨w, a⟩ hsym₁ hB₁ ht₁).trans
        (h2 ρ hρ2' B₁ (Sym.diag (fd Z ρ I)) 1 ⟨w, a⟩ ⟨w, a⟩ (U ⟨w, a⟩) hsym₁ hB₁ ht₁)
    have hop_eq : 𝒞.op ρ B₂ (Sym.diag (fd Z ρ (un I))) U₁ (embCoarse L₁ ρ ⟨w, a⟩) =
        𝒞.op ρ B₁ (Sym.diag (fd Z ρ I)) U ⟨w, a⟩ :=
      hop_lhs.trans (hop_mid.trans hop_rhs.symm)
    have hd_eq : d₂ (embCoarse L₁ ρ ⟨w, a⟩) = d₁ ⟨w, a⟩ :=
      congrArg₂ HSub.hSub hop_eq (congrArg (atom Em φ K₂ ρ a) hG_eq)
    exact le_of_eq (congrArg Norm.norm hd_eq)
  have h_off_emb : ∀ z : (un (un I)).W, z.1.2 ≠ coarse L₁ ρ z.2 → ‖d₂ z‖ ≤ 0 := fun z hb => by
    have hU0 : U₁ z = 0 := by rw [hU₁ z]; exact ite_eq_right hb
    have hG0 : G₁ z = 0 := by rw [hG₁ z]; exact ite_eq_right hb
    have hop0 : 𝒞.op ρ B₂ (Sym.diag (fd Z ρ (un I))) U₁ z = 0 := by
      rw [hloc_diag B₂ (fd Z ρ (un I)) U₁ z hsym₂ hB₂ ht₂, hU0, map_zero, map_zero]
      rfl
    have hat0 : atomF Em hφ K₂ ρ (un I) G₁ z = 0 :=
      (congrArg (atom Em φ K₂ ρ z.2) hG0).trans (map_zero _)
    have hd0 : d₂ z = 0 := (congrArg₂ HSub.hSub hop0 hat0).trans (sub_zero 0)
    rw [hd0, norm_zero]
  refine OG.norm_le_of_sqLe ((sqLe_liftCoarse L₁ ρ (OG.sqLe_norm d₁)).mono (fun z => ⟨norm_nonneg _, ?_⟩) le_rfl)
  split_ifs with hb
  · have hz : z = embCoarse L₁ ρ ⟨z.1.1, z.2⟩ := by
      rcases z with ⟨⟨w, b⟩, a₀⟩; dsimp only [embCoarse] at hb ⊢; rw [hb]
    rw [hz]
    exact h_on_emb ⟨z.1.1, z.2⟩
  · exact h_off_emb z hb

end

end IsingCompleteness.Fin6.Tight
