-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyMain

/-!
# Scalar products of localized vectors with cut vectors

`t` lives on a region `Z` that lies, with some room, over a set `X` of the plane. Then `t` does not notice the restriction of a state to `X`, and it is orthogonal to `F (1 - E_X) h` up to an exponentially small error, also if further cuts follow.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### One component -/

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]
variable {m Y Λ d e Λ' d' e' : ℝ} {ψ ψ' : ℝ → ℝ} {n₁ : ℕ} {ε s R : ℝ} {Ψ : Set (ℝ → ℝ)}

/-- A vector over `X` is almost orthogonal to `(1 - E_X) h`. -/
theorem inner_off (X : Set (ι × Plane)) (f h : S.KK ω ι) : ‖⟪f, h - S.KE ω X h⟫_ℂ‖ ≤ out X f * ‖h‖ := by
  have e : ⟪f, h - S.KE ω X h⟫_ℂ = ⟪f - S.KE ω X f, h⟫_ℂ := by rw [inner_sub_right, inner_sub_left, KE_inner]
  rw [e]
  exact norm_inner_le_norm _ _

theorem cutH_back_inner (hm : 0 < m) (hψ : IsCut m Y Λ d e ψ) (t : T.HH ι) (g : S.KK ω ι) : ⟪t, cutH T ψ ι (Em.back ι g)⟫_ℂ = ⟪Em.emb ι (cutH T ψ ι t), g⟫_ℂ := by
  rw [← cutH_inner hm hψ, ← inner_conj_symm, back_inner, inner_conj_symm]

variable (hQ : QlAt S ω n₁ ε s R Ψ) (hι : Fintype.card ι ≤ n₁) (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ) (hψ' : IsCut m Y Λ' d' e' ψ') (hΨ' : ψ' ∈ Ψ)
  (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m)
include hQ hι hψ hΨ hIn hω hm

/-- `t` is almost orthogonal to `F (1 - E_X) h`. -/
theorem perp_one {Z X : Set (ι × Plane)} (hZ : InBalls R Z) (hZX : nbhd s Z ⊆ X) (t : T.HH ι) (h : S.KK ω ι) :
    ‖⟪t, cutH T ψ ι (Em.back ι (h - S.KE ω X h))⟫_ℂ‖ ≤ (ε * ‖t‖ + out Z (Em.emb ι t)) * ‖h‖ := by
  rw [cutH_back_inner Em hm hψ]
  exact (inner_off X _ h).trans (mul_le_mul_of_nonneg_right ((out_mono hZX _).trans (out_cutH hQ hι hψ hΨ Em hIn hω hm hZ t)) (norm_nonneg _))

include hψ' hΨ' in
/-- The same after a further part has been taken. -/
theorem perp_two {Z X : Set (ι × Plane)} (G : ℕ → Set Plane) (X' : Set (ι × Plane)) (k : ℕ) (hZ : InBalls (R - (k + 3) * s) Z) (hZX : nbhd ((k + 4) * s) Z ⊆ X) (t : T.HH ι) (h : S.KK ω ι) :
    ‖⟪t, cutH T ψ' ι (Em.back ι (S.KE ω X' (wK S ω ι G k (Em.emb ι (cutH T ψ ι (Em.back ι (h - S.KE ω X h)))))))⟫_ℂ‖ ≤ 8 * 3 ^ k * (ε * ‖t‖ + out Z (Em.emb ι t)) * ‖h‖ := by
  have hs := hQ.s_nonneg
  have hks : 0 ≤ (k : ℝ) * s := by positivity
  have hε := hQ.ε_nonneg
  set f₁ := Em.emb ι (cutH T ψ' ι t) with hf₁
  have hf₁n : ‖f₁‖ ≤ ‖t‖ := by rw [hf₁, (Em.emb ι).norm_map]; exact cutH_norm_le hψ' t
  set H := wK S ω ι (fun j => G (k - 1 - j)) k (S.KE ω X' f₁) with hH
  have hHn : ‖H‖ ≤ ‖t‖ := (wK_norm_le _ _ _).trans ((KE_apply_le _ _).trans hf₁n)
  have e1 : ⟪t, cutH T ψ' ι (Em.back ι (S.KE ω X' (wK S ω ι G k (Em.emb ι (cutH T ψ ι (Em.back ι (h - S.KE ω X h)))))))⟫_ℂ = ⟪Em.back ι H, cutH T ψ ι (Em.back ι (h - S.KE ω X h))⟫_ℂ := by
    rw [cutH_back_inner Em hm hψ', ← KE_inner, ← inner_conj_symm, wK_adjoint, inner_conj_symm, back_inner]
  rw [e1, cutH_back_inner Em hm hψ]
  refine (inner_off X _ h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- the localization of `F back H`
  have a1 : out (nbhd s Z) f₁ ≤ ε * ‖t‖ + out Z (Em.emb ι t) := out_cutH hQ hι hψ' hΨ' Em hIn hω hm (hZ.mono subset_rfl (by linarith)) t
  have hZ₁ : InBalls (R - (k + 2) * s) (nbhd s Z) := hZ.nbhd.mono subset_rfl (by linarith)
  have a2 := out_KE' hQ hι (hZ₁.mono subset_rfl (by linarith) : InBalls R (nbhd s Z)) X' f₁
  have hZ₂ : InBalls (R - (k + 1) * s) (nbhd s (nbhd s Z)) := hZ₁.nbhd.mono subset_rfl (by linarith)
  have a3 := out_wK hQ hι (fun j => G (k - 1 - j)) k (hZ₂.mono subset_rfl (by linarith) : InBalls (R - k * s) (nbhd s (nbhd s Z))) (S.KE ω X' f₁)
  have hZ₃ : InBalls (R - s) (nbhd (k * s) (nbhd s (nbhd s Z))) := hZ₂.nbhd.mono subset_rfl (by linarith)
  have a4 := out_cutH_back hQ hι hψ hΨ Em hIn hω hm (hZ₃.mono subset_rfl (by linarith) : InBalls R (nbhd (k * s) (nbhd s (nbhd s Z)))) H
  have hsub : nbhd s (nbhd (k * s) (nbhd s (nbhd s Z))) ⊆ X := by
    refine Set.Subset.trans ?_ hZX
    refine (nbhd_mono le_rfl (nbhd_mono le_rfl (nbhd_nbhd _ _ _))).trans ((nbhd_mono le_rfl (nbhd_nbhd _ _ _)).trans ((nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl)))
  refine (out_mono hsub _).trans (a4.trans ?_)
  have b1 : ε * ‖f₁‖ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_left hf₁n hε
  have b2 : ε * ‖S.KE ω X' f₁‖ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_left ((KE_apply_le _ _).trans hf₁n) hε
  have b3 : ε * ‖H‖ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_left hHn hε
  have b4 : 0 ≤ ε * ‖t‖ := mul_nonneg hε (norm_nonneg _)
  have b5 := out_nonneg Z (Em.emb ι t)
  have b6 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have b7 : 0 ≤ ε * ‖S.KE ω X' f₁‖ := mul_nonneg hε (norm_nonneg _)
  have b8 : out (nbhd s (nbhd s Z)) (S.KE ω X' f₁) + ε * ‖S.KE ω X' f₁‖ ≤ 7 * (ε * ‖t‖ + out Z (Em.emb ι t)) := by linarith
  have b9 := mul_le_mul_of_nonneg_left b8 (by positivity : (0 : ℝ) ≤ 3 ^ k)
  have b10 : ε * ‖t‖ ≤ 3 ^ k * (ε * ‖t‖ + out Z (Em.emb ι t)) := by nlinarith
  change ε * ‖H‖ + out _ H ≤ _
  have b11 : out (nbhd (k * s) (nbhd s (nbhd s Z))) H ≤ 3 ^ k * (out (nbhd s (nbhd s Z)) (S.KE ω X' f₁) + ε * ‖S.KE ω X' f₁‖) := by linarith
  linarith

/-- `t` does not notice the restriction of an occupied vector with small energies to `X`. -/
theorem pair_one (hmT : m = T.m) (hd : m ≤ d) {Y' : ℝ} (hY : Y' ≤ d) {Z X : Set (ι × Plane)} (hZ : InBalls R Z) (hZX : nbhd s Z ⊆ X) (t y u : T.HH ι) (hy : T.Occupied y) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y') u) :
    ‖⟪t, y - cutH T ψ ι (Em.back ι (S.KE ω X (Em.emb ι y)))⟫_ℂ‖ ≤ ‖t‖ * (2 * ‖y - u‖) + (ε * ‖t‖ + out Z (Em.emb ι t)) * ‖y‖ := by
  have e : y - cutH T ψ ι (Em.back ι (S.KE ω X (Em.emb ι y))) = -(cutH T ψ ι y - y) + cutH T ψ ι (Em.back ι (Em.emb ι y - S.KE ω X (Em.emb ι y))) := by
    rw [map_sub, map_sub, back_emb]; abel
  rw [e, inner_add_right, inner_neg_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (cutH_sub_le hm hmT hψ hd hY y u hy hu) (norm_nonneg _))
  · have := perp_one Em hQ hι hψ hΨ hIn hω hm hZ hZX t (Em.emb ι y)
    rwa [(Em.emb ι).norm_map] at this

end one

/-! ### Families -/

section fam
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

theorem inner_le_sq {I : Idx} {t v : T.Fam I} {a b : I.W → ℝ} {α β : ℝ} (h : ∀ w, ‖⟪t w, v w⟫_ℂ‖ ≤ a w * b w) (ha : SqLe a α) (hb : SqLe b β) : ‖⟪t, v⟫_ℂ‖ ≤ α * β := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) t v
  refine le_of_tendsto h1.norm (Eventually.of_forall fun s => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => h w).trans ?_)
  refine le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq s a b).trans ?_) (mul_nonneg ha.1 hb.1)
  rw [mul_pow]
  exact mul_le_mul (ha.2 s) (hb.2 s) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- The scalar products at the error scale `L`. -/
structure PairAt (c L : ℝ) : Prop where
  pair : ∀ (I : Idx) (Z : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (X : Set Plane) (t y : T.Fam I) (Y₁ Y' q q' : ℝ), GoodCut P L ψ d e → Y' ≤ d → (∀ w, InBalls (R₃ L) (Z w)) → (∀ w, nbhd (L ^ (1 / 5 : ℝ)) (Z w) ⊆ ov _ X) →
    IsState Em c L Y₁ q Z t → (∃ B, IsState Em c L Y' q' B y) → ‖⟪t, y - gpF Em ψ G X 0 y⟫_ℂ‖ ≤ q * q' * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))
  perp : ∀ (I : Idx) (Z : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (G : ℕ → Set Plane) (i : ℕ) (t x : T.Fam I) (Y₁ q : ℝ), GoodCut P L ψ d e → (∀ w, InBalls (R₃ L) (Z w)) → (∀ w, nbhd (L ^ (1 / 5 : ℝ)) (Z w) ⊆ ov _ (G i)) →
    IsState Em c L Y₁ q Z t → ‖⟪t, gwF Em ψ G (i + 1) x⟫_ℂ‖ ≤ q * ‖x‖ * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))
  perp₂ : ∀ (I : Idx) (Z : Reg I) (ψ ψ' : ℝ → ℝ) (d e d' e' : ℝ) (G G' : ℕ → Set Plane) (X : Set Plane) (i k : ℕ) (t x : T.Fam I) (Y₁ q : ℝ), GoodCut P L ψ d e → GoodCut P L ψ' d' e' → k ≤ P.grids → (∀ w, InBalls (R₃ L) (Z w)) →
    (∀ w, nbhd (L ^ (1 / 4 : ℝ)) (Z w) ⊆ ov _ (G i)) → IsState Em c L Y₁ q Z t → ‖⟪t, gpF Em ψ' G' X k (gwF Em ψ G (i + 1) x)⟫_ℂ‖ ≤ q * ‖x‖ * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

set_option maxHeartbeats 2000000 in
-- one long proof with many constants
theorem pair_at {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, PairAt (P := P) Em c L := by
  have hm := P.m_pos
  have hYm := P.Y_large
  have hYp := P_Y_pos P
  set K₀ : ℝ := 8 * 3 ^ P.grids + 3 with hK₀
  have hK3 : (1 : ℝ) ≤ 3 ^ P.grids := one_le_pow₀ (by norm_num)
  filter_upwards [ql_at (ω := ω) T hIn.lattice hω P.m P.Y hm hYm P.n₀, num_at (2 * P.n₀ + 3) one_pos P.n₀, exp_abs K₀ hc] with L hQ hnum habs
  obtain ⟨hL1, n1, n2, -⟩ := hnum
  have hL0 : 0 < L := by linarith
  set s := L ^ (1 / 5 : ℝ) with hs
  have hs0 : 0 ≤ s := hQ.s_nonneg
  set ε := Real.exp (-(L ^ (1 / 12 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set E := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set E' := Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) with hE'
  have hgr : ((P.grids : ℕ) : ℝ) = 2 * P.n₀ + 3 := by unfold CalcParam.grids; push_cast; ring
  have hn0 : (0 : ℝ) ≤ P.n₀ := Nat.cast_nonneg _
  have hR3R : R₃ L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := by
    have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
    exact Real.exp_le_exp.2 (by linarith)
  have hK0 : 0 ≤ K₀ := by positivity
  have hsum : ∀ {I : Idx} {Z : Reg I} {t : T.Fam I} {Y₁ q : ℝ}, IsState Em c L Y₁ q Z t → SqLe (fun w => ε * ‖t w‖ + out (Z w) (Em.emb _ (t w))) (ε * q + q * E) := fun ht =>
    (((isState_iff Em).1 ht).2.2.1.smul hε0.le).add ((isState_iff Em).1 ht).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro I Z ψ d e G X t y Y₁ Y' q q' ⟨Λ, hΛ, hψ, hd, hde, he⟩ hY hZ hZX ht ⟨B, hy⟩
    have he0 : 0 ≤ e := by linarith
    obtain ⟨hy1, ⟨u, hu, hyu⟩, hy3, -⟩ := (isState_iff Em).1 hy
    have ht3 := ((isState_iff Em).1 ht).2.2.1
    have hq := ht3.1
    have hq' := hy3.1
    -- the vector is the sum of a small one and of one that is almost orthogonal
    set v₁ : T.Fam I := y - gpF Em ψ G X 0 y with hv₁
    have key : ∀ w, ‖⟪t w, v₁ w⟫_ℂ‖ ≤ ‖t w‖ * (2 * ‖y w - u w‖) + (ε * ‖t w‖ + out (Z w) (Em.emb _ (t w))) * ‖y w‖ := fun w => by
      have e1 : v₁ w = y w - cutH T ψ (I.ι w) (Em.back _ (S.KE ω (ov _ X) (Em.emb _ (y w)))) := by
        rw [hv₁, lp.coeFn_sub, Pi.sub_apply, gpF_ap Em hψ]; rfl
      rw [e1]
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · exact pair_one Em hQ hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hIn hω hm hmT hd hY ((hZ w).mono subset_rfl hR3R) (hZX w) (t w) (y w) (u w) (hy1 w) (hu w)
      · have h1 : ∀ x, cutH T ψ (I.ι w) x = 0 := cutH_many hm hmT hψ (n₀_many P he hw) he0
        have h2 := cutH_sub_le hm hmT hψ hd hY (y w) (u w) (hy1 w) (hu w)
        rw [h1, zero_sub, norm_neg] at h2
        rw [h1, sub_zero]
        refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (le_add_of_nonneg_right ?_))
        exact mul_nonneg (add_nonneg (by positivity) (out_nonneg _ _)) (norm_nonneg _)
    -- square sums of a product in two parts
    have h1 := lp.hasSum_inner (𝕜 := ℂ) t v₁
    have h2 : ‖⟪t, v₁⟫_ℂ‖ ≤ q * (2 * (q' * E)) + (ε * q + q * E) * q' := by
      refine le_of_tendsto h1.norm (Eventually.of_forall fun r => ?_)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => key w).trans ?_)
      rw [Finset.sum_add_distrib]
      have cs : ∀ {a b : I.W → ℝ} {α β : ℝ}, SqLe a α → SqLe b β → ∑ w ∈ r, a w * b w ≤ α * β := fun {a b α β} ha hb => by
        refine le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq r a b).trans ?_) (mul_nonneg ha.1 hb.1)
        rw [mul_pow]
        exact mul_le_mul (ha.2 r) (hb.2 r) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      exact add_le_add (cs ht3 (hyu.smul zero_le_two)) (cs (hsum ht) hy3)
    refine h2.trans ?_
    calc q * (2 * (q' * E)) + (ε * q + q * E) * q' = q * q' * (3 * E + ε) := by ring
      _ ≤ q * q' * (K₀ * (E + ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq hq')
          rw [hK₀]; nlinarith [mul_pos hE0 (by positivity : (0 : ℝ) < 3 ^ P.grids), mul_pos hε0 (by positivity : (0 : ℝ) < 3 ^ P.grids)]
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (mul_nonneg hq hq')
  · rintro I Z ψ d e G i t x Y₁ q ⟨Λ, hΛ, hψ, hd, hde, he⟩ hZ hZX ht
    have he0 : 0 ≤ e := by linarith
    have hq := ((isState_iff Em).1 ht).2.2.1.1
    refine (inner_le_sq (fun w => ?_) (hsum ht) (sqLe_norm x)).trans ?_
    · rw [gwF_ap Em hψ, wK_succ]
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · refine (perp_one Em hQ hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hIn hω hm ((hZ w).mono subset_rfl hR3R) (hZX w) (t w) _).trans ?_
        refine mul_le_mul_of_nonneg_left ((wK_norm_le _ _ _).trans_eq ((Em.emb _).norm_map _)) (add_nonneg (by positivity) (out_nonneg _ _))
      · rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, inner_zero_right, norm_zero]
        exact mul_nonneg (add_nonneg (by positivity) (out_nonneg _ _)) (norm_nonneg _)
    · calc (ε * q + q * E) * ‖x‖ = q * ‖x‖ * (E + ε) := by ring
        _ ≤ q * ‖x‖ * (K₀ * (E + ε)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq (norm_nonneg _))
            exact le_mul_of_one_le_left (by positivity) (by rw [hK₀]; linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left habs (mul_nonneg hq (norm_nonneg _))
  · rintro I Z ψ ψ' d e d' e' G G' X i k t x Y₁ q ⟨Λ, hΛ, hψ, hd, hde, he⟩ ⟨Λ', hΛ', hψ', hd', hde', he'⟩ hk hZ hZX ht
    have he0 : 0 ≤ e := by linarith
    have he0' : 0 ≤ e' := by linarith
    have hq := ((isState_iff Em).1 ht).2.2.1.1
    have hk4 : ((k : ℝ) + 4) * s ≤ L ^ (1 / 4 : ℝ) := by
      have h1 : (k : ℝ) ≤ P.grids := by exact_mod_cast hk
      push_cast at n1
      rw [hgr] at h1
      nlinarith
    have hk3 : R₃ L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) - (k + 3) * s := by
      have h1 : (k : ℝ) ≤ P.grids := by exact_mod_cast hk
      push_cast at n2
      rw [hgr] at h1
      unfold R₃; nlinarith
    refine (inner_le_sq (fun w => ?_) ((hsum ht).smul (show (0 : ℝ) ≤ 8 * 3 ^ k by positivity)) (sqLe_norm x)).trans ?_
    · rw [gpF_ap Em hψ', gwF_ap Em hψ, wK_succ]
      by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
      · refine (perp_two Em hQ hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hψ' ⟨Λ', d', e', hΛ', hψ'⟩ hIn hω hm G' (ov _ X) k ((hZ w).mono subset_rfl hk3) ((nbhd_mono hk4 subset_rfl).trans (hZX w)) (t w) _).trans ?_
        exact mul_le_mul_of_nonneg_left ((wK_norm_le _ _ _).trans_eq ((Em.emb _).norm_map _)) (mul_nonneg (by positivity) (add_nonneg (by positivity) (out_nonneg _ _)))
      · rw [cutH_many hm hmT hψ' (n₀_many P he' hw) he0', inner_zero_right, norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (out_nonneg _ _))) (norm_nonneg _)
    · have h3 : (3 : ℝ) ^ k ≤ 3 ^ P.grids := pow_le_pow_right₀ (by norm_num) hk
      calc 8 * 3 ^ k * (ε * q + q * E) * ‖x‖ = q * ‖x‖ * (8 * 3 ^ k * (E + ε)) := by ring
        _ ≤ q * ‖x‖ * (K₀ * (E + ε)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (mul_nonneg hq (norm_nonneg _))
            rw [hK₀]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left habs (mul_nonneg hq (norm_nonneg _))

end fam

end IsingCompleteness.Asm
