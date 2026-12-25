-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalLocFam
public import IsingCompleteness.Slow.FinalTightCell
public import IsingCompleteness.Slow.FinalTightSmall

/-!
# Helper lemmas and proof of `exists_le_step` for `FinalUncutGlue`
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Operations on states and single-component symbols -/

theorem isSym_comp_single {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J}
    (h : IsSym P K L A Ψ) (w : I.W) (z : J.W) : IsSym P K L A (Ψ.component w z) where
  scale_pos := h.scale_pos
  amp := h.amp
  perm _ _ n π o t l := h.perm w z n π o t l
  smooth _ _ n o t := h.smooth w z n o t
  row N _ n o l hl s := by
    classical
    have h1 : ∑ u ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l ≤ ∑ _u ∈ ({()} : Finset Unit), ∑ t, symDeriv L N (Ψ w z n o t) l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun u _ => Finset.mem_singleton.2 (by cases u; rfl))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => symDeriv_nonneg _ _ _ _
    rw [Finset.sum_singleton] at h1
    have h2 := h.row N w n o l hl {z}
    rw [Finset.sum_singleton] at h2
    exact h1.trans h2
  col N _ n t l hl s := by
    classical
    have h1 : ∑ u ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l ≤ ∑ _u ∈ ({()} : Finset Unit), ∑ o, symDeriv L N (Ψ w z n o t) l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun u _ => Finset.mem_singleton.2 (by cases u; rfl))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => symDeriv_nonneg _ _ _ _
    rw [Finset.sum_singleton] at h1
    have h2 := h.col N z n t l hl {w}
    rw [Finset.sum_singleton] at h2
    exact h1.trans h2
  merge _ _ := h.merge w z
  occupied _ _ := h.occupied w z
  sep _ _ := h.sep w z

theorem tame_comp_single {r L : ℝ} {I J : Idx} {B : Reg I} {Ψ : Sym I J}
    (h : Tame P r L B Ψ) (w : I.W) (z : J.W) :
    Tame P r L (I := Idx.single (I.ι w)) (fun _ => B w) (Ψ.component w z) := by
  obtain ⟨ζ, hζ⟩ := h
  exact ⟨fun _ => ζ z, fun _ _ n o t l hl h0 hin => hζ w z n o t l hl h0 hin⟩

/-- The difference of two states on the same regions is a state with the sum of the sizes. -/
theorem isState_sub {I : Idx} {c L Y' q₁ q₂ : ℝ} {B : Reg I} {v₁ v₂ : T.Fam I}
    (h₁ : IsState Em c L Y' q₁ B v₁) (h₂ : IsState Em c L Y' q₂ B v₂) :
    IsState Em c L Y' (q₁ + q₂) B (v₁ - v₂) := by
  obtain ⟨o₁, ⟨u₁, e₁, d₁⟩, n₁, t₁⟩ := (OG.isState_iff Em).1 h₁
  obtain ⟨o₂, ⟨u₂, e₂, d₂⟩, n₂, t₂⟩ := (OG.isState_iff Em).1 h₂
  refine (OG.isState_iff Em).2 ⟨fun w => ?_, ⟨u₁ - u₂, fun w => ?_, ?_⟩, ?_, ?_⟩
  · change T.occ (v₁ w - v₂ w) = v₁ w - v₂ w
    rw [map_sub, o₁ w, o₂ w]
  · intro g hg h0
    change cfc g (T.stepH (I.ι w)) (u₁ w - u₂ w) = 0
    rw [map_sub, e₁ w g hg h0, e₂ w g hg h0, sub_zero]
  · refine (d₁.add d₂).mono (fun w => ⟨norm_nonneg _, ?_⟩) (le_of_eq (by ring))
    change ‖(v₁ w - v₂ w) - (u₁ w - u₂ w)‖ ≤ ‖v₁ w - u₁ w‖ + ‖v₂ w - u₂ w‖
    have e : (v₁ w - v₂ w) - (u₁ w - u₂ w) = (v₁ w - u₁ w) - (v₂ w - u₂ w) := by abel
    rw [e]; exact norm_sub_le _ _
  · refine (n₁.add n₂).mono (fun w => ⟨norm_nonneg _, norm_sub_le (v₁ w) (v₂ w)⟩) le_rfl
  · refine (t₁.add t₂).mono (fun w => ⟨OG.out_nonneg _ _, ?_⟩) (le_of_eq (by ring))
    unfold OG.out
    change ‖Em.emb _ (v₁ w - v₂ w) - S.KE ω (B w) (Em.emb _ (v₁ w - v₂ w))‖ ≤ _
    have e : Em.emb _ (v₁ w - v₂ w) - S.KE ω (B w) (Em.emb _ (v₁ w - v₂ w)) =
        (Em.emb _ (v₁ w) - S.KE ω (B w) (Em.emb _ (v₁ w))) -
        (Em.emb _ (v₂ w) - S.KE ω (B w) (Em.emb _ (v₂ w))) := by
      simp only [map_sub]; abel
    rw [e]; exact norm_sub_le _ _

/-- Multiplying each component of a state by a scalar of norm at most `1` preserves `IsState`. -/
theorem exists_smul_state {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I}
    (hv : IsState Em c L Y' q B v) (α : I.W → ℂ) (hα : ∀ w, ‖α w‖ ≤ 1) :
    ∃ v' : T.Fam I, (∀ w, v' w = α w • v w) ∧ IsState Em c L Y' q B v' := by
  obtain ⟨ho, ⟨u, he, hd⟩, hn, ht⟩ := (OG.isState_iff Em).1 hv
  have h1 : ∀ (z : T.Fam I) w, ‖α w • z w‖ ≤ ‖z w‖ := fun z w => by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα w)
  obtain ⟨v', hv'⟩ := OG.exists_fam (fun w => α w • v w) ((OG.sqLe_norm v).mono (fun w => ⟨norm_nonneg _, h1 v w⟩) le_rfl)
  obtain ⟨u', hu'⟩ := OG.exists_fam (fun w => α w • u w) ((OG.sqLe_norm u).mono (fun w => ⟨norm_nonneg _, h1 u w⟩) le_rfl)
  refine ⟨v', hv', (OG.isState_iff Em).2 ⟨fun w => ?_, ⟨u', fun w => ?_, ?_⟩, ?_, ?_⟩⟩
  · change T.occ (v' w) = v' w
    rw [hv' w, map_smul, ho w]
  · intro g hg h0
    rw [hu' w, (cfc g (T.stepH (I.ι w))).map_smul, he w g hg h0, smul_zero]
  · refine hd.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl
    rw [hv' w, hu' w, ← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hα w)
  · refine hn.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl
    rw [hv' w]; exact h1 v w
  · refine ht.mono (fun w => ⟨OG.out_nonneg _ _, ?_⟩) le_rfl
    unfold OG.out
    rw [hv' w, map_smul, map_smul, ← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hα w)

theorem norm_psi_le (Z : Cut) (ρ lam : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (p a : ι → ℤ × ℤ) :
    ‖(psi Z ρ lam p a : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := psi_sq_sum Z ρ lam a {p}
  rw [Finset.sum_singleton] at h
  exact (abs_le_of_sq_le_sq' (by simpa only [sq_abs, one_pow] using h) zero_le_one).2

/-- Multiplying a symbol by a componentwise scalar `α w` of norm at most `1` preserves `IsSym`. -/
theorem isSym_mul_src {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Θ : Sym I J}
    (h : IsSym P K L A Θ) (hL1 : 1 ≤ L) (α : I.W → ℂ) (hα : ∀ w, ‖α w‖ ≤ 1) :
    IsSym P (mulB (fun N => |K N|) fun N => |if N = 0 then (1 : ℝ) else 0|) L A
      (fun w z n o t l => Θ w z n o t l * α w) := by
  have h1 := isSym_mulf h hL1 (M := fun N => if N = 0 then 1 else 0) zero_le_one
    (g := fun w _ _ _ _ _ => α w)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun w _ _ _ _ _ _ _ => (DB.const (α w) 0).mono fun N => by
      rw [one_mul]
      split_ifs with hN
      · exact hα w
      · exact le_rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  rwa [mul_one] at h1

/-- Moving a componentwise scalar `α w` from the family `v` into the symbol `Θ`, when only finitely many source components contribute to each target. -/
theorem exists_op_smul_src (𝒞 : Calculus Em P) (K : ℕ → ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Θ : Sym I J) (A : ℝ) (α : I.W → ℂ) (v v_α : T.Fam I),
      1 ≤ L → IsSym P K L A Θ → IsCell L B → Tame P 𝒞.r₀ L B Θ →
      (∀ w, ‖α w‖ ≤ 1) → (∀ w, v_α w = α w • v w) →
      (∀ z : J.W, ∃ s : Finset I.W, ∀ w, w ∉ s → v w = 0 ∨ ∀ n o t l, Θ w z n o t l = 0) →
        𝒞.op L B Θ v_α = 𝒞.op L B (fun w z n o t l => Θ w z n o t l * α w) v := by
  let K' : ℕ → ℝ := mulB (fun N => |K N|) fun N => |if N = 0 then (1 : ℝ) else 0|
  obtain ⟨L₁, hfs1⟩ := op_finsum 𝒞 K
  obtain ⟨L₂, hfs2⟩ := op_finsum 𝒞 K'
  obtain ⟨L₃, hcp1⟩ := 𝒞.component K
  obtain ⟨L₄, hcp2⟩ := 𝒞.component K'
  obtain ⟨L₅, hsm⟩ := 𝒞.smul K
  refine ⟨max (max L₁ L₂) (max L₃ (max L₄ L₅)),
    fun L hL I J B Θ A α v v_α hL1 hΘ hB ht hα hv_α hfin => ?_⟩
  have b1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have b2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have b3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b4 : L₄ ≤ L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have b5 : L₅ ≤ L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  set Θ_α : Sym I J := fun w z n o t l => Θ w z n o t l * α w
  have hΘ_α : IsSym P K' L A Θ_α := isSym_mul_src hΘ hL1 α hα
  have ht_α : Tame P 𝒞.r₀ L B Θ_α := by
    obtain ⟨ζ, hζ⟩ := ht
    exact ⟨ζ, fun w z n o t l hl h0 => hζ w z n o t l hl (left_ne_zero_of_mul h0)⟩
  refine lp.ext (funext fun z => ?_)
  obtain ⟨s, hs⟩ := hfin z
  rw [hfs1 L b1 B Θ A hΘ hB ht z v_α s (fun w hw => (hs w hw).imp (fun h0 => by rw [hv_α w, h0, smul_zero]) id),
    hfs2 L b2 B Θ_α A hΘ_α hB ht_α z v s (fun w hw => (hs w hw).imp id fun h0 n o t l => by dsimp only [Θ_α]; rw [h0 n o t l, zero_mul])]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e1 : T.famSingle I w (v_α w) = α w • T.famSingle I w (v w) := by
    rw [hv_α w]; exact (T.famSingle I w).toLinearMap.map_smul (α w) (v w)
  have e2 : 𝒞.op L B Θ (α w • T.famSingle I w (v w)) z = α w • (𝒞.op L B Θ (T.famSingle I w (v w)) z) := by
    rw [map_smul]; rfl
  rw [e1, e2, hcp1 L b3 B Θ A w z (v w) hΘ hB ht, hcp2 L b4 B Θ_α A w z (v w) hΘ_α hB ht_α]
  have hcell_w : IsCell (I := Idx.single (I.ι w)) L (fun _ => B w) := fun _ => hB w
  have hsm_w := hsm L b5 (fun _ => B w) (α w) (Θ.component w z) A
    (isSym_comp_single hΘ w z) hcell_w (tame_comp_single ht w z)
  have hcomp_eq : (fun u₁ u₂ n o t l => α w * (Θ.component w z) u₁ u₂ n o t l) = Θ_α.component w z := by
    funext _ _ n o t l; exact mul_comm (α w) _
  rw [hcomp_eq] at hsm_w
  rw [hsm_w]
  rfl

/-! ### Proof of `exists_le_step` -/

theorem sq_le_add_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 ≤ b ^ 2 + c ^ 2) :
    a ≤ b + c := by
  refine (pow_le_pow_iff_left₀ ha (add_nonneg hb hc) two_ne_zero).1 (h.trans ?_)
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have e : (b + c) ^ 2 = b ^ 2 + c ^ 2 + 2 * (b * c) := by ring
  linarith only [hbc, e]

set_option maxHeartbeats 1000000 in
/-- Core version of `exists_le_step` for any region `B_un : Reg (un I)` with `InBalls (C₃ * ρ) B_un`. -/
theorem exists_le_step_core (𝒞 : Calculus Em P) (_hIn : LimitInputs T) (_hω : (ω : Filter ℕ) ≤ atTop) (_hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (_hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r) (D_lam : ℕ) :
    ∃ (Cle L₀ : ℝ), 0 ≤ Cle ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B_un : Reg (un I)),
      InBalls (C₃ * ρ) B_un →
      let lam : ℝ := ρ ^ (2 / 3 : ℝ)
      ∀ (M : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ)) (Y : T.Fam (un (un I))) (U_un F_psi : T.Fam (un I)) (Y' q : ℝ),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y →
        (∀ x, ((M x).card : ℝ) ≤ lam ^ D_lam) →
        (∀ x, ∀ a ∈ M x, cellB 2 lam a ⊆ nbhd (3 * lam) (B_un x)) →
        IsState Em r lam Y' q (cellR 2 lam M) Y →
        (∀ x a, a ∉ M x → Y ⟨x, a⟩ = 0) →
        IsSum M Y U_un →
        IsState Em r lam Y' q B_un U_un →
        (∀ x, F_psi x = ∑ a ∈ M x, (psi Z ρ lam x.2 a : ℂ) • Y ⟨x, a⟩) →
        IsState Em r lam Y' q B_un F_psi →
          ‖𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U_un - F_psi‖ ≤
            Cle * q * ρ ^ (-(P.δ / 12)) := by
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, hZ.sep, hZ.c_le]
  have hc_pos := hZ.c_pos
  obtain ⟨K_one, h_one⟩ := exists_one_consts hZ
  obtain ⟨M_sp, K_sp, R_sp, hR_sp, hS⟩ := exists_split_consts hZ.farH hZ.sep
  obtain ⟨M_fd, hM_fd⟩ := exists_splitSym_DB hZ.farH
  let R₁ : ℕ := ⌈C⌉₊ + 2
  let Rs : ℕ := R₁ + ⌈2 * (2 : ℝ)⌉₊ + 2
  let R_sm : ℝ := ((R₁ + Rs : ℕ) : ℝ)
  obtain ⟨M_sm, hM_sm⟩ := exists_small hZ R_sm
  let K_c1 : ℕ → ℝ := mulB (fun N => |K_one N|) fun N => |M_fd N|
  let K_sh0 : ℕ → ℝ := fun N => cnt P Rs * |K_one N|
  let K_sh1 : ℕ → ℝ := fun N => cnt P Rs * |K_c1 N|
  let K_psi : ℕ → ℝ := mulB (fun N => |K_sh0 N|) fun N => |if N = 0 then (1 : ℝ) else 0|
  let K_diff : ℕ → ℝ := mulB (fun N => |K_sh0 N|) fun N => |M_sm N|
  let K_all : ℕ → ℝ := fun N => |K_one N| + |K_c1 N| + |K_sh0 N| + |K_sh1 N| + |K_psi N| + |K_diff N|
  have hk_one : ∀ N, K_one N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [le_abs_self (K_one N), abs_nonneg (K_c1 N), abs_nonneg (K_sh0 N), abs_nonneg (K_sh1 N), abs_nonneg (K_psi N), abs_nonneg (K_diff N)]
  have hk_c1 : ∀ N, K_c1 N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), le_abs_self (K_c1 N), abs_nonneg (K_sh0 N), abs_nonneg (K_sh1 N), abs_nonneg (K_psi N), abs_nonneg (K_diff N)]
  have hk_sh0 : ∀ N, K_sh0 N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_c1 N), le_abs_self (K_sh0 N), abs_nonneg (K_sh1 N), abs_nonneg (K_psi N), abs_nonneg (K_diff N)]
  have hk_sh1 : ∀ N, K_sh1 N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_c1 N), abs_nonneg (K_sh0 N), le_abs_self (K_sh1 N), abs_nonneg (K_psi N), abs_nonneg (K_diff N)]
  have hk_psi : ∀ N, K_psi N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_c1 N), abs_nonneg (K_sh0 N), abs_nonneg (K_sh1 N), le_abs_self (K_psi N), abs_nonneg (K_diff N)]
  have hk_diff : ∀ N, K_diff N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_c1 N), abs_nonneg (K_sh0 N), abs_nonneg (K_sh1 N), abs_nonneg (K_psi N), le_abs_self (K_diff N)]
  -- Calculus constants
  obtain ⟨C_sc, L_sc, hscale⟩ := 𝒞.scale K_one r hr 1
  obtain ⟨L_td, htd⟩ := Tame.diag P 𝒞.r₀ hr0.le
  obtain ⟨c_loc, hc_loc, hloc₀⟩ := 𝒞.localize K_one r hr
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc₀ 1
  obtain ⟨L_abs, _, habs⟩ := exists_absorb C_loc c_loc hc_loc
  let r₁ : ℝ := min r (c_loc / 2)
  have hr₁ : 0 < r₁ := lt_min hr (half_pos hc_loc)
  obtain ⟨C_sn, L_sn, hC_sn0, _, hsn⟩ := split_norm 𝒞 hZ.farH hZ.sep r₁ hr₁
  obtain ⟨C_nm, L_nm, hnorm⟩ := 𝒞.norm_le K_all
  obtain ⟨C_cmp, L_cmp, hcomp⟩ := 𝒞.comp K_all r hr
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K_all r hr 1
  obtain ⟨C_cs1, L_cs1, hC_cs1, _, hcs1⟩ := exists_cells_sharp 𝒞 hr1 K_c1 hr 2 R₁ D_lam
  obtain ⟨C_cs0, L_cs0, hC_cs0, _, hcs0⟩ := exists_cells_sharp 𝒞 hr1 K_one hr 2 R₁ D_lam
  obtain ⟨L_smul_src, hsmul_src⟩ := exists_op_smul_src 𝒞 K_sh0
  obtain ⟨L_add, hadd⟩ := 𝒞.add K_all
  obtain ⟨L_sm, hsm_op⟩ := 𝒞.smul K_all
  obtain ⟨L_eR, _, heR⟩ := exists_scale_le_exp (max 2 (max (R₁ : ℝ) (R_sp : ℝ)))
  -- Asymptotics for ρ and lam = ρ^(2/3)
  obtain ⟨L_asy1, hasy1⟩ := eventually_atTop.1
    ((Spc.asy' 1 one_pos (show (0 : ℝ) < 1 / 60 by norm_num)).and
      (Spc.asy' 1 one_pos (show (0 : ℝ) < 1 / 150 by norm_num)))
  obtain ⟨L_rp, hrp⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_gt_atTop (2 * R_sm / c))
  let M_lam : ℝ := max (max 1 (Real.exp 4))
    (max (max L_sc L_td) (max (max L_loc L_abs) (max (max L_sn L_nm)
      (max (max L_cmp L_reg) (max (max L_cs1 L_cs0) (max L_smul_src (max L_add (max L_sm L_eR))))))))
  obtain ⟨L_mlam, hmlam⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).eventually_ge_atTop M_lam)
  let C_S : ℝ := |K_all 0| + |C_nm| + 1
  let q_fac : ℝ := |C_loc| + 2
  let Cle : ℝ := |C_sc| + |C_loc| + C_S * |C_loc| + Real.sqrt C_sn * q_fac +
    |C_cmp| + |C_reg| + C_cs1 + C_cs0 + C_S
  let L₀ : ℝ := max (max 3 (|C₃| + 3)) (max L_asy1 (max L_rp L_mlam))
  refine ⟨Cle, L₀, by positivity, (le_max_left _ _).trans (le_max_left _ _),
    fun ρ hρ I B_un hBun_balls => ?_⟩
  intro lam M Y U_un F_psi Y' q hY'0 hY' hM_card hM_sub hY_st hY_out hU_sum hU_st hF_eq hF_st
  have hρ3 : 3 ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have hρC₃ : |C₃| + 3 ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have hρasy : L_asy1 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρrp : L_rp ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have hρmlam : L_mlam ≤ ρ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ3]
  have hq0 : 0 ≤ q := (norm_nonneg U_un).trans hU_st.norm
  have hlamM : M_lam ≤ lam := hmlam ρ hρmlam
  have mL := (le_max_left _ _).trans hlamM
  have mR := (le_max_right _ _).trans hlamM
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans mL
  have hlame4 : Real.exp 4 ≤ lam := (le_max_right _ _).trans mL
  have hlam0 : 0 < lam := by linarith only [hlam1]
  have hlamρ : lam ≤ ρ := (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)).trans_eq (Real.rpow_one ρ)
  have hlam_sc : L_sc ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans mR
  have hlam_td : L_td ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans mR
  have mRR := (le_max_right _ _).trans mR
  have hlam_loc : L_loc ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans mRR
  have hlam_abs : L_abs ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans mRR
  have mRRR := (le_max_right _ _).trans mRR
  have hlam_sn : L_sn ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans mRRR
  have hlam_nm : L_nm ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans mRRR
  have mRRRR := (le_max_right _ _).trans mRRR
  have hlam_cmp : L_cmp ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans mRRRR
  have hlam_reg : L_reg ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans mRRRR
  have mRRRRR := (le_max_right _ _).trans mRRRR
  have hlam_cs1 : L_cs1 ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans mRRRRR
  have hlam_cs0 : L_cs0 ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans mRRRRR
  have mRRRRRR := (le_max_right _ _).trans mRRRRR
  have hlam_ss : L_smul_src ≤ lam := (le_max_left _ _).trans mRRRRRR
  have hlam_add : L_add ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans mRRRRRR
  have hlam_sm : L_sm ≤ lam := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans mRRRRRR
  have hlam_eR : L_eR ≤ lam := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans mRRRRRR
  -- Powers and exponents
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
      linarith only [h11]
    nlinarith only [h8, h9, P.δ_pos]
  have hp_lam1 : lam ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 12)) := by
    have e1 : lam ^ (-(1 : ℝ)) = ρ ^ (-(2 / 3 : ℝ)) := by
      dsimp only [lam]; rw [← Real.rpow_mul hρ0.le]; norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ1])
  have hp_lam2 : lam ^ (-(1 / 2 : ℝ)) ≤ ρ ^ (-(P.δ / 12)) := by
    have e1 : lam ^ (-(1 / 2 : ℝ)) = ρ ^ (-(1 / 3 : ℝ)) := by
      dsimp only [lam]; rw [← Real.rpow_mul hρ0.le]; norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ1])
  have hp_lam4 : lam ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(P.δ / 12)) := by
    have e1 : lam ^ (-(1 / 4 : ℝ)) = ρ ^ (-(1 / 6 : ℝ)) := by
      dsimp only [lam]; rw [← Real.rpow_mul hρ0.le]; norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ1])
  have hp_ratio : lam / ρ ≤ ρ ^ (-(P.δ / 12)) := by
    have e1 : lam / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
      dsimp only [lam]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0]
      norm_num
    rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ1])
  have hPY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hYY : Y' ≤ P.Y := hY'.trans (by linarith only [hPY0])
  have hY1_le : (1 + 1 / Real.log lam) * Y' ≤ P.Y := by
    have hlog4 : 4 ≤ Real.log lam := (Real.le_log_iff_exp_le hlam0).2 hlame4
    have h1 : 1 + 1 / Real.log lam ≤ 5 / 4 := by
      have : 1 / Real.log lam ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
      linarith only [this]
    calc (1 + 1 / Real.log lam) * Y' ≤ (5 / 4) * (3 / 4 * P.Y) := mul_le_mul h1 hY' hY'0 (by norm_num)
      _ ≤ P.Y := by linarith only [hPY0]
  -- Regions B_un and B_pad := Reg.nbhd (3 * lam) B_un
  set B_pad : Reg (un I) := Reg.nbhd (3 * lam) B_un
  have hρ_exp60 : ρ ≤ Real.exp (lam ^ (1 / 40 : ℝ)) := by
    have h1 := (hasy1 ρ hρasy).1
    rw [Real.rpow_one, one_mul] at h1
    have e1 : lam ^ (1 / 40 : ℝ) = ρ ^ (1 / 60 : ℝ) := by
      dsimp only [lam]; rw [← Real.rpow_mul hρ0.le]; norm_num
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ρ ^ (1 / 60 : ℝ))).le
    rwa [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at h2
  have hC₃ρ_exp : C₃ * ρ + 3 * lam ≤ Real.exp (2 * lam ^ (1 / 100 : ℝ)) := by
    have h1 := (hasy1 ρ hρasy).2
    rw [Real.rpow_one, one_mul] at h1
    have e1 : lam ^ (1 / 100 : ℝ) = ρ ^ (1 / 150 : ℝ) := by
      dsimp only [lam]; rw [← Real.rpow_mul hρ0.le]; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ρ ^ (1 / 150 : ℝ))).le
    rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at h2
    have h3 : C₃ * ρ + 3 * lam ≤ ρ * ρ := by
      have c1 : C₃ + 3 ≤ ρ := by linarith [le_abs_self C₃]
      calc C₃ * ρ + 3 * lam ≤ C₃ * ρ + 3 * ρ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hlamρ (by norm_num : (0 : ℝ) ≤ 3))
        _ = (C₃ + 3) * ρ := by ring
        _ ≤ ρ * ρ := mul_le_mul_of_nonneg_right c1 hρ0.le
    calc C₃ * ρ + 3 * lam ≤ ρ * ρ := h3
      _ ≤ Real.exp (ρ ^ (1 / 150 : ℝ)) * Real.exp (ρ ^ (1 / 150 : ℝ)) := mul_le_mul h2 h2 hρ0.le (Real.exp_pos _).le
      _ = Real.exp (2 * lam ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add, e1]; congr 1; ring
  have hcell_un : IsCell lam B_un :=
    hBun_balls.isCell (le_trans (by linarith only [hlam0]) hC₃ρ_exp)
  have hcell_pad : IsCell lam B_pad :=
    (hBun_balls.nbhd (s := 3 * lam)).isCell hC₃ρ_exp
  have hsub_pad : ∀ x, B_un x ⊆ B_pad x := fun x p hp => ⟨p.2, hp, by rw [dist_self]; positivity⟩
  -- Step A: Calculus.scale from lam to ρ on Sym.diag (fd Z ρ I)
  have hsym_fd_lam : IsSym P K_one lam 1 (Sym.diag (fd Z ρ I)) := (h_one ρ lam I hlam1 hlamρ).2.2.2.2.2.1
  have hsym_fd_ρ : IsSym P K_one ρ 1 (Sym.diag (fd Z ρ I)) := (h_one ρ ρ I hρ1 le_rfl).2.2.2.2.2.1
  have hstepA := hscale lam hlam_sc ρ (un I) (un I) (Sym.diag (fd Z ρ I)) 1 B_un U_un Y' q
    hlamρ hρ_exp60 hsym_fd_lam hsym_fd_ρ hcell_un
    (fun M' hM'1 _ => htd M' (hlam_td.trans hM'1) (un I) B_un (fd Z ρ I)
      (hBun_balls.isCell ((le_trans (by linarith only [hlam0]) hC₃ρ_exp).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlam0.le hM'1 (by norm_num)) zero_le_two)))))
    hYY hU_st
  rw [Nat.cast_one] at hstepA
  -- Step B: Localize op lam B_un (Sym.diag fd) U_un and apply split_norm at scale lam
  set B_loc1 : Reg (un I) := Reg.nbhd (𝒞.r₀ * lam) B_un
  have hcell_loc1 : IsCell lam B_loc1 :=
    hcell_pad.mono fun _ _ ⟨p₁, hp₁, hd⟩ => ⟨p₁, hp₁, hd.trans (by nlinarith only [hr1, hlam0])⟩
  obtain ⟨u₁, hu₁_st, hu₁_err⟩ := hloc lam hlam_loc (un I) (un I) (Sym.diag (fd Z ρ I)) 1 B_un B_loc1 U_un Y' q
    hsym_fd_lam hcell_un hcell_loc1 hYY hU_st
    (fun x z n o t l _ h0 hin i => by
      obtain ⟨heq, _⟩ := IsingCompleteness.diag_ne h0
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq h1
      exact hin i)
  rw [Nat.cast_one] at hu₁_err
  have hu₁_pad : IsState Em r₁ lam ((1 + 1 / Real.log lam) * Y') ((|C_loc| + 1) * q) B_pad u₁ := by
    have hu₁_w : IsState Em (c_loc / 2) lam ((1 + 1 / Real.log lam) * Y') ((|C_loc| + 1) * q) B_pad u₁ := by
      refine hu₁_st.widen (fun x => ?_) ?_ ?_
      · rintro ⟨i, p⟩ ⟨p₁, ⟨p₂, hp₂, hd₂⟩, hd₁⟩
        refine ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans ((add_le_add hd₁ hd₂).trans ?_)⟩
        nlinarith only [hr1, hlam0]
      · refine hu₁_st.norm.trans ?_
        have : C_loc * 1 ≤ |C_loc| + 1 := by linarith [le_abs_self C_loc]
        exact mul_le_mul_of_nonneg_right this hq0
      · have hq1 : q ≤ (|C_loc| + 1) * q := le_mul_of_one_le_left hq0 (by linarith [abs_nonneg C_loc])
        calc C_loc * 1 * q * Real.exp (-(c_loc * lam ^ (1 / 20 : ℝ)))
            = q * (C_loc * Real.exp (-(c_loc * lam ^ (1 / 20 : ℝ)))) := by ring
          _ ≤ q * Real.exp (-(c_loc / 2 * lam ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left (habs lam hlam_abs) hq0
          _ ≤ (|C_loc| + 1) * q * Real.exp (-(c_loc / 2 * lam ^ (1 / 20 : ℝ))) :=
              mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    exact IsState.relax hu₁_w le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (min_le_right r (c_loc / 2)) (Real.rpow_nonneg hlam0.le _))
  have hF_pad : IsState Em r₁ lam ((1 + 1 / Real.log lam) * Y') q B_pad F_psi :=
    IsState.relax (hF_st.widen hsub_pad hF_st.norm le_rfl)
      (le_mul_of_one_le_left hY'0 (by
        have : 0 ≤ 1 / Real.log lam := one_div_nonneg.2 (Real.log_nonneg hlam1)
        linarith only [this]))
      le_rfl (mul_le_mul_of_nonneg_right (min_le_left r (c_loc / 2)) (Real.rpow_nonneg hlam0.le _))
  have hΔ₁_st : IsState Em r₁ lam ((1 + 1 / Real.log lam) * Y') (q_fac * q) B_pad (u₁ - F_psi) :=
    IsState.relax (isState_sub hu₁_pad hF_pad) le_rfl (le_of_eq (by simp only [q_fac]; ring)) le_rfl
  set Φ₀ : Sym (un I) (un I).split := Z.splitSym lam (un I)
  set S_lam := 𝒞.op lam B_pad Φ₀
  have hsn_app := hsn lam hlam_sn (un I) B_pad (u₁ - F_psi) ((1 + 1 / Real.log lam) * Y') (q_fac * q)
    hcell_pad hY1_le hΔ₁_st
  have hΔ₁_le : ‖u₁ - F_psi‖ ≤ ‖S_lam (u₁ - F_psi)‖ + Real.sqrt C_sn * (q_fac * q) * lam ^ (-(1 / 4 : ℝ)) := by
    refine sq_le_add_sqrt (norm_nonneg _) (norm_nonneg _) (by positivity) ?_
    have h1 := (abs_le.1 hsn_app).1
    have he2 : (Real.sqrt C_sn * (q_fac * q) * lam ^ (-(1 / 4 : ℝ))) ^ 2 =
        C_sn * lam ^ (-(1 / 2 : ℝ)) * (q_fac * q) ^ 2 := by
      have elam : (lam ^ (-(1 / 4 : ℝ))) ^ 2 = lam ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; norm_num
      calc (Real.sqrt C_sn * (q_fac * q) * lam ^ (-(1 / 4 : ℝ))) ^ 2
          = (Real.sqrt C_sn) ^ 2 * (lam ^ (-(1 / 4 : ℝ))) ^ 2 * (q_fac * q) ^ 2 := by ring
        _ = C_sn * lam ^ (-(1 / 2 : ℝ)) * (q_fac * q) ^ 2 := by rw [Real.sq_sqrt hC_sn0, elam]
    rw [he2]; linarith only [h1]
  -- Bounds on S_lam
  have hsym_Φ₀ : IsSym P K_one lam 1 Φ₀ := (h_one lam lam (un I) hlam1 le_rfl).1
  have heR_lam := heR lam hlam_eR
  have h100_lam : 0 ≤ lam ^ (1 / 100 : ℝ) := Real.rpow_nonneg hlam0.le _
  have htame_Φ₀_pad : Tame P 𝒞.r₀ lam B_pad Φ₀ :=
    (hS lam lam (un I) hlam1 le_rfl).1.tame hlam0 B_pad 𝒞.r₀ fun _ _ =>
      ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hlam0.le).trans heR_lam).trans
        (Real.exp_le_exp.2 (by linarith only [h100_lam]))
  have hdec_lam : lam ^ (-(P.δ / 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by have := P.δ_pos; linarith only [this])
  have hnorm_S : ‖S_lam‖ ≤ C_S := by
    have hsym_all := hsym_Φ₀.mono hk_one
    have h1 := hnorm lam hlam_nm (un I) (un I).split Φ₀ 1 (|K_all 0| * 1) B_pad
      hsym_all hcell_pad htame_Φ₀_pad hsym_all.supLE
    have a1 : C_nm * 1 * lam ^ (-(P.δ / 4)) ≤ |C_nm| := by
      calc C_nm * 1 * lam ^ (-(P.δ / 4)) ≤ |C_nm| * lam ^ (-(P.δ / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hlam0.le _)
        _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec_lam (abs_nonneg _)
        _ = |C_nm| := mul_one _
    simp only [C_S]; linarith only [h1, a1]
  set w_lam := 𝒞.op lam B_un (Sym.diag (fd Z ρ I)) U_un
  have hΔ_via_S : ‖w_lam - F_psi‖ ≤ ‖S_lam (w_lam - F_psi)‖ +
      (|C_loc| + C_S * |C_loc| + Real.sqrt C_sn * q_fac) * q * ρ ^ (-(P.δ / 12)) := by
    have hu1_b : ‖w_lam - u₁‖ ≤ |C_loc| * q * ρ ^ (-(P.δ / 12)) := by
      refine hu₁_err.trans ?_
      have c1 : C_loc * 1 ≤ |C_loc| := by linarith [le_abs_self C_loc]
      calc C_loc * 1 * q * lam ^ (-(1 : ℝ)) ≤ |C_loc| * q * lam ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hq0) (Real.rpow_nonneg hlam0.le _)
        _ ≤ |C_loc| * q * ρ ^ (-(P.δ / 12)) := mul_le_mul_of_nonneg_left hp_lam1 (by positivity)
    have hSu1_b : ‖S_lam (u₁ - w_lam)‖ ≤ C_S * |C_loc| * q * ρ ^ (-(P.δ / 12)) := by
      rw [norm_sub_rev] at hu1_b
      calc ‖S_lam (u₁ - w_lam)‖ ≤ C_S * ‖u₁ - w_lam‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _))
        _ ≤ C_S * (|C_loc| * q * ρ ^ (-(P.δ / 12))) := mul_le_mul_of_nonneg_left hu1_b (by positivity)
        _ = C_S * |C_loc| * q * ρ ^ (-(P.δ / 12)) := by ring
    have e1 : ‖w_lam - F_psi‖ ≤ ‖w_lam - u₁‖ + ‖u₁ - F_psi‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have e2 : ‖S_lam (u₁ - F_psi)‖ ≤ ‖S_lam (w_lam - F_psi)‖ + ‖S_lam (u₁ - w_lam)‖ := by
      have : u₁ - F_psi = (w_lam - F_psi) + (u₁ - w_lam) := by abel
      rw [this, map_add]; exact norm_add_le _ _
    have e3 : Real.sqrt C_sn * (q_fac * q) * lam ^ (-(1 / 4 : ℝ)) ≤
        Real.sqrt C_sn * q_fac * q * ρ ^ (-(P.δ / 12)) := by
      calc Real.sqrt C_sn * (q_fac * q) * lam ^ (-(1 / 4 : ℝ))
          = (Real.sqrt C_sn * q_fac * q) * lam ^ (-(1 / 4 : ℝ)) := by ring
        _ ≤ (Real.sqrt C_sn * q_fac * q) * ρ ^ (-(P.δ / 12)) :=
            mul_le_mul_of_nonneg_left hp_lam4 (by positivity)
    linarith only [e1, e2, e3, hΔ₁_le, hu1_b, hSu1_b]
  -- Step C: Bound ‖S_lam (w_lam - F_psi)‖ = ‖S_lam w_lam - S_lam F_psi‖
  set Φ₁ : Sym (un I) (un I).split := Φ₀.comp (Sym.diag (fd Z ρ I))
  have hΦ₁_eq : Φ₁ = fun x z n o t l => Φ₀ x z n o t l * fd Z ρ I x n o l := by
    funext x z n o t l
    exact comp_diag Φ₀ (fd Z ρ I) fun h0 => (lab_of_ne h0).choose_spec.2.2
  have hsym_Φ₁_c1 : IsSym P K_c1 lam 1 Φ₁ := by
    rw [hΦ₁_eq]
    have h1 := isSym_mulf hsym_Φ₀ hlam1 (M := M_fd) zero_le_one
      (g := fun x _ n o _ l => fd Z ρ I x n o l)
      (fun x _ n π o _ l => splitSym_perm hρ0 x.1 (unW x) n π o (fun c => unE x (o c)) l)
      (fun x _ n o _ l hl _ => by
        have hdb := hM_fd ρ lam I x.1 (unW x) n o (fun c => unE x (o c)) l hlam0 hlamρ hl
        exact hdb.mono fun N => by rw [one_mul])
      (fun x _ n n' π o _ l l' hπ hM' hl hd _ =>
        (h_one ρ ρ I hρ1 le_rfl).2.2.1.merge x.1 x n n' π o o l l' hπ hM' hl fun c₁ c₂ he =>
          (hd c₁ c₂ he).trans (mul_le_mul_of_nonneg_left hlamρ P.ε₀_pos.le))
    rwa [mul_one] at h1
  have htocut_Φ₀ : ToCut P K_one lam 1 R₁ Φ₀ :=
    ⟨hsym_Φ₀, fun _ _ _ _ _ _ h0 => (lab_of_ne h0).choose,
      fun _ _ _ _ _ l hl h0 c => ((hZ.farH.near hlam0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 c).trans
        (by simp only [R₁]; push_cast; linarith [Nat.le_ceil C])⟩
  have htocut_Φ₁ : ToCut P K_c1 lam 1 R₁ Φ₁ :=
    ⟨hsym_Φ₁_c1,
      fun x z n o t l h0 => htocut_Φ₀.src x z n o t l (left_ne_zero_of_mul (by rwa [hΦ₁_eq] at h0)),
      fun x z n o t l hl h0 c => htocut_Φ₀.near x z n o t l hl (left_ne_zero_of_mul (by rwa [hΦ₁_eq] at h0)) c⟩
  have g2 : 2 * lam ≤ Real.exp (2 * lam ^ (1 / 100 : ℝ)) :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hlam0.le).trans heR_lam).trans
      (Real.exp_le_exp.2 (by linarith only [h100_lam]))
  have gR₁ : (R₁ : ℝ) * lam ≤ Real.exp (3 * lam ^ (1 / 100 : ℝ)) :=
    ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlam0.le).trans heR_lam).trans
      (Real.exp_le_exp.2 (by linarith only [h100_lam]))
  -- Step C1: S_lam w_lam -> op lam B_cell (sharp Rs Φ₁) Y
  have hc1_comp := hcomp lam hlam_cmp (un I) (un I) (un I).split (Sym.diag (fd Z ρ I)) Φ₀ 1 1 B_un B_pad U_un Y' q
    (hsym_fd_lam.mono hk_one) (hsym_Φ₀.mono hk_one) hcell_un hcell_pad hYY hU_st
    (fun x x' n o t l _ h0 hin i => by
      obtain ⟨heq, _⟩ := IsingCompleteness.diag_ne h0
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq h1
      rintro ⟨j, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hj : j = o i := congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hj; subst hp0_eq
      obtain ⟨p₁, hp₁, hp₀₁⟩ := hin i
      refine ⟨p₁, hp₁, (dist_triangle p (toPlane (l i).2.2) p₁).trans ((add_le_add hp₀2 hp₀₁).trans ?_)⟩
      nlinarith only [hr1, hlam0])
    htame_Φ₀_pad
  have hc1_reg := hreg lam hlam_reg (un I) (un I).split Φ₁ 1 B_un B_pad U_un Y' q
    (hsym_Φ₁_c1.mono hk_c1) hcell_un hcell_pad (htocut_Φ₁.tame gR₁ B_un _) (htocut_Φ₁.tame gR₁ B_pad _)
    hYY hU_st (hU_st.widen hsub_pad hU_st.norm le_rfl)
  rw [Nat.cast_one] at hc1_reg
  have hc1_cs := hcs1 lam hlam_cs1 (un I) B_pad Φ₁ 1 Y' q M Y U_un
    htocut_Φ₁ hcell_pad hM_card hM_sub hYY hY_st hY_out hU_sum
  -- Step C2: S_lam F_psi -> op lam B_cell Ψ_psi Y
  set B_cell : Reg (un (un I)) := cellR 2 lam M
  have hcell_Bcell : IsCell lam B_cell := isCell_cellR M g2
  let α_psi : (un (un I)).W → ℂ := fun y => (psi Z ρ lam y.1.2 y.2 : ℂ)
  have hα_psi : ∀ y, ‖α_psi y‖ ≤ 1 := fun y => norm_psi_le Z ρ lam y.1.2 y.2
  obtain ⟨Y_psi, hY_psi_ap, hY_psi_st⟩ := exists_smul_state hY_st α_psi hα_psi
  have hY_psi_out : ∀ x a, a ∉ M x → Y_psi ⟨x, a⟩ = 0 := fun x a ha => by
    rw [hY_psi_ap, hY_out x a ha, smul_zero]
  have hF_sum : IsSum M Y_psi F_psi := fun x => by
    rw [hF_eq x]; exact Finset.sum_congr rfl fun a _ => (hY_psi_ap ⟨x, a⟩).symm
  have hc2_cs := hcs0 lam hlam_cs0 (un I) B_pad Φ₀ 1 Y' q M Y_psi F_psi
    htocut_Φ₀ hcell_pad hM_card hM_sub hYY hY_psi_st hY_psi_out hF_sum
  have hsym_sh0 : IsSym P K_sh0 lam 1 (sharp Rs Φ₀) := isSym_sharp hsym_Φ₀ hlam1 Rs
  have htame_sh0 : Tame P 𝒞.r₀ lam B_cell (sharp Rs Φ₀) := tame_sharp htocut_Φ₀ gR₁ Rs B_cell 𝒞.r₀
  set Ψ_psi : Sym (un (un I)) (un I).split := fun y z n o t l => sharp Rs Φ₀ y z n o t l * α_psi y
  have hop_psi_eq : 𝒞.op lam B_cell (sharp Rs Φ₀) Y_psi = 𝒞.op lam B_cell Ψ_psi Y := by
    refine hsmul_src lam hlam_ss B_cell (sharp Rs Φ₀) 1 α_psi Y Y_psi hlam1 hsym_sh0 hcell_Bcell htame_sh0
      hα_psi hY_psi_ap fun z => ?_
    refine ⟨(M z.1).map ⟨fun a => (⟨z.1, a⟩ : (un (un I)).W), fun a a' e => eq_of_heq (Sigma.mk.inj_iff.1 e).2⟩,
      fun ⟨x, a⟩ hy => ?_⟩
    by_cases hx : x = z.1
    · subst hx
      exact Or.inl (hY_out _ a fun ha => hy (Finset.mem_map.2 ⟨a, ha, rfl⟩))
    · exact Or.inr fun n o t l => by_contra fun h0 =>
        hx (htocut_Φ₀.src x z n o t l fun h' => h0 (by unfold sharp mask; simp only [h', ite_self]))
  rw [hop_psi_eq] at hc2_cs
  -- Step C3: Difference op lam B_cell (sharp Rs Φ₁) Y - op lam B_cell Ψ_psi Y = op lam B_cell Ψ_diff Y
  set Ψ_diff : Sym (un (un I)) (un I).split :=
    fun y z n o t l => sharp Rs Φ₀ y z n o t l * (fd Z ρ I y.1 n o l - α_psi y)
  have hsym_diff : IsSym P K_diff lam (lam / ρ) Ψ_diff := by
    have h1 := isSym_mulf hsym_sh0 hlam1 (M := M_sm) (div_nonneg hlam0.le hρ0.le)
      (g := fun y _ n o _ l => fd Z ρ I y.1 n o l - α_psi y)
      (fun y _ n π o _ l =>
        congrArg (· - α_psi y) ((h_one ρ ρ I hρ1 le_rfl).2.2.1.perm y.1.1 y.1 n π o o l))
      (fun y z n o t l hl hfreq => by
        have ho : Function.Surjective o := by
          obtain ⟨l', hl'⟩ := hfreq.exists
          have hne : Φ₀ y.1 z n o t l' ≠ 0 := fun h2 => hl' (by unfold sharp mask; simp only [h2, ite_self])
          exact (lab_of_ne hne).choose_spec.2.2
        have hsmall : 2 * R_sm * lam < c * ρ := by
          have hgt : 2 * R_sm / c < ρ ^ (1 / 3 : ℝ) := hrp ρ hρrp
          have hmul : (2 * R_sm / c) * (c * lam) < ρ ^ (1 / 3 : ℝ) * (c * lam) :=
            mul_lt_mul_of_pos_right hgt (mul_pos hc_pos hlam0)
          have elhs : (2 * R_sm / c) * (c * lam) = 2 * R_sm * lam := by field_simp
          have erhs : ρ ^ (1 / 3 : ℝ) * (c * lam) = c * ρ := by
            dsimp only [lam]
            calc ρ ^ (1 / 3 : ℝ) * (c * ρ ^ (2 / 3 : ℝ))
                = c * (ρ ^ (1 / 3 : ℝ) * ρ ^ (2 / 3 : ℝ)) := by ring
              _ = c * ρ ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← Real.rpow_add hρ0]
              _ = c * ρ := by norm_num
          rwa [elhs, erhs] at hmul
        have hnear_sm : ∀ i, ‖lam⁻¹ • (l i).2.2 - ptZ (y.2 (o i))‖ ≤ R_sm := fun i => by
          have hnearP : nearP Rs y z n o t := by
            by_contra hnot
            obtain ⟨l', hl'⟩ := hfreq.exists
            exact hl' (congrFun (mask_neg (I := un (un I)) (J := (un I).split) (p := nearP Rs) hnot) l')
          have hfreq₀ : ∃ᶠ l' in nhds l, Φ₀ y.1 z n o t l' ≠ 0 :=
            hfreq.mono fun l' hl' h2 => hl' (by unfold sharp mask; simp only [h2, ite_self])
          have k1 : ‖lam⁻¹ • (l i).2.2 - ptZ (z.2.2 (t i))‖ ≤ (R₁ : ℝ) :=
            (splitSym_near hZ.farH hlam0 hl hfreq₀ i).trans
              (by simp only [R₁]; push_cast; linarith [Nat.le_ceil C])
          have k2 : ‖ptZ (z.2.2 (t i)) - ptZ (y.2 (o i))‖ ≤ (Rs : ℝ) := hnearP i
          have e : lam⁻¹ • (l i).2.2 - ptZ (y.2 (o i)) =
              (lam⁻¹ • (l i).2.2 - ptZ (z.2.2 (t i))) + (ptZ (z.2.2 (t i)) - ptZ (y.2 (o i))) := by abel
          rw [e]
          refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
          simp only [R_sm]; push_cast; ring
        exact hM_sm ρ lam I y.1 y.2 n o l ho hlam0 hlamρ hsmall hl hnear_sm)
      (fun y _ n n' π o _ l l' hπ hM' hl hd _ =>
        congrArg (· - α_psi y) ((h_one ρ ρ I hρ1 le_rfl).2.2.1.merge y.1.1 y.1 n n' π o o l l' hπ hM' hl fun c₁ c₂ he =>
          (hd c₁ c₂ he).trans (mul_le_mul_of_nonneg_left hlamρ P.ε₀_pos.le)))
    rwa [one_mul] at h1
  have htame_diff : Tame P 𝒞.r₀ lam B_cell Ψ_diff := by
    obtain ⟨ζ, hζ⟩ := htame_sh0
    exact ⟨ζ, fun y z n o t l hl h0 => hζ y z n o t l hl (left_ne_zero_of_mul h0)⟩
  have hsym_psi : IsSym P K_psi lam 1 Ψ_psi := isSym_mul_src hsym_sh0 hlam1 α_psi hα_psi
  have htame_psi : Tame P 𝒞.r₀ lam B_cell Ψ_psi := by
    obtain ⟨ζ, hζ⟩ := htame_sh0
    exact ⟨ζ, fun y z n o t l hl h0 => hζ y z n o t l hl (left_ne_zero_of_mul h0)⟩
  have hop_sub_eq : 𝒞.op lam B_cell (sharp Rs Φ₁) Y - 𝒞.op lam B_cell Ψ_psi Y =
      𝒞.op lam B_cell Ψ_diff Y := by
    have hsum_sym : (fun y z n o t l => Ψ_diff y z n o t l + Ψ_psi y z n o t l) = sharp Rs Φ₁ := by
      funext y z n o t l
      have hsh1 : sharp Rs Φ₁ y z n o t l = sharp Rs Φ₀ y z n o t l * fd Z ρ I y.1 n o l := by
        unfold sharp mask
        rw [hΦ₁_eq]
        split_ifs <;> ring
      rw [hsh1]
      dsimp only [Ψ_diff, Ψ_psi]
      ring
    have hadd_eq := hadd lam hlam_add B_cell Ψ_diff Ψ_psi (lam / ρ) 1
      (hsym_diff.mono hk_diff) (hsym_psi.mono hk_psi) hcell_Bcell htame_diff htame_psi
    rw [hsum_sym] at hadd_eq
    rw [hadd_eq, _root_.add_apply, add_sub_cancel_right]
  have hc3_norm : ‖𝒞.op lam B_cell Ψ_diff Y‖ ≤ C_S * q * ρ ^ (-(P.δ / 12)) := by
    have hsym_all := hsym_diff.mono hk_diff
    have h1 := hnorm lam hlam_nm _ _ Ψ_diff (lam / ρ) (|K_all 0| * (lam / ρ)) B_cell
      hsym_all hcell_Bcell htame_diff hsym_all.supLE
    have h2 : ‖𝒞.op lam B_cell Ψ_diff‖ ≤ C_S * (lam / ρ) := by
      refine h1.trans ?_
      have hrat0 : 0 ≤ lam / ρ := div_nonneg hlam0.le hρ0.le
      have a1 : C_nm * (lam / ρ) * lam ^ (-(P.δ / 4)) ≤ |C_nm| * (lam / ρ) := by
        calc C_nm * (lam / ρ) * lam ^ (-(P.δ / 4))
            ≤ |C_nm| * (lam / ρ) * lam ^ (-(P.δ / 4)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hrat0) (Real.rpow_nonneg hlam0.le _)
          _ ≤ |C_nm| * (lam / ρ) * 1 := mul_le_mul_of_nonneg_left hdec_lam (by positivity)
          _ = |C_nm| * (lam / ρ) := mul_one _
      have a2 : |K_all 0| * (lam / ρ) + |C_nm| * (lam / ρ) ≤ C_S * (lam / ρ) := by
        simp only [C_S]
        have : |K_all 0| + |C_nm| ≤ |K_all 0| + |C_nm| + 1 := by linarith only
        nlinarith only [this, hrat0]
      linarith only [a1, a2]
    calc ‖𝒞.op lam B_cell Ψ_diff Y‖
        ≤ (C_S * (lam / ρ)) * ‖Y‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (C_S * (lam / ρ)) * q := mul_le_mul_of_nonneg_left hY_st.norm (by positivity)
      _ = C_S * q * (lam / ρ) := by ring
      _ ≤ C_S * q * ρ ^ (-(P.δ / 12)) := mul_le_mul_of_nonneg_left hp_ratio (by positivity)
  -- Assemble all bounds
  have hS_diff : ‖S_lam (w_lam - F_psi)‖ ≤
      (|C_cmp| + |C_reg| + C_cs1 + C_cs0 + C_S) * q * ρ ^ (-(P.δ / 12)) := by
    rw [map_sub]
    have e : S_lam w_lam - S_lam F_psi =
        (S_lam w_lam - 𝒞.op lam B_un Φ₁ U_un) +
        (𝒞.op lam B_un Φ₁ U_un - 𝒞.op lam B_pad Φ₁ U_un) +
        (𝒞.op lam B_pad Φ₁ U_un - 𝒞.op lam B_cell (sharp Rs Φ₁) Y) +
        (𝒞.op lam B_cell Ψ_diff Y) +
        (𝒞.op lam B_cell Ψ_psi Y - S_lam F_psi) := by
      rw [← hop_sub_eq]; abel
    rw [e]
    have b1 : ‖S_lam w_lam - 𝒞.op lam B_un Φ₁ U_un‖ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 12)) := by
      refine hc1_comp.trans ?_
      have c1 : C_cmp * 1 * 1 ≤ |C_cmp| := by linarith [le_abs_self C_cmp]
      calc C_cmp * 1 * 1 * q * lam ^ (-(1 / 2 : ℝ)) ≤ |C_cmp| * q * lam ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hq0) (Real.rpow_nonneg hlam0.le _)
        _ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 12)) := mul_le_mul_of_nonneg_left hp_lam2 (by positivity)
    have b2 : ‖𝒞.op lam B_un Φ₁ U_un - 𝒞.op lam B_pad Φ₁ U_un‖ ≤ |C_reg| * q * ρ ^ (-(P.δ / 12)) := by
      refine hc1_reg.trans ?_
      have c1 : C_reg * 1 ≤ |C_reg| := by linarith [le_abs_self C_reg]
      calc C_reg * 1 * q * lam ^ (-(1 : ℝ)) ≤ |C_reg| * q * lam ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hq0) (Real.rpow_nonneg hlam0.le _)
        _ ≤ |C_reg| * q * ρ ^ (-(P.δ / 12)) := mul_le_mul_of_nonneg_left hp_lam1 (by positivity)
    have b3 : ‖𝒞.op lam B_pad Φ₁ U_un - 𝒞.op lam B_cell (sharp Rs Φ₁) Y‖ ≤ C_cs1 * q * ρ ^ (-(P.δ / 12)) := by
      refine hc1_cs.trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hp_lam1 (by positivity)
    have b5 : ‖𝒞.op lam B_cell Ψ_psi Y - S_lam F_psi‖ ≤ C_cs0 * q * ρ ^ (-(P.δ / 12)) := by
      rw [norm_sub_rev]
      refine hc2_cs.trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hp_lam1 (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) hc3_norm)) b5)).trans (le_of_eq ?_)
    ring
  have hstepA_b : ‖𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U_un - w_lam‖ ≤ |C_sc| * q * ρ ^ (-(P.δ / 12)) := by
    refine hstepA.trans ?_
    have c1 : C_sc * 1 ≤ |C_sc| := by linarith [le_abs_self C_sc]
    calc C_sc * 1 * q * lam ^ (-(1 : ℝ)) ≤ |C_sc| * q * lam ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hq0) (Real.rpow_nonneg hlam0.le _)
      _ ≤ |C_sc| * q * ρ ^ (-(P.δ / 12)) := mul_le_mul_of_nonneg_left hp_lam1 (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ w_lam _).trans
    ((add_le_add hstepA_b (hΔ_via_S.trans (add_le_add hS_diff le_rfl))).trans (le_of_eq ?_))
  simp only [Cle]; ring

end

end IsingCompleteness.Fin6.Tight
