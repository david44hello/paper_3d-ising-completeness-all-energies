-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyCross

/-!
# The adjoint of the sum over the grids

The image of a state that is good for the grid `k` is a state over the good set of this grid. So the other vector may be restricted to this grid, and there the adjoint is exact.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-! ### Differences of states -/

theorem _root_.IsingCompleteness.IsState.neg {Em : T.Embedding ω} {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y' q B v) : IsState Em c L Y' q B (-v) := by
  rw [isState_iff] at h ⊢
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := h
  have e1 : ∀ (x : T.Fam I) w, (-x) w = -(x w) := fun x w => rfl
  refine ⟨fun w => ?_, ⟨-u, fun w g hg h0 => ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; change T.occ _ = _; rw [map_neg, show T.occ (v w) = v w from h1 w]
  · rw [e1, map_neg, hu w g hg h0, neg_zero]
  · exact hvu.mono (fun w => ⟨norm_nonneg _, by rw [e1, e1, neg_sub_neg, norm_sub_rev]⟩) le_rfl
  · exact h3.mono (fun w => ⟨norm_nonneg _, by rw [e1, norm_neg]⟩) le_rfl
  · exact h4.mono (fun w => ⟨out_nonneg _ _, by rw [e1, map_neg]; unfold out; rw [map_neg, neg_sub_neg, norm_sub_rev]⟩) le_rfl

theorem _root_.IsingCompleteness.IsState.sub {Em : T.Embedding ω} {I : Idx} {c L Y' q q' : ℝ} {B : Reg I} {v v' : T.Fam I} (h : IsState Em c L Y' q B v) (h' : IsState Em c L Y' q' B v') : IsState Em c L Y' (q + q') B (v - v') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

/-! ### Numbers and cutoffs -/

/-- Cutoffs between two given energies are good at large scales. -/
theorem cut_between (P : CalcParam) (d e : ℝ) (hd : P.m ≤ d) (hde : d < e) (he : e ≤ 26 / 25 * P.Y) : ∃ ψ, ∀ᶠ L : ℝ in atTop, GoodCut P L ψ d e := by
  have hY := P_Y_pos P
  obtain ⟨A₀, hA₀, h⟩ := exists_cut P.m P.Y P.m_pos P.Y_large
  have hw : 0 < min (e - d) (P.Y / 100) := lt_min (by linarith) (by positivity)
  obtain ⟨ψ, hψ⟩ := h d (min (e - d) (P.Y / 100)) hd (by linarith) hw (min_le_right _ _)
  refine ⟨ψ, ?_⟩
  filter_upwards [small_pow (A₀ * (1 + 1 / min (e - d) (P.Y / 100)))] with L hL
  exact ⟨_, hL, ⟨hψ.gevrey, hψ.one_le, hψ.range, hψ.one, fun E hE => hψ.zero E (lt_of_le_of_lt (by have := min_le_left (e - d) (P.Y / 100); linarith) hE)⟩, hd, hde.le, by linarith⟩

/-- Points near a set. -/
theorem cthick_sub {X : Set Plane} {δ : ℝ} (hδ : 0 < δ) {p : Plane} (hp : p ∈ Metric.cthickening δ X) : ∃ z ∈ X, dist p z ≤ 2 * δ := by
  have h := Metric.cthickening_subset_thickening' (by linarith : 0 < 2 * δ) (by linarith : δ < 2 * δ) X hp
  obtain ⟨z, hz, h2⟩ := Metric.mem_thickening_iff.1 h
  exact ⟨z, hz, h2.le⟩

theorem step_le : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) ∧ 1000 * L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) ∧ L ^ (1 / 3 : ℝ) ≤ L ^ (7 / 20 : ℝ) ∧ 0 < L ^ (1 / 4 : ℝ) := by
  filter_upwards [third_at, eventually_ge_atTop 1] with L h1 h2
  exact ⟨h2, Real.rpow_le_rpow_of_exponent_le h2 (by norm_num), by linarith, Real.rpow_le_rpow_of_exponent_le h2 (by norm_num), by positivity⟩

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- A state that is good for the grid `k`: its operator is computed in this grid. -/
theorem in_grid (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A q E : ℝ) (x : T.Fam I) (k : ℕ), k < P.grids → IsSym P K L A Ψ →
    (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → E ≤ 41 / 40 * P.Y → IsState Em c L E q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x → IsState Em c L E q (cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ) / 7)) x →
      ‖opSum Em 𝒟 L B Ψ x - opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ x‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := sum_eq Em 𝒟 hIn hω hmT hEq K hc N
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, parts_at Em 𝒟 hIn hω hmT hc, rb_at, step_le] with L h hP hRb hst I J B Ψ A q E x k hk hΨ hB hT hE hx hxk
  have hP := hP L le_rfl
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith [hst.2.2.2.2])
  exact h L (𝒟.grid L k) I J B _ _ Ψ A q E x le_rfl (by linarith [hst.1]) (hP.fine k) (fun w => (hP.short _ _ k (hB4 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith))
    (tgt_short 𝒟 hIn hω hmT hT hk) hΨ hΨ hB hT (hT k hk).1 hE hx hxk

/-- **The image** of a state that is good for the grid `k`. -/
theorem image_state (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) : ∃ c' > 0, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A q E : ℝ) (x : T.Fam I) (k : ℕ) (X : Set Plane), k < P.grids → IsSym P K L A Ψ →
    (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → E ≤ 41 / 40 * P.Y → IsState Em c L E q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x → IsState Em c L E q ((cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ) / 7)).over X) x →
      ∃ r : T.Fam J, IsState Em c' L ((1 + 1 / (2 * Real.log L)) * E) (C * A * q) ((cellReg (𝒟.grid L k) (tl 𝒟 L k B Ψ) 0).over (Metric.cthickening (L ^ (1 / 4 : ℝ)) X)) r ∧
        ‖opSum Em 𝒟 L B Ψ x - r‖ ≤ C * A * q * L ^ (-(N : ℝ)) ∧ ‖opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ x - r‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨c', hc', h₁⟩ := opCut_state Em 𝒟 hIn hω hmT K c hc
  refine ⟨c', hc', fun N => ?_⟩
  obtain ⟨C₁, L₁, h₁⟩ := h₁ N
  obtain ⟨C₂, hC₂, h₂⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc N
  refine ⟨|C₁| + C₂, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, h₂, parts_at Em 𝒟 hIn hω hmT hc, rb_at, step_le] with L hL₁ h₂ hP hRb hst I J B Ψ A q E x k X hk hΨ hB hT hE hx hxk
  have hP := hP L le_rfl
  have hL1 := hst.1
  have hY := P_Y_pos P
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hx).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith [hst.2.2.2.2])
  obtain ⟨r, hr, hr2⟩ := h₁ L hL₁ (𝒟.grid L k) I J (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ A (L ^ (1 / 3 : ℝ) / 7) q E x X (hP.fine k)
    (fun w => (hP.short _ _ k (hB4 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith)) (tgt_short 𝒟 hIn hω hmT hT hk) hΨ (by linarith [hst.2.2.1, hst.2.2.2.2]) hE hxk
  have h3 := h₂ I J B Ψ A q E x k hk hΨ hB hT (by linarith) hx (hxk.mono (by linarith) le_rfl le_rfl le_rfl fun w => Set.inter_subset_left)
  have hC1 : C₁ * A * q ≤ (|C₁| + C₂) * A * q := by gcongr; linarith [le_abs_self C₁]
  have hC1' : C₁ * A * q * L ^ (-(N : ℝ)) ≤ (|C₁| + C₂) * A * q * L ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_right hC1 hLN.le
  refine ⟨r, hr.mono (by linarith) le_rfl le_rfl hC1 fun w => ?_, ?_, hr2.trans hC1'⟩
  · rintro z ⟨⟨c, hc, hz⟩, hzX⟩
    exact ⟨⟨c, hc, fun y hy => hz y (hy.trans (by linarith [hst.2.2.1, hst.2.2.2.2]))⟩, hzX⟩
  · have e : opSum Em 𝒟 L B Ψ x - r = (opSum Em 𝒟 L B Ψ x - opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ x) + (opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ x - r) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h3 hr2).trans ?_)
    have : C₁ * A * q * L ^ (-(N : ℝ)) ≤ |C₁| * A * q * L ^ (-(N : ℝ)) := by gcongr; exact le_abs_self C₁
    calc _ ≤ C₂ * A * q * L ^ (-(N : ℝ)) + |C₁| * A * q * L ^ (-(N : ℝ)) := add_le_add le_rfl this
      _ = _ := by ring

/-- What the symbol must satisfy for matrix elements: both the symbol and its adjoint are tame. -/
structure TameBoth (L : ℝ) {I J : Idx} (B : Reg I) (B' : Reg J) (Ψ : Sym I J) : Prop where
  ball : ∀ w, InBalls (Rb L) (B w)
  ball' : ∀ z, InBalls (Rb L) (B' z)
  tgt : TgtOK 𝒟 L L B Ψ
  tgt' : TgtOK 𝒟 L L B' Ψ.adj
  im : ∀ k z, InBalls (Rb L) (cellReg (𝒟.grid L k) (tl 𝒟 L k B Ψ) 0 z)
  im' : ∀ k w, InBalls (Rb L) (cellReg (𝒟.grid L k) (tl 𝒟 L k B' Ψ.adj) 0 w)

omit hIn hω hmT in
theorem TameBoth.symm {𝒟 : OpData P} {L : ℝ} {I J : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J} (h : TameBoth 𝒟 L B B' Ψ) : TameBoth 𝒟 L B' B Ψ.adj :=
  ⟨h.ball', h.ball, h.tgt', by rw [adj_adj]; exact h.tgt, h.im', by rw [adj_adj]; exact h.im⟩

/-- **A state that is good for the grid `k`**: the other vector may be restricted to this grid. -/
theorem restrict_small (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Z : Reg J) (Ψ : Sym I J) (A q q' E E' d e : ℝ) (ψ : ℝ → ℝ) (G : ℕ → Set Plane) (x : T.Fam I) (y : T.Fam J) (k : ℕ),
    k < P.grids → GoodCut P L ψ d e → E' ≤ d → E ≤ 41 / 40 * P.Y → IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → (∀ k z, InBalls (Rb L) (cellReg (𝒟.grid L k) (tl 𝒟 L k B Ψ) 0 z)) →
      IsState Em c L E q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x → IsState Em c L E q ((cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ) / 7)).over (gset 𝒟 (9 / 5) L k)) x → IsState Em c L E' q' Z y →
        ‖⟪y - gpF Em ψ G (gset 𝒟 (3 / 2) L k) 0 y, opSum Em 𝒟 L B Ψ x⟫_ℂ‖ ≤ C * A * q * q' * L ^ (-(N : ℝ)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := image_state Em 𝒟 hIn hω hmT hEq K hc
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ N
  have hc₅ : 0 < min c c₁ := lt_min hc hc₁
  refine ⟨3 * C₁, by positivity, ?_⟩
  filter_upwards [h₁, pair_at (P := P) Em hIn hω hmT hc₅, rb_at, step_le, exp_neg_pow N (cc_pos hc₅) 0]
    with L h₁ hpair hRb hst hexp I J B Z Ψ A q q' E E' d e ψ G x y k hk hψ hE' hE hΨ hB hT him hx hxk hy
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hx).2.2.1.1
  have hq' := ((isState_iff Em).1 hy).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have h7 : 0 < L ^ (7 / 20 : ℝ) := by positivity
  set yk := gpF Em ψ G (gset 𝒟 (3 / 2) L k) 0 y with hyk
  obtain ⟨r, hr, hr1, -⟩ := h₁ I J B Ψ A q E x k (gset 𝒟 (9 / 5) L k) hk hΨ hB hT hE hx hxk
  have hrange : ∀ z, nbhd (L ^ (1 / 5 : ℝ)) ((cellReg (𝒟.grid L k) (tl 𝒟 L k B Ψ) 0).over (Metric.cthickening (L ^ (1 / 4 : ℝ)) (gset 𝒟 (9 / 5) L k)) z) ⊆ ov (J.ι z) (gset 𝒟 (3 / 2) L k) := by
    rintro z p ⟨p', ⟨-, hp'⟩, hpp⟩
    obtain ⟨p'', hp1, hp2⟩ := cthick_sub hs0 hp'
    refine gset_mono 𝒟 (by norm_num) hL0 k (t := 3 * L ^ (1 / 4 : ℝ)) (by linarith) hp1 ?_
    linarith [dist_triangle p.2 p' p'']
  have k1 : ‖⟪r, y - yk⟫_ℂ‖ ≤ C₁ * A * q * q' * L ^ (-(N : ℝ)) := by
    have k0 := hpair.pair J _ ψ d e G (gset 𝒟 (3 / 2) L k) r y _ E' (C₁ * A * q) q' hψ hE' (fun z => ((him k z).mono Set.inter_subset_left (by linarith) : InBalls (R₃ L) _)) hrange
      (hr.mono hL0 (min_le_right _ _) le_rfl le_rfl fun _ => subset_rfl) ⟨_, hy.mono hL0 (min_le_left _ _) le_rfl le_rfl fun _ => subset_rfl⟩
    refine k0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [Real.rpow_zero, one_mul] at hexp
  have hykn : ‖yk‖ ≤ q' := by
    obtain ⟨Λ, -, hcut, -⟩ := hψ
    exact (gpF_norm_le Em hcut _ _ _ _).trans hy.norm
  have hyn : ‖y - yk‖ ≤ 2 * q' := by
    refine (norm_sub_le _ _).trans ?_
    have := hy.norm; linarith
  have e : ⟪y - yk, opSum Em 𝒟 L B Ψ x⟫_ℂ = ⟪y - yk, r⟫_ℂ + ⟪y - yk, opSum Em 𝒟 L B Ψ x - r⟫_ℂ := by rw [← inner_add_right, add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have k3 : ‖⟪y - yk, r⟫_ℂ‖ ≤ C₁ * A * q * q' * L ^ (-(N : ℝ)) := by rw [← inner_conj_symm, RCLike.norm_conj]; exact k1
  have k4 : ‖⟪y - yk, opSum Em 𝒟 L B Ψ x - r⟫_ℂ‖ ≤ 2 * q' * (C₁ * A * q * L ^ (-(N : ℝ))) := (norm_inner_le_norm _ _).trans (mul_le_mul hyn hr1 (norm_nonneg _) (by positivity))
  linarith

set_option maxHeartbeats 2000000 in
-- one long proof with many constants
/-- **Half of the adjoint**: `x` is good for the grid `k`. Then `y` may be restricted to this grid, and the operator goes to the other side. -/
theorem half_adj (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (B' : Reg J) (Ψ : Sym I J) (A q q' E E' d e : ℝ) (ψ : ℝ → ℝ) (x : T.Fam I) (y : T.Fam J) (k : ℕ),
    k < P.grids → GoodCut P L ψ d e → e ≤ 41 / 40 * P.Y → E' ≤ d → E ≤ 41 / 40 * P.Y → IsSym P K L A Ψ → TameBoth 𝒟 L B B' Ψ →
      IsState Em c L E q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x → IsState Em c L E q ((cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ) / 7)).over (gset 𝒟 (9 / 5) L k)) x →
        IsState Em c L E' q' (B'.nbhd (2 * L ^ (1 / 4 : ℝ))) y →
          ‖⟪y, opSum Em 𝒟 L B Ψ x⟫_ℂ - ⟪opSum Em 𝒟 L B' Ψ.adj (gpF Em ψ (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L k) 0 y), x⟫_ℂ‖ ≤ C * A * q * q' * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := restrict_small Em 𝒟 hIn hω hmT hEq K hc N
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨C₂, hC₂, h₂⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc N
  obtain ⟨C₃, hC₃, h₃⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc₂ N
  obtain ⟨C₄, hC₄, h₄⟩ := cut_mat Em 𝒟 hIn hω hmT K hc₂ N
  refine ⟨C₁ + (C₂ + C₃ + C₄), by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, parts_at Em 𝒟 hIn hω hmT hc, parts_good Em 𝒟 hIn hω hmT hc, rb_at, step_le]
    with L h₁ h₂ h₃ h₄ hP hG hRb hst I J B B' Ψ A q q' E E' d e ψ x y k hk hψ he hE' hE hΨ hT hx hxk hy
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hY := P_Y_pos P
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hx).2.2.1.1
  have hq' := ((isState_iff Em).1 hy).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hT.ball w).mono subset_rfl (by linarith)
  have hB4' : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B' w) := fun w => (hT.ball' w).mono subset_rfl (by linarith)
  have hym : IsState Em c L E' q' (B'.nbhd (3 * L ^ (1 / 4 : ℝ))) y := hy.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl
  have k2 := h₁ I J B _ Ψ A q q' E E' d e ψ (G₂ 𝒟 L) x y k hk hψ hE' hE hΨ hT.ball hT.tgt hT.im hx hxk hy
  set yk := gpF Em ψ (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L k) 0 y with hyk
  obtain ⟨g1, -, g3⟩ := hG L le_rfl J B' (B'.nbhd (2 * L ^ (1 / 4 : ℝ))) ψ d e (3 / 2) (1 / 10) (G₂ 𝒟 L) y k 0 E' q' hk.le (Nat.zero_le _) hψ (by norm_num) (by norm_num) (by linarith) (fun w => (hT.ball' w).mono subset_rfl (by linarith)) hE' hym
  have g3 := (g3 hy).mono hL0 le_rfl le_rfl le_rfl fun w => (nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl : _ ⊆ nbhd (3 * L ^ (1 / 4 : ℝ)) (B' w))
  have hxk' := hxk.mono hL0 (le_refl c) le_rfl le_rfl fun w => (Set.inter_subset_left : _ ⊆ cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ) / 7) w)
  have m1 := h₂ I J B Ψ A q E x k hk hΨ hT.ball hT.tgt (by linarith) hx hxk'
  have g1' := g1.mono hL0 (le_refl _) le_rfl le_rfl fun w => (Set.inter_subset_left.trans ((Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L k) (fun w => 𝒟.near L k (B' w)) (r' := L ^ (1 / 3 : ℝ) / 7) (by linarith) w)) :
    _ ⊆ cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B' w)) (L ^ (1 / 3 : ℝ) / 7) w)
  have m3 := h₃ J I B' Ψ.adj A q' e yk k hk (isSym_adj hΨ) hT.ball' hT.tgt' (by linarith) g3 g1'
  have hcc : cc (cc c) ≤ c := (cc_le (cc_pos hc)).trans (cc_le hc)
  have to8 : ∀ {I : Idx} (𝒩 : Lists (𝒟.grid L k) I) w, cellReg (𝒟.grid L k) 𝒩 (L ^ (1 / 3 : ℝ) / 7) w ⊆ cellReg (𝒟.grid L k) 𝒩 (L ^ (1 / 3 : ℝ) / 8) w := fun 𝒩 w =>
    (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd 𝒩 (by linarith) w)
  have m2 := h₄ (𝒟.grid L k) I J (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B' Ψ.adj) (fun w => 𝒟.near L k (B' w)) (tl 𝒟 L k B Ψ) Ψ A q q' yk x (hP.fine k) (fun w => hP.short _ _ k (hB4 w)) (fun w => hP.short _ _ k (hB4' w))
    (hT.tgt k hk).2 (hT.tgt' k hk).2 (hT.tgt k hk).1 (hT.tgt' k hk).1 hΨ (hxk'.mono hL0 hcc hE le_rfl fun w => to8 _ w) (g1'.mono hL0 le_rfl he le_rfl fun w => to8 _ w)
  set O := opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B w)) (tl 𝒟 L k B Ψ) Ψ
  set O' := opCut Em 𝒟 (𝒟.grid L k) L (fun w => 𝒟.near L k (B' w)) (tl 𝒟 L k B' Ψ.adj) Ψ.adj
  have e : ⟪y, opSum Em 𝒟 L B Ψ x⟫_ℂ - ⟪opSum Em 𝒟 L B' Ψ.adj yk, x⟫_ℂ =
      ⟪y - yk, opSum Em 𝒟 L B Ψ x⟫_ℂ + ⟪yk, opSum Em 𝒟 L B Ψ x - O x⟫_ℂ + (⟪yk, O x⟫_ℂ - ⟪O' yk, x⟫_ℂ) - ⟪opSum Em 𝒟 L B' Ψ.adj yk - O' yk, x⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have n1 : ‖⟪yk, opSum Em 𝒟 L B Ψ x - O x⟫_ℂ‖ ≤ q' * (C₂ * A * q * L ^ (-(N : ℝ))) := (norm_inner_le_norm _ _).trans (mul_le_mul g3.norm m1 (norm_nonneg _) hq')
  have n3 : ‖⟪opSum Em 𝒟 L B' Ψ.adj yk - O' yk, x⟫_ℂ‖ ≤ (C₃ * A * q' * L ^ (-(N : ℝ))) * q := (norm_inner_le_norm _ _).trans (mul_le_mul m3 hx.norm (norm_nonneg _) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k2 n1)) m2)) n3).trans_eq ?_)
  ring

set_option maxHeartbeats 2000000 in
-- one long proof with many constants
/-- **The adjoint of the sum over the grids**, tested with two states. -/
theorem sum_adj (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (B' : Reg J) (Ψ : Sym I J) (A q q' : ℝ) (v : T.Fam I) (v' : T.Fam J),
    IsSym P K L A Ψ → TameBoth 𝒟 L B B' Ψ → IsState Em c L (81 / 80 * P.Y) q (B.nbhd (L ^ (1 / 4 : ℝ))) v → IsState Em c L (81 / 80 * P.Y) q' (B'.nbhd (L ^ (1 / 4 : ℝ))) v' →
      ‖⟪v', opSum Em 𝒟 L B Ψ v⟫_ℂ - ⟪opSum Em 𝒟 L B' Ψ.adj v', v⟫_ℂ‖ ≤ C * A * q * q' * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hYm := P.Y_large
  have hm := P.m_pos
  obtain ⟨ψa, hψa⟩ := cut_between P (81 / 80 * P.Y) (1014 / 1000 * P.Y) (by linarith) (by linarith) (by linarith)
  obtain ⟨ψb, hψb⟩ := cut_between P (1014 / 1000 * P.Y) (1016 / 1000 * P.Y) (by linarith) (by linarith) (by linarith)
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  have hc₃ : 0 < cc (cc (cc (cc c))) := cc_pos (cc_pos hc₂)
  have hcc₃ : cc (cc (cc (cc c))) ≤ cc (cc c) := (cc_le (cc_pos hc₂)).trans (cc_le hc₂)
  obtain ⟨C₁, hC₁, h₁⟩ := restrict_small Em 𝒟 hIn hω hmT hEq K hc₃ N
  obtain ⟨C₂, hC₂, h₂⟩ := half_adj Em 𝒟 hIn hω hmT hEq K hc₃ N
  obtain ⟨C₀, hC₀, h₀⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  refine ⟨M * (M * (C₁ + 3 * C₂)) + 4 * C₀ * (M + 1), by positivity, ?_⟩
  filter_upwards [hψa, hψb, h₁, h₂, h₀, parts_at Em 𝒟 hIn hω hmT hc, parts_good Em 𝒟 hIn hω hmT hc, parts_good Em 𝒟 hIn hω hmT hc₂, rb_at, step_le, exp_neg_pow N (cc_pos hc) (1 / 50), self_exp]
    with L hψa hψb h₁ h₂ h₀ hP hG hG' hRb hst hexp hself I J B B' Ψ A q q' v v' hΨ hT hv hv'
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hq' := ((isState_iff Em).1 hv').2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have h7 : 0 < L ^ (7 / 20 : ℝ) := by positivity
  -- the parts of a state
  have parts : ∀ {I : Idx} {B : Reg I} {v : T.Fam I} {q : ℝ}, (∀ w, InBalls (Rb L) (B w)) → IsState Em c L (81 / 80 * P.Y) q (B.nbhd (L ^ (1 / 4 : ℝ))) v → ∀ k < P.grids,
      IsState Em (cc (cc c)) L (1014 / 1000 * P.Y) q (B.nbhd (2 * L ^ (1 / 4 : ℝ))) (gpF Em ψa (G₂ 𝒟 L) (G₂ 𝒟 L k) k v) ∧
      IsState Em (cc (cc c)) L (1014 / 1000 * P.Y) q ((cellReg (𝒟.grid L k) (fun w => 𝒟.near L k (B w)) (L ^ (1 / 3 : ℝ))).over (gset 𝒟 (19 / 10) L k)) (gpF Em ψa (G₂ 𝒟 L) (G₂ 𝒟 L k) k v) := by
    intro I B v q hB hv k hk
    obtain ⟨g1, -, g3⟩ := hG L le_rfl I B (B.nbhd (L ^ (1 / 4 : ℝ))) ψa _ _ 2 (1 / 10) (G₂ 𝒟 L) v k k _ q hk.le hk.le hψa (by norm_num) (by norm_num) (by linarith) (fun w => (hB w).mono subset_rfl (by linarith)) le_rfl (hv.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl)
    refine ⟨(g3 hv).mono hL0 le_rfl le_rfl le_rfl fun w => (nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl), ?_⟩
    have e : (2 : ℝ) - 1 / 10 = 19 / 10 := by norm_num
    rw [e] at g1; exact g1
  -- the restriction of a part to a further grid
  have restr : ∀ {I : Idx} {B : Reg I} {z : T.Fam I} {q : ℝ}, (∀ w, InBalls (Rb L) (B w)) → ∀ i k, k < P.grids → IsState Em (cc (cc c)) L (1014 / 1000 * P.Y) q (B.nbhd (2 * L ^ (1 / 4 : ℝ))) z →
      IsState Em (cc (cc c)) L (1014 / 1000 * P.Y) q ((cellReg (𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (L ^ (1 / 3 : ℝ))).over (gset 𝒟 (19 / 10) L i)) z →
        IsState Em (cc (cc (cc (cc c)))) L (1016 / 1000 * P.Y) q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) (gpF Em ψb (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L k) 0 z) ∧
        IsState Em (cc (cc (cc (cc c)))) L (1016 / 1000 * P.Y) q ((cellReg (𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (L ^ (1 / 3 : ℝ) / 7)).over (gset 𝒟 (9 / 5) L i)) (gpF Em ψb (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L k) 0 z) := by
    intro I B z q hB i k hk hz hzi
    have hz3 := hz.mono hL0 (le_refl (cc (cc c))) le_rfl le_rfl fun w => (nbhd_mono (by linarith) subset_rfl : _ ⊆ nbhd (3 * L ^ (1 / 4 : ℝ)) (B w))
    obtain ⟨-, -, g3⟩ := hG' L le_rfl I B (B.nbhd (2 * L ^ (1 / 4 : ℝ))) ψb _ _ (3 / 2) (1 / 10) (G₂ 𝒟 L) z k 0 _ q hk.le (Nat.zero_le _) hψb (by norm_num) (by norm_num) (by linarith) (fun w => (hB w).mono subset_rfl (by linarith)) le_rfl hz3
    obtain ⟨-, -, g3'⟩ := hG' L le_rfl I B ((cellReg (𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (L ^ (1 / 3 : ℝ))).over (gset 𝒟 (19 / 10) L i)) ψb _ _ (3 / 2) (1 / 10) (G₂ 𝒟 L) z k 0 _ q hk.le (Nat.zero_le _) hψb (by norm_num) (by norm_num) (by linarith) (fun w => (hB w).mono subset_rfl (by linarith)) le_rfl hz3
    refine ⟨(g3 hz).mono hL0 le_rfl le_rfl le_rfl fun w => (nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl), (g3' hzi).mono hL0 le_rfl le_rfl le_rfl fun w => Set.subset_inter ?_ ?_⟩
    · exact (nbhd_mono le_rfl Set.inter_subset_left).trans (cellReg_nbhd (𝒯 := 𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (by linarith) w)
    · rintro p ⟨p', ⟨-, hp'⟩, hpp⟩
      exact gset_mono 𝒟 (by norm_num) hL0 i (t := L ^ (1 / 4 : ℝ)) (by linarith) hp' hpp
  -- the margin and the good set become a little smaller
  have relax : ∀ {I : Idx} {B : Reg I} {z : T.Fam I} {q : ℝ} (i : ℕ), IsState Em (cc (cc c)) L (1014 / 1000 * P.Y) q ((cellReg (𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (L ^ (1 / 3 : ℝ))).over (gset 𝒟 (19 / 10) L i)) z →
      IsState Em (cc (cc (cc (cc c)))) L (1016 / 1000 * P.Y) q ((cellReg (𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (L ^ (1 / 3 : ℝ) / 7)).over (gset 𝒟 (9 / 5) L i)) z := by
    intro I B z q i hz
    refine hz.mono hL0 hcc₃ (by linarith) le_rfl fun w => Set.inter_subset_inter ?_ fun p hp => ?_
    · exact (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L i) (fun w => 𝒟.near L i (B w)) (by linarith) w)
    · exact gset_mono 𝒟 (by norm_num) hL0 i (t := 0) (by linarith) hp (by rw [dist_self])
  set x : ℕ → T.Fam I := fun k => gpF Em ψa (G₂ 𝒟 L) (G₂ 𝒟 L k) k v with hx
  set y : ℕ → T.Fam J := fun i => gpF Em ψa (G₂ 𝒟 L) (G₂ 𝒟 L i) i v' with hy
  set O := opSum Em 𝒟 L B Ψ with hO
  set O' := opSum Em 𝒟 L B' Ψ.adj with hO'
  -- one pair of parts
  have pair : ∀ i < P.grids, ∀ k < P.grids, ‖⟪y i, O (x k)⟫_ℂ - ⟪O' (y i), x k⟫_ℂ‖ ≤ (C₁ + 3 * C₂) * A * q * q' * L ^ (-(N : ℝ)) := by
    intro i hi k hk
    obtain ⟨x1, x2⟩ := parts hT.ball hv k hk
    obtain ⟨y1, y2⟩ := parts hT.ball' hv' i hi
    obtain ⟨xi1, xi2⟩ := restr hT.ball k i hi x1 x2
    obtain ⟨yk1, yk2⟩ := restr hT.ball' i k hk y1 y2
    set xi := gpF Em ψb (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L i) 0 (x k) with hxi
    set yk := gpF Em ψb (G₂ 𝒟 L) (gset 𝒟 (3 / 2) L k) 0 (y i) with hyk
    have x1' := x1.mono hL0 hcc₃ (by linarith : 1014 / 1000 * P.Y ≤ 1016 / 1000 * P.Y) le_rfl fun w => (nbhd_mono (by linarith) subset_rfl : _ ⊆ nbhd (3 * L ^ (1 / 4 : ℝ)) (B w))
    have y1' := y1.mono hL0 hcc₃ (by linarith : 1014 / 1000 * P.Y ≤ 1016 / 1000 * P.Y) le_rfl fun w => (nbhd_mono (by linarith) subset_rfl : _ ⊆ nbhd (3 * L ^ (1 / 4 : ℝ)) (B' w))
    have a1 := h₂ I J B B' Ψ A q q' _ _ _ _ ψb (x k) (y i) k hk hψb (by linarith) le_rfl (by linarith) hΨ hT x1' (relax k x2) (y1.mono hL0 hcc₃ le_rfl le_rfl fun _ => subset_rfl)
    have a2 := h₂ J I B' B Ψ.adj A (q' + q') q _ _ _ _ ψb (y i - yk) (x k) i hi hψb (by linarith) le_rfl (by linarith) (isSym_adj hΨ) hT.symm (y1'.sub yk1) ((relax i y2).sub yk2) (x1.mono hL0 hcc₃ le_rfl le_rfl fun _ => subset_rfl)
    rw [adj_adj] at a2
    have a3 := h₁ I J B _ Ψ A q q' _ _ _ _ ψb (G₂ 𝒟 L) xi (y i) k hk hψb le_rfl (by linarith) hΨ hT.ball hT.tgt hT.im xi1 xi2 (y1.mono hL0 hcc₃ le_rfl le_rfl fun _ => subset_rfl)
    have e : ⟪y i, O (x k)⟫_ℂ - ⟪O' (y i), x k⟫_ℂ = (⟪y i, O (x k)⟫_ℂ - ⟪O' yk, x k⟫_ℂ) - (starRingEnd ℂ) (⟪x k, O' (y i - yk)⟫_ℂ - ⟪O xi, y i - yk⟫_ℂ) - ⟪y i - yk, O xi⟫_ℂ := by
      rw [map_sub, inner_conj_symm, inner_conj_symm, map_sub, inner_sub_left (O' (y i))]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a1 ((RCLike.norm_conj _).le.trans a2))) a3).trans_eq ?_)
    ring
  -- the sums
  have hB3 : ∀ {I : Idx} {B : Reg I}, (∀ w, InBalls (Rb L) (B w)) → ∀ w, InBalls (R₃ L) (B.nbhd (L ^ (1 / 4 : ℝ)) w) := fun hB w => (hB w).nbhd.mono subset_rfl (by linarith)
  have sx := hP.sum I _ ψa _ _ (G₂ 𝒟 L) v _ q (gridSets_two 𝒟 L) hψa (hB3 hT.ball) le_rfl hv
  have sy := hP.sum J _ ψa _ _ (G₂ 𝒟 L) v' _ q' (gridSets_two 𝒟 L) hψa (hB3 hT.ball') le_rfl hv'
  have nO : ∀ z, ‖O z‖ ≤ C₀ * A * L ^ (1 / 50 : ℝ) * ‖z‖ := h₀ L I J B Ψ A le_rfl hself hΨ hT.ball hT.tgt
  have nO' : ∀ z, ‖O' z‖ ≤ C₀ * A * L ^ (1 / 50 : ℝ) * ‖z‖ := h₀ L J I B' Ψ.adj A le_rfl hself (isSym_adj hΨ) hT.ball' hT.tgt'
  set X := ∑ k ∈ Finset.range P.grids, x k with hX
  set Y := ∑ i ∈ Finset.range P.grids, y i with hYd
  set ε := Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  have nY : ‖Y‖ ≤ M * q' := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (parts hT.ball' hv' i (Finset.mem_range.1 hi)).1.norm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have main : ‖⟪Y, O X⟫_ℂ - ⟪O' Y, X⟫_ℂ‖ ≤ M * (M * ((C₁ + 3 * C₂) * A * q * q' * L ^ (-(N : ℝ)))) := by
    have e : ⟪Y, O X⟫_ℂ - ⟪O' Y, X⟫_ℂ = ∑ i ∈ Finset.range P.grids, ∑ k ∈ Finset.range P.grids, (⟪y i, O (x k)⟫_ℂ - ⟪O' (y i), x k⟫_ℂ) := by
      simp only [Finset.sum_sub_distrib]
      rw [hX, hYd, map_sum, map_sum, sum_inner, sum_inner]
      simp only [inner_sum]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => pair i (Finset.mem_range.1 hi) k (Finset.mem_range.1 hk))).trans_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  have e : ⟪v', O v⟫_ℂ - ⟪O' v', v⟫_ℂ = (⟪Y, O X⟫_ℂ - ⟪O' Y, X⟫_ℂ) + (⟪v' - Y, O v⟫_ℂ + ⟪Y, O (v - X)⟫_ℂ) - (⟪O' (v' - Y), v⟫_ℂ + ⟪O' Y, v - X⟫_ℂ) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have b : ∀ {z : ℝ}, z ≤ C₀ * A * (L ^ (1 / 50 : ℝ) * ε) * q * q' * (M + 1) → z ≤ C₀ * (M + 1) * A * q * q' * L ^ (-(N : ℝ)) := fun {z} hz => by
    refine hz.trans ?_
    calc C₀ * A * (L ^ (1 / 50 : ℝ) * ε) * q * q' * (M + 1) = C₀ * (M + 1) * A * q * q' * (L ^ (1 / 50 : ℝ) * ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hO0 : 0 ≤ C₀ * A * L ^ (1 / 50 : ℝ) := by positivity
  have hpos : 0 ≤ C₀ * A * (L ^ (1 / 50 : ℝ) * ε) * q * q' := by positivity
  have b1 : ‖⟪v' - Y, O v⟫_ℂ‖ ≤ C₀ * (M + 1) * A * q * q' * L ^ (-(N : ℝ)) := b <| by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul sy ((nO v).trans (mul_le_mul_of_nonneg_left hv.norm hO0)) (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [mul_nonneg hpos hM0]
  have b2 : ‖⟪Y, O (v - X)⟫_ℂ‖ ≤ C₀ * (M + 1) * A * q * q' * L ^ (-(N : ℝ)) := b <| by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul nY ((nO _).trans (mul_le_mul_of_nonneg_left sx hO0)) (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [hpos]
  have b3 : ‖⟪O' (v' - Y), v⟫_ℂ‖ ≤ C₀ * (M + 1) * A * q * q' * L ^ (-(N : ℝ)) := b <| by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul ((nO' _).trans (mul_le_mul_of_nonneg_left sy hO0)) hv.norm (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [mul_nonneg hpos hM0]
  have b4 : ‖⟪O' Y, v - X⟫_ℂ‖ ≤ C₀ * (M + 1) * A * q * q' * L ^ (-(N : ℝ)) := b <| by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul ((nO' _).trans (mul_le_mul_of_nonneg_left nY hO0)) sx (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [hpos]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add main ((norm_add_le _ _).trans (add_le_add b1 b2)))) ((norm_add_le _ _).trans (add_le_add b3 b4))).trans_eq ?_)
  ring

end IsingCompleteness.Asm
