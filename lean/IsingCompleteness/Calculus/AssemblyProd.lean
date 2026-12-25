-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyImg
public import IsingCompleteness.Calculus.AssemblySym

/-!
# Products and adjoints of the operators of the grids
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- An operator that agrees on every part with the operators of the grids agrees on the state. -/
theorem sum_err {I J : Idx} (F G : T.Fam I →L[ℂ] T.Fam J) (n : ℕ) (v : T.Fam I) (u : ℕ → T.Fam I) {a b d e : ℝ} (hF : ∀ x, ‖F x‖ ≤ a * ‖x‖) (hG : ∀ x, ‖G x‖ ≤ b * ‖x‖) (hab : 0 ≤ a + b)
    (hv : ‖v - ∑ j ∈ Finset.range n, u j‖ ≤ d) (hu : ∀ j < n, ‖F (u j) - G (u j)‖ ≤ e) : ‖F v - G v‖ ≤ (a + b) * d + n * e := by
  have e1 : F v - G v = (F (v - ∑ j ∈ Finset.range n, u j) - G (v - ∑ j ∈ Finset.range n, u j)) + ∑ j ∈ Finset.range n, (F (u j) - G (u j)) := by
    rw [Finset.sum_sub_distrib, map_sub, map_sub, map_sum, map_sum]; abel
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ((add_le_add (hF _) (hG _)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hv hab
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hu j (Finset.mem_range.1 hj)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The new cells lie in the regions `B'` that contain the neighborhoods of the images. -/
theorem tl_reg {L : ℝ} (hL : 0 < L) {j : ℕ} {I J : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J}
    (h : ∀ w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → ∀ i, nbhd (𝒟.reach * L) {(t i, toPlane (l i).2.2)} ⊆ B' z)
    {z : J.W} {p : J.ι z × (𝒟.grid L j).Z} (hp : p ∈ tl 𝒟 L j B Ψ z) : ∀ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ B' z := fun x hx => by
  obtain ⟨w, n, o, t, l, i, k1, k2, k3, k4, k5⟩ := img_point 𝒟 hL hp
  refine h w z n o t l k1 k2 k3 i ⟨toPlane (l i).2.2, ?_, k5 x hx⟩
  change (p.1, toPlane (l i).2.2) = (t i, toPlane (l i).2.2)
  rw [k4]

/-- The new cells are cells near the regions `B'`. -/
theorem tl_near {L : ℝ} (hL : 0 < L) (hε : L ^ (7 / 20 : ℝ) ≤ 𝒟.ε₁ * L / 2) {j : ℕ} {I J : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J} {K : ℕ → ℝ} {A : ℝ} (hΨ : IsSym P K L A Ψ)
    (hf : ∀ z, Fintype.card (J.ι z) ≤ P.n₀ → {p : J.ι z × (𝒟.grid L j).Z | ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) (B' z)}.Finite)
    (h : ∀ w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → ∀ i, nbhd (𝒟.reach * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) (z : J.W) :
    tl 𝒟 L j B Ψ z ⊆ 𝒟.near L j (B' z) := fun p hp => by
  obtain ⟨w, n, o, t, l, i, k1, k2, k3, k4, k5⟩ := img_point 𝒟 hL hp
  have h1 : Fintype.card (J.ι z) ≤ P.n₀ := by
    have h2 := Fintype.card_le_of_surjective t (hΨ.occupied w z n o t l k2).2
    rw [Fintype.card_fin] at h2
    exact h2.trans (card_of_room k1)
  have h2 : (𝒟.grid L j).z p.2 ∈ (𝒟.grid L j).D p.2 := by
    change dist ((𝒟.grid L j).z p.2) ((𝒟.grid L j).z p.2) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ)
    rw [dist_self]; linarith
  refine mem_near_of 𝒟 (hf z h1) h1 ⟨_, h2, Clus.subset_nbhd (mul_pos 𝒟.ε₁_pos hL).le _ ?_⟩
  exact tl_reg 𝒟 hL h hp _ h2

/-- The product of tame symbols is tame. -/
theorem tame_comp {L : ℝ} (hL : 0 < L) {K : ℕ → ℝ} {A A' : ℝ} {I J J' : Idx} {B : Reg I} {B' : Reg J} {Ψ : Sym I J} {Φ : Sym J J'} (hΨ : IsSym P K L A Ψ) (hΦ : IsSym P K L A' Φ)
    (h : ∀ w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → InReg (B' z) t l) (hT : Tame₂ P 𝒟.reach L L B' Φ) :
    Tame₂ P 𝒟.reach L L B (Φ.comp Ψ) := by
  obtain ⟨ζ, hζ⟩ := hT
  refine ⟨ζ, fun w z n o t l h1 h2 h3 i => ?_⟩
  obtain ⟨y, a, k1, k2⟩ := comp_ne hΨ hΦ h2
  exact hζ y z n a t l h1 k1 (fun c => Clus.subset_nbhd (mul_pos (reach_pos 𝒟) hL).le _ (h w y n o a l h1 k2 h3 c)) i

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

omit hIn hω hmT in
/-- Numbers for the lists near a region. -/
theorem near_fin_at : ∀ᶠ L : ℝ in atTop, L ^ (7 / 20 : ℝ) ≤ 𝒟.ε₁ * L / 2 ∧ ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)) (j : ℕ), InBalls (Rb L) B → Fintype.card ι ≤ P.n₀ → {p : ι × (𝒟.grid L j).Z | ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B}.Finite := by
  filter_upwards [num_at (2 * P.n₀ + 2) 𝒟.ε₁_pos P.n₀, ev_pow 1 (show 0 < 𝒟.ε₁ / 2 by have := 𝒟.ε₁_pos; positivity) (show (7 / 20 : ℝ) < 1 by norm_num)] with L hnum h1
  obtain ⟨hL1, -, -, -, -, -, n6, n7⟩ := hnum
  have hL0 : 0 < L := by linarith
  have h6 := n6 L le_rfl
  rw [Real.rpow_one, one_mul] at h1
  refine ⟨by linarith, fun ι _ B j hB hι => ?_⟩
  have hu : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  have h2 : Rb L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h4 : 0 < Rb L := Real.exp_pos _
  obtain ⟨F, hF, -⟩ := short_near 𝒟 (L := L) (R := Rb L + 𝒟.ε₁ * L) hL0 h6 (by positivity) (by nlinarith [Real.exp_pos (4 * L ^ (1 / 100 : ℝ))]) n7 j hB.nbhd hι
  exact (Finset.finite_toSet F).subset hF

set_option maxHeartbeats 1000000 in
-- one long proof with many constants
/-- **Products.** -/
theorem grid_comp (hEq : CutEq Em 𝒟 𝒟) {C₁ : ℝ} (hC₁κ : C₁ * 𝒟.ε₁ ≤ 𝒟.κ) (hcomp : ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J J' : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (𝒩'' : Lists 𝒯 J')
      (Ψ : Sym I J) (Φ : Sym J J') (A A' q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → Short L 𝒩'' → IsSym P K L A Ψ → IsSym P K L A' Φ → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ →
      IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) v →
        ‖opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v) - opCut Em 𝒟 𝒯 L 𝒩 𝒩'' (Φ.comp Ψ) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ) ∧
        (Sym.Disjoint P Φ Ψ → ‖opCut Em 𝒟 𝒯 L 𝒩' 𝒩'' Φ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ))))
    (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J J' : Idx) (Ψ : Sym I J) (Φ : Sym J J') (A A' : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsSym P K L A' Φ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → ∀ i, nbhd (𝒟.reach * L) {(t i, toPlane (l i).2.2)} ⊆ B' z) → Tame P 𝒟.reach L B' Φ →
      ‖opGrid Em 𝒟 L B' Φ (opGrid Em 𝒟 L B Ψ v) - opGrid Em 𝒟 L B (Φ.comp Ψ) v‖ ≤ C * A * A' * q * L ^ (-(1 / 2) : ℝ) ∧
        (Sym.Disjoint P Φ Ψ → ‖opGrid Em 𝒟 L B' Φ (opGrid Em 𝒟 L B Ψ v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ))) := by
  have hY := P_Y_pos P
  have hYm := P.Y_large
  obtain ⟨c', hc', h₁⟩ := split_image Em 𝒟 hIn hω hmT hEq K hc
  obtain ⟨C, hC, h₁⟩ := h₁ (N + 1)
  obtain ⟨Ca, hCa, h₂⟩ := grid_sum Em 𝒟 hIn hω hmT K hc' (N + 1)
  obtain ⟨Cb, hCb, h₃⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc' (N + 1)
  obtain ⟨Cc, L₄, h₄⟩ := opCut_apply Em 𝒟 hIn hω hmT K
  obtain ⟨Cd, L₅, h₅⟩ := hcomp 𝒟 hC₁κ K c' hc' N
  obtain ⟨Ce, hCe, h₆⟩ := in_grid Em 𝒟 hIn hω hmT hEq (compK K) hc' (N + 1)
  obtain ⟨C₀, hC₀, h₇⟩ := grid_norm₀ Em 𝒟 hIn hω hmT K
  obtain ⟨C₈, hC₈, h₈⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT (compK K)
  obtain ⟨C₉, hC₉, h₉⟩ := grid_sum Em 𝒟 hIn hω hmT (compK K) hc (N + 1)
  obtain ⟨C₁₀, hC₁₀, h₁₀⟩ := grid_norm₀ Em 𝒟 hIn hω hmT (compK K)
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨L₀, hall⟩ := eventually_atTop.1 (((((h₁.and h₂).and h₃).and ((eventually_ge_atTop L₄).and (eventually_ge_atTop L₅))).and ((h₆.and h₇).and (h₈.and h₉))).and
    (((h₁₀.and (tgt_ok 𝒟)).and ((near_short Em 𝒟 hIn hω hmT).and (near_fin_at 𝒟))).and (((step_le.and (Real.tendsto_log_atTop.eventually_ge_atTop 200)).and (self_exp.and (exp_neg_pow (N + 1) hc' (1 / 50)))).and (exp_neg_pow (N + 1) hc (1 / 25)))))
  refine ⟨C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * |Cd| + 2 * Ce) + C₈ + C₉ + C₀ * C₀ + C₁₀, L₀, fun L hL I J J' Ψ Φ A A' B B' v Y' q hΨ hΦ hB hB' hYP hv hsupp hTΦ => ?_⟩
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, hL₄, hL₅⟩, ⟨h₆, h₇⟩, h₈, h₉⟩, ⟨⟨h₁₀, htgt⟩, hn, hε, hfin⟩, ⟨⟨⟨hL1, hs4, h43, h37, hs0⟩, hlog⟩, hself, hexp⟩, hexp'⟩ := hall L hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hA' := hΦ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hr0 : 0 ≤ 𝒟.reach * L := (mul_pos (reach_pos 𝒟) hL0).le
  have hB1 : ∀ w, InBalls (Rb L) (B w) := hB.balls hL0.le
  have hB1' : ∀ w, InBalls (Rb L) (B' w) := hB'.balls hL0.le
  have hsupp' := inReg_of_nbhd hr0 hsupp
  have hΦΨ := hΨ.comp hΦ
  have hT := htgt L le_rfl I J B Ψ hΨ.occupied (tame_image hL1 hB' hsupp')
  have hT' := htgt L le_rfl J J' B' Φ hΦ.occupied (hTΦ.two le_rfl hL1)
  have hT'' := htgt L le_rfl I J' B (Φ.comp Ψ) hΦΨ.occupied (tame_comp 𝒟 hL0 hΨ hΦ hsupp' (hTΦ.two le_rfl hL1))
  -- the small numbers
  set l := L ^ (1 / 50 : ℝ) with hl
  set η := L ^ (-((N + 1 : ℕ) : ℝ)) with hη
  set h := L ^ (-(1 / 2) : ℝ) with hh
  have hl1 : 1 ≤ l := Real.one_le_rpow hL1 (by norm_num)
  have hη0 : 0 < η := by positivity
  have hh0 : 0 < h := by positivity
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hX : l * η ≤ h := by
    rw [hl, hη, hh, ← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    push_cast; linarith
  have hX' : l * η ≤ L ^ (-(N : ℝ)) := by
    rw [hl, hη, ← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    push_cast; linarith
  have hηX : η ≤ l * η := le_mul_of_one_le_left hη0.le hl1
  have hη1 : l * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ≤ η := hexp
  have hη2 : l * (l * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ≤ η := by
    have e : l * l = L ^ (1 / 25 : ℝ) := by rw [hl, ← Real.rpow_add hL0]; norm_num
    rw [← mul_assoc, e]; exact hexp'
  set D := A * A' * q with hD
  have hD0 : 0 ≤ D := by positivity
  have hDX : 0 ≤ D * (l * η) := by positivity
  set O := opGrid Em 𝒟 L B Ψ with hO
  set O' := opGrid Em 𝒟 L B' Φ with hO'
  set G := opGrid Em 𝒟 L B (Φ.comp Ψ) with hG
  have nO' : ∀ x, ‖O' x‖ ≤ C₀ * A' * l * ‖x‖ := h₇ J J' B' Φ A' hΦ hB1' hT'
  have hO'0 : 0 ≤ C₀ * A' * l := by positivity
  -- it is enough to bound the two vectors by the small number and the bound of one cutting
  suffices key : ∃ a b d : ℝ, ‖O' (O v)‖ ≤ (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉ + C₀ * C₀ + C₁₀) * (D * (l * η)) + M * a ∧
      ‖O' (O v) - G v‖ ≤ (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉ + C₀ * C₀ + C₁₀) * (D * (l * η)) + M * b ∧ b ≤ 2 * |Cd| * (D * h) ∧ (Sym.Disjoint P Φ Ψ → a ≤ 2 * |Cd| * (D * L ^ (-(N : ℝ)))) by
    obtain ⟨a, b, -, k1, k2, k3, k4⟩ := key
    have hS : 0 ≤ C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉ + C₀ * C₀ + C₁₀ := by positivity
    constructor
    · refine k2.trans ((add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hD0) hS) (mul_le_mul_of_nonneg_left k3 hM0)).trans_eq ?_)
      rw [hD]; ring
    · intro hdis
      refine k1.trans ((add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX' hD0) hS) (mul_le_mul_of_nonneg_left (k4 hdis) hM0)).trans_eq ?_)
      rw [hD]; ring
  have nG : ∀ x, ‖G x‖ ≤ C₁₀ * (A * A') * l * ‖x‖ := h₁₀ I J' B (Φ.comp Ψ) (A * A') hΦΨ hB1 hT''
  rcases lt_or_ge Y' 0 with hneg | hpos
  · -- negative energies
    have k1 := neg_small Em hneg hv
    have nO : ∀ x, ‖O x‖ ≤ C₀ * A * l * ‖x‖ := h₇ I J B Ψ A hΨ hB1 hT
    have k2 : ‖O' (O v)‖ ≤ C₀ * C₀ * (D * (l * η)) := by
      calc ‖O' (O v)‖ ≤ C₀ * A' * l * (C₀ * A * l * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) := (nO' _).trans (mul_le_mul_of_nonneg_left ((nO v).trans (mul_le_mul_of_nonneg_left k1 (by positivity))) hO'0)
        _ = C₀ * C₀ * (D * (l * (l * Real.exp (-(c * L ^ (1 / 20 : ℝ)))))) := by rw [hD]; ring
        _ ≤ C₀ * C₀ * (D * (l * η)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη2.trans hηX) hD0) (by positivity)
    have k3 : ‖G v‖ ≤ C₁₀ * (D * (l * η)) := by
      calc ‖G v‖ ≤ C₁₀ * (A * A') * l * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := (nG v).trans (mul_le_mul_of_nonneg_left k1 (by positivity))
        _ = C₁₀ * (D * (l * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) := by rw [hD]; ring
        _ ≤ C₁₀ * (D * (l * η)) := by
          have h1 : l * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ l * (l * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := le_mul_of_one_le_left (by positivity) hl1
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h1.trans hη2).trans hηX) hD0) hC₁₀
    have hS : 0 ≤ (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉) * (D * (l * η)) := by positivity
    have hS1 : 0 ≤ C₁₀ * (D * (l * η)) := by positivity
    refine ⟨0, 0, 0, ?_, ?_, by positivity, fun _ => by positivity⟩
    · rw [mul_zero, add_zero]
      calc ‖O' (O v)‖ ≤ (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉) * (D * (l * η)) + C₀ * C₀ * (D * (l * η)) + C₁₀ * (D * (l * η)) := by linarith
        _ = _ := by ring
    · rw [mul_zero, add_zero]
      calc ‖O' (O v) - G v‖ ≤ (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉) * (D * (l * η)) + C₀ * C₀ * (D * (l * η)) + C₁₀ * (D * (l * η)) := by linarith [norm_sub_le (O' (O v)) (G v)]
        _ = _ := by ring
  -- the parts of the state and of its image
  obtain ⟨u, r, hu, hr, hj⟩ := h₁ I J B Ψ A q Y' v hΨ hB1 hT hpos hYP hv
  set G' := opSum Em 𝒟 L B (Φ.comp Ψ) with hG'
  have hen : (1 + 1 / Real.log L) * Y' ≤ 201 / 200 * P.Y := by
    have h1 : 1 / Real.log L ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hlog
    calc (1 + 1 / Real.log L) * Y' ≤ 201 / 200 * Y' := mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ _ := by linarith
  have one : ∀ j < P.grids, ∃ y : T.Fam J', ‖O' (r j) - y‖ ≤ (Ca * C + Cb * C + |Cc| * C) * (D * (l * η)) ∧ ‖y - G' (u j)‖ ≤ 2 * |Cd| * (D * h) + 2 * Ce * (D * (l * η)) ∧ (Sym.Disjoint P Φ Ψ → ‖y‖ ≤ 2 * |Cd| * (D * L ^ (-(N : ℝ)))) := by
    intro j hjg
    obtain ⟨u1, u2, r1, r2⟩ := hj j hjg
    obtain ⟨n1, n2⟩ := hn I B hB1 j
    obtain ⟨-, n2'⟩ := hn J B' hB1' j
    have hsub := tl_near 𝒟 hL0 hε hΨ (fun z hz => hfin (J.ι z) (B' z) j (hB1' z) hz) hsupp (j := j)
    have hCAq : 0 ≤ C * A * q := by positivity
    have r3 : IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) B' (r j) := r1.mono hL0.le le_rfl le_rfl le_rfl (by
      rintro z x ⟨p, hp, hx⟩
      exact tl_reg 𝒟 hL0 hsupp hp x.2 (hx x.2 (by rw [dist_self]; positivity)))
    have r4 : IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) (cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B' w)) (L ^ (1 / 3 : ℝ) / 7)) (r j) := r1.mono hL0.le le_rfl le_rfl le_rfl (by
      rintro z x ⟨p, hp, hx⟩
      exact ⟨p, hsub z hp, fun y hy => hx y (hy.trans (by linarith))⟩)
    set Q := opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B' w)) (tl 𝒟 L j B' Φ) Φ with hQ
    set R := opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ with hR
    have hreach : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B' w)) Ψ := Reach.mono (hT j hjg).1 (fun _ => subset_rfl) hsub
    have eR : R = opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B' w)) Ψ := opCut_enlarge Em 𝒟 (hT j hjg).1 hreach
    refine ⟨Q (R (u j)), ?_, ?_, ?_⟩
    · have a1 := h₂ J J' B' Φ A' (C * A * q) _ (r j) hΦ hB1' hT' hen r3
      have a2 := h₃ J J' B' Φ A' (C * A * q) _ (r j) j hjg hΦ hB1' hT' (hen.trans (by linarith)) (r3.mono hL0.le le_rfl le_rfl le_rfl fun w => Clus.subset_nbhd (by positivity) _) r4
      have a3 : ‖Q (r j) - Q (R (u j))‖ ≤ |Cc| * A' * l * (C * A * q * η) := by
        rw [← map_sub]
        have b1 := (h₄ L hL₄ L (𝒟.grid L j) J J' (fun w => 𝒟.near L j (B' w)) (tl 𝒟 L j B' Φ) Φ A' le_rfl hself n1 n2'.short (Half.short (hT' j hjg).2) hΦ).1
        refine (Q.le_of_opNorm_le b1 _).trans ?_
        have b2 : Cc * A' * L ^ (1 / 50 : ℝ) ≤ |Cc| * A' * l := by gcongr; exact le_abs_self Cc
        refine mul_le_mul b2 ?_ (norm_nonneg _) (by positivity)
        rw [norm_sub_rev]; exact r2
      have a4 : ‖O' (r j) - Q (R (u j))‖ ≤ Ca * A' * (C * A * q) * η + Cb * A' * (C * A * q) * η + |Cc| * A' * l * (C * A * q * η) := by
        have e : O' (r j) - Q (R (u j)) = (O' (r j) - opSum Em 𝒟 L B' Φ (r j)) + (opSum Em 𝒟 L B' Φ (r j) - Q (r j)) + (Q (r j) - Q (R (u j))) := by abel
        rw [e]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) a3)
      refine a4.trans ?_
      have b3 : (Ca * C + Cb * C) * (D * η) ≤ (Ca * C + Cb * C) * (D * (l * η)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηX hD0) (by positivity)
      calc _ = (Ca * C + Cb * C) * (D * η) + |Cc| * C * (D * (l * η)) := by rw [hD]; ring
        _ ≤ (Ca * C + Cb * C) * (D * (l * η)) + |Cc| * C * (D * (l * η)) := add_le_add b3 le_rfl
        _ = _ := by ring
    · have a1 := (h₅ L hL₅ (𝒟.grid L j) I J J' (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B' w)) (tl 𝒟 L j B' Φ) Ψ Φ A A' (2 * q) (u j) n1 n2.short n2'.short (Half.short (hT' j hjg).2) hΨ hΦ hreach
        (u1.mono hL0.le le_rfl (by linarith) le_rfl fun _ => subset_rfl)).1
      rw [← eR, ← hQ] at a1
      have hreach' : Reach 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B' Φ) (Φ.comp Ψ) := by
        intro w z n o k t l' ho hl' i
        unfold OpData.blk at hl'
        have b1 := left_ne_zero_of_mul hl'
        obtain ⟨y, a, b2, b3⟩ := comp_ne hΨ hΦ (right_ne_zero_of_mul hl')
        have b4 := hreach w y n o k a l' ho (mul_ne_zero b1 b3)
        exact (hT' j hjg).1 y z n a k t l' b4 (mul_ne_zero b1 b2) i
      rw [opCut_enlarge Em 𝒟 hreach' (hT'' j hjg).1] at a1
      have a2 := h₆ I J' B (Φ.comp Ψ) (A * A') (2 * q) _ (u j) j hjg hΦΨ hB1 hT'' (by linarith : 81 / 80 * P.Y ≤ 41 / 40 * P.Y) (u2.mono hL0.le le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl)
        (u1.mono hL0.le le_rfl le_rfl le_rfl fun w => (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith) w))
      rw [norm_sub_rev] at a2
      refine (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B (Φ.comp Ψ)) (Φ.comp Ψ) (u j)) _).trans ((add_le_add a1 a2).trans ?_)
      have b1 : Cd * A * A' * (2 * q) * h ≤ 2 * |Cd| * (D * h) := by
        have : Cd * (2 * (D * h)) ≤ |Cd| * (2 * (D * h)) := mul_le_mul_of_nonneg_right (le_abs_self Cd) (by positivity)
        calc Cd * A * A' * (2 * q) * h = Cd * (2 * (D * h)) := by rw [hD]; ring
          _ ≤ |Cd| * (2 * (D * h)) := this
          _ = _ := by ring
      have b2 : Ce * (A * A') * (2 * q) * η ≤ 2 * Ce * (D * (l * η)) := by
        calc Ce * (A * A') * (2 * q) * η = 2 * Ce * (D * η) := by rw [hD]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηX hD0) (by positivity)
      exact add_le_add b1 b2
    · intro hdis
      have a1 := (h₅ L hL₅ (𝒟.grid L j) I J J' (fun w => 𝒟.near L j (B w)) (fun w => 𝒟.near L j (B' w)) (tl 𝒟 L j B' Φ) Ψ Φ A A' (2 * q) (u j) n1 n2.short n2'.short (Half.short (hT' j hjg).2) hΨ hΦ hreach
        (u1.mono hL0.le le_rfl (by linarith) le_rfl fun _ => subset_rfl)).2 hdis
      rw [← eR, ← hQ] at a1
      refine a1.trans ?_
      have : Cd * (2 * (D * L ^ (-(N : ℝ)))) ≤ |Cd| * (2 * (D * L ^ (-(N : ℝ)))) := mul_le_mul_of_nonneg_right (le_abs_self Cd) (by positivity)
      calc Cd * A * A' * (2 * q) * L ^ (-(N : ℝ)) = Cd * (2 * (D * L ^ (-(N : ℝ)))) := by rw [hD]; ring
        _ ≤ |Cd| * (2 * (D * L ^ (-(N : ℝ)))) := this
        _ = _ := by ring
  choose! y hy1 hy2 hy3 using one
  have t1 : ‖O' (O v - ∑ j ∈ Finset.range P.grids, r j)‖ ≤ C₀ * C * (D * (l * η)) := by
    refine ((nO' _).trans (mul_le_mul_of_nonneg_left hr hO'0)).trans_eq ?_
    rw [hD]; ring
  have t2 : ‖∑ j ∈ Finset.range P.grids, (O' (r j) - y j)‖ ≤ M * ((Ca * C + Cb * C + |Cc| * C) * (D * (l * η))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hy1 j (Finset.mem_range.1 hj)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have t3 : ‖∑ j ∈ Finset.range P.grids, (y j - G' (u j))‖ ≤ M * (2 * |Cd| * (D * h) + 2 * Ce * (D * (l * η))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hy2 j (Finset.mem_range.1 hj)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have t4 : ‖G' (v - ∑ j ∈ Finset.range P.grids, u j)‖ ≤ C₈ * (D * (l * η)) := by
    calc ‖G' (v - ∑ j ∈ Finset.range P.grids, u j)‖ ≤ C₈ * (A * A') * l * (q * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) :=
          (h₈ L I J' B (Φ.comp Ψ) (A * A') le_rfl hself hΦΨ hB1 hT'' _).trans (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = C₈ * (D * (l * Real.exp (-(c' * L ^ (1 / 20 : ℝ))))) := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη1.trans hηX) hD0) hC₈
  have t5 : ‖G v - G' v‖ ≤ C₉ * (D * (l * η)) := by
    refine (h₉ I J' B (Φ.comp Ψ) (A * A') q Y' v hΦΨ hB1 hT'' (by linarith) hv).trans ?_
    calc C₉ * (A * A') * q * η = C₉ * (D * η) := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηX hD0) hC₉
  have e1 : O' (O v) = O' (O v - ∑ j ∈ Finset.range P.grids, r j) + ∑ j ∈ Finset.range P.grids, (O' (r j) - y j) + ∑ j ∈ Finset.range P.grids, y j := by
    rw [Finset.sum_sub_distrib, map_sub, map_sum]; abel
  have e2 : O' (O v) - G v = O' (O v - ∑ j ∈ Finset.range P.grids, r j) + ∑ j ∈ Finset.range P.grids, (O' (r j) - y j) + ∑ j ∈ Finset.range P.grids, (y j - G' (u j)) - G' (v - ∑ j ∈ Finset.range P.grids, u j) - (G v - G' v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, map_sub, map_sub, map_sum, map_sum]; abel
  have hZ1 : 0 ≤ C₀ * C₀ * (D * (l * η)) := by positivity
  have hZ2 : 0 ≤ C₁₀ * (D * (l * η)) := by positivity
  have hZ3 : 0 ≤ C₈ * (D * (l * η)) := by positivity
  have hZ4 : 0 ≤ C₉ * (D * (l * η)) := by positivity
  have hZ5 : 0 ≤ M * (2 * Ce * (D * (l * η))) := by positivity
  have eS : (C₀ * C + M * (Ca * C + Cb * C + |Cc| * C + 2 * Ce) + C₈ + C₉ + C₀ * C₀ + C₁₀) * (D * (l * η)) = C₀ * C * (D * (l * η)) + M * ((Ca * C + Cb * C + |Cc| * C) * (D * (l * η))) + M * (2 * Ce * (D * (l * η))) + C₈ * (D * (l * η)) +
      C₉ * (D * (l * η)) + C₀ * C₀ * (D * (l * η)) + C₁₀ * (D * (l * η)) := by ring
  rw [mul_add] at t3
  by_cases hdis : Sym.Disjoint P Φ Ψ
  · refine ⟨2 * |Cd| * (D * L ^ (-(N : ℝ))), 2 * |Cd| * (D * h), 0, ?_, ?_, le_rfl, fun _ => le_rfl⟩
    · have t6 : ‖∑ j ∈ Finset.range P.grids, y j‖ ≤ M * (2 * |Cd| * (D * L ^ (-(N : ℝ)))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hy3 j (Finset.mem_range.1 hj) hdis).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [e1]
      refine (norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t6)).trans ?_
      rw [eS]; linarith
    · rw [e2]
      refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)) t4)) t5)).trans ?_
      rw [eS]; linarith
  · refine ⟨‖O' (O v)‖ / M, 2 * |Cd| * (D * h), 0, ?_, ?_, le_rfl, fun hd => absurd hd hdis⟩
    · have hM1 : 0 < M := by rw [hM]; unfold CalcParam.grids; positivity
      rw [mul_div_cancel₀ _ hM1.ne']
      exact le_add_of_nonneg_left (by positivity)
    · rw [e2]
      refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)) t4)) t5)).trans ?_
      rw [eS]; linarith

end IsingCompleteness.Asm
