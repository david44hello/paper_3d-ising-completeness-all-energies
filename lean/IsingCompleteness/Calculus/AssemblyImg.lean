-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyAlg

/-!
# The image of a state

A state is a sum of states `u j` that are good for one grid each, and the operator maps `u j` to a state on the new cells of the grid `j`, up to a negligible vector.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- A state with negative energies is exponentially small. -/
theorem neg_small {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (hY : Y' < 0) (hv : IsState Em c L Y' q B v) : ‖v‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hv
  refine norm_le_of_sqLe (hvu.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)
  have h1 : T.occ (u w) = 0 := low_zero (hY.trans T.m_pos) (Or.inr hY) (u w) (hu w)
  have h2 : v w = T.occ (v w - u w) := by rw [map_sub, h1, sub_zero]; exact (hv1 w).symm
  conv_lhs => rw [h2]
  exact occ_norm_le _

/-- A new cell contains the position of a cluster at which the symbol does not vanish. -/
theorem img_point {L : ℝ} (hL : 0 < L) {j : ℕ} {I J : Idx} {B : Reg I} {Ψ : Sym I J} {z : J.W} {p : J.ι z × (𝒟.grid L j).Z} (hp : p ∈ tl 𝒟 L j B Ψ z) :
    ∃ (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt) (i : Fin n), Room P.m P.Y (1 / 6) l ∧ Ψ w z n o t l ≠ 0 ∧ InReg (nbhd (𝒟.reach * L) (B w)) o l ∧ p.1 = t i ∧
      ∀ x ∈ (𝒟.grid L j).D p.2, dist x (toPlane (l i).2.2) ≤ 𝒟.reach * L := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  obtain ⟨w, n, o, c, t, l, ho, hl, i, hi⟩ := mem_reachL hp
  obtain ⟨l', h3, h4, h5, h6⟩ := blk_near hL ho hl
  refine ⟨w, n, o, t, l', i, h3, h4, h5, congrArg Prod.fst hi, fun x hx => ?_⟩
  have e2 : p.2 = c i := congrArg Prod.snd hi
  rw [e2] at hx
  have h7 : dist x ((𝒟.grid L j).z (c i)) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ) := hx
  have h8 : 0 ≤ L ^ (7 / 20 : ℝ) := by positivity
  have h9 := h6 i
  have h10 := dist_triangle_right x (toPlane (l' i).2.2) ((𝒟.grid L j).z (c i))
  have e : 𝒟.reach * L = 10 * (𝒟.ε₁ * L) + 10 * (𝒟.κ * L) + 10 * (𝒟.κ / P.m * L) := by unfold OpData.reach; ring
  have h11 : 0 ≤ 𝒟.κ / P.m * L := by positivity
  have h12 : 0 ≤ 𝒟.κ * L := by positivity
  have h13 : 0 ≤ 𝒟.ε₁ * L := by positivity
  rw [e]
  linarith

theorem reach_pos : 0 < 𝒟.reach := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  unfold OpData.reach; positivity

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- **A state and its image** in terms of the grids. -/
theorem split_image (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) : ∃ c' > 0, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A q Y' : ℝ) (v : T.Fam I), IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) →
    TgtOK 𝒟 L L B Ψ → 0 ≤ Y' → Y' ≤ P.Y → IsState Em c L Y' q B v → ∃ (u : ℕ → T.Fam I) (r : ℕ → T.Fam J), ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧
      ‖opGrid Em 𝒟 L B Ψ v - ∑ j ∈ Finset.range P.grids, r j‖ ≤ C * A * q * L ^ (-(N : ℝ)) ∧ ∀ j < P.grids,
        IsState Em c' L (81 / 80 * P.Y) (2 * q) (cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ) / 6)) (u j) ∧ IsState Em c' L (81 / 80 * P.Y) (2 * q) (B.nbhd (2 * L ^ (1 / 4 : ℝ))) (u j) ∧
          IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) (cellReg (𝒟.grid L j) (tl 𝒟 L j B Ψ) (L ^ (1 / 3 : ℝ) / 6)) (r j) ∧
            ‖opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ (u j) - r j‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨c₃, hc₃, h₁⟩ := opCut_state Em 𝒟 hIn hω hmT K _ hc₂
  refine ⟨min (cc (cc c)) c₃, lt_min hc₂ hc₃, fun N => ?_⟩
  obtain ⟨C₁, L₁, h₁⟩ := h₁ N
  obtain ⟨C₂, hC₂, h₂⟩ := in_grid Em 𝒟 hIn hω hmT hEq K hc₂ N
  obtain ⟨C₃, hC₃, h₃⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  obtain ⟨C₄, hC₄, h₄⟩ := grid_sum Em 𝒟 hIn hω hmT K hc N
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  refine ⟨C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|) + 2 * |C₁|, by positivity, ?_⟩
  filter_upwards [split_at Em 𝒟 hIn hω hmT hc, eventually_ge_atTop L₁, h₂, h₃, h₄, near_short Em 𝒟 hIn hω hmT, step_le, log_large, self_exp, exp_neg_pow N hc₂ (1 / 50)]
    with L hsp hL₁ h₂ h₃ h₄ hn hst hlog hself hexp I J B Ψ A q Y' v hΨ hB hT hY0 hYP hv
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have h20 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  have hlog0 : 0 < Real.log L := by linarith
  obtain ⟨u, hu, hu'⟩ := hsp I B v Y' q hB (by linarith) (hv.mono hL0 le_rfl le_rfl le_rfl fun w => Clus.subset_nbhd hs0.le _)
  have he : (1 + 1 / (8 * Real.log L)) * Y' ≤ 81 / 80 * P.Y := (gain_le hY.le hYP hlog).trans (by linarith)
  have shr : ∀ {j : ℕ} {r : ℝ}, r ≤ L ^ (1 / 3 : ℝ) → ∀ w, cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ)) w ⊆ cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) r w := fun {j _} hr w =>
    (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (by linarith) w)
  have hen : (1 + 1 / (2 * Real.log L)) * ((1 + 1 / (8 * Real.log L)) * Y') ≤ (1 + 1 / Real.log L) * Y' := by
    set t := 1 / Real.log L with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hlog
    have e1 : 1 / (2 * Real.log L) = t / 2 := by rw [ht]; field_simp
    have e2 : 1 / (8 * Real.log L) = t / 8 := by rw [ht]; field_simp
    rw [e1, e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hY0
  have himg : ∀ j < P.grids, ∃ r : T.Fam J, IsState Em c₃ L ((1 + 1 / Real.log L) * Y') (2 * |C₁| * A * q) (cellReg (𝒟.grid L j) (tl 𝒟 L j B Ψ) (L ^ (1 / 3 : ℝ) / 6)) r ∧
      ‖opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ (u j) - r‖ ≤ 2 * |C₁| * A * q * L ^ (-(N : ℝ)) := by
    intro j hj
    obtain ⟨u1, -, -⟩ := hu' j hj
    obtain ⟨n1, n2⟩ := hn I B hB j
    obtain ⟨r, hr, hr2⟩ := h₁ L hL₁ (𝒟.grid L j) I J (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ A (L ^ (1 / 3 : ℝ)) (2 * q) _ (u j) Set.univ n1 n2.short (Half.short (hT j hj).2) hΨ (by linarith) (he.trans (by linarith))
      (u1.mono hL0 le_rfl le_rfl le_rfl fun w x hx => ⟨hx, Set.mem_univ _⟩)
    have hC : C₁ * A * (2 * q) ≤ 2 * |C₁| * A * q := by
      have : C₁ * A * (2 * q) ≤ |C₁| * A * (2 * q) := by gcongr; exact le_abs_self C₁
      linarith
    refine ⟨r, hr.mono hL0 le_rfl hen hC fun w => Set.inter_subset_left.trans ?_, hr2.trans (mul_le_mul_of_nonneg_right hC hLN.le)⟩
    exact (Clus.subset_nbhd (le_refl (0 : ℝ)) _).trans (cellReg_nbhd (𝒯 := 𝒟.grid L j) (tl 𝒟 L j B Ψ) (by linarith) w)
  choose! r hr hr2 using himg
  have hCr : 2 * |C₁| * A * q ≤ (C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|) + 2 * |C₁|) * A * q := by
    have : 0 ≤ C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|) := by positivity
    have h0 : 0 ≤ (C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|)) * A * q := by positivity
    linarith
  refine ⟨u, r, hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) h20))) hq), ?_, fun j hj => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hterm : ∀ j ∈ Finset.range P.grids, ‖opSum Em 𝒟 L B Ψ (u j) - r j‖ ≤ (2 * C₂ + 2 * |C₁|) * A * q * L ^ (-(N : ℝ)) := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      obtain ⟨u1, u2, -⟩ := hu' j hj
      have k1 := h₂ I J B Ψ A (2 * q) _ (u j) j hj hΨ hB hT (he.trans (by linarith)) (u2.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl) (u1.mono hL0 le_rfl le_rfl le_rfl (shr (by linarith)))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ (u j)) _).trans ((add_le_add k1 (hr2 j hj)).trans_eq ?_)
      ring
    set x := v - ∑ j ∈ Finset.range P.grids, u j with hx
    have e1 : opGrid Em 𝒟 L B Ψ v - ∑ j ∈ Finset.range P.grids, r j = (opGrid Em 𝒟 L B Ψ v - opSum Em 𝒟 L B Ψ v) + opSum Em 𝒟 L B Ψ x + ∑ j ∈ Finset.range P.grids, (opSum Em 𝒟 L B Ψ (u j) - r j) := by
      rw [hx, Finset.sum_sub_distrib, map_sub, map_sum]; abel
    have n1 := h₄ I J B Ψ A q Y' v hΨ hB hT (by linarith) hv
    have n2 : ‖opSum Em 𝒟 L B Ψ x‖ ≤ C₃ * A * q * L ^ (-(N : ℝ)) := by
      refine (h₃ L I J B Ψ A le_rfl hself hΨ hB hT x).trans ?_
      calc C₃ * A * L ^ (1 / 50 : ℝ) * ‖x‖ ≤ C₃ * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = C₃ * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    have n3 := (norm_sum_le (Finset.range P.grids) fun j => opSum Em 𝒟 L B Ψ (u j) - r j).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at n3
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_)
    have h0 : 0 ≤ 2 * |C₁| * A * q * L ^ (-(N : ℝ)) := by positivity
    calc _ = (C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|)) * A * q * L ^ (-(N : ℝ)) := by rw [hM]; ring
      _ ≤ (C₄ + C₃ + M * (2 * C₂ + 2 * |C₁|)) * A * q * L ^ (-(N : ℝ)) + 2 * |C₁| * A * q * L ^ (-(N : ℝ)) := le_add_of_nonneg_right h0
      _ = _ := by ring
  · exact (hu' j hj).1.mono hL0 (min_le_left _ _) he le_rfl (shr (by linarith))
  · exact (hu' j hj).2.1.mono hL0 (min_le_left _ _) he le_rfl fun _ => subset_rfl
  · exact (hr j hj).mono hL0 (min_le_right _ _) le_rfl hCr fun _ => subset_rfl
  · exact (hr2 j hj).trans (mul_le_mul_of_nonneg_right hCr hLN.le)

/-- The operators of the grids on all vectors. -/
theorem grid_norm₀ (K : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L B Ψ → ∀ x, ‖opGrid Em 𝒟 L B Ψ x‖ ≤ C * A * L ^ (1 / 50 : ℝ) * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := opSum_norm₀ Em 𝒟 hIn hω hmT K
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, self_exp, good_φ₁ 𝒟, eventually_ge_atTop 1] with L h hself hφ hL1 I J B Ψ A hΨ hB hT x
  obtain ⟨Λ, -, hψ, -⟩ := hφ
  have hA := hΨ.amp
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  exact (h L I J B Ψ A le_rfl hself hΨ hB hT _).trans (mul_le_mul_of_nonneg_left (first_norm_le Em 𝒟 hψ B x) (by positivity))

/-- **Localization.** -/
theorem grid_localize (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) : ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (B' : Reg J) (v : T.Fam I) (Y' q : ℝ),
    IsSym P K L A Ψ → IsCell L B → IsCell L B' → Y' ≤ P.Y → IsState Em c L Y' q B v →
    (∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (𝒟.reach * L) (B w)) o l → InReg (B' z) t l) →
      ∃ u : T.Fam J, IsState Em c' L ((1 + 1 / Real.log L) * Y') (C * A * q) (Reg.nbhd (𝒟.reach * L) B') u ∧ ‖opGrid Em 𝒟 L B Ψ v - u‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨c', hc', h₁⟩ := split_image Em 𝒟 hIn hω hmT hEq K hc
  refine ⟨c', hc', fun N => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ N
  obtain ⟨C₂, hC₂, h₂⟩ := grid_norm₀ Em 𝒟 hIn hω hmT K
  set M : ℝ := ((P.grids : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (((h₁.and h₂).and (tgt_ok 𝒟)).and ((eventually_ge_atTop 1).and (exp_neg_pow N hc (1 / 50))))
  refine ⟨M * C₁ + C₁ + C₂, L₀, fun L hL I J Ψ A B B' v Y' q hΨ hB hB' hY hv hsupp => ?_⟩
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, hL1, hexp⟩ := h L hL
  have hL0 : 0 < L := by linarith
  have hA := hΨ.amp
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have h50 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
  have hB1 : ∀ w, InBalls (Rb L) (B w) := hB.balls hL0.le
  have hT := h₃ L le_rfl I J B Ψ hΨ.occupied (tame_image hL1 hB' hsupp)
  rcases lt_or_ge Y' 0 with hneg | hpos
  · refine ⟨0, isState_zero Em (by positivity) _, ?_⟩
    rw [sub_zero]
    have h4 : 0 ≤ (M * C₁ + C₁) * A * q * L ^ (-(N : ℝ)) := by positivity
    calc ‖opGrid Em 𝒟 L B Ψ v‖ ≤ C₂ * A * L ^ (1 / 50 : ℝ) * ‖v‖ := h₂ I J B Ψ A hΨ hB1 hT v
      _ ≤ C₂ * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left (neg_small Em hneg hv) (by positivity)
      _ = C₂ * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ C₂ * A * q * L ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (M * C₁ + C₁) * A * q * L ^ (-(N : ℝ)) + C₂ * A * q * L ^ (-(N : ℝ)) := le_add_of_nonneg_left h4
      _ = _ := by ring
  · obtain ⟨u, r, -, hr, hj⟩ := h₁ I J B Ψ A q Y' v hΨ hB1 hT hpos hY hv
    have hreg : ∀ j < P.grids, IsState Em c' L ((1 + 1 / Real.log L) * Y') (C₁ * A * q) (Reg.nbhd (𝒟.reach * L) B') (r j) := fun j hjg => by
      refine (hj j hjg).2.2.1.mono hL0.le le_rfl le_rfl le_rfl ?_
      rintro z x ⟨p, hp, hx⟩
      obtain ⟨w, n, o, t, l, i, k1, k2, k3, k4, k5⟩ := img_point 𝒟 hL0 hp
      refine ⟨toPlane (l i).2.2, ?_, k5 x.2 (hx x.2 (by rw [dist_self]; positivity))⟩
      have k6 := hsupp w z n o t l k1 k2 k3 i
      simp only at k4
      rw [k4]; exact k6
    refine ⟨∑ j ∈ Finset.range P.grids, r j, (isState_sum Em (by positivity) P.grids r hreg).mono hL0.le le_rfl le_rfl ?_ fun _ => subset_rfl, hr.trans ?_⟩
    · have h4 : 0 ≤ (C₁ + C₂) * A * q := by positivity
      calc (P.grids : ℝ) * (C₁ * A * q) ≤ M * (C₁ * A * q) + (C₁ + C₂) * A * q := le_add_of_nonneg_right h4
        _ = _ := by ring
    · have h4 : 0 ≤ (M * C₁ + C₂) * A * q * L ^ (-(N : ℝ)) := by positivity
      calc C₁ * A * q * L ^ (-(N : ℝ)) ≤ C₁ * A * q * L ^ (-(N : ℝ)) + (M * C₁ + C₂) * A * q * L ^ (-(N : ℝ)) := le_add_of_nonneg_right h4
        _ = _ := by ring

end IsingCompleteness.Asm
