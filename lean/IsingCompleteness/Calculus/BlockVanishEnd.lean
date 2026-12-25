-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanishOne
public import IsingCompleteness.Calculus.BlockVanishFam

/-!
# Vanishing, the identity and disjoint supports for matrices of functions

The proofs of the theorems of `Calculus/BlockVanish.lean`: the bounds for one vector of `Calculus/BlockVanishOne.lean`, for every entry of the matrix, and the Schur test of `Calculus/BlockVanishFam.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Van
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps Blk BlkSt

/-! ### Numbers -/

/-- The order of Taylor's formula. -/
def Mm (N n₁ : ℕ) : ℕ := 8000 * (N + n₁)

/-- The order of the approximations. -/
def Nn (N n₁ : ℕ) : ℕ := N + Mm N n₁ + 1 + n₁

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 16000 := by
  have hm := P.m_pos
  have h1 : 1 ≤ P.Y / P.m := (one_le_div hm).2 P.Y_large
  have h2 : (16 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have h3 := P.δ_small
  have h4 : P.δ * (1000 * 16) ≤ P.δ * (1000 * (1 + P.Y / P.m) ^ 4) := mul_le_mul_of_nonneg_left (by linarith) P.δ_pos.le
  linarith

theorem pow_lam {L δ : ℝ} (hL : 1 ≤ L) (e : ℕ) : (L ^ δ) ^ e = L ^ (δ * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]

/-- The growth of the derivatives is much smaller than the gain. -/
theorem ngl_num {δ : ℝ} (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 16000) (N n₁ : ℕ) {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : n ≤ n₁) :
    (L ^ δ) ^ (Mm N n₁ + 1 + 5 * n) * (L ^ δ) ^ (Mm N n₁ + 1 + 5 * n) * ngl L (Mm N n₁) (Nn N n₁) ≤ 2 * L ^ (-(N : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hn' : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hM : ((Mm N n₁ : ℕ) : ℝ) = 8000 * (N + n₁) := by unfold Mm; push_cast; ring
  have hN : ((Nn N n₁ : ℕ) : ℝ) = N + 8000 * (N + n₁) + 1 + n₁ := by unfold Nn; push_cast; rw [hM]
  have he : δ * ((Mm N n₁ + 1 + 5 * n : ℕ) : ℝ) ≤ 1 / 16000 * (8000 * (N + n₁) + 1 + 5 * n₁) := by
    push_cast
    rw [hM]
    exact mul_le_mul hδ1 (by linarith) (by positivity) (by norm_num)
  rw [pow_lam hL, ← Real.rpow_add hL0, ngl, mul_add, ← Real.rpow_add hL0, ← Real.rpow_add hL0, two_mul]
  refine add_le_add (rpow_le_rpow_of hL ?_) (rpow_le_rpow_of hL ?_)
  · have : ((Mm N n₁ + 1 : ℕ) : ℝ) = 8000 * (N + n₁) + 1 := by push_cast; rw [hM]
    rw [this]; linarith
  · rw [hN]; linarith

theorem exp_num {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (N n₁ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ n ≤ n₁, (L ^ δ) ^ (5 * n) * (L ^ δ) ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ C * L ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := Blk.pow_exp_bdd (δ * (5 * n₁) + δ * (5 * n₁) + N) (1 / 20) c (by norm_num) hc
  refine ⟨C, hC, fun L hL n hn => ?_⟩
  have hL0 : 0 < L := by linarith
  have hn' : (n : ℝ) ≤ n₁ := by exact_mod_cast hn
  have h1 : (L ^ δ) ^ (5 * n) ≤ L ^ (δ * (5 * n₁)) := by
    rw [pow_lam hL]
    refine rpow_le_rpow_of hL (mul_le_mul_of_nonneg_left ?_ hδ)
    push_cast; linarith
  have h2 : L ^ (δ * (5 * n₁)) * L ^ (δ * (5 * n₁)) = L ^ (δ * (5 * n₁) + δ * (5 * n₁) + N) * L ^ (-(N : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
  calc (L ^ δ) ^ (5 * n) * (L ^ δ) ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (δ * (5 * n₁)) * L ^ (δ * (5 * n₁)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by gcongr
    _ = (L ^ (δ * (5 * n₁) + δ * (5 * n₁) + N) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) * L ^ (-(N : ℝ)) := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h L hL) (Real.rpow_nonneg hL0.le _)

theorem unif_mass (R : ℝ) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ n₁, massC R K n ≤ B :=
  ⟨∑ n ∈ Finset.range (n₁ + 1), massC R K n, Finset.sum_nonneg fun n _ => massC_nonneg _ _ _, fun n hn =>
    Finset.single_le_sum (f := fun n => massC R K n) (fun i _ => massC_nonneg _ _ _) (Finset.mem_range.2 (by omega))⟩

/-! ### The region of the variables -/

theorem norm_two (a b : ℝ) : ‖(!₂[a, b] : Graf.V2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

/-- Near a point where no cutoff vanishes the energies and momenta are near the spectrum and the positions are bounded. -/
theorem region {n : ℕ} {m Y κ : ℝ} (hm : 0 < m) (hY : 0 < Y) (hκ : 0 < κ) {l : Quant.Par n} (h1 : piE n l ∈ setE n m Y) (h2 : ∀ i j, |l (i, kIx j)| ≤ κ) :
    ∀ᶠ l' in nhds (eP (Fin n) l), Room m Y (1 / 8) l' ∧ ∀ i, ‖(l' i).2.2‖ ≤ 2 * κ := by
  obtain ⟨a1, a2⟩ := h1
  have b1 : ∀ c, (1 - 1 / 8) * m < (eP (Fin n) l c).1 := fun c => by
    have h3 : 9 / 10 * m ≤ (eP (Fin n) l c).1 := (a1 c).1
    linarith
  have b2 : ∀ c, ‖(eP (Fin n) l c).2.1‖ < (1 + 1 / 8) * (eP (Fin n) l c).1 := fun c => by
    have h3 : 9 / 10 * m ≤ (eP (Fin n) l c).1 := (a1 c).1
    have h4 : l (c, 1) ^ 2 + l (c, 2) ^ 2 ≤ 6 / 5 * (eP (Fin n) l c).1 ^ 2 := (a1 c).2
    have h5 : ‖(eP (Fin n) l c).2.1‖ ^ 2 = l (c, 1) ^ 2 + l (c, 2) ^ 2 := norm_two _ _
    have h6 : 0 < (eP (Fin n) l c).1 := by linarith
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h5]; nlinarith [pow_pos h6 2]
  have b3 : ∑ c, (eP (Fin n) l c).1 < (1 + 1 / 8) * Y := by
    have h3 : ∑ c, (eP (Fin n) l c).1 ≤ 111 / 100 * Y := a2
    linarith
  have b4 : ∀ i, ‖(eP (Fin n) l i).2.2‖ < 2 * κ := fun i => by
    have h3 : |l (i, 3)| ≤ κ := by simpa [kIx] using h2 i 0
    have h4 : |l (i, 4)| ≤ κ := by simpa [kIx] using h2 i 1
    have h5 : ‖(eP (Fin n) l i).2.2‖ ^ 2 = l (i, 3) ^ 2 + l (i, 4) ^ 2 := norm_two _ _
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs] at h6 h7
    rw [h5]; nlinarith [pow_pos hκ 2]
  have c1 : ∀ᶠ l' in nhds (eP (Fin n) l), ∀ c, (1 - 1 / 8) * m < (l' c).1 := Filter.eventually_all.2 fun c =>
    (isOpen_lt continuous_const (by fun_prop : Continuous fun l' : Fin n → Pt => (l' c).1)).mem_nhds (b1 c)
  have c2 : ∀ᶠ l' in nhds (eP (Fin n) l), ∀ c, ‖(l' c).2.1‖ < (1 + 1 / 8) * (l' c).1 := Filter.eventually_all.2 fun c =>
    (isOpen_lt (by fun_prop : Continuous fun l' : Fin n → Pt => ‖(l' c).2.1‖) (by fun_prop)).mem_nhds (b2 c)
  have c3 : ∀ᶠ l' in nhds (eP (Fin n) l), ∑ c, (l' c).1 < (1 + 1 / 8) * Y :=
    (isOpen_lt (by fun_prop : Continuous fun l' : Fin n → Pt => ∑ c, (l' c).1) continuous_const).mem_nhds b3
  have c4 : ∀ᶠ l' in nhds (eP (Fin n) l), ∀ i, ‖(l' i).2.2‖ < 2 * κ := Filter.eventually_all.2 fun c =>
    (isOpen_lt (by fun_prop : Continuous fun l' : Fin n → Pt => ‖(l' c).2.2‖) continuous_const).mem_nhds (b4 c)
  filter_upwards [c1, c2, c3, c4] with l' d1 d2 d3 d4
  exact ⟨⟨fun c => ⟨d1 c, d2 c⟩, d3⟩, fun i => (d4 i).le⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### Vanishing -/

theorem blk_vanish_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (K : ℕ → ℝ) (n₁ : ℕ) (s : ℝ), 0 < s → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsState Em c L (21 / 20 * P.Y) q (ptReg z (s * L)) v →
      (∀ w w' l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → F w w' l = 0) → ‖blkOp T z L F v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY0 := Blk.Y_pos P
  have hmY := P.Y_large
  have hδ0 := P.δ_pos.le
  obtain ⟨C₁, hC₁, hv⟩ := van_one Em hIn hω (21 / 20 * P.Y) P.Y (by rw [← hm]; linarith) hY0 (by linarith)
  refine ⟨4 * C₁, by linarith, fun K n₁ s hs c hc N => ?_⟩
  set M := Mm N n₁ with hMd
  set N₁ := Nn N n₁ with hN₁d
  obtain ⟨C, hC, hev⟩ := unif_n (fun n => hv n s c hs hc M N₁) n₁
  obtain ⟨B, hB, hBn⟩ := unif_mom (radB P K) K n₁ (M + 1)
  obtain ⟨B₂, hB₂, hBn₂⟩ := unif_mass (radB P K) K n₁
  obtain ⟨C₂, hC₂, hexp⟩ := exp_num (δ := P.δ) hδ0 hc N n₁
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨C * B * 8 + B₂ * C₂, L₁, fun L hL W W' n z z' F A q v hn h hst hF => ?_⟩
  obtain ⟨hevL, hL1⟩ := hL₁ L hL
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  obtain ⟨C', hC', hC'C, hvan⟩ := hevL n hn
  have hM := h.mat
  have hlam : 1 ≤ L ^ P.δ := Real.one_le_rpow hL1 hδ0
  have hng := ngl_nonneg hL0.le M N₁
  obtain ⟨u, Nw, hlev, hvu, hNw, hNs⟩ := state_lev Em hc.le hL0.le hst
  have hq := state_nonneg Em hst
  have hA := h.amp
  have hnum := ngl_num hδ0 (delta_le P) N n₁ hL1 hn
  have hex := hexp L hL1 n hn
  rw [← hMd, ← hN₁d] at hnum
  set lam := L ^ P.δ with hlamd
  set p := L ^ (-(N : ℝ)) with hp
  have hBA : momK (radB P K) K n (M + 1) * A * lam ^ (M + 1 + 5 * n) ≤ B * A * lam ^ (M + 1 + 5 * n) := by gcongr; exact hBn n hn
  have key : ‖blkOp T z L F u‖ ≤ (C' * ngl L M N₁ * (B * A * lam ^ (M + 1 + 5 * n))) * (4 * q) := by
    refine fam_schur (blkOp T z L F u) (fun w w' => T.quant (z w) L (F w w') (u w)) (blk_hasSum T hM L u) (b := fun w w' => C' * ngl L M N₁ * mF (F w w') (M + 1))
      (fun w w' => mul_nonneg (mul_nonneg hC' hng) (mF_nonneg _ _)) (by positivity) (fun w s => ?_) (fun w' s => ?_) hNw (by positivity) hNs fun w w' => ?_
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((mom_row hM hlam (M + 1) w s).trans hBA) (mul_nonneg hC' hng)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((mom_col hM hlam (M + 1) w' s).trans hBA) (mul_nonneg hC' hng)
    · suffices hb : ∀ x : T.HH (Fin n), Lev (ι := Fin n) Em (z w) (21 / 20 * P.Y) (s * L) (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * Nw w) (Nw w) x →
          ‖T.quant (z w) L (F w w') x‖ ≤ C' * ngl L M N₁ * mF (F w w') (M + 1) * Nw w from hb (u w) (hlev w)
      intro x hx
      rw [← entD_op T hM w w' (z w) hLne]
      refine (hvan hLne (z w) (Nw w) x hx (entD T hM w w') (entD_comm T hM w w' (z w) hLne) fun l => ?_).trans ?_
      · by_cases h1 : piE n l ∈ setE n T.m P.Y
        · by_cases h2 : ∃ i j, 2 * (C₁ * s) < |l (i, kIx j)|
          · exact Or.inr (Or.inr h2)
          · push Not at h2
            refine Or.inl (entD_van T hM w w' ?_)
            filter_upwards [region T.m_pos hY0 (by positivity) h1 h2] with l' hl'
            refine hF w w' l' (by rw [hm]; exact hl'.1) fun i => (hl'.2 i).trans (le_of_eq (by ring))
        · exact Or.inr (Or.inl h1)
      · have h1 := entD_mom T hM w w' (M + 1)
        have h2 := hNw w
        calc C' * (entD T hM w w').momN (M + 1) * ngl L M N₁ * Nw w ≤ C' * mF (F w w') (M + 1) * ngl L M N₁ * Nw w := by gcongr
          _ = _ := by ring
  have hop := (blk_apply_aux T (L := L) hM).1
  have hlp : 0 ≤ lam ^ (5 * n) := by positivity
  have hlp1 : 1 ≤ lam ^ (5 * n) := one_le_pow₀ hlam
  have hle1 : 1 ≤ lam ^ (M + 1 + 5 * n) := one_le_pow₀ hlam
  have key₂ : ‖blkOp T z L F (v - u)‖ ≤ (B₂ * A * lam ^ (5 * n)) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
    refine ((blkOp T z L F).le_opNorm _).trans (mul_le_mul (hop.trans ?_) hvu (norm_nonneg _) (by positivity))
    gcongr
    exact hBn₂ n hn
  have e1 : blkOp T z L F v = blkOp T z L F u + blkOp T z L F (v - u) := by rw [map_sub]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add key key₂).trans ?_)
  have f1 : lam ^ (M + 1 + 5 * n) * ngl L M N₁ ≤ 2 * p := by
    refine le_trans ?_ hnum
    refine mul_le_mul_of_nonneg_right ?_ hng
    exact le_mul_of_one_le_left (by positivity) hle1
  have f2 : lam ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ C₂ * p := by
    refine le_trans ?_ hex
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_left hlp hlp1
  have hp0 : 0 ≤ p := Real.rpow_nonneg hL0.le _
  calc C' * ngl L M N₁ * (B * A * lam ^ (M + 1 + 5 * n)) * (4 * q) + B₂ * A * lam ^ (5 * n) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))
      = C' * (B * A * (4 * q) * (lam ^ (M + 1 + 5 * n) * ngl L M N₁)) + B₂ * A * q * (lam ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
    _ ≤ C * (B * A * (4 * q) * (2 * p)) + B₂ * A * q * (C₂ * p) := by gcongr
    _ = _ := by ring

/-! ### The identity -/

theorem blk_one_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (K : ℕ → ℝ) (n₁ : ℕ) (s : ℝ), 0 < s → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (f : W → (Fin n → Pt) → ℂ) (q : ℝ)
    (v : T.Fam (Idx.pts W n)) (F : W → W → (Fin n → Pt) → ℂ), n ≤ n₁ → IsBlk P K L 1 z z F → (∀ w w', w ≠ w' → F w w' = 0) → (∀ w, F w w = f w) → IsState Em c L (21 / 20 * P.Y) q (ptReg z (s * L)) v →
      (∀ w l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → f w l = 1) → ‖blkOp T z L F v - v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  have hY0 := Blk.Y_pos P
  have hmY := P.Y_large
  have hδ0 := P.δ_pos.le
  obtain ⟨C₁, hC₁, hv⟩ := van_one Em hIn hω (21 / 20 * P.Y) P.Y (by rw [← hm]; linarith) hY0 (by linarith)
  refine ⟨4 * C₁, by linarith, fun K n₁ s hs c hc N => ?_⟩
  set M := Mm N n₁ with hMd
  set N₁ := Nn N n₁ with hN₁d
  obtain ⟨C, hC, hev⟩ := unif_n (fun n => hv n s c hs hc M N₁) n₁
  obtain ⟨B, hB, hBn⟩ := unif_mom (radB P K) K n₁ (M + 1)
  obtain ⟨B₂, hB₂, hBn₂⟩ := unif_mass (radB P K) K n₁
  obtain ⟨C₂, hC₂, hexp⟩ := exp_num (δ := P.δ) hδ0 hc N n₁
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨C * (1 + B) * 8 + (B₂ + 1) * C₂, L₁, fun L hL W n z f q v F hn h hoff hdiag hst hf => ?_⟩
  obtain ⟨hevL, hL1⟩ := hL₁ L hL
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  obtain ⟨C', hC', hC'C, hvan⟩ := hevL n hn
  have hM := h.mat
  have hlam : 1 ≤ L ^ P.δ := Real.one_le_rpow hL1 hδ0
  have hng := ngl_nonneg hL0.le M N₁
  obtain ⟨u, Nw, hlev, hvu, hNw, hNs⟩ := state_lev Em hc.le hL0.le hst
  have hq := state_nonneg Em hst
  have hnum := ngl_num hδ0 (delta_le P) N n₁ hL1 hn
  have hex := hexp L hL1 n hn
  rw [← hMd, ← hN₁d] at hnum
  set lam := L ^ P.δ with hlamd
  set p := L ^ (-(N : ℝ)) with hp
  have hlp : 0 ≤ lam ^ (5 * n) := by positivity
  have hlp1 : 1 ≤ lam ^ (5 * n) := one_le_pow₀ hlam
  have hle1 : 1 ≤ lam ^ (M + 1 + 5 * n) := one_le_pow₀ hlam
  have hval : ∀ w, (blkOp T z L F u) w = T.quant (z w) L (F w w) (u w) := fun w =>
    (blk_hasSum T hM L u w).unique (hasSum_single w fun w' hw' => quant_zero T (z w') L hM (hoff w' w hw') (u w'))
  have hmem : ∀ w : W, ‖(blkOp T z L F u) w - u w‖ ≤ (C' * ((1 + B) * lam ^ (M + 1 + 5 * n)) * ngl L M N₁) * Nw w := fun w => by
    suffices hb : ∀ x : T.HH (Fin n), Lev (ι := Fin n) Em (z w) (21 / 20 * P.Y) (s * L) (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * Nw w) (Nw w) x →
        ‖T.quant (z w) L (F w w) x - x‖ ≤ (C' * ((1 + B) * lam ^ (M + 1 + 5 * n)) * ngl L M N₁) * Nw w from
      (le_of_eq (congrArg (fun y => ‖y - u w‖) (hval w))).trans (hb (u w) (hlev w))
    intro x hx
    rw [← entD_op T hM w w (z w) hLne, norm_sub_rev, ← Dat.op_oneSub (Gam T (z w) L hLne) (LocRep.G_zero _)]
    refine (hvan hLne (z w) (Nw w) x hx (Dat.oneSub (entD T hM w w)) (Dat.Comm.oneSub (entD_comm T hM w w (z w) hLne)) fun l => ?_).trans ?_
    · by_cases h1 : piE n l ∈ setE n T.m P.Y
      · by_cases h2 : ∃ i j, 2 * (C₁ * s) < |l (i, kIx j)|
        · exact Or.inr (Or.inr h2)
        · push Not at h2
          refine Or.inl ?_
          filter_upwards [(eP_cont n).continuousAt.eventually (region T.m_pos hY0 (by positivity) h1 h2)] with l' hl'
          have h3 : F w w (eP (Fin n) l') = 1 := by
            rw [hdiag]
            exact hf w _ (by rw [hm]; exact hl'.1) fun i => (hl'.2 i).trans (le_of_eq (by ring))
          have h4 := entD_sym T hM w w l'
          rw [h3, one_smul] at h4
          change (Dat.oneSub (entD T hM w w)).symL _ = 0
          rw [Dat.symL_oneSub, sub_eq_zero]
          exact h4.symm
      · exact Or.inr (Or.inl h1)
    · have h1 : (Dat.oneSub (entD T hM w w)).momN (M + 1) ≤ (1 + B) * lam ^ (M + 1 + 5 * n) := by
        refine (Dat.momN_oneSub _ _).trans ?_
        have h2 := (entD_mom T hM w w (M + 1)).trans (mom_le hM hlam (M + 1) w w)
        have h3 : momK (radB P K) K n (M + 1) * 1 * lam ^ (M + 1 + 5 * n) ≤ B * lam ^ (M + 1 + 5 * n) := by rw [mul_one]; gcongr; exact hBn n hn
        rw [add_mul, one_mul]
        exact add_le_add hle1 (h2.trans h3)
      have h2 := hNw w
      gcongr
  set E := C' * ((1 + B) * lam ^ (M + 1 + 5 * n)) * ngl L M N₁ with hE
  have hE0 : 0 ≤ E := by positivity
  have key : ‖blkOp T z L F u - u‖ ≤ E * (4 * q) := by
    refine fam_norm_le (by positivity) fun t => ?_
    calc ∑ w ∈ t, ‖(blkOp T z L F u - u) w‖ ^ 2 ≤ ∑ w ∈ t, E ^ 2 * Nw w ^ 2 := Finset.sum_le_sum fun w _ => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hmem w) 2
      _ = E ^ 2 * ∑ w ∈ t, Nw w ^ 2 := by rw [Finset.mul_sum]
      _ ≤ E ^ 2 * (4 * q) ^ 2 := mul_le_mul_of_nonneg_left (hNs t) (by positivity)
      _ = _ := by ring
  have hop := (blk_apply_aux T (L := L) hM).1
  have hx0 := (Real.exp_pos (-(c * L ^ (1 / 20 : ℝ)))).le
  have key₂ : ‖blkOp T z L F (v - u) - (v - u)‖ ≤ ((B₂ + 1) * lam ^ (5 * n)) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖blkOp T z L F (v - u)‖ ≤ (B₂ * lam ^ (5 * n)) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
      refine ((blkOp T z L F).le_opNorm _).trans (mul_le_mul (hop.trans ?_) hvu (norm_nonneg _) (by positivity))
      rw [mul_one]
      gcongr
      exact hBn₂ n hn
    have h2 : ‖v - u‖ ≤ lam ^ (5 * n) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := hvu.trans (le_mul_of_one_le_left (by positivity) hlp1)
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  have e1 : blkOp T z L F v - v = (blkOp T z L F u - u) + (blkOp T z L F (v - u) - (v - u)) := by rw [map_sub]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add key key₂).trans ?_)
  have f1 : lam ^ (M + 1 + 5 * n) * ngl L M N₁ ≤ 2 * p := by
    refine le_trans ?_ hnum
    refine mul_le_mul_of_nonneg_right ?_ hng
    exact le_mul_of_one_le_left (by positivity) hle1
  have f2 : lam ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ C₂ * p := by
    refine le_trans ?_ hex
    refine mul_le_mul_of_nonneg_right ?_ hx0
    exact le_mul_of_one_le_left hlp hlp1
  have hp0 : 0 ≤ p := Real.rpow_nonneg hL0.le _
  calc E * (4 * q) + (B₂ + 1) * lam ^ (5 * n) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))
      = C' * ((1 + B) * (4 * q) * (lam ^ (M + 1 + 5 * n) * ngl L M N₁)) + (B₂ + 1) * q * (lam ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by rw [hE]; ring
    _ ≤ C * ((1 + B) * (4 * q) * (2 * p)) + (B₂ + 1) * q * (C₂ * p) := by gcongr
    _ = _ := by ring

/-! ### Disjoint supports -/

theorem blk_disjoint_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' W'' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (z'' : W'' → Fin n → Plane)
    (F : W → W' → (Fin n → Pt) → ℂ) (G : W' → W'' → (Fin n → Pt) → ℂ) (A A' q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → IsBlk P K L A' z' z'' G → IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v →
      (∀ w w' w'' l, (∀ᶠ l' in nhds l, G w' w'' l' = 0) ∨ ∀ᶠ l' in nhds l, F w w' l' = 0) → ‖blkOp T z' L G (blkOp T z L F v)‖ ≤ C * A * A' * q * L ^ (-(N : ℝ)) := by
  intro c hc N
  have hY0 := Blk.Y_pos P
  have hδ0 := P.δ_pos.le
  set M := Mm N n₁ with hMd
  set N₁ := Nn N n₁ with hN₁d
  obtain ⟨C, hC, hev⟩ := unif_n (fun n => dis_one Em hIn hω n (21 / 20 * P.Y) P.ε₀ c (by positivity) P.ε₀_pos hc M N₁) n₁
  obtain ⟨B, hB, hBn⟩ := unif_mom (radB P K) K n₁ (M + 1)
  obtain ⟨B₂, hB₂, hBn₂⟩ := unif_mass (radB P K) K n₁
  obtain ⟨C₂, hC₂, hexp⟩ := exp_num (δ := P.δ) hδ0 hc N n₁
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨C * B * B * 8 + B₂ * B₂ * C₂, L₁, fun L hL W W' W'' n z z' z'' F G A A' q v hn h h' hst hdis => ?_⟩
  obtain ⟨hevL, hL1⟩ := hL₁ L hL
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  obtain ⟨C', hC', hC'C, hvan⟩ := hevL n hn
  have hM := h.mat
  have hM' := h'.mat
  have hlam : 1 ≤ L ^ P.δ := Real.one_le_rpow hL1 hδ0
  have hng := ngl_nonneg hL0.le M N₁
  obtain ⟨u, Nw, hlev, hvu, hNw, hNs⟩ := state_lev Em hc.le hL0.le hst
  have hq := state_nonneg Em hst
  have hA := h.amp
  have hA' := h'.amp
  have hnum := ngl_num hδ0 (delta_le P) N n₁ hL1 hn
  have hex := hexp L hL1 n hn
  rw [← hMd, ← hN₁d] at hnum
  set lam := L ^ P.δ with hlamd
  set p := L ^ (-(N : ℝ)) with hp
  set e := lam ^ (M + 1 + 5 * n) with he
  have he0 : 0 ≤ e := by positivity
  have hBA : momK (radB P K) K n (M + 1) * A * e ≤ B * A * e := by gcongr; exact hBn n hn
  have hBA' : momK (radB P K) K n (M + 1) * A' * e ≤ B * A' * e := by gcongr; exact hBn n hn
  -- the bounds of the first operator
  obtain ⟨g1, g2⟩ := schur_real (b := fun w w' => mF (F w w') (M + 1)) (B := B * A * e) (Q := 4 * q) (fun w w' => mF_nonneg _ _) (by positivity) (fun w s => (mom_row hM hlam (M + 1) w s).trans hBA)
    (fun w' s => (mom_col hM hlam (M + 1) w' s).trans hBA) hNw (by positivity) hNs
  have key : ‖blkOp T z' L G (blkOp T z L F u)‖ ≤ (C' * ngl L M N₁ * (B * A' * e)) * (B * A * e * (4 * q)) := by
    refine fam_schur _ (fun w' w'' => T.quant (z' w') L (G w' w'') ((blkOp T z L F u) w')) (blk_hasSum T hM' L _) (b := fun w' w'' => C' * ngl L M N₁ * mF (G w' w'') (M + 1))
      (fun w w' => mul_nonneg (mul_nonneg hC' hng) (mF_nonneg _ _)) (by positivity) (fun w s => ?_) (fun w' s => ?_) (a := fun w' => ∑' w, mF (F w w') (M + 1) * Nw w)
      (fun w' => tsum_nonneg fun w => mul_nonneg (mF_nonneg _ _) (hNw w)) (by positivity) g2 fun w' w'' => ?_
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((mom_row hM' hlam (M + 1) w s).trans hBA') (mul_nonneg hC' hng)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((mom_col hM' hlam (M + 1) w' s).trans hBA') (mul_nonneg hC' hng)
    · have h1 := (T.quant (z' w') L (G w' w'')).hasSum (blk_hasSum T hM L u w')
      have h2 : ∀ w, ‖T.quant (z' w') L (G w' w'') (T.quant (z w) L (F w w') (u w))‖ ≤ C' * ngl L M N₁ * mF (G w' w'') (M + 1) * (mF (F w w') (M + 1) * Nw w) := fun w => by
        have h0 := hNw w
        have hg0 := mF_nonneg (G w' w'') (M + 1)
        have hf0 := mF_nonneg (F w w') (M + 1)
        suffices hb : ∀ x : T.HH (Fin n), Lev (ι := Fin n) Em (z w) (21 / 20 * P.Y) (P.ε₀ * L) (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * Nw w) (Nw w) x →
            ‖T.quant (z' w') L (G w' w'') (T.quant (z w) L (F w w') x)‖ ≤ C' * ngl L M N₁ * mF (G w' w'') (M + 1) * (mF (F w w') (M + 1) * Nw w) from hb (u w) (hlev w)
        intro x hx
        by_cases hF0 : F w w' = 0
        · rw [quant_zero T (z w) L hM hF0, map_zero, norm_zero]; positivity
        · rw [← h.base w w' hF0, ← entD_op T hM' w' w'' (z w) hLne, ← entD_op T hM w w' (z w) hLne]
          refine (hvan hLne (z w) (Nw w) x hx _ _ (entD_comm T hM' w' w'' (z w) hLne) (entD_comm T hM w w' (z w) hLne) fun l => ?_).trans ?_
          · rcases hdis w w' w'' (eP (Fin n) l) with h3 | h3
            · exact Or.inl (entD_van T hM' w' w'' h3)
            · exact Or.inr (entD_van T hM w w' h3)
          · have h3 := entD_mom T hM' w' w'' (M + 1)
            have h4 := entD_mom T hM w w' (M + 1)
            have h5 := (entD T hM w w').momN_nonneg (M + 1)
            calc C' * ((entD T hM' w' w'').momN (M + 1) * (entD T hM w w').momN (M + 1)) * ngl L M N₁ * Nw w ≤ C' * (mF (G w' w'') (M + 1) * mF (F w w') (M + 1)) * ngl L M N₁ * Nw w := by gcongr
              _ = _ := by ring
      have h3 := tsum_of_norm_bounded ((g1 w').hasSum.mul_left (C' * ngl L M N₁ * mF (G w' w'') (M + 1))) h2
      rwa [h1.tsum_eq] at h3
  have hop := (blk_apply_aux T (L := L) hM).1
  have hop' := (blk_apply_aux T (L := L) hM').1
  have hlp : 0 ≤ lam ^ (5 * n) := by positivity
  have key₂ : ‖blkOp T z' L G (blkOp T z L F (v - u))‖ ≤ (B₂ * A' * lam ^ (5 * n)) * ((B₂ * A * lam ^ (5 * n)) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) := by
    refine ((blkOp T z' L G).le_opNorm _).trans (mul_le_mul (hop'.trans ?_) (((blkOp T z L F).le_opNorm _).trans (mul_le_mul (hop.trans ?_) hvu (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
    · gcongr
      exact hBn₂ n hn
    · gcongr
      exact hBn₂ n hn
  have e1 : blkOp T z' L G (blkOp T z L F v) = blkOp T z' L G (blkOp T z L F u) + blkOp T z' L G (blkOp T z L F (v - u)) := by rw [map_sub, map_sub]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add key key₂).trans ?_)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hL0.le _
  calc C' * ngl L M N₁ * (B * A' * e) * (B * A * e * (4 * q)) + B₂ * A' * lam ^ (5 * n) * (B₂ * A * lam ^ (5 * n) * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))))
      = C' * (B * A' * (B * A) * (4 * q) * (e * e * ngl L M N₁)) + B₂ * A' * (B₂ * A) * q * (lam ^ (5 * n) * lam ^ (5 * n) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by ring
    _ ≤ C * (B * A' * (B * A) * (4 * q) * (2 * p)) + B₂ * A' * (B₂ * A) * q * (C₂ * p) := by gcongr
    _ = _ := by ring

end

end IsingCompleteness.Van
