-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockStateCut

/-!
# The image of a state under a block is a state
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The image of a state under a block, with any allowance `al` for the energy that is at least `(L / 256)^{-1/2}`. -/
theorem blk_state_al (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ al : ℝ, (L / 256) ^ (-(1 / 2) : ℝ) ≤ al → ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A q Y' : ℝ)
    (B : Reg (Idx.pts W n)) (B' : Reg (Idx.pts W' n)) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → (∀ w w', F w w' ≠ 0 → B w = B' w') → Y' ≤ 21 / 20 * P.Y → (∀ w, B w ⊆ ptReg z (P.ε₀ * L) w) → IsState Em c L Y' q B v →
      ∃ y : T.Fam (Idx.pts W' n), IsState Em c' L ((1 + al) * Y') (C * A * q) (Reg.nbhd (L ^ (1 / 4 : ℝ) / 4) B') y ∧ ‖blkOp T z L F v - y‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  intro c hc
  obtain ⟨c', hc', hcut⟩ := BlkSt.cut_state Em (P := P) hIn hω K n₁ c hc
  refine ⟨c', hc', fun N => ?_⟩
  obtain ⟨Cb, Lb, hnorm⟩ := blk_norm Em hIn hω hm K n₁ c hc
  have hδ := P.δ_pos
  have hδ1 : 2 * P.δ ≤ 1 := by
    have h1 : 0 ≤ P.Y / P.m := div_nonneg (Blk.Y_pos P).le P.m_pos.le
    have h2 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
    have h3 := P.δ_small
    nlinarith
  set M : ℕ := ⌈((N : ℝ) + 5 * n₁ * P.δ) / P.δ⌉₊ with hM
  have hMδ : (N : ℝ) + 5 * n₁ * P.δ ≤ P.δ * M := by
    have h1 : ((N : ℝ) + 5 * n₁ * P.δ) / P.δ ≤ M := Nat.le_ceil _
    rw [div_le_iff₀ hδ] at h1
    linarith
  set f : ℕ → ℝ := fun n => Blk.hatC (Blk.radB P K) K n (M + (5 * n + 1)) * Blk.profC (Fin n) (5 * n + 1) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (Blk.hatC_nonneg _ _ _ _) (Blk.profC_nonneg _)
  set Ct := (∑ n ∈ Finset.range (n₁ + 1), f n) * 256 ^ M with hCt
  have hCt0 : 0 ≤ Ct := mul_nonneg (Finset.sum_nonneg fun n _ => hf0 n) (by positivity)
  set C := |K 0| + |Cb| + Ct + 1 with hC
  have hC1 : 1 ≤ C := by have := abs_nonneg (K 0); have := abs_nonneg Cb; linarith
  obtain ⟨Lc, hLc⟩ := eventually_atTop.1 hcut
  refine ⟨C, max (max Lb Lc) 1, fun L hL al hal W W' n z z' F A q Y' B B' v hn hF hBB hY hBz hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hq := BlkSt.state_nonneg Em hv
  have hA := hF.amp
  have hAq : 0 ≤ A * q := mul_nonneg hA hq
  have hNle : L ^ (-(N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.2 (Nat.cast_nonneg _))
  set r := (L / 256) ^ (2 * P.δ) with hr
  have hr0 : 0 < r := by positivity
  set y : T.Fam (Idx.pts W' n) := BlkSt.cutS r (fun w => Blk.motT T n L (z w)) F v with hy
  -- the large motions
  have key : ∀ x : Blk.Sq W (T.HH (Fin n)), ‖x‖ ≤ q →
      ‖Blk.opS (fun w => Blk.motT T n L (z w)) F x - BlkSt.cutS r (fun w => Blk.motT T n L (z w)) F x‖ ≤ Ct * (A * q) * L ^ (-(N : ℝ)) := fun x hx => by
    refine (BlkSt.opS_sub_cutS hF.mat (fun w => Blk.motT T n L (z w)) hr0 M x).trans ?_
    have h1 := BlkSt.cut_small hL1 hδ hδ1 hn hMδ
    have h2 : f n ≤ ∑ n ∈ Finset.range (n₁ + 1), f n := Finset.single_le_sum (fun n _ => hf0 n) (Finset.mem_range.2 (by omega))
    calc _ = f n * ((L ^ P.δ / r) ^ M * (L ^ P.δ) ^ (5 * n)) * (A * ‖x‖) := by simp only [hf]; ring
      _ ≤ (∑ n ∈ Finset.range (n₁ + 1), f n) * (256 ^ M * L ^ (-(N : ℝ))) * (A * q) :=
          mul_le_mul (mul_le_mul h2 h1 (by positivity) ((hf0 n).trans h2)) (mul_le_mul_of_nonneg_left hx hA) (by positivity) (mul_nonneg ((hf0 n).trans h2) (by positivity))
      _ = _ := by rw [hCt]; ring
  have htail : ‖blkOp T z L F v - y‖ ≤ Ct * (A * q) * L ^ (-(N : ℝ)) := by
    rw [hF.mat.blkOp_eq T L v]
    exact key v hv.norm
  -- the size
  have hsize : ‖blkOp T z L F v‖ ≤ (|K 0| + |Cb|) * (A * q) := by
    have h1 : ∀ w l, ∀ s : Finset W', ∑ w' ∈ s, ‖F w w' l‖ ≤ |K 0| * A := fun w l s => by
      have h2 := hF.row 0 w l s
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hA)
    have h1' : ∀ w' l, ∀ s : Finset W, ∑ w ∈ s, ‖F w w' l‖ ≤ |K 0| * A := fun w l s => by
      have h2 := hF.col 0 w l s
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hA)
    have hs : 0 ≤ |K 0| * A := by positivity
    have h3 := hnorm L ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) W W' n z z' F A q (|K 0| * A) v hn hF (BlkSt.state_mono Em hY hBz hv) hs fun l X X' a =>
      BlkSt.schur_num hs (fun w s => h1 w l s) (fun w' s => h1' w' l s) X X' a
    refine h3.trans ?_
    have h4 : L ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have h5 : Cb * A * L ^ (-(P.δ / 4)) ≤ |Cb| * A :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (by positivity)).trans (mul_le_of_le_one_right (by positivity) h4)
    calc _ ≤ (|K 0| * A + |Cb| * A) * q := mul_le_mul_of_nonneg_right (by linarith) hq
      _ = _ := by ring
  have hynorm : ‖y‖ ≤ C * A * q := by
    have h1 := norm_sub_le (blkOp T z L F v) (blkOp T z L F v - y)
    rw [sub_sub_cancel] at h1
    have h2 : Ct * (A * q) * L ^ (-(N : ℝ)) ≤ Ct * (A * q) := mul_le_of_le_one_right (by positivity) hNle
    have h3 : C * A * q = (|K 0| + |Cb|) * (A * q) + Ct * (A * q) + A * q := by rw [hC]; ring
    linarith
  have hQ : A * q ≤ C * A * q := by rw [mul_assoc]; exact le_mul_of_one_le_left hAq hC1
  refine ⟨y, hLc L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) al hal W W' n z z' F A q (C * A * q) Y' B B' v hn hF hBB hY hBz hv hQ hynorm, htail.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hCC : Ct ≤ C := by have := abs_nonneg (K 0); have := abs_nonneg Cb; linarith
  exact (mul_le_mul_of_nonneg_right hCC hAq).trans (le_of_eq (mul_assoc _ _ _).symm)

/-- **The image is a state**, up to a negligible vector: the motions with parameters above `L^{2δ}` are negligible, and the others move the points by less than `L^{1/4}`. `B` are any regions near the base points on which `v` lives. -/
theorem blk_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (n₁ : ℕ) : ∀ c > 0, ∃ c' > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ) (A q Y' : ℝ)
    (B : Reg (Idx.pts W n)) (B' : Reg (Idx.pts W' n)) (v : T.Fam (Idx.pts W n)), n ≤ n₁ → IsBlk P K L A z z' F → (∀ w w', F w w' ≠ 0 → B w = B' w') → Y' ≤ 21 / 20 * P.Y → (∀ w, B w ⊆ ptReg z (P.ε₀ * L) w) → IsState Em c L Y' q B v →
      ∃ y : T.Fam (Idx.pts W' n), IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (C * A * q) (Reg.nbhd (L ^ (1 / 4 : ℝ) / 4) B') y ∧ ‖blkOp T z L F v - y‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  intro c hc
  obtain ⟨c', hc', h⟩ := blk_state_al Em hIn hω hm K n₁ c hc
  obtain ⟨L₁, h₁⟩ := eventually_atTop.1 BlkSt.ev_energy
  refine ⟨c', hc', fun N => ?_⟩
  obtain ⟨C, L₀, h₂⟩ := h N
  exact ⟨C, max L₀ L₁, fun L hL => h₂ L ((le_max_left _ _).trans hL) _ (h₁ L ((le_max_right _ _).trans hL)).2⟩

end

end IsingCompleteness
