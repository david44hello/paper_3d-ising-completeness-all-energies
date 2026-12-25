-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoTileOne
public import IsingCompleteness.Calculus.StepsTwoTileNum

/-!
# Two cuttings: a moved part is the sum of its moved pieces

`tile_main`: for a vector `v = F(H) u` with `u` on the finer cells, the part of `v` in the cells of a name `p` of the coarse cutting, moved by a small motion and read in new factors, is the sum over the pieces `s` of the moved and read parts of `v` in the finer cells.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The arithmetic of the errors. -/
theorem tile_arith {N τ U e w s Y₁ Y₂ Z q q₁ C₁ P B : ℝ} (hN : 0 ≤ N) (hτ : 0 ≤ τ) (hU : 0 ≤ U) (hw : 0 ≤ w) (hs : 0 ≤ s) (hY₁ : 1 ≤ Y₁) (hY₂ : 1 ≤ Y₂) (hZ : 1 ≤ Z) (hC₁ : 0 ≤ C₁) (hP : 0 ≤ P) (hew : e ≤ w) (he : 0 ≤ e)
    (h1 : 4 * (12 + 2 * C₁ * (P * 4) + (N + 1) * (84 + 4 * s + 42 * (P * 4))) * (Z * Y₁ * Y₂) * w ≤ B) (h2 : 16 * q₁ ≤ B) (h3 : 8 * (N + 1) * Z * q ≤ B) (hB : 0 ≤ B) :
    2 * (2 * τ + 6 * e * U) + 2 * (C₁ * Y₂ * (P * (4 * e) * U) + q₁ * (2 * U)) + (N + 1) * (Z * (28 * τ + (84 * e + 4 * (s * w) + 42 * Y₁ * (P * (4 * e)) + 2 * q) * U)) ≤ (32 * (N + 1)) * Z * τ + B * U := by
  have k1 : 1 ≤ Z * Y₁ * Y₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hZ hY₁) hY₂
  have k2 : Y₂ ≤ Z * Y₁ * Y₂ := le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hZ hY₁)
  have k3 : Z * Y₁ ≤ Z * Y₁ * Y₂ := le_mul_of_one_le_right (by positivity) hY₂
  have k4 : Z ≤ Z * Y₁ * Y₂ := (le_mul_of_one_le_right (by linarith) hY₁).trans k3
  set V := Z * Y₁ * Y₂ with hV
  have hV0 : 0 ≤ V := by linarith
  have a1 : 12 * e ≤ 12 * V * w := by nlinarith [mul_le_mul k1 hew he hV0]
  have a2 : 2 * C₁ * (P * 4) * (Y₂ * e) ≤ 2 * C₁ * (P * 4) * (V * w) := mul_le_mul_of_nonneg_left (mul_le_mul k2 hew he hV0) (by positivity)
  have a3 : (N + 1) * 84 * (Z * e) ≤ (N + 1) * 84 * (V * w) := mul_le_mul_of_nonneg_left (mul_le_mul k4 hew he hV0) (by positivity)
  have a4 : (N + 1) * (4 * s) * (Z * w) ≤ (N + 1) * (4 * s) * (V * w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k4 hw) (by positivity)
  have a5 : (N + 1) * (42 * (P * 4)) * (Z * Y₁ * e) ≤ (N + 1) * (42 * (P * 4)) * (V * w) := mul_le_mul_of_nonneg_left (mul_le_mul k3 hew he hV0) (by positivity)
  have b1 : 12 * e + 2 * C₁ * (P * 4) * (Y₂ * e) + 4 * q₁ + ((N + 1) * 84 * (Z * e) + (N + 1) * (4 * s) * (Z * w) + (N + 1) * (42 * (P * 4)) * (Z * Y₁ * e) + 2 * (N + 1) * Z * q) ≤ B := by nlinarith
  have b2 := mul_le_mul_of_nonneg_right b1 hU
  have b3 : 4 * τ ≤ 4 * (N + 1) * Z * τ := by
    have : 1 ≤ (N + 1) * Z := one_le_mul_of_one_le_of_one_le (by linarith) hZ
    nlinarith
  nlinarith

/-- **A moved part is the sum of its moved pieces.** -/
theorem tile_main (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε A₁ b δ : ℝ) (hb : T.m ≤ b) (hbN : b < (N₀ + 1) * T.m) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ c₀ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (L' : ℝ) (𝒯 𝒯₁ : Cutting) (θ : 𝒯₁.Z → 𝒯.Z) (ι κ' : Type) [Fintype ι] [Fintype κ'] (𝒩 : Finset (ι × 𝒯.Z)) (𝒩₁ : Finset (ι × 𝒯₁.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n) (t : Fin n → κ')
      (a : Fin n → Vec3 × (ℝ × ℝ)) (F : ℝ → ℝ) (b' : ℝ) (u v : T.HH ι), L ≤ L' → L' ≤ 2 * L → 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → Refines 𝒯₁ 𝒯 θ → (𝒩₁.card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)) →
        n ≤ N₀ → SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells p.cell) → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → Cl T.m A₁ L b' F → b' ≤ b → (0 < n → v = funOf F (T.stepH ι) u) →
          ‖Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell v)) - fineSum Em N₀ L' θ 𝒩₁ p t a v‖ ≤ Real.exp (C₀ * L ^ (1 / 40 : ℝ)) * tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u + Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * ‖u‖ := by
  classical
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  have hb0 : 0 < b := hm.trans_le hb
  obtain ⟨A₂, F₂, hA₂, hF₂, hF₂01, hF₂1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) (2 * b) (3 * b) (by linarith) (by linarith) (by linarith)
  set A₀ := max |A₁| A₂ with hA₀
  have hclF₂ : ∀ L : ℝ, 1 ≤ L → Cl T.m A₀ L (3 * b) F₂ := fun L hL =>
    ⟨⟨A₂, hA₂, (le_max_right _ _).trans (le_mul_of_one_le_right (by linarith [le_max_right |A₁| A₂]) (Real.one_le_rpow hL (by norm_num))), hF₂⟩, hF₂01⟩
  obtain ⟨c₂, hc₂, hmot⟩ := tile_motion Em hIn hω N₀ ε A₀ b δ hb ⟨F₂, hclF₂ 1 le_rfl, fun E h1 h2 => hF₂1 E ⟨h1, h2⟩⟩ hδ hδ1
  obtain ⟨c₁, d₀, C₁, hc₁, hsum⟩ := parts_sum Em hIn hω b N₀ N₀ hbN
  set K₂ : ℝ := 2 ^ N₀ * 2 * (8 + 2 * (2 ^ N₀ * 24 + 24)) with hK₂
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  refine ⟨c₂ / 2, by positivity, 32 * (N₀ + 1) + 3 * N₀, by positivity, ?_⟩
  filter_upwards [hmot, ev_tileE Em hIn hω N₀ ε A₀ (3 * b) (by linarith), ev_tile N₀ ε (12 + 2 * |C₁| * (2 ^ N₀ * 4) + (N₀ + 1) * (84 + 4 * Real.sqrt K₂ + 42 * (2 ^ N₀ * 4))) c₂ c₁ d₀ hc₂ hc₁] with L hmot hT ⟨hL, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩
  intro L' 𝒯 𝒯₁ θ ι κ' _ _ 𝒩 𝒩₁ n p t a F b' u v hLL hLL' hfit hfit₁ hθ hcard hn hst ha hF hb' hv
  have hM : MotE Em N₀ ε b δ c₂ L := hmot hT
  have hL0 : 0 < L := by linarith
  have he := err_pos L
  set τ := tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u with hτ
  have hτ0 : 0 ≤ τ := tw_tl_nonneg Em _ _
  have hu0 := norm_nonneg u
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [fineSum_zero, sub_self, norm_zero]
    positivity
  have hF' : Cl T.m A₀ L b' F := by
    obtain ⟨⟨Λ, h1, h2, h3⟩, h4⟩ := hF
    exact ⟨⟨Λ, h1, h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) (by positivity)), h3⟩, h4⟩
  have hv1 : Em.emb ι v = funOf F (KH1 S ω ι) (Em.emb ι u) := by
    obtain ⟨⟨Λ, -, -, h3⟩, -⟩ := hF
    rw [hv hn0, emb_funOf Em hm4 h3]
  have hu1 : ‖Em.emb ι u‖ = ‖u‖ := (Em.emb ι).norm_map u
  have hc' : (𝒩₁.card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := hcard.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  -- the part in the cells of `p`
  obtain ⟨ζ, f₁, h2, h3, h4, h5, h6, hP⟩ := tile_piece hIn hω hT hθ hfit hfit₁ hc' hn p hF' (by linarith) (r := L ^ (1 / 3 : ℝ) / 16) (by linarith) hv1 (δ := τ) le_rfl
  have hone := fun (n' : ℕ) (hn' : n' ≤ N₀) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n') => tile_one Em hIn hω hb (hclF₂ L hL) (fun E h1 h2 => hF₂1 E ⟨h1, h2⟩) hT hM g₅ g₇ p hLL hLL' hfit hfit₁ hθ hcard hn hn0 hst ha hF' hb' hv1 h2 h3 h4 h5 h6 hP hn' s
  rw [hu1] at hP
  set y := T.occ ζ with hy
  have hcs : ((subL θ 𝒩₁ p).card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
    have h1 : ((subL θ 𝒩₁ p).card : ℝ) ≤ n * 𝒩₁.card := by exact_mod_cast card_subL θ 𝒩₁ p
    have h2 : (n : ℝ) ≤ N₀ + 1 := by have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
                                     linarith
    exact h1.trans (mul_le_mul h2 hcard (Nat.cast_nonneg _) (by positivity))
  -- it is the sum of its pieces
  have hsum' := hsum 𝒯₁ (ε * L) (1 / 4 * L ^ (1 / 3 : ℝ)) (2 ^ N₀ * (4 * err L) * ‖u‖) (Fin n) (subL θ 𝒩₁ p) y g₁ g₂ (Fits.mono hfit₁ le_rfl (by
      have : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
      linarith)) (hcs.trans g₃) (by rw [Fintype.card_fin]; exact hn) hP.occ (energiesIn_mono (Set.Iic_subset_Iic.2 hb') hP.low)
    ((tw_tl_mono Em (inn_mono (𝒩₁ := subL θ 𝒩₁ p) g₆) y).trans hP.tail)
  have Nt := hT.row _ _ t _ (cov_cells hT.cov p hfit hn) hst
  set W : T.HH (Fin n) →L[ℂ] T.HH κ' := (Em.readH t p.cell).comp (T.expoN p.base L' a) with hWdef
  have hW : ∀ x, ‖W x‖ ≤ 2 * ‖x‖ := fun x => by
    have := readH_norm Nt (T.expoN p.base L' a x)
    rwa [Blk.expoN_norm] at this
  -- the numbers
  set w := Real.exp (-(1 / 2 * L ^ (1 / 11 : ℝ))) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hew : err L = w * w := by rw [hw, ← Real.exp_add]; unfold err; congr 1; ring
  have hew' : err L ≤ w := by rw [hew]; exact mul_le_of_le_one_left hw0.le hw1
  have hsq : Real.sqrt (K₂ * err L) = Real.sqrt K₂ * w := by rw [Real.sqrt_mul hK₂0, hew, Real.sqrt_mul_self hw0.le]
  set Y₁ := Real.exp (L ^ (1 / 25 : ℝ)) with hY₁
  set q := Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hY₁0 : 0 < Y₁ := Real.exp_pos _
  set G : ℝ := 28 * τ + (84 * err L + 4 * (Real.sqrt K₂ * w) + 42 * Y₁ * (2 ^ N₀ * (4 * err L)) + 2 * q) * ‖u‖ with hG
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hpiece : ∀ (n' : ℕ) (_ : n' ≤ N₀) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n'), ‖W (Em.readH s.fac s.cell (Em.part s.fac s.cell y)) -
      (if Function.Surjective s.fac then Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v)) else 0)‖ ≤ G := fun n' hn' s => by
    obtain ⟨k1, k2⟩ := hone n' hn' s
    by_cases hs : Function.Surjective s.fac
    · rw [ite_eq_left hs]
      have := k1 hs
      rw [← hK₂, hsq] at this
      exact this
    · rw [ite_eq_right hs, sub_zero]
      refine (k2 hs).trans ?_
      have : 0 ≤ (76 * err L + 4 * (Real.sqrt K₂ * w) + 42 * Y₁ * (2 ^ N₀ * (4 * err L)) + 2 * q) * ‖u‖ := by positivity
      rw [hG]; linarith
  -- the sum
  have hcount : ∀ n' : Fin (N₀ + 1), (Fintype.card (Names 𝒯₁ (subL θ 𝒩₁ p) n') : ℝ) ≤ Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) := fun n' =>
    tw_card_le (hcs.trans g₄) hL0.le (by norm_num) (Nat.lt_succ_iff.1 n'.2)
  set Z := Real.exp (3 * N₀ * L ^ (1 / 40 : ℝ)) with hZ
  have e2 : Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell v)) - fineSum Em N₀ L' θ 𝒩₁ p t a v =
      W (Em.part p.fac p.cell v - y) + W (y - ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) n', Em.readH s.fac s.cell (Em.part s.fac s.cell y)) +
        ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) n', (W (Em.readH s.fac s.cell (Em.part s.fac s.cell y)) -
          (if Function.Surjective s.fac then Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v)) else 0)) := by
    unfold fineSum
    simp only [Finset.sum_sub_distrib, smul_sub, map_sub, map_sum, map_smul]
    change W _ - _ = _
    abel
  rw [e2]
  have b1 : ‖W (Em.part p.fac p.cell v - y)‖ ≤ 2 * (2 * τ + 6 * err L * ‖u‖) := (hW _).trans (mul_le_mul_of_nonneg_left hP.near (by norm_num))
  have b2 := (hW _).trans (mul_le_mul_of_nonneg_left hsum' (show (0 : ℝ) ≤ 2 by norm_num))
  have b3 : ‖∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) n', (W (Em.readH s.fac s.cell (Em.part s.fac s.cell y)) -
      (if Function.Surjective s.fac then Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v)) else 0))‖ ≤ (N₀ + 1) * (Z * G) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n' _ => (?_ : _ ≤ Z * G)).trans (le_of_eq ?_))
    · rw [norm_smul, norm_inv, Complex.norm_natCast]
      have h1 : ((n' : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (n' : ℕ).factorial_pos)
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hpiece n' (Nat.lt_succ_iff.1 n'.2) s).trans ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcount n') hG0
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  set Y₂ := Real.exp ((1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ)) with hY₂
  set q₁ := Real.exp (-(c₁ * (1 / 4 * L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ))) with hq₁
  have b4 : C₁ * Y₂ * (2 ^ N₀ * (4 * err L) * ‖u‖) + q₁ * ‖y‖ ≤ |C₁| * Y₂ * (2 ^ N₀ * (4 * err L) * ‖u‖) + q₁ * (2 * ‖u‖) := by
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hP.norm (Real.exp_pos _).le)
    have : 0 ≤ Y₂ := (Real.exp_pos _).le
    gcongr
    exact le_abs_self C₁
  have b5 := tile_arith (N := N₀) (τ := τ) (U := ‖u‖) (e := err L) (w := w) (s := Real.sqrt K₂) (Y₁ := Y₁) (Y₂ := Y₂) (Z := Z) (q := q) (q₁ := q₁) (C₁ := |C₁|) (P := 2 ^ N₀) hN0 hτ0 hu0 hw0.le (Real.sqrt_nonneg _) (Real.one_le_exp (by positivity))
    (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity)) (abs_nonneg _) (by positivity) hew' he.le g₈ g₉ g₁₀ (Real.exp_pos _).le
  refine le_trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left b4 (by norm_num)) _) _) (b5.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ hτ0) _))
  exact const_exp (by positivity) hL

end

end Steps
end IsingCompleteness
