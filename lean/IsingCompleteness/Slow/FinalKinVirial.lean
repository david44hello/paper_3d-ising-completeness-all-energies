-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinBase

/-!
# The virial estimate for all large constants of the regions, and for the towers above a threshold

The virial estimate for every constant `C₃ ≥ C + 3` (`virial_all`). The scales above the threshold `2^k L` of the tower with the base `L` are the scales of the tower with the base `2^k L` (`scalesAt_upper`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The constants of the virial estimate, for every large `C₃`. -/
theorem exists_const_all (h : CutFits Z P c C) (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) {C₃ : ℝ} (hC : C + 3 ≤ C₃) : ∃ D r' Df Dop D' L₀ : ℝ, Virial.Const 𝒞 Z K s C₃ D r' Df Dop D' L₀ := by
  obtain ⟨r', hr', D, L₂, hD, hL₂, hcc⟩ := Virial.exists_cutConst 𝒞 h C₃ hC
  obtain ⟨L₃, hL₃, hF⟩ := Virial.ev_all (Virial.ev_facts C₃ D P.δ_pos hr')
  obtain ⟨L₄, hL₄, hF1⟩ := Virial.ev_all (Virial.ev_facts C₃ D P.δ_pos one_pos)
  obtain ⟨Df, Lf, hDf, hLf, hfb⟩ := Virial.exists_formBounds 𝒞 K hs 1 one_pos
  obtain ⟨D', L', hD', hDD, hLL', -, hcut⟩ := Virial.exists_cut_value 𝒞 h C₃ hC K hs hDf hLf hfb
  obtain ⟨Dop, L₅, hDop, hL₅, hop⟩ := Virial.exists_op_norm 𝒞 K hs
  obtain ⟨L₆, hlin⟩ := Virial.exists_qf_linear 𝒞 K hs
  have a6 := le_abs_self L₆
  have a6' := abs_nonneg L₆
  refine ⟨D, r', Df, Dop, D', L₂ + L₃ + L₄ + Lf + L' + L₅ + |L₆| + 8 * D, P.ε₀_pos.le.trans hs, hD, hDf, hDop, hD', hDD, by linarith, by linarith, hcc.mono (by linarith), fun x hx => hF x (by linarith), fun x hx => hF1 x (by linarith),
    hfb.mono (by linarith), fun M hM => hcut M (by linarith), fun M hM => hop M (by linarith), fun M hM => hlin M (by linarith)⟩

/-- **The virial estimate** for every constant `C₃ ≥ C + 3` of the regions. -/
theorem virial_all (h : CutFits Z P c C) : ∃ c₅ : ℝ, 0 < c₅ ∧ c₅ ≤ 1 / 2 ∧ ∀ C₃ ≥ C + 3, ∃ c' C' L₀ : ℝ, 0 < c' ∧ 0 ≤ C' ∧ ∀ (ε c'' t₁ : ℝ) (u : T.Fam Idx.one), 0 < ε → ε < 1 → 0 < c'' →
    (∀ t ≥ t₁, ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∃ u'' : T.Fam Idx.one, IsState Em c'' t (P.Y / 4) 2 (ballReg (2 * t ^ (1 + P.δ))) u'' ∧ ‖T.evolF Idx.one s u - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5)))) →
      ∀ L ≥ L₀, ∃ t₀ : ℝ, ∀ t ≥ t₀, mean t (Virial.qF 𝒞 Z C₃ L (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u) ≤
        C' * (ε + L ^ (-c') + mean t (Virial.yF 𝒞 Z (ballReg (4 * t ^ (1 + P.δ))) (c₅ * ε * t) u)) := by
  obtain ⟨K, c₅, C₁, L₁, hc₅, hc₅', hC₁, hL₁, hK1, f1, f2, f3, f4, f5⟩ := Virial.exists_functions h.farH
  have hf : Virial.FunsAll P Z K (c / 2) c₅ C₁ L₁ := ⟨hc₅, hc₅', hC₁, hL₁, hK1, f1, f2, f3, f4, f5⟩
  have hs : P.ε₀ ≤ c / 2 := by linarith [P.ε₀_small, h.sep, P.ε₀_pos, h.c_pos]
  refine ⟨c₅, hc₅, hc₅', fun C₃ hC₃ => ?_⟩
  obtain ⟨D, r', Df, Dop, D', L₀, hc⟩ := exists_const_all 𝒞 h K hs hC₃
  have hS₁ : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ := inv_nonneg.2 (by linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)])
  have hCe : 0 ≤ Virial.Ce Df Dop D D' C₁ := by
    have := hc.D_nn; have := hc.Df_nn; have := hc.D'_nn; have := hc.Dop_nn
    unfold Virial.Ce
    positivity
  have hDop := hc.Dop_nn
  have hδ := P.δ_pos
  have hδ1 : P.δ ≤ 1 := by
    have h1 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have h2 := one_le_pow₀ (n := 4) (show (1 : ℝ) ≤ 1 + P.Y / P.m by linarith)
    nlinarith [P.δ_small]
  refine ⟨P.δ / 2, 2 * (25 * Dop + Virial.Ce Df Dop D D' C₁ + C₁), max L₀ L₁, by positivity, by positivity, fun ε c'' t₁ u hε hε1 hc'' hu L hL => ?_⟩
  have hL1 : 1 ≤ L := hL₁.trans ((le_max_right _ _).trans hL)
  obtain ⟨Dg, Lg, hDg, hLg, hg⟩ := Virial.exists_formBounds 𝒞 K hs c'' hc''
  have hl : 0 < L ^ (-(P.δ / 2)) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨t₀, ht₀, hlarge⟩ := Virial.ev_all (Virial.ev_large (Lg + L + 1) (Virial.Qc (6 * Df + 3 * Dg + 2 * D') (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ C₁ Df Dg) hL1 hδ hε hc₅ hc'' hl)
  refine ⟨max t₀ t₁, fun t ht => ?_⟩
  have htl := hlarge t ((le_max_left _ _).trans ht)
  obtain ⟨n, n₁, hS⟩ := Virial.exists_setup hc hf ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hDg hLg hg hε hε1 hc'' htl (hu t ((le_max_right _ _).trans ht))
  obtain ⟨e1, e2⟩ := hS.errors hδ1 (le_mul_of_one_le_left (Real.exp_pos _).le htl.one) htl.small
  have key := hS.mean hε.le rfl (by linarith [htl.one]) hCe hl.le (hS.step e1) (hS.low e2)
  rw [← mul_assoc] at key
  unfold mean
  rw [← one_div]
  exact key

end

/-! ### The base `2^k L` -/

theorem nextScale_max {L : ℝ} (hL : 1 ≤ L) (k : ℕ) (X : ℝ) : nextScale (2 ^ k * L) X = max (2 ^ k * L) (nextScale L X) := by
  have hL0 : 0 < L := by linarith
  have hM : 1 ≤ 2 ^ k * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hL
  obtain ⟨i, hi, hi1, hi2⟩ := Virial.nextScale_spec hM X
  obtain ⟨j, hj, hj1, hj2⟩ := Virial.nextScale_spec hL X
  have e : ∀ i : ℕ, (2 : ℝ) ^ i * (2 ^ k * L) = 2 ^ (i + k) * L := fun i => by rw [pow_add, mul_assoc]
  have h1 : j ≤ i + k := hj2 (i + k) (by rw [← e]; exact hi1)
  have h2 : i ≤ j - k := hi2 (j - k) (by
    rw [e]
    refine hj1.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hL0.le)
  rw [hi, hj, e]
  rcases le_total j k with h3 | h3
  · have : i = 0 := by omega
    rw [this, zero_add, max_eq_left]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h3) hL0.le
  · have : i + k = j := by omega
    rw [this, max_eq_right]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h3) hL0.le

open Classical in
theorem scales_upper {L : ℝ} (hL : 1 ≤ L) (C₃ : ℝ) (k n : ℕ) : ∀ X : ℝ, scales C₃ (2 ^ k * L) n X = (scales C₃ L n X).takeWhile fun ρ => decide ((2 ^ k * L) ^ 3 < ρ) := by
  have hL0 : 0 < L := by linarith
  have hLM : L ≤ 2 ^ k * L := le_mul_of_one_le_left hL0.le (one_le_pow₀ one_le_two)
  induction n with
  | zero => intro X; simp [scales]
  | succ n ih =>
    intro X
    have hx := Virial.le_nextScale hL X
    by_cases h1 : nextScale L X ≤ 2 ^ k * L
    · have e1 : scales C₃ (2 ^ k * L) (n + 1) X = [] := by
        unfold scales; rw [ite_eq_left]
        rw [nextScale_max hL, max_eq_left h1]
      rw [e1]
      by_cases h2 : nextScale L X ≤ L
      · have e2 : scales C₃ L (n + 1) X = [] := by unfold scales; rw [ite_eq_left h2]
        rw [e2]; rfl
      · have e2 : scales C₃ L (n + 1) X = nextScale L X ^ 3 :: scales C₃ L n (C₃ * nextScale L X ^ 3) := by conv_lhs => { unfold scales }; rw [ite_eq_right h2]
        rw [e2, List.takeWhile_cons_of_neg]
        simpa using pow_le_pow_left₀ (by linarith) h1 3
    · have h1' := not_le.1 h1
      have h2 : ¬ nextScale L X ≤ L := fun h => h1 (h.trans hLM)
      have e0 : nextScale (2 ^ k * L) X = nextScale L X := by rw [nextScale_max hL, max_eq_right h1'.le]
      have e1 : scales C₃ (2 ^ k * L) (n + 1) X = nextScale L X ^ 3 :: scales C₃ (2 ^ k * L) n (C₃ * nextScale L X ^ 3) := by
        conv_lhs => unfold scales
        rw [e0, ite_eq_right h1]
      have e2 : scales C₃ L (n + 1) X = nextScale L X ^ 3 :: scales C₃ L n (C₃ * nextScale L X ^ 3) := by
        conv_lhs => unfold scales
        rw [ite_eq_right h2]
      rw [e1, e2, List.takeWhile_cons_of_pos, ih]
      simpa using pow_lt_pow_left₀ h1' (by positivity) (by norm_num : (3 : ℕ) ≠ 0)

theorem scalesAt_upper {L : ℝ} (hL : 1 ≤ L) (P : CalcParam) (C₃ : ℝ) (k : ℕ) (t : ℝ) : scalesAt P C₃ (2 ^ k * L) t = upper P C₃ L k t := by
  classical
  unfold scalesAt upper scalesAt
  rw [scales_upper hL]

section
variable {Z : Cut} {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The kinetic energy of the virial estimate with the base `2^k L` is the one of the tower above the threshold `2^k L`. -/
theorem qF_upper {L : ℝ} (hL : 1 ≤ L) (C₃ : ℝ) (k : ℕ) (t : ℝ) (u : T.Fam Idx.one) (s : ℝ) :
    Virial.qF 𝒞 Z C₃ (2 ^ k * L) (⌈t⌉₊ + 1) (4 * t ^ (1 + P.δ)) (ballReg (4 * t ^ (1 + P.δ))) u s =
      qf (𝒞.op (2 ^ k * L) (towerK 𝒞 Z C₃ L k t).reg (Virial.dg (towerK 𝒞 Z C₃ L k t).J fun _ l => Z.kin (2 ^ k * L) l)) (curveK 𝒞 Z C₃ L k t u s) := by
  rw [← Virial.value_kin, scalesAt_upper hL]
  rfl

end

end Kin

end IsingCompleteness.Fin6
