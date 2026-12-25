-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialStep
public import IsingCompleteness.Slow.VirialLarge

/-!
# The virial estimate: constants, large times, and the sum of the errors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

section
variable {Z : Cut} {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {𝒞 : Calculus Em P}

theorem CutConst.mono {C₃ D r L₀ L : ℝ} (h : CutConst 𝒞 Z C₃ D r L₀) (hL : L₀ ≤ L) : CutConst 𝒞 Z C₃ D r L :=
  ⟨fun ρ hρ => h.norm ρ (hL.trans hρ), fun ρ hρ => h.state ρ (hL.trans hρ), fun ρ hρ => h.evol ρ (hL.trans hρ)⟩

theorem FormBounds.mono {K : ℕ → ℝ} {s ρ D L₀ L : ℝ} (h : FormBounds 𝒞 K s ρ D L₀) (hL : L₀ ≤ L) : FormBounds 𝒞 K s ρ D L :=
  ⟨fun M hM => h.bound M (hL.trans hM), fun M hM => h.close M (hL.trans hM), fun M hM => h.scale M (hL.trans hM), fun M hM => h.nonneg M (hL.trans hM), fun M hM => h.step M (hL.trans hM)⟩

theorem qf_continuous {I J : Idx} (M : ℝ) (reg : Reg J) (f : ∀ n, (Fin n → Pt) → ℝ) (A : T.Fam I →L[ℂ] T.Fam J) {g : ℝ → T.Fam I} (hg : Continuous g) : Continuous fun s => qf 𝒞 M reg f (A (g s)) := by
  unfold qf
  have h1 : Continuous fun s => A (g s) := A.continuous.comp hg
  exact Complex.continuous_re.comp (h1.inner ((𝒞.op M reg (dg J f)).continuous.comp h1))

/-- The constants of the virial estimate; they do not depend on the vector and on the time. -/
structure Const (𝒞 : Calculus Em P) (Z : Cut) (K : ℕ → ℝ) (s C₃ D r' Df Dop D' L₀ : ℝ) : Prop where
  s_nn : 0 ≤ s
  D_nn : 0 ≤ D
  Df_nn : 0 ≤ Df
  Dop_nn : 0 ≤ Dop
  D'_nn : 0 ≤ D'
  DfD : Df ≤ D'
  one : 1 ≤ L₀
  D8 : 8 * D ≤ L₀
  cut : CutConst 𝒞 Z C₃ D r' L₀
  fac : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r' x
  fac1 : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ 1 x
  fb : FormBounds 𝒞 K s 1 Df L₀
  val : ∀ M ≥ L₀, ∀ (I : Idx) (B : Reg I) (v u : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), (2 * M) ^ 3 ≤ Real.exp (M ^ (1 / 40 : ℝ)) → 2 * M ≤ Real.exp (M ^ (1 / 40 : ℝ)) → RF P.m P.Y K s (2 * M) A f → IsCell M B → IsCell M (splitReg C₃ ((2 * M) ^ 3) I) → IsState Em 1 M (P.Y / 2) 4 B u → ‖v - u‖ ≤ d → d ≤ 1 →
      ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I)‖ ≤ 2 → (∃ x, IsState Em 1 M (P.Y / 2) 4 (splitReg C₃ ((2 * M) ^ 3) I) x ∧ ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) u - x‖ ≤ 4 / M) →
        |qf 𝒞 M (splitReg C₃ ((2 * M) ^ 3) I) f (𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) v) - qf 𝒞 (2 * M) B f v| ≤ D' * A * (M ^ (-(1 / 2) : ℝ) + d)
  opn : ∀ M ≥ L₀, ∀ (I : Idx) (B : Reg I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s M A f → IsCell M B → ‖𝒞.op M B (dg I f)‖ ≤ Dop * A
  lin : ∀ M ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s M A f → RF P.m P.Y K s M A' g → IsCell M B →
    qf 𝒞 M B (fun n l => f n l + g n l) x = qf 𝒞 M B f x + qf 𝒞 M B g x ∧ ∀ a : ℝ, qf 𝒞 M B (fun n l => a * f n l) x = a * qf 𝒞 M B f x

theorem env_of {K : ℕ → ℝ} {s C₃ D r' Df Dop D' L₀ L Dg Lg ρ t X eps : ℝ} {N : ℕ} {B : Reg Idx.one} (h : Const 𝒞 Z K s C₃ D r' Df Dop D' L₀) (hL : L₀ ≤ L) (hDg : 0 ≤ Dg) (hg : FormBounds 𝒞 K s ρ Dg Lg) (hLg : Lg ≤ nextScale L X) (hN : nextScale L X ≤ 2 ^ N * L)
    (he0 : 0 ≤ eps) (he : eps ≤ 1 / 4) (hB : Ball X B) : Env 𝒞 Z K s C₃ D L Df Dg Dop D' ρ (nextScale L X) t eps N X B := by
  have hL1 : 1 ≤ L := h.one.trans hL
  have hfuel : ∀ k : ℕ, nextScale L X ≤ 2 ^ N * (2 ^ k * L) := fun k => hN.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)) (by positivity))
  have hlog := (h.fac1 _ (hL.trans (le_nextScale hL1 X))).log
  have hD := h.D_nn
  refine ⟨h.s_nn, hL1, hD, h.Df_nn, hDg, h.Dop_nn, h.D'_nn, he0, rfl, Gf_ge_one hlog, Gf_le_two hlog, fun M hM => h.fac1 M (hL.trans hM), hB, fun k => tower_facts 𝒞 hD h.cut h.one h.fac hL k N X Idx.one B (hfuel k) hB, fun M hM => ?_, by linarith,
    h.fb.mono hL, hg.mono hLg, fun M hM => h.opn M (hL.trans hM), fun M hM => h.lin M (hL.trans hM), fun k v u d hd hu hv hE A f hf => ?_⟩
  · have hM1 : 1 ≤ M := hL1.trans hM
    have h1 : 4 * D / M ^ 3 ≤ 4 * D / M := div_le_div_of_nonneg_left (by linarith) (by linarith) (le_self_pow₀ hM1 (by norm_num))
    have h2 : 4 * D / M ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith [h.D8]
    linarith
  · exact threshold 𝒞 hD h.cut h.one h.fac h.fac1 (by linarith [h.D8]) hL le_rfl h.fb h.DfD h.Df_nn h.val k N X Idx.one B (hfuel k) hB v u d hd hu hv hE A f hf

theorem nearS_of {L ρ t X eps : ℝ} {B B₀ : Reg Idx.one} {v w : T.Fam Idx.one} (hρ : 0 < ρ) (hL : 1 ≤ L) (hG : 1 ≤ Gf (nextScale L X)) (hG' : Gf (nextScale L X) ≤ 2) (hw : IsState Em ρ t (P.Y / 4) 2 B₀ w) (hB : ∀ w, B₀ w ⊆ B w)
    (hr : 1 * (nextScale L X ^ 3) ^ (1 / 20 : ℝ) ≤ ρ * t ^ (1 / 20 : ℝ)) (hv : ‖v - w‖ ≤ eps) : NearS Em P L ρ (nextScale L X) t eps X B v w := by
  have hY := P.m_pos.trans_le P.Y_large
  have hlam := le_nextScale hL X
  refine ⟨fun k hk => ⟨fun h' => absurd h' (not_le.2 hk), fun _ => state_weaken (state_mono hw hB) hr ?_ ?_⟩, fun M hM hMt => state_weaken (state_mono hw hB) ?_ (by linarith) (by norm_num), hv⟩
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hMt (by norm_num)) hρ.le

end

/-! ### Errors -/

theorem sum_err {U H L lam eps t : ℝ} (hU : 0 ≤ U) (hH : 0 ≤ H) (hL : 1 ≤ L) (hlam : 0 < lam) (he : 0 ≤ eps) {n : ℕ} (hn : 2 ^ n * L ≤ t) :
    ∑ k ∈ Finset.range n, err U H L lam eps k ≤ U * ((1 - (2 : ℝ) ^ (-(1 / 2) : ℝ))⁻¹ * L ^ (-(1 / 2) : ℝ)) + H * (lam ^ (-(1 / 4) : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹) + H * (t * eps) := by
  have h1 := sum_dyadic_rpow hL (show (0 : ℝ) < 1 / 2 by norm_num) n
  have h2 := sum_dyadic_rpow hL (show (0 : ℝ) < 1 / 4 by norm_num) n
  have h3 := (sum_dyadic_le hL n).trans hn
  have h4 : L ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h5 : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ))⁻¹ := inv_nonneg.2 (by linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (show (-(1 / 4) : ℝ) ≤ 0 by norm_num)])
  have h6 : 0 ≤ lam ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hlam.le _
  have h7 : ∑ k ∈ Finset.range n, err U H L lam eps k = U * ∑ k ∈ Finset.range n, (2 ^ k * L) ^ (-(1 / 2) : ℝ) + H * (lam ^ (-(1 / 4) : ℝ) * ∑ k ∈ Finset.range n, (2 ^ k * L) ^ (-(1 / 4) : ℝ)) + H * ((∑ k ∈ Finset.range n, 2 ^ k * L) * eps) := by
    simp only [err, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [h7]
  gcongr
  exact h2.trans (mul_le_of_le_one_right h5 h4)

/-- The number that is multiplied by the small terms. -/
noncomputable def Qc (H S₂ C₁ Df Dg : ℝ) : ℝ := (2 + C₁) * H * (S₂ + 1) + 2 * Df + C₁ * Dg + 6 * Dg

theorem total_err {U H S₁ S₂ Dop Df Dg D C₁ iL iL3 l1 eps l w1 w2 w3 w4 sg : ℝ} (hU : 0 ≤ U) (hH : 0 ≤ H) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hDop : 0 ≤ Dop) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg) (hD : 0 ≤ D) (hC₁ : 0 ≤ C₁) (h1 : l1 ≤ l) (h2 : iL ≤ l) (h3 : iL3 ≤ l)
    (w10 : 0 ≤ w1) (w20 : 0 ≤ w2) (w30 : 0 ≤ w3) (he0 : 0 ≤ eps) (he : eps ≤ w4) (hsum : sg ≤ U * (S₁ * l1) + H * (w1 * S₂) + H * w4) (hQ : Qc H S₂ C₁ Df Dg * (w1 + w2 + w3 + w4) ≤ l) :
    (2 + C₁) * sg + 25 * Dop * (C₁ * iL) + Df * (l + (2 * eps + 4 * D * iL3)) + C₁ * (Dg * (w3 + eps)) + Dg * (w3 + eps) + Dg * (w2 + eps) ≤ ((2 + C₁) * U * S₁ + 25 * Dop * C₁ + Df * (1 + 4 * D) + 1) * l ∧ Dg * (w2 + eps) ≤ l / 4 := by
  set W := w1 + w2 + w3 + w4 with hW
  have w40 : 0 ≤ w4 := he0.trans he
  have a1 : w1 ≤ W := by linarith
  have a2 : w2 + eps ≤ W := by linarith
  have a3 : w3 + eps ≤ W := by linarith
  have a4 : w4 ≤ W := by linarith
  have a5 : eps ≤ W := by linarith
  have W0 : 0 ≤ W := by linarith
  have b1 : (2 + C₁) * sg ≤ (2 + C₁) * (U * (S₁ * l) + H * (W * S₂) + H * W) := by
    refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by linarith)
    gcongr
  have b2 : 25 * Dop * (C₁ * iL) ≤ 25 * Dop * (C₁ * l) := by gcongr
  have b3 : Df * (l + (2 * eps + 4 * D * iL3)) ≤ Df * (l + (2 * W + 4 * D * l)) := by gcongr
  have b4 : C₁ * (Dg * (w3 + eps)) ≤ C₁ * (Dg * W) := by gcongr
  have b5 : Dg * (w3 + eps) ≤ Dg * W := by gcongr
  have b6 : Dg * (w2 + eps) ≤ Dg * W := by gcongr
  have b7 : 0 ≤ Dg * W := by positivity
  have b8 : 0 ≤ (2 + C₁) * H * (S₂ + 1) * W + 2 * Df * W + C₁ * Dg * W := by positivity
  unfold Qc at hQ
  constructor
  · linarith
  · linarith

theorem final_arith {q y e l a b c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c') (he : 0 ≤ e) (hl : 0 ≤ l) (hy : -(l / 4) ≤ y) (h : 2 * q ≤ 2 * c' * y + b * l + 2 * a * e) : q ≤ 2 * (a + b + c') * (e + l + y) := by
  have h1 : 0 ≤ (2 * (a + b + c') - c') * (y + l / 4) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (a + 2 * b + 2 * c') * e := by positivity
  have h3 : 0 ≤ (a + b + c') * l := by positivity
  nlinarith

end Virial

end IsingCompleteness
