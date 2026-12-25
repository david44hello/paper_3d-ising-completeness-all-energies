-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsFlowBlk
public import IsingCompleteness.Calculus.StepsFlowFam

/-!
# The evolution in time for the part of the operator with `n` clusters

`cutN Ψ` is the product of the analysis, the block and the synthesis. The evolution in time is moved through the three factors, with `ana_evol`, `blk_flow` and `syn_evol`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsFlow
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB StepsOne
open Steps (FrameB NIx nbase stp gain inner pReg pReg_nbhd exists_isBlk evolF_norm cutN growth_le)

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The norm of the block of a symbol. -/
theorem blkP_norm (𝒟 : OpData P) (K : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (n : ℕ) (A : ℝ) (x : Pl T (NIx 𝒯 𝒩 n) n), n ≤ P.n₀ → IsSym P K L A Ψ →
    ‖blkP 𝒟 L 𝒩 𝒩' Ψ n x‖ ≤ C * A * L ^ (1 / 50 : ℝ) * ‖x‖ := by
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' P.n₀
  refine ⟨|C|, abs_nonneg _, fun L hL 𝒯 I J 𝒩 𝒩' Ψ n A x hn hΨ => ?_⟩
  have hA := hΨ.amp
  refine (blkP 𝒟 L 𝒩 𝒩' Ψ n : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] Pl T (NIx 𝒯 𝒩' n) n).le_of_opNorm_le ?_ x
  refine (hC L hL _ _ n _ _ _ A hn (hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL hn hΨ)).1.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (Real.rpow_le_rpow_of_exponent_le hL (growth_le P)) (by positivity) (by positivity)

set_option maxHeartbeats 1600000 in
/-- **The evolution in time for `n` clusters.** -/
theorem cutN_flow (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ 𝒟 : OpData P, C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z))
    (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (hb' : FrameB Em P.n₀ 𝒩') (Ψ : Sym I J) (n : ℕ) (hn : n ≤ P.n₀) (A τ q : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) →
      (∀ z, ((𝒩' z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → IsSym P K L A Ψ → IsSym P K L A (Ψ.flow τ) → |τ| ≤ 1 → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 6) Set.univ) v →
        ‖cutN Em 𝒟 hm hb hb' hn L Ψ (T.evolF I τ v) - T.evolF J τ (cutN Em 𝒟 hm hb hb' hn L (Ψ.flow τ) v)‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, hflow⟩ := blk_flow Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 hεκ K c hc N => ?_⟩
  have hY0 := Blk.Y_pos P
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨c₁, hc₁, hst⟩ := blk_state Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  obtain ⟨C₂, L₂, hst⟩ := hst N
  obtain ⟨C₃, L₃, hC₃, hflow⟩ := hflow 𝒟 hεκ K (c / 2) (half_pos hc) N
  obtain ⟨C₄, hC₄, hnorm⟩ := blkP_norm (T := T) 𝒟 K
  set D := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨2 * (C₄ * (1 + 2 * D)) + 2 * (C₃ * D) + (4 * (|C₂| * D) + (1 + 2 * Real.sqrt 2) * (|C₂| * D)), by positivity, ?_⟩
  filter_upwards [ana_state Em 𝒟 hIn hω hm c hc, ana_evol Em 𝒟 hIn hω hm c hc, syn_evol Em 𝒟 hIn hω hm (21 / 20 * P.Y) c₁ (by positivity) hc₁, ev_margin, ev_gain P.Y (21 / 20) hY0 (by norm_num), eventually_ge_atTop (max L₂ L₃),
    ev_negl (c / 160) (by positivity) N, ev_negl (c₁ / 256000) (by positivity) N] with L hana hanae hsyne hmar hgain hLm hneg₁ hneg₂
  obtain ⟨hL1, hlog, hs0, hs, hs3⟩ := hmar
  intro 𝒯 I J 𝒩 𝒩' hb hb' Ψ n hn A τ q v hfit h𝒩 h𝒩' hΨ hΨ' hτ hv
  have hLL₂ : L₂ ≤ L := (le_max_left _ _).trans hLm
  have hLL₃ : L₃ ≤ L := (le_max_right _ _).trans hLm
  have hLp : 0 ≤ L := by linarith
  have hA := hΨ.amp
  have hq := state_nonneg Em hv
  set X := L ^ (-(N : ℝ)) with hX
  have hX0 : 0 ≤ X := by positivity
  have h2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  obtain ⟨hg1, hg2⟩ := hgain (41 / 40 * P.Y) le_rfl
  -- the parts
  set a : Pl T (NIx 𝒯 𝒩 n) n := anaP Em 𝒟 hm hb hn v with ha
  have has := hana 𝒯 I 𝒩 hb n hn (L ^ (1 / 3 : ℝ) / 6) (41 / 40 * P.Y) q Set.univ v hfit h𝒩 (by linarith) le_rfl hv
  have has' : IsState Em (c / 2) L (gain L * (41 / 40 * P.Y)) (D * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 (L ^ (1 / 3 : ℝ) / 6 - 3 * stp L) Set.univ) a :=
    state_mono Em has hLp le_rfl le_rfl le_rfl fun w x hx => ⟨hx.1, trivial⟩
  have hr0 : 0 ≤ L ^ (1 / 3 : ℝ) / 6 - 3 * stp L := by linarith
  -- the block
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' (Ψ.flow τ) n hL1 hn hΨ'
  obtain ⟨(y : Pl T (NIx 𝒯 𝒩' n) n), hy, hyd⟩ := hst L hLL₂ _ _ n _ _ _ A (D * q) (gain L * (41 / 40 * P.Y)) (fun x : NIx 𝒯 𝒩 n => pReg x.2 (L ^ (1 / 3 : ℝ) / 6 - 3 * stp L) Set.univ) (fun y : NIx 𝒯 𝒩' n => pReg y.2 (L ^ (1 / 3 : ℝ) / 6 - 3 * stp L) Set.univ) a hn hF
    (fun w w' h => reg_eq 𝒟 w w' h) hg2 (fun w => reg_pt 𝒟 hLp hr0 _ hfit w) has'
  have hq1 : 0 ≤ A * (D * q) := by positivity
  have hy' : IsState Em c₁ L (21 / 20 * P.Y) (|C₂| * A * (D * q)) (I := Idx.pts (NIx 𝒯 𝒩' n) n) (fun y => pReg y.2 (L ^ (1 / 3 : ℝ) / 6 - 7 * stp L) Set.univ) y := by
    refine state_mono Em hy hLp le_rfl hg1 (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hq1) fun w => ?_
    have h1 := pReg_nb (w : NIx 𝒯 𝒩' n).2 (r := L ^ (1 / 3 : ℝ) / 6 - 3 * stp L) (s := 4 * stp L)
    have h3 : L ^ (1 / 4 : ℝ) / 4 = 4 * stp L := by rw [hs]; ring
    rw [show L ^ (1 / 3 : ℝ) / 6 - 3 * stp L - 4 * stp L = L ^ (1 / 3 : ℝ) / 6 - 7 * stp L by ring] at h1
    change nbhd (L ^ (1 / 4 : ℝ) / 4) _ ⊆ _
    rw [h3]; exact h1
  set b : Pl T (NIx 𝒯 𝒩' n) n := blkP 𝒟 L 𝒩 𝒩' (Ψ.flow τ) n a with hbd
  have hyd' : ‖b - y‖ ≤ |C₂| * D * (A * q * X) := by
    refine le_trans hyd ?_
    calc C₂ * A * (D * q) * X = C₂ * (A * (D * q) * X) := by ring
      _ ≤ |C₂| * (A * (D * q) * X) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  have hfb : full 𝒩' n b = b := full_blk 𝒟 hL1 hΨ' a
  -- the three errors
  set a' : Pl T (NIx 𝒯 𝒩 n) n := anaP Em 𝒟 hm hb hn (T.evolF I τ v) with ha'
  have hsyn := synP_norm Em 𝒟 hm hb' hn
  have e₁ : ‖synP Em 𝒟 hm hb' hn (blkP 𝒟 L 𝒩 𝒩' Ψ n (a' - evP T _ n τ a))‖ ≤ 2 * (C₄ * (1 + 2 * D)) * (A * q * X) := by
    have h3 := hanae 𝒯 I 𝒩 hb n hn (L ^ (1 / 3 : ℝ) / 6) q τ v hfit h𝒩 (by linarith) hτ hv
    have h4 := hnorm L hL1 𝒯 I J 𝒩 𝒩' Ψ n A (a' - evP T _ n τ a) hn hΨ
    have h5 : L ^ (1 / 50 : ℝ) * sml (c / 160) L ≤ X := hneg₁.2
    calc _ ≤ 2 * (C₄ * A * L ^ (1 / 50 : ℝ) * ((1 + 2 * D) * q * sml (c / 160) L)) :=
          (hsyn _).trans (mul_le_mul h2 (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (norm_nonneg _) (by norm_num))
      _ = 2 * (C₄ * (1 + 2 * D)) * (A * q * (L ^ (1 / 50 : ℝ) * sml (c / 160) L)) := by ring
      _ ≤ _ := by gcongr
  have e₂ : ‖synP Em 𝒟 hm hb' hn (blkP 𝒟 L 𝒩 𝒩' Ψ n (evP T _ n τ a) - evP T _ n τ b)‖ ≤ 2 * (C₃ * D) * (A * q * X) := by
    have h3 : IsState Em (c / 2) L (21 / 20 * P.Y) (D * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L)) a :=
      state_mono Em has' hLp le_rfl hg2 le_rfl fun w x hx => hfit.small (w.2.1 x.1).2 (Steps.pReg_sub w.2 hr0 _ hx)
    have h4 := hflow L hLL₃ 𝒯 I J 𝒩 𝒩' Ψ n A (D * q) τ a hn hΨ hΨ' hτ h3
    calc _ ≤ 2 * (C₃ * A * (D * q) * X) := (hsyn _).trans (mul_le_mul h2 h4 (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have e₃ : ‖synP Em 𝒟 hm hb' hn (evP T _ n τ b) - T.evolF J τ (synP Em 𝒟 hm hb' hn b)‖ ≤ (4 * (|C₂| * D) + (1 + 2 * Real.sqrt 2) * (|C₂| * D)) * (A * q * X) := by
    have h3 := hsyne 𝒯 J 𝒩' hb' n hn (L ^ (1 / 3 : ℝ) / 6 - 7 * stp L) (|C₂| * A * (D * q)) τ y hfit h𝒩' (by linarith) hτ hy'
    have h4 : synP Em 𝒟 hm hb' hn (evP T _ n τ b) = synP Em 𝒟 hm hb' hn (full 𝒩' n (evP T _ n τ b)) := by rw [full_evol, hfb]
    have h5 : synP Em 𝒟 hm hb' hn b = synP Em 𝒟 hm hb' hn (full 𝒩' n b) := by rw [hfb]
    have h6 : synP Em 𝒟 hm hb' hn (evP T _ n τ b) - T.evolF J τ (synP Em 𝒟 hm hb' hn b) = (synP Em 𝒟 hm hb' hn (full 𝒩' n (evP T _ n τ (b - y))) - T.evolF J τ (synP Em 𝒟 hm hb' hn (full 𝒩' n (b - y)))) +
        (synP Em 𝒟 hm hb' hn (full 𝒩' n (evP T _ n τ y)) - T.evolF J τ (synP Em 𝒟 hm hb' hn (full 𝒩' n y))) := by
      rw [h4, h5]; simp only [map_sub]; abel
    have h7 : ‖synP Em 𝒟 hm hb' hn (full 𝒩' n (evP T _ n τ (b - y)))‖ ≤ 2 * ‖b - y‖ := by
      refine (hsyn _).trans (mul_le_mul h2 ((full_norm 𝒩' n _).trans (le_of_eq (evP_norm τ _))) (norm_nonneg _) (by norm_num))
    have h8 : ‖T.evolF J τ (synP Em 𝒟 hm hb' hn (full 𝒩' n (b - y)))‖ ≤ 2 * ‖b - y‖ := by
      rw [evolF_norm]
      exact (hsyn _).trans (mul_le_mul h2 (full_norm 𝒩' n _) (norm_nonneg _) (by norm_num))
    have h9 : sml (c₁ / 256000) L ≤ X := by
      refine le_trans ?_ hneg₂.2
      exact le_mul_of_one_le_left (sml_pos _ _).le (Real.one_le_rpow hL1 (by norm_num))
    rw [h6]
    calc _ ≤ (2 * ‖b - y‖ + 2 * ‖b - y‖) + (1 + 2 * Real.sqrt 2) * (|C₂| * A * (D * q)) * sml (c₁ / 256000) L := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h7 h8)) h3)
      _ ≤ (2 * (|C₂| * D * (A * q * X)) + 2 * (|C₂| * D * (A * q * X))) + (1 + 2 * Real.sqrt 2) * (|C₂| * A * (D * q)) * X := by gcongr
      _ = _ := by ring
  have e₀ : cutN Em 𝒟 hm hb hb' hn L Ψ (T.evolF I τ v) - T.evolF J τ (cutN Em 𝒟 hm hb hb' hn L (Ψ.flow τ) v) = synP Em 𝒟 hm hb' hn (blkP 𝒟 L 𝒩 𝒩' Ψ n (a' - evP T _ n τ a)) +
      synP Em 𝒟 hm hb' hn (blkP 𝒟 L 𝒩 𝒩' Ψ n (evP T _ n τ a) - evP T _ n τ b) + (synP Em 𝒟 hm hb' hn (evP T _ n τ b) - T.evolF J τ (synP Em 𝒟 hm hb' hn b)) := by
    rw [cutN_apply, cutN_apply, ← ha, ← ha', ← hbd]; simp only [map_sub]; abel
  rw [e₀]
  calc _ ≤ 2 * (C₄ * (1 + 2 * D)) * (A * q * X) + 2 * (C₃ * D) * (A * q * X) + (4 * (|C₂| * D) + (1 + 2 * Real.sqrt 2) * (|C₂| * D)) * (A * q * X) := norm_add₃_le.trans (add_le_add (add_le_add e₁ e₂) e₃)
    _ = _ := by ring

end one

end StepsFlow
end IsingCompleteness
