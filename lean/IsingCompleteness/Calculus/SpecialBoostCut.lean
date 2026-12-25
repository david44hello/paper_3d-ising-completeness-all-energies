-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostCore

/-!
# The commutator for one cutting

`cut_core`: the commutator of the operator of a symbol with a motion, applied to the image of a symbol, is the synthesis of the commutators of the blocks up to negligible errors.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps StepsComp LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section core
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

set_option maxHeartbeats 3200000 in
/-- **The commutator for one cutting is the synthesis of the commutators of the blocks.** -/
theorem cut_core (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (hb : FrameB Em P.n₀ 𝒩) (Θ Ψ : Sym I I)
    (q Y τ β : ℝ) (j : Fin 2) (u : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → Short L 𝒩 → (∀ z, ∀ p ∈ 𝒩 z, 𝒯.D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) → IsSym P K L 1 Θ → IsSym P K L 1 Ψ → |τ| ≤ 1 → Y ≤ 401 / 400 * P.Y →
      IsState Em c L Y q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 6)) u → 0 ≤ β →
        (∀ n : Fin (P.n₀ + 1), ‖bl 𝒟 L Ψ (mv L j τ (bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u)) n - mv L j τ (bl 𝒟 L Ψ (bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u)) n‖ ≤ β) →
          ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (T.boostStep I j L τ (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Θ u)) - T.boostStep I j L τ (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Θ u))‖ ≤ C * (β + q * L ^ (-(N : ℝ))) := by
  classical
  have hY0 := Steps.Y_pos P
  obtain ⟨c₁, hc₁, himg⟩ := nr_img Em 𝒟 hIn hω hm K c hc
  obtain ⟨C₁, hC₁, himg⟩ := himg (N + 1)
  obtain ⟨c₂, hc₂, hblk⟩ := nr_blk Em 𝒟 hIn hω hm K c₁ hc₁
  obtain ⟨C₂, hC₂, hblk⟩ := hblk (N + 1)
  obtain ⟨c₃, hc₃, hV⟩ := nr_V Em 𝒟 hIn hω hm c₁ hc₁
  obtain ⟨A₁, hA₁, hana⟩ := nr_ana Em 𝒟 hIn hω hm c₁ hc₁
  obtain ⟨A₂, hA₂, hana'⟩ := nr_ana Em 𝒟 hIn hω hm c₃ hc₃
  obtain ⟨S₁, s₁, hS₁, hs₁, hsyn⟩ := nr_syn Em 𝒟 hIn hω hm c₁ hc₁
  obtain ⟨S₂, s₂, hS₂, hs₂, hsyn'⟩ := nr_syn Em 𝒟 hIn hω hm c₂ hc₂
  set D : ℝ := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  set n₁ : ℝ := (P.n₀ : ℝ) + 1 with hn₁
  have hn0 : 0 < n₁ := by positivity
  set a₄ : ℝ := D * (2 * S₁ * C₁) + 2 * A₂ * C₁ with ha₄
  have ha₄0 : 0 ≤ a₄ := by positivity
  refine ⟨2 * n₁ + (n₁ * (2 * (C₂ * a₄)) + S₂ * (3 * C₂ * C₁) + n₁ * (2 * (C₂ * (2 * A₁ * C₁)))), by positivity, ?_⟩
  filter_upwards [ev_en P, himg, hblk, hV, hana, hana', hsyn, hsyn', StepsComp.ev_neglC (c₁ / 2) (half_pos hc₁) (N + 1), StepsComp.ev_neglC (c₃ / 2) (half_pos hc₃) (N + 1), StepsComp.ev_neglC s₁ hs₁ (N + 1), StepsComp.ev_neglC s₂ hs₂ (N + 1)]
    with L hen himg hblk hV hana hana' hsyn hsyn' hx₁ hx₃ hxs₁ hxs₂
  obtain ⟨hL1, hlog, -, hY1, hY2, hmar, hs0, hstp⟩ := hen
  intro 𝒯 I 𝒩 hb Θ Ψ q Y τ β j u hfit h𝒩 hcell hΘ hΨ hτ hY hu hβ0 hβ
  have hL0 : 0 < L := by linarith
  have hq := Steps.state_nonneg Em hu
  set X := L ^ (-((N + 1 : ℕ) : ℝ)) with hX
  have hX0 : 0 < X := by positivity
  have h50 : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hneg : ∀ {a : ℝ}, 1 ≤ L ∧ L ^ (1 / 50 : ℝ) * Real.exp (-(a * L ^ (1 / 20 : ℝ))) ≤ X → xp a L ≤ X := fun h => (le_mul_of_one_le_left (Real.exp_pos _).le h50).trans h.2
  have hXN : L ^ (1 / 50 : ℝ) * X ≤ L ^ (-(N : ℝ)) := by
    rw [hX, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hX50 : X ≤ L ^ (1 / 50 : ℝ) * X := le_mul_of_one_le_left hX0.le h50
  obtain ⟨hpm, -, y, hw⟩ := himg 𝒯 I 𝒩 hb Θ q Y u hfit h𝒩 hY hΘ hu
  set w : Prt T P 𝒩 := bl 𝒟 L Θ fun n => Steps.anaP Em 𝒟 hm hb (fin_le n) u with hwd
  set r := L ^ (1 / 3 : ℝ) / 6 - 7 * stp L with hr
  have hr0 : 100 * stp L ≤ r := by rw [hr]; linarith
  have hq₁ : 0 ≤ C₁ * q := by positivity
  set V := T.boostStep I j L τ with hVd
  -- the image
  set z := opCut Em 𝒟 𝒯 L 𝒩 𝒩 Θ u with hz
  have hz1 : z = ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (w n) := opCut_parts Em 𝒟 hm hb hL1 hΘ u
  have e1 : ∀ m : Fin (P.n₀ + 1), ‖Steps.anaP Em 𝒟 hm hb (fin_le m) z - w m‖ ≤ 2 * A₁ * C₁ * q * X := fun m => by
    have h1 := hana 𝒯 I 𝒩 hb r _ _ _ w y hfit h𝒩 (by linarith) (by linarith) hw hpm m
    rw [← hz1] at h1
    refine h1.trans ?_
    calc _ ≤ A₁ * (C₁ * q * X + C₁ * q * X) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hneg hx₁) hq₁)) hA₁
      _ = _ := by ring
  -- the moved image
  set mw : Prt T P 𝒩 := mv L j τ w with hmw
  set zV := ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (mw n) with hzV
  have e2 : ‖zV - V z‖ ≤ 2 * S₁ * C₁ * q * X := by
    have h1 := hsyn 𝒯 I 𝒩 hb r _ _ _ τ j w y hfit h𝒩 hcell (by linarith) hτ (by linarith) hw
    rw [← hz1] at h1
    refine h1.trans ?_
    calc _ ≤ S₁ * (C₁ * q * X + C₁ * q * X) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hneg hxs₁) hq₁)) hS₁
      _ = _ := by ring
  have hmwN := hV 𝒯 I 𝒩 r _ _ _ τ j w y hcell (by linarith) hτ le_rfl hw
  have e3 : ∀ m : Fin (P.n₀ + 1), ‖Steps.anaP Em 𝒟 hm hb (fin_le m) zV - mw m‖ ≤ 2 * A₂ * C₁ * q * X := fun m => by
    refine (hana' 𝒯 I 𝒩 hb _ _ _ _ mw _ hfit h𝒩 (by linarith) hY2 hmwN (pm_mv hpm L j τ) m).trans ?_
    calc _ ≤ A₂ * (C₁ * q * X + C₁ * q * X) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hneg hx₃) hq₁)) hA₂
      _ = _ := by ring
  have hanan : ∀ (m : Fin (P.n₀ + 1)) (x : T.Fam I), ‖Steps.anaP Em 𝒟 hm hb (fin_le m) x‖ ≤ D * ‖x‖ := fun m x => (Steps.anaP_norm Em 𝒟 hm hb (fin_le m) x).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (fin_le m)) (by norm_num))) (norm_nonneg _))
  have e4 : ∀ m : Fin (P.n₀ + 1), ‖Steps.anaP Em 𝒟 hm hb (fin_le m) (V z) - mw m‖ ≤ a₄ * q * X := fun m => by
    have h1 : Steps.anaP Em 𝒟 hm hb (fin_le m) (V z) - mw m = (Steps.anaP Em 𝒟 hm hb (fin_le m) zV - mw m) - Steps.anaP Em 𝒟 hm hb (fin_le m) (zV - V z) := by rw [map_sub]; abel
    rw [h1]
    calc _ ≤ 2 * A₂ * C₁ * q * X + D * (2 * S₁ * C₁ * q * X) := (norm_sub_le _ _).trans (add_le_add (e3 m) ((hanan m _).trans (mul_le_mul_of_nonneg_left e2 hD0)))
      _ = _ := by rw [ha₄]; ring
  -- the images of the parts
  obtain ⟨hbn, y', hf⟩ := hblk 𝒯 I 𝒩 Ψ r _ _ _ w y hfit (by linarith) (by linarith) hΨ hw
  set f : Prt T P 𝒩 := bl 𝒟 L Ψ w with hfd
  have e5 : ‖∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (mv L j τ f n) - V (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (f n))‖ ≤ S₂ * (3 * C₂ * C₁) * (q * (L ^ (1 / 50 : ℝ) * X)) := by
    refine (hsyn' 𝒯 I 𝒩 hb _ _ _ _ τ j f y' hfit h𝒩 hcell (by linarith) hτ hY1 hf).trans ?_
    have h1 : C₂ * (C₁ * q) * xp s₂ L ≤ C₂ * (C₁ * q) * (L ^ (1 / 50 : ℝ) * X) := mul_le_mul_of_nonneg_left ((hneg hxs₂).trans hX50) (by positivity)
    have h2 : C₂ * (C₁ * q) * X ≤ C₂ * (C₁ * q) * (L ^ (1 / 50 : ℝ) * X) := mul_le_mul_of_nonneg_left hX50 (by positivity)
    calc _ ≤ S₂ * ((C₂ * L ^ (1 / 50 : ℝ) * (C₁ * q * X) + C₂ * (C₁ * q) * (L ^ (1 / 50 : ℝ) * X)) + C₂ * (C₁ * q) * (L ^ (1 / 50 : ℝ) * X)) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h2) h1) hS₂
      _ = _ := by ring
  -- together
  have h2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hsn : ∀ (n : Fin (P.n₀ + 1)) x, ‖Steps.synP Em 𝒟 hm hb (fin_le n) x‖ ≤ 2 * ‖x‖ := fun n x => (Steps.synP_norm Em 𝒟 hm hb (fin_le n) x).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hO : ∀ x : T.Fam I, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ x = ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (Steps.anaP Em 𝒟 hm hb (fin_le n) x)) := fun x => opCut_parts Em 𝒟 hm hb hL1 hΨ x
  have t1 : ‖∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (Steps.anaP Em 𝒟 hm hb (fin_le n) (V z) - mw n))‖ ≤ n₁ * (2 * (C₂ * a₄)) * (q * (L ^ (1 / 50 : ℝ) * X)) := by
    refine (sum_fin_le (B := 2 * (C₂ * L ^ (1 / 50 : ℝ) * (a₄ * q * X))) fun n => (hsn n _).trans (mul_le_mul_of_nonneg_left ((hbn n _).trans (mul_le_mul_of_nonneg_left (e4 n) (by positivity))) (by norm_num))).trans (le_of_eq (by rw [hn₁]; ring))
  have t2 : ‖∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (bl 𝒟 L Ψ mw n - mv L j τ f n)‖ ≤ 2 * n₁ * β :=
    (sum_fin_le (B := 2 * β) fun n => (hsn n _).trans (mul_le_mul_of_nonneg_left (hβ n) (by norm_num))).trans (le_of_eq (by rw [hn₁]; ring))
  have t3 : ‖V (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (Steps.anaP Em 𝒟 hm hb (fin_le n) z - w n)))‖ ≤ n₁ * (2 * (C₂ * (2 * A₁ * C₁))) * (q * (L ^ (1 / 50 : ℝ) * X)) := by
    rw [hVd, Spc.boostStep_norm I j hL0]
    refine (sum_fin_le (B := 2 * (C₂ * L ^ (1 / 50 : ℝ) * (2 * A₁ * C₁ * q * X))) fun n => (hsn n _).trans (mul_le_mul_of_nonneg_left ((hbn n _).trans (mul_le_mul_of_nonneg_left (e1 n) (by positivity))) (by norm_num))).trans (le_of_eq (by rw [hn₁]; ring))
  have hfin : opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ (V z) - V (opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ z) = ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (Steps.anaP Em 𝒟 hm hb (fin_le n) (V z) - mw n)) +
      ∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (bl 𝒟 L Ψ mw n - mv L j τ f n) +
        (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (mv L j τ f n) - V (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (f n))) -
          V (∑ n : Fin (P.n₀ + 1), Steps.synP Em 𝒟 hm hb (fin_le n) (Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (Steps.anaP Em 𝒟 hm hb (fin_le n) z - w n))) := by
    rw [hO, hO]
    simp only [map_sub, Finset.sum_sub_distrib]
    have e6 : ∀ n : Fin (P.n₀ + 1), bl 𝒟 L Ψ mw n = Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (mw n) := fun _ => rfl
    have e7 : ∀ n : Fin (P.n₀ + 1), f n = Steps.blkP 𝒟 L 𝒩 𝒩 Ψ (n : ℕ) (w n) := fun _ => rfl
    simp only [e6, e7]
    abel
  rw [hfin]
  have hqX : q * (L ^ (1 / 50 : ℝ) * X) ≤ q * L ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_left hXN hq
  have p1 : 0 ≤ n₁ * (2 * (C₂ * a₄)) + S₂ * (3 * C₂ * C₁) + n₁ * (2 * (C₂ * (2 * A₁ * C₁))) := by positivity
  have hqN : 0 ≤ q * L ^ (-(N : ℝ)) := by positivity
  calc _ ≤ n₁ * (2 * (C₂ * a₄)) * (q * (L ^ (1 / 50 : ℝ) * X)) + 2 * n₁ * β + S₂ * (3 * C₂ * C₁) * (q * (L ^ (1 / 50 : ℝ) * X)) + n₁ * (2 * (C₂ * (2 * A₁ * C₁))) * (q * (L ^ (1 / 50 : ℝ) * X)) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) e5)) t3)
    _ = 2 * n₁ * β + (n₁ * (2 * (C₂ * a₄)) + S₂ * (3 * C₂ * C₁) + n₁ * (2 * (C₂ * (2 * A₁ * C₁)))) * (q * (L ^ (1 / 50 : ℝ) * X)) := by ring
    _ ≤ 2 * n₁ * β + (n₁ * (2 * (C₂ * a₄)) + S₂ * (3 * C₂ * C₁) + n₁ * (2 * (C₂ * (2 * A₁ * C₁)))) * (q * L ^ (-(N : ℝ))) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hqX p1)
    _ ≤ _ := by nlinarith [mul_nonneg p1 hβ0, mul_nonneg hn0.le hqN]

end core

end IsingCompleteness.Bst
