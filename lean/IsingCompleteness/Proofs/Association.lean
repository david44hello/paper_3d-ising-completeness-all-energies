-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.MeasureTheory.Integral.Pi
public import IsingCompleteness.Defs.Screening

/-!
# Positive association and the oscillation of increasing functions
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

open Real (exp exp_pos exp_add)
open Finset (sum_congr sum_le_sum sum_mul mul_sum sum_comm sum_add_distrib sum_sub_distrib mem_univ)
open ProbabilityTheory

private lemma spin_le {p r : Bool} (h : p ≤ r) : spin p ≤ spin r := by
 cases p <;> cases r <;> first | exact absurd h (by decide) | exact le_rfl | norm_num [spin]

private lemma spin_pair (p q r t : Bool) : spin p * spin q + spin r * spin t ≤
   spin (p ⊓ r) * spin (q ⊓ t) + spin (p ⊔ r) * spin (q ⊔ t) := by
 rcases le_total p r with h | h <;> rcases le_total q t with k | k <;>
  simp only [h, k, inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right] <;>
  nlinarith [mul_nonneg (sub_nonneg.2 (spin_le h)) (sub_nonneg.2 (spin_le k))]
private lemma inf2 {p q p' q' : Bool} (h : p = p') (k : q = q') : p ⊓ q = p' ⊓ q' := by rw [h, k]
private lemma sup2 {p q p' q' : Bool} (h : p = p') (k : q = q') : p ⊔ q = p' ⊔ q' := by rw [h, k]
private lemma spin_lin (p r : Bool) : spin p + spin r = spin (p ⊓ r) + spin (p ⊔ r) := by
 rcases le_total p r with h | h
 ·rw [inf_eq_left.2 h, sup_eq_right.2 h]
 ·rw [inf_eq_right.2 h, sup_eq_left.2 h, add_comm]

section aux
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma shiftS (W f : (Row V → ℝ)) : ∑ σ, W σ * (f σ - f ⊥) = (∑ σ, W σ * f σ) - (∑ σ, W σ) * f ⊥ := by
 rw [sum_mul, ← sum_sub_distrib]
 exact sum_congr rfl fun σ _ => by ring
private lemma domS (W₁ W₂ f : (Row V → ℝ)) (h₁ : (∀ σ, 0 ≤ W₁ σ)) (h₂ : (∀ σ, 0 ≤ W₂ σ)) (hD : (∀ a b, W₁ a * W₂ b ≤ W₁ (a ⊓ b) * W₂ (a ⊔ b))) (hf : Monotone f) :
  (∑ σ, W₁ σ * f σ) * (∑ σ, W₂ σ) ≤ (∑ σ, W₁ σ) * ∑ σ, W₂ σ * f σ := by
 have g0 : ∀ σ, 0 ≤ f σ - f ⊥ := fun σ => sub_nonneg.2 (hf bot_le)
 have p₁ : ∀ σ, 0 ≤ W₁ σ * (f σ - f ⊥) := fun σ => mul_nonneg (h₁ σ) (g0 σ)
 have p₂ : ∀ σ, 0 ≤ W₂ σ * (f σ - f ⊥) := fun σ => mul_nonneg (h₂ σ) (g0 σ)
 have hk : ∀ a b, W₁ a * (f a - f ⊥) * W₂ b ≤ W₁ (a ⊓ b) * (W₂ (a ⊔ b) * (f (a ⊔ b) - f ⊥)) := by
  intro a b
  rw [mul_right_comm, ← mul_assoc]
  exact mul_le_mul (hD a b) (sub_le_sub_right (hf le_sup_left) _) (g0 a) (mul_nonneg (h₁ _) (h₂ _))
 have k : (∑ σ, W₁ σ * (f σ - f ⊥)) * (∑ σ, W₂ σ) ≤ (∑ σ, W₁ σ) * ∑ σ, W₂ σ * (f σ - f ⊥) :=
  four_functions_theorem_univ (f₁ := fun σ => W₁ σ * (f σ - f ⊥)) (f₂ := W₂) (f₃ := W₁)
   (f₄ := fun σ => W₂ σ * (f σ - f ⊥)) p₁ h₂ h₁ p₂ hk
 rw [shiftS W₁ f, shiftS W₂ f] at k
 nlinarith [k]
private lemma assocS (W f g : (Row V → ℝ)) (h₀ : (∀ σ, 0 ≤ W σ)) (hD : (∀ a b, W a * W b ≤ W (a ⊓ b) * W (a ⊔ b))) (hf : Monotone f) (hg : Monotone g) :
  (∑ σ, W σ * f σ) * (∑ σ, W σ * g σ) ≤ (∑ σ, W σ) * ∑ σ, W σ * (f σ * g σ) := by
 have g0 : ∀ σ, 0 ≤ g σ - g ⊥ := fun σ => sub_nonneg.2 (hg bot_le)
 have k : (∑ σ, W σ * f σ) * (∑ σ, W σ * (g σ - g ⊥)) ≤ (∑ σ, W σ) * ∑ σ, W σ * (g σ - g ⊥) * f σ := by
  refine domS W (fun σ => W σ * (g σ - g ⊥)) f h₀ (fun σ => mul_nonneg (h₀ σ) (g0 σ)) ?_ hf
  intro a b
  change W a * (W b * (g b - g ⊥)) ≤ W (a ⊓ b) * (W (a ⊔ b) * (g (a ⊔ b) - g ⊥))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul (hD a b) (sub_le_sub_right (hg le_sup_right) _) (g0 b) (mul_nonneg (h₀ _) (h₀ _))
 have e : ∑ σ, W σ * (g σ - g ⊥) * f σ = (∑ σ, W σ * (f σ * g σ)) - (∑ σ, W σ * f σ) * g ⊥ := by
  rw [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun σ _ => by ring
 rw [shiftS W g, e] at k
 nlinarith [k]
private lemma posS {W : (Row V → ℝ)} (h₀ : (∀ σ, 0 ≤ W σ)) (hp : ∃ ρ, 0 < W ρ) : 0 < ∑ σ, W σ := by
 obtain ⟨ρ, hρ⟩ := hp
 exact Finset.sum_pos' (fun σ _ => h₀ σ) ⟨ρ, mem_univ ρ, hρ⟩
private lemma domM (W₁ W₂ f : (Row V → ℝ)) (h₁ : (∀ σ, 0 ≤ W₁ σ)) (h₂ : (∀ σ, 0 ≤ W₂ σ))
  (hD : (∀ a b, W₁ a * W₂ b ≤ W₁ (a ⊓ b) * W₂ (a ⊔ b))) (z₁ : 0 < ∑ σ, W₁ σ) (z₂ : 0 < ∑ σ, W₂ σ)
  (hf : Monotone f) : meanW W₁ f ≤ meanW W₂ f := by
 unfold meanW
 rw [div_le_div_iff₀ z₁ z₂]
 exact (domS W₁ W₂ f h₁ h₂ hD hf).trans_eq (mul_comm _ _)
private lemma assocM (W f g : (Row V → ℝ)) (h₀ : (∀ σ, 0 ≤ W σ)) (hD : (∀ a b, W a * W b ≤ W (a ⊓ b) * W (a ⊔ b))) (hz : 0 < ∑ σ, W σ)
  (hf : Monotone f) (hg : Monotone g) :
  meanW W f * meanW W g ≤ meanW W (fun σ => f σ * g σ) := by
 unfold meanW
 rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz]
 have k := mul_le_mul_of_nonneg_right (assocS W f g h₀ hD hf hg) hz.le
 change (∑ σ, W σ * f σ) * (∑ σ, W σ * g σ) * (∑ σ, W σ) ≤
  (∑ σ, W σ * (f σ * g σ)) * ((∑ σ, W σ) * ∑ σ, W σ)
 nlinarith [k]
private lemma subM (W F G : (Row V → ℝ)) : meanW W (fun σ => F σ - G σ) = meanW W F - meanW W G := by
 unfold meanW
 rw [← sub_div, ← sum_sub_distrib]
 simp only [mul_sub]
private lemma congrM (U F f : (Row V → ℝ)) (h : ∑ σ, U σ * F σ = ∑ σ, U σ * f σ) : meanW U F = meanW U f := by
 unfold meanW
 rw [h]

private lemma pinT (W : (Row V → ℝ)) {B : (Finset V)} {ξ σ : Row V} (h : AgreeOn B ξ σ) : pinW B ξ W σ = W σ := by
 unfold pinW
 exact if_pos h
private lemma pinF (W : (Row V → ℝ)) {B : (Finset V)} {ξ σ : Row V} (h : ¬ AgreeOn B ξ σ) : pinW B ξ W σ = 0 := by
 unfold pinW
 exact if_neg h
private lemma pin0 {W : (Row V → ℝ)} (h₀ : (∀ σ, 0 ≤ W σ)) (B : (Finset V)) (ξ : Row V) : ∀ σ, 0 ≤ pinW B ξ W σ := by
 intro σ
 by_cases h : AgreeOn B ξ σ
 ·rw [pinT W h]; exact h₀ σ
 ·rw [pinF W h]
private lemma pinE (W : (Row V → ℝ)) (ξ : Row V) : pinW ∅ ξ W = W :=
 funext fun σ => pinT W fun x hx => absurd hx (Finset.notMem_empty x)
private lemma pinC (W : (Row V → ℝ)) (B N : (Finset V)) (ξ ζ : Row V) : pinW B ξ (pinW N ζ W) = pinW N ζ (pinW B ξ W) := by
 funext σ
 by_cases h : AgreeOn B ξ σ <;> by_cases k : AgreeOn N ζ σ
 ·rw [pinT _ h, pinT _ k, pinT _ k, pinT _ h]
 ·rw [pinT _ h, pinF _ k, pinF _ k]
 ·rw [pinF _ h, pinT _ k, pinF _ h]
 ·rw [pinF _ h, pinF _ k]
private lemma pinG (W : (Row V → ℝ)) {N : (Finset V)} {σ ρ : Row V} (h : AgreeOn N σ ρ) : pinW N σ W = pinW N ρ W := by
 funext τ
 by_cases k : AgreeOn N ρ τ
 ·have k' : AgreeOn N σ τ := fun x hx => (h x hx).trans (k x hx)
  rw [pinT W k, pinT W k']
 ·have k' : ¬ AgreeOn N σ τ := fun k' => k fun x hx => (h x hx).symm.trans (k' x hx)
  rw [pinF W k, pinF W k']
private lemma domP (W₁ W₂ : (Row V → ℝ)) (h₁ : (∀ σ, 0 ≤ W₁ σ)) (h₂ : (∀ σ, 0 ≤ W₂ σ)) (hD : (∀ a b, W₁ a * W₂ b ≤ W₁ (a ⊓ b) * W₂ (a ⊔ b))) (B₁ B₂ : (Finset V)) (ξ₁ ξ₂ : Row V)
  (hA : ∀ a b, AgreeOn B₁ ξ₁ a → AgreeOn B₂ ξ₂ b → AgreeOn B₁ ξ₁ (a ⊓ b) ∧ AgreeOn B₂ ξ₂ (a ⊔ b)) :
  ∀ a b, pinW B₁ ξ₁ W₁ a * pinW B₂ ξ₂ W₂ b ≤ pinW B₁ ξ₁ W₁ (a ⊓ b) * pinW B₂ ξ₂ W₂ (a ⊔ b) := by
 intro a b
 have hr := mul_nonneg (pin0 h₁ B₁ ξ₁ (a ⊓ b)) (pin0 h₂ B₂ ξ₂ (a ⊔ b))
 by_cases ha : AgreeOn B₁ ξ₁ a
 ·by_cases hb : AgreeOn B₂ ξ₂ b
  ·obtain ⟨hc, hd⟩ := hA a b ha hb
   rw [pinT W₁ ha, pinT W₂ hb, pinT W₁ hc, pinT W₂ hd]
   exact hD a b
  ·rw [pinF W₂ hb, mul_zero]
   exact hr
 ·rw [pinF W₁ ha, zero_mul]
  exact hr
private lemma agr (N : (Finset V)) {ξ ξ' : Row V} (hξ : ∀ x, ξ x ≤ ξ' x) (a b : Row V)
  (ha : AgreeOn N ξ a) (hb : AgreeOn N ξ' b) : AgreeOn N ξ (a ⊓ b) ∧ AgreeOn N ξ' (a ⊔ b) :=
 ⟨fun x hx => (inf_eq_left.2 (hξ x)).symm.trans (inf2 (ha x hx) (hb x hx)),
  fun x hx => (sup_eq_right.2 (hξ x)).symm.trans (sup2 (ha x hx) (hb x hx))⟩
private lemma agrT {B₁ B₂ : (Finset V)} (hB : B₁ ⊆ B₂) (a b : Row V) (ha : AgreeOn B₁ (fun _ : V => true) a)
  (hb : AgreeOn B₂ (fun _ : V => true) b) : AgreeOn B₁ (fun _ : V => true) (a ⊓ b) ∧ AgreeOn B₂ (fun _ : V => true) (a ⊔ b) :=
 ⟨fun x hx => (inf_idem true).symm.trans (inf2 (ha x hx) (hb x (hB hx))),
  fun x hx => (sup_eq_right.2 (Bool.le_true (a x))).symm.trans (sup2 rfl (hb x hx))⟩
private lemma agrF {B₁ B₂ : (Finset V)} (hB : B₂ ⊆ B₁) (a b : Row V) (ha : AgreeOn B₁ (fun _ : V => false) a)
  (hb : AgreeOn B₂ (fun _ : V => false) b) : AgreeOn B₁ (fun _ : V => false) (a ⊓ b) ∧ AgreeOn B₂ (fun _ : V => false) (a ⊔ b) :=
 ⟨fun x hx => (inf_eq_left.2 (Bool.false_le (b x))).symm.trans (inf2 (ha x hx) rfl),
  fun x hx => (sup_idem false).symm.trans (sup2 (ha x (hB hx)) (hb x hx))⟩
private lemma tower (U f : (Row V → ℝ)) (hU : (∀ σ, 0 ≤ U σ)) (N : (Finset V)) :
  ∑ σ, U σ * meanW (pinW N σ U) f = ∑ σ, U σ * f σ := by
 simp only [meanW, Finset.sum_div, mul_sum]
 rw [sum_comm]
 refine sum_congr rfl fun ρ _ => ?_
 have hr : AgreeOn N ρ ρ := fun x _ => rfl
 have h2 : ∀ σ, U σ * (pinW N σ U ρ * f ρ / ∑ τ, pinW N σ U τ) =
   pinW N ρ U σ * (U ρ * f ρ / ∑ τ, pinW N ρ U τ) := by
  intro σ
  by_cases h : AgreeOn N σ ρ
  ·have h' : AgreeOn N ρ σ := fun x hx => (h x hx).symm
   rw [pinT U h', pinG U h, pinT U hr]
  ·have h' : ¬ AgreeOn N ρ σ := fun h' => h fun x hx => (h' x hx).symm
   rw [pinF U h', pinF U h, zero_mul, zero_mul, zero_div, mul_zero]
 refine (sum_congr rfl fun σ _ => h2 σ).trans ?_
 rw [← sum_mul]
 by_cases hz : ∑ τ, pinW N ρ U τ = 0
 ·have h3 : pinW N ρ U ρ ≤ ∑ τ, pinW N ρ U τ :=
   Finset.single_le_sum (f := fun τ => pinW N ρ U τ) (fun τ _ => pin0 hU N ρ τ) (mem_univ ρ)
  rw [hz, pinT U hr] at h3
  have h4 : U ρ = 0 := le_antisymm h3 (hU ρ)
  rw [hz, h4, zero_mul, zero_mul]
 ·rw [← mul_div_assoc, mul_div_cancel_left₀ _ hz]
private lemma posP {W : (Row V → ℝ)} {P : (Finset V)} (hE : (∀ D, Disjoint D P → ∀ ξ, ∃ ρ, AgreeOn D ξ ρ ∧ 0 < W ρ)) {B : (Finset V)} (hB : Disjoint B P) (ξ : Row V) :
  ∃ ρ, 0 < pinW B ξ W ρ := by
 obtain ⟨ρ, h1, h2⟩ := hE B hB ξ
 exact ⟨ρ, by rw [pinT W h1]; exact h2⟩
private lemma posPP {W : (Row V → ℝ)} (h₀ : (∀ σ, 0 ≤ W σ)) {P : (Finset V)} (hE : (∀ D, Disjoint D P → ∀ ξ, ∃ ρ, AgreeOn D ξ ρ ∧ 0 < W ρ))
  {B N : (Finset V)} (hB : Disjoint B P) (hN : Disjoint N P) (hBN : Disjoint B N) (ξ ζ : Row V) :
  0 < ∑ ρ, pinW B ξ (pinW N ζ W) ρ := by
 refine posS (pin0 (pin0 h₀ N ζ) B ξ) ?_
 obtain ⟨ρ, h1, h2⟩ := hE (B ∪ N) (Finset.disjoint_union_left.2 ⟨hB, hN⟩)
  (fun x => if x ∈ B then ξ x else ζ x)
 have k1 : AgreeOn B ξ ρ := fun x hx => (if_pos hx).symm.trans (h1 x (Finset.mem_union_left N hx))
 have k2 : AgreeOn N ζ ρ := fun x hx =>
  (if_neg (Finset.disjoint_right.1 hBN hx)).symm.trans (h1 x (Finset.mem_union_right B hx))
 exact ⟨ρ, by rw [pinT _ k1, pinT _ k2]; exact h2⟩
private lemma reveal {W : (Row V → ℝ)} (h₀ : (∀ σ, 0 ≤ W σ)) (hD : (∀ a b, W a * W b ≤ W (a ⊓ b) * W (a ⊔ b))) (hW : 0 < ∑ σ, W σ) (B : (Finset V))
  (zp : ∀ ξ : Row V, 0 < ∑ σ, pinW B ξ W σ) (f : (Row V → ℝ)) (F : Row V → (Row V → ℝ))
  (mono : ∀ ξ, Monotone (F ξ)) (tw : ∀ ξ, meanW (pinW B ξ W) (F ξ) = meanW (pinW B ξ W) f) :
  meanW W (fun σ => F (fun _ : V => true) σ - F (fun _ : V => false) σ) ≤ oscW B W f := by
 have hT := domP W W h₀ h₀ hD ∅ B (fun _ : V => true) (fun _ : V => true) (agrT (Finset.empty_subset B))
 have hF := domP W W h₀ h₀ hD B ∅ (fun _ : V => false) (fun _ : V => false) (agrF (Finset.empty_subset B))
 rw [pinE] at hT hF
 rw [subM]
 change _ ≤ meanW (pinW B (fun _ : V => true) W) f - meanW (pinW B (fun _ : V => false) W) f
 rw [← tw (fun _ : V => true), ← tw (fun _ : V => false)]
 exact sub_le_sub (domM _ _ _ h₀ (pin0 h₀ B _) hT hW (zp _) (mono _))
  (domM _ _ _ (pin0 h₀ B _) h₀ hF (zp _) hW (mono _))
private lemma revP (W : (Row V → ℝ)) (h₀ : (∀ σ, 0 ≤ W σ)) (hD : (∀ a b, W a * W b ≤ W (a ⊓ b) * W (a ⊔ b))) (P : (Finset V)) (hE : (∀ D, Disjoint D P → ∀ ξ, ∃ ρ, AgreeOn D ξ ρ ∧ 0 < W ρ))
  (hW : 0 < ∑ σ, W σ) (B N : (Finset V)) (hB : Disjoint B P) (hBN : Disjoint B N) (hN : Disjoint N P)
  (f : (Row V → ℝ)) (hf : Monotone f) :
  meanW W (fun σ => oscW B (pinW N σ W) f) ≤ oscW B W f := by
 have hp := fun ξ ζ : Row V => posPP h₀ hE hB hN hBN ξ ζ
 have mono : ∀ ξ : Row V, Monotone fun σ => meanW (pinW B ξ (pinW N σ W)) f := by
  intro ξ σ σ' hs
  exact domM (pinW B ξ (pinW N σ W)) (pinW B ξ (pinW N σ' W)) f
   (pin0 (pin0 h₀ N σ) B ξ) (pin0 (pin0 h₀ N σ') B ξ)
   (domP _ _ (pin0 h₀ N σ) (pin0 h₀ N σ')
    (domP W W h₀ h₀ hD N N σ σ' (agr N (ξ := σ) (ξ' := σ') hs)) B B ξ ξ
    (agr B (ξ := ξ) (ξ' := ξ) fun _ => le_rfl))
   (hp ξ σ) (hp ξ σ') hf
 have tw : ∀ ξ : Row V, meanW (pinW B ξ W) (fun σ => meanW (pinW B ξ (pinW N σ W)) f) =
   meanW (pinW B ξ W) f := by
  intro ξ
  refine congrM _ _ _ ?_
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) (tower (pinW B ξ W) f (pin0 h₀ B ξ) N)
  exact congrArg (fun U : (Row V → ℝ) => pinW B ξ W σ * meanW U f) (pinC W B N ξ σ)
 exact reveal h₀ hD hW B (fun ξ => posS (pin0 h₀ B ξ) (posP hE hB ξ)) f
  (fun ξ σ => meanW (pinW B ξ (pinW N σ W)) f) mono tw

private lemma isP (J : V → (V → ℝ)) (h : (V → ℝ)) (σ : Row V) : 0 < isingWeight J h σ := by
 unfold isingWeight
 exact exp_pos _
private lemma isL (J : V → (V → ℝ)) (hJ : ∀ x y, 0 ≤ J x y) (h : (V → ℝ)) (a b : Row V) :
  isingWeight J h a * isingWeight J h b ≤ isingWeight J h (a ⊓ b) * isingWeight J h (a ⊔ b) := by
 have e1 : (∑ x, ∑ y, J x y * (spin (a x) * spin (a y))) + (∑ x, ∑ y, J x y * (spin (b x) * spin (b y))) ≤
   (∑ x, ∑ y, J x y * (spin ((a ⊓ b) x) * spin ((a ⊓ b) y))) +
    ∑ x, ∑ y, J x y * (spin ((a ⊔ b) x) * spin ((a ⊔ b) y)) := by
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (spin_pair (a x) (a y) (b x) (b y)) (hJ x y)
 have e2 : (∑ x, h x * spin (a x)) + (∑ x, h x * spin (b x)) =
   (∑ x, h x * spin ((a ⊓ b) x)) + ∑ x, h x * spin ((a ⊔ b) x) := by
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← mul_add]
  exact congrArg (fun t : ℝ => h x * t) (spin_lin (a x) (b x))
 unfold isingWeight
 rw [← exp_add, ← exp_add]
 refine Real.exp_le_exp.2 ?_
 linarith
private lemma b0 (J : V → (V → ℝ)) (h : (V → ℝ)) (P : (Finset V)) (η : Row V) :
  ∀ σ, 0 ≤ pinW P η (isingWeight J h) σ :=
 pin0 (W := isingWeight J h) (fun σ => (isP J h σ).le) P η
private lemma bL (J : V → (V → ℝ)) (h : (V → ℝ)) (P : (Finset V)) (η : Row V) (hJ : ∀ x y, 0 ≤ J x y) :
  ∀ a b, pinW P η (isingWeight J h) a * pinW P η (isingWeight J h) b ≤
   pinW P η (isingWeight J h) (a ⊓ b) * pinW P η (isingWeight J h) (a ⊔ b) :=
 domP (isingWeight J h) (isingWeight J h) (fun σ => (isP J h σ).le) (fun σ => (isP J h σ).le)
  (isL J hJ h) P P η η (agr P (ξ := η) (ξ' := η) fun _ => le_rfl)
private lemma bE (J : V → (V → ℝ)) (h : (V → ℝ)) (P : (Finset V)) (η : Row V) :
  ∀ D : (Finset V), Disjoint D P → ∀ ξ : Row V, ∃ ρ, AgreeOn D ξ ρ ∧ 0 < pinW P η (isingWeight J h) ρ := by
 intro D hDP ξ
 have hP : AgreeOn P η (fun x => if x ∈ D then ξ x else η x) :=
  fun x hx => (if_neg (Finset.disjoint_right.1 hDP hx)).symm
 have hQ : AgreeOn D ξ (fun x => if x ∈ D then ξ x else η x) := fun x hx => (if_pos hx).symm
 exact ⟨_, hQ, (isP J h _).trans_eq (pinT (isingWeight J h) hP).symm⟩
private lemma bS (J : V → (V → ℝ)) (h : (V → ℝ)) (P : (Finset V)) (η : Row V) :
  0 < ∑ σ, pinW P η (isingWeight J h) σ := by
 obtain ⟨ρ, -, hρ⟩ := bE J h P η ∅ (Finset.disjoint_empty_left P) η
 exact posS (b0 J h P η) ⟨ρ, hρ⟩
private lemma bP (J : V → (V → ℝ)) (h : (V → ℝ)) (P : (Finset V)) (η : Row V) (B : (Finset V)) (hB : Disjoint B P) (ξ : Row V) :
  0 < ∑ σ, pinW B ξ (pinW P η (isingWeight J h)) σ :=
 posS (pin0 (b0 J h P η) B ξ) (posP (bE J h P η) hB ξ)

end aux

section
variable {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (hsymm : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)

include hsymm hJ in
/-- Positive association of a ferromagnetic Ising law in any field and with any pins. -/
theorem pinned_association (h : V → ℝ) (P : Finset V) (η : Row V) (f g : Row V → ℝ) (hf : Monotone f) (hg : Monotone g) :
    meanW (pinW P η (isingWeight J h)) f * meanW (pinW P η (isingWeight J h)) g ≤
      meanW (pinW P η (isingWeight J h)) (fun σ => f σ * g σ) := by
  exact assocM _ f g (b0 J h P η) (bL J h P η hJ) (bS J h P η) hf hg

include hsymm hJ in
/-- A larger set of pins has a larger oscillation. -/
theorem osc_mono (h : V → ℝ) (P : Finset V) (η : Row V) (B B' : Finset V) (hBB : B ⊆ B') (hB : Disjoint B' P) (f : Row V → ℝ)
    (hf : Monotone f) :
    oscW B (pinW P η (isingWeight J h)) f ≤ oscW B' (pinW P η (isingWeight J h)) f := by
  have h₀ := b0 J h P η
  have hD := bL J h P η hJ
  have hB₁ : Disjoint B P := Finset.disjoint_of_subset_left hBB hB
  unfold oscW
  refine sub_le_sub ?_ ?_
  · exact domM _ _ f (pin0 h₀ B _) (pin0 h₀ B' _)
      (domP _ _ h₀ h₀ hD B B' (fun _ => true) (fun _ => true) (agrT hBB))
      (bP J h P η B hB₁ _) (bP J h P η B' hB _) hf
  · exact domM _ _ f (pin0 h₀ B' _) (pin0 h₀ B _)
      (domP _ _ h₀ h₀ hD B' B (fun _ => false) (fun _ => false) (agrF hBB))
      (bP J h P η B' hB _) (bP J h P η B hB₁ _) hf

include hsymm hJ in
/-- [Huang, (15.2)]: further pins, averaged with their law, lower the mean oscillation. -/
theorem osc_reveal_pins (h : V → ℝ) (P : Finset V) (η : Row V) (B N : Finset V) (hBP : Disjoint B P) (hBN : Disjoint B N) (hNP : Disjoint N P)
    (f : Row V → ℝ) (hf : Monotone f) :
    meanW (pinW P η (isingWeight J h)) (fun σ => oscW B (pinW N σ (pinW P η (isingWeight J h))) f) ≤
      oscW B (pinW P η (isingWeight J h)) f := by
  exact revP _ (b0 J h P η) (bL J h P η hJ) P (bE J h P η)
    (bS J h P η) B N hBP hBN hNP f hf

end

end IsingCompleteness
