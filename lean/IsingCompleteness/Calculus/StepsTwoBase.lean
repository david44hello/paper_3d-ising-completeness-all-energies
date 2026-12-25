-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsState

/-!
# Two cuttings: tails of vectors, states, and numbers of names

Small facts that the files `StepsTwo*` use.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

theorem tw_sq_add (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]

section tails
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The part of a vector outside of a region. -/
noncomputable def tw_tl {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ℝ := ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖

theorem tw_tl_nonneg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : 0 ≤ tw_tl Em B x := norm_nonneg _

theorem tw_tl_le {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x y : T.HH ι) : tw_tl Em B x ≤ tw_tl Em B y + ‖x - y‖ := by
  have e : Em.emb ι x - S.KE ω B (Em.emb ι x) = (Em.emb ι y - S.KE ω B (Em.emb ι y)) + (Em.emb ι (x - y) - S.KE ω B (Em.emb ι (x - y))) := by simp only [map_sub]; abel
  unfold tw_tl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_KE_le S _ _).trans (le_of_eq ?_)) _)
  rw [(Em.emb ι).norm_map]

theorem tw_tl_mono {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} (h : A ⊆ B) (x : T.HH ι) : tw_tl Em B x ≤ tw_tl Em A x := norm_sub_KE_mono S h _

theorem tw_tl_norm {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : tw_tl Em B x ≤ ‖x‖ := by
  unfold tw_tl; exact (norm_sub_KE_le S _ _).trans (le_of_eq ((Em.emb ι).norm_map x))

/-- A vector is a state if it is close to a localized vector of bounded energy. -/
theorem tw_isState {I : Idx} {c L Y q a b : ℝ} {B : Reg I} {v y : T.Fam I} (hq : 0 ≤ q) (ho : ∀ w, T.Occupied (v w)) (hn : ‖v‖ ≤ q) (hE : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (y w))
    (ha : ‖v - y‖ ≤ a) (hb : ∀ s : Finset I.W, ∑ w ∈ s, tw_tl Em (B w) (y w) ^ 2 ≤ b ^ 2) (hab : 2 * (a ^ 2 + b ^ 2) ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2) : IsState Em c L Y q B v := by
  set e := q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 ≤ e := by positivity
  have h1 : a ≤ e := by nlinarith [sq_nonneg b, sq_nonneg a, abs_le_of_sq_le_sq' (show a ^ 2 ≤ e ^ 2 by nlinarith [sq_nonneg b, sq_nonneg a]) he0]
  have h2 : ∀ s : Finset I.W, ∑ w ∈ s, tw_tl Em (B w) (v w) ^ 2 ≤ e ^ 2 := fun s => by
    have h3 : ∀ w ∈ s, tw_tl Em (B w) (v w) ^ 2 ≤ 2 * ‖(v - y) w‖ ^ 2 + 2 * tw_tl Em (B w) (y w) ^ 2 := fun w _ => by
      have h4 := tw_tl_le Em (B w) (v w) (y w)
      have h5 : ‖v w - y w‖ = ‖(v - y) w‖ := by rw [lp.coeFn_sub, Pi.sub_apply]
      rw [h5] at h4
      have h6 := pow_le_pow_left₀ (tw_tl_nonneg Em (B w) (v w)) h4 2
      linarith [tw_sq_add (tw_tl Em (B w) (y w)) ‖(v - y) w‖]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 := (fam_sum_sq_le (v - y) s).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    linarith [hb s]
  have hs : Summable fun w => tw_tl Em (B w) (v w) ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) h2
  exact ⟨ho, ⟨y, hE, ha.trans h1⟩, hn, hs, hs.tsum_le_of_sum_le h2⟩

/-- The tails of a state. -/
theorem tw_state_tail {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (s : Finset I.W) : ∑ w ∈ s, tw_tl Em (B w) (v w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 :=
  (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans h.tail

theorem tw_state_nonneg {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : 0 ≤ q := (norm_nonneg v).trans h.norm

/-- The occupied approximant with bounded energies. -/
theorem tw_state_low {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
    ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  obtain ⟨u, hu, hvu⟩ := h.energy
  let U : T.Fam I := famMap T (fun w => (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w))) u
  have hU : ∀ w, U w = T.occ (u w) := fun w => famMap_apply zero_le_one (fun w x => by rw [one_mul]; exact occ_norm_le T _ x) u w
  refine ⟨U, fun w => ?_, le_trans (fam_norm_le (norm_nonneg _) fun s => ?_) hvu⟩
  · rw [hU]; exact ⟨occupied_occ T _ _, occ_energies (hu w)⟩
  · refine le_trans (Finset.sum_le_sum fun w _ => ?_) (fam_sum_sq_le (v - u) s)
    rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hU, ← show T.occ (v w) = v w from h.occupied w, ← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      have := occ_norm_le T _ (v w - u w)
      rwa [show T.occ (v w) = v w from h.occupied w]) 2

end tails

section count
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

theorem tw_card_names : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ (𝒩.card : ℝ) ^ n := by
  classical
  have h : Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) ≤ Fintype.card (Fin n → 𝒩) :=
    Fintype.card_le_of_injective (fun (p : Names 𝒯 𝒩 n) (i : Fin n) => (⟨p.1 i, p.2.2 i⟩ : 𝒩)) fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

/-- The number of names, if the list has at most `e^{a L^{1/40}}` members. -/
theorem tw_card_le {L a : ℝ} (h : (𝒩.card : ℝ) ≤ Real.exp (a * L ^ (1 / 40 : ℝ))) (hL : 0 ≤ L) (ha : 0 ≤ a) {N₀ : ℕ} (hn : n ≤ N₀) : (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ Real.exp (a * N₀ * L ^ (1 / 40 : ℝ)) := by
  have h0 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  calc _ ≤ (𝒩.card : ℝ) ^ n := tw_card_names
    _ ≤ Real.exp (a * L ^ (1 / 40 : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) h n
    _ = Real.exp (n * (a * L ^ (1 / 40 : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (N₀ * (a * L ^ (1 / 40 : ℝ))) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
    _ = _ := by congr 1; ring

end count

/-- Exponentials of a larger power beat constants and exponentials of a smaller power. -/
theorem tw_ev_exp (K N c a b : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hab : b < a) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K * Real.exp (N * L ^ b) * Real.exp (-(c * L ^ a)) ≤ 1 := by
  filter_upwards [ev_dom ((|K| + |N|) / c) a b hb hab] with L h2
  have hL : 1 ≤ L := h2.1
  have hlog := Real.log_nonneg hL
  have hX : 0 ≤ L ^ b := by positivity
  refine ⟨hL, ?_⟩
  have h3 : |K| + N * L ^ b ≤ c * L ^ a := by
    have h4 := mul_le_mul_of_nonneg_left h2.2 hc.le
    have e : c * ((|K| + |N|) / c * (1 + Real.log L + L ^ b)) = (|K| + |N|) * (1 + Real.log L + L ^ b) := by field_simp
    rw [e] at h4
    refine le_trans ?_ h4
    have h5 : N * L ^ b ≤ |N| * L ^ b := mul_le_mul_of_nonneg_right (le_abs_self N) hX
    nlinarith [abs_nonneg K, abs_nonneg N, mul_nonneg (abs_nonneg K) hlog, mul_nonneg (abs_nonneg N) hlog, mul_nonneg (abs_nonneg K) hX]
  calc K * Real.exp (N * L ^ b) * Real.exp (-(c * L ^ a)) ≤ Real.exp |K| * Real.exp (N * L ^ b) * Real.exp (-(c * L ^ a)) := by
        gcongr; exact le_exp_abs K
    _ = Real.exp (|K| + N * L ^ b - c * L ^ a) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_one_iff.2 (by linarith)

end Steps
end IsingCompleteness
