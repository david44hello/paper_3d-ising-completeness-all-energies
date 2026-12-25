-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTime

/-!
# States and vectors close to them

General facts about `IsState`.
-/

@[expose] public section

namespace IsingCompleteness
namespace BlkSt
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section general
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The part of a vector outside of a region. -/
noncomputable def tl {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ℝ := ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖

theorem tl_nonneg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : 0 ≤ tl Em B x := norm_nonneg _

theorem tl_le {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x y : T.HH ι) : tl Em B x ≤ tl Em B y + ‖x - y‖ := by
  have e : Em.emb ι x - S.KE ω B (Em.emb ι x) = (Em.emb ι y - S.KE ω B (Em.emb ι y)) + (Em.emb ι (x - y) - S.KE ω B (Em.emb ι (x - y))) := by simp only [map_sub]; abel
  unfold tl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_KE_le S _ _).trans (le_of_eq ?_)) _)
  rw [(Em.emb ι).norm_map]

theorem tl_mono {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} (h : A ⊆ B) (x : T.HH ι) : tl Em B x ≤ tl Em A x := norm_sub_KE_mono S h _

/-- A vector is a state if it is close to a localized vector of bounded energy. -/
theorem isState_of_approx {I : Idx} {c L Y q a b : ℝ} {B : Reg I} {v y : T.Fam I} (hq : 0 ≤ q) (ho : ∀ w, T.Occupied (v w)) (hn : ‖v‖ ≤ q) (hE : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (y w))
    (_ha0 : 0 ≤ a) (ha : ‖v - y‖ ≤ a) (hb : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (y w) ^ 2 ≤ b ^ 2) (hab : 2 * (a ^ 2 + b ^ 2) ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2) : IsState Em c L Y q B v := by
  set e := q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 ≤ e := by positivity
  have h1 : a ≤ e := by nlinarith [sq_nonneg b, sq_nonneg a, abs_le_of_sq_le_sq' (show a ^ 2 ≤ e ^ 2 by nlinarith [sq_nonneg b, sq_nonneg a]) he0]
  have h2 : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ e ^ 2 := fun s => by
    have h3 : ∀ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ 2 * ‖(v - y) w‖ ^ 2 + 2 * tl Em (B w) (y w) ^ 2 := fun w _ => by
      have h4 := tl_le Em (B w) (v w) (y w)
      have h5 : ‖v w - y w‖ = ‖(v - y) w‖ := by rw [lp.coeFn_sub, Pi.sub_apply]
      rw [h5] at h4
      have h6 := tl_nonneg Em (B w) (v w)
      have h7 := tl_nonneg Em (B w) (y w)
      nlinarith [sq_nonneg (tl Em (B w) (y w) - ‖(v - y) w‖), pow_le_pow_left₀ h6 h4 2]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 := (fam_sum_sq_le (v - y) s).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    linarith [hb s]
  have hs : Summable fun w => tl Em (B w) (v w) ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) h2
  exact ⟨ho, ⟨y, hE, ha.trans h1⟩, hn, hs, hs.tsum_le_of_sum_le h2⟩

/-- The tails of a state. -/
theorem state_tail {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (s : Finset I.W) : ∑ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 :=
  (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans h.tail

theorem state_nonneg {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : 0 ≤ q := (norm_nonneg v).trans h.norm

/-- The occupied approximant with bounded energies. -/
theorem state_low {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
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

/-- A state on larger regions with a larger bound of the energies. -/
theorem state_mono {I : Idx} {c L Y Y₁ q : ℝ} {B B₁ : Reg I} {v : T.Fam I} (hY : Y ≤ Y₁) (hB : ∀ w, B w ⊆ B₁ w) (h : IsState Em c L Y q B v) : IsState Em c L Y₁ q B₁ v := by
  have h1 : ∀ w, tl Em (B₁ w) (v w) ^ 2 ≤ tl Em (B w) (v w) ^ 2 := fun w => pow_le_pow_left₀ (tl_nonneg Em _ _) (tl_mono Em (hB w) _) 2
  have h2 : Summable fun w => tl Em (B₁ w) (v w) ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h1 h.summable
  obtain ⟨u, hu, hvu⟩ := h.energy
  exact ⟨h.occupied, ⟨u, fun w => energiesIn_mono (Set.Iic_subset_Iic.2 hY) (hu w), hvu⟩, h.norm, h2, (Summable.tsum_le_tsum h1 h2 h.summable).trans h.tail⟩

/-- The occupied approximant with bounded energies, its size and its tails. -/
theorem state_approx {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
    ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖u‖ ≤ 2 * q ∧ ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 4 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := by
  obtain ⟨u, hu, hvu⟩ := state_low Em h
  have hq := state_nonneg Em h
  have he : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  refine ⟨u, hu, hvu, ?_, fun s => ?_⟩
  · have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [h.norm]
  · have h1 : ∀ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 2 * tl Em (B w) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (B w) (u w) (v w)
      have h3 : ‖u w - v w‖ = ‖(v - u) w‖ := by rw [norm_sub_rev, lp.coeFn_sub, Pi.sub_apply]
      rw [h3] at h2
      have h4 := pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2
      nlinarith [sq_nonneg (tl Em (B w) (v w) - ‖(v - u) w‖)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith [state_tail Em h s]

end general

end BlkSt
end IsingCompleteness
