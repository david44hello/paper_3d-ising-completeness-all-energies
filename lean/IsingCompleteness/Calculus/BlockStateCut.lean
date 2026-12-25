-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockStateMove
public import IsingCompleteness.Calculus.BlockStateFam

/-!
# The cut integral of a state is a state
-/

@[expose] public section

namespace IsingCompleteness
namespace BlkSt
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps Blk LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The part of a vector outside of a region, as an operator. -/
noncomputable def offReg {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ _ - S.KE ω B).comp (Em.emb ι).toContinuousLinearMap

theorem offReg_norm {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ‖offReg Em B x‖ = tl Em B x := rfl

theorem offReg_le {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : ‖offReg Em B x‖ ≤ 1 * ‖x‖ := by
  rw [offReg_norm, one_mul]
  refine (norm_sub_KE_le S _ _).trans (le_of_eq ?_)
  rw [(Em.emb ι).norm_map]

/-- **The tails of the cut integral**, if the tails of the moved vectors are at most `G x w + e ‖u w‖`. -/
theorem cut_tail {R lam A r G e q : ℝ} {K : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsMat R K lam A z z' F) (U : W → Mots (Fin n) (T.HH (Fin n)))
    (C : W → Set (Fin n × Plane)) (C' : W' → Set (Fin n × Plane)) (hC : ∀ w w', F w w' ≠ 0 → C w = C' w') (u : Sq W (T.HH (Fin n))) (x : W → ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hq : 0 ≤ q) (hu : ‖u‖ ≤ 2 * q)
    (hx : ∀ s : Finset W, ∑ w ∈ s, x w ^ 2 ≤ 4 * (q * e) ^ 2) (hm : ∀ a : Fin n → Par, ‖a‖ ≤ r → ∀ w, tl Em (C w) ((U w).G a (u w)) ≤ G * x w + e * ‖u w‖) (s : Finset W') :
    ∑ w' ∈ s, tl Em (C' w') (cutS r U F u w') ^ 2 ≤ (massC R K n * A * lam ^ (5 * n) * (4 * q * (G * e + e))) ^ 2 := by
  obtain ⟨V, hV⟩ := exists_diagX (fun w : W => offReg Em (C w)) zero_le_one fun w x => offReg_le Em _ x
  obtain ⟨V', hV'⟩ := exists_diagX (fun w : W' => offReg Em (C' w)) zero_le_one fun w x => offReg_le Em _ x
  have h0 : ‖V' (cutS r U F u)‖ ≤ massC R K n * A * lam ^ (5 * n) * (4 * q * (G * e + e)) := by
    refine diag_cutS_le h U r (fun w w' h0 => by rw [hC w w' h0]) hV hV' u (by positivity) fun a ha => fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ w ∈ s, ‖V (motS U a u) w‖ ^ 2 ≤ 2 * G ^ 2 * x w ^ 2 + 2 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
      rw [hV, motS_apply, offReg_norm]
      have h3 := pow_le_pow_left₀ (tl_nonneg Em _ _) (hm a ha w) 2
      nlinarith [sq_nonneg (G * x w - e * ‖u w‖)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (hx s) (show 0 ≤ 2 * G ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left ((fam_sum_sq_le u s).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (show 0 ≤ 2 * e ^ 2 by positivity)
    have h6 : 0 ≤ q ^ 2 * (G * e) * e := by positivity
    nlinarith [sq_nonneg (q * (G * e)), sq_nonneg (q * e)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun w' _ => ?_)) ((fam_sum_sq_le (V' (cutS r U F u)) s).trans (pow_le_pow_left₀ (norm_nonneg _) h0 2))
  rw [hV', offReg_norm]

/-- **The cut integral of a state is a state.** `mass` bounds the mass of the densities. -/
theorem cut_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (K : ℕ → ℝ) (n₁ : ℕ) (c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∀ᶠ L : ℝ in atTop, ∀ al : ℝ, (L / 256) ^ (-(1 / 2) : ℝ) ≤ al → ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ)
    (A q Q Y' : ℝ) (B : W → Set (Fin n × Plane)) (B' : W' → Set (Fin n × Plane)) (v : Sq W (T.HH (Fin n))), n ≤ n₁ → IsBlk P K L A z z' F → (∀ w w', F w w' ≠ 0 → B w = B' w') → Y' ≤ 21 / 20 * P.Y → (∀ w, B w ⊆ {x | dist x.2 (z w x.1) ≤ P.ε₀ * L}) → IsState Em c L Y' q (I := Idx.pts W n) B v →
      A * q ≤ Q → ‖cutS ((L / 256) ^ (2 * P.δ)) (fun w => motT T n L (z w)) F v‖ ≤ Q →
        IsState Em c' L ((1 + al) * Y') Q (I := Idx.pts W' n) (fun w => nbhd (L ^ (1 / 4 : ℝ) / 4) (B' w)) (cutS ((L / 256) ^ (2 * P.δ)) (fun w => motT T n L (z w)) F v) := by
  have hδ := P.δ_pos
  have hδ1 : P.δ ≤ 1 / 1000 := by
    have h1 : 0 ≤ P.Y / P.m := div_nonneg (Y_pos P).le P.m_pos.le
    have h2 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
    have h3 := P.δ_small
    nlinarith
  obtain ⟨c₂, hc₂, hmove⟩ := move_state Em hIn hω (21 / 20 * P.Y) P.ε₀ n₁ P.δ hδ hδ1
  set c₃ := min c c₂ with hc₃
  have hc₃0 : 0 < c₃ := lt_min hc hc₂
  set Cm := ∑ n ∈ Finset.range (n₁ + 1), massC (radB P K) K n with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun n _ => massC_nonneg _ K n
  refine ⟨c₃ / 2, by positivity, ?_⟩
  filter_upwards [hmove, ev_exp (16 * Cm) (5 * n₁ * P.δ) c₃ (by positivity) hc₃0] with L hmove hnum
  intro al hal W W' n z z' F A q Q Y' B B' v hn hF hBB hY hBz hv hQ hnorm
  obtain ⟨hL1, hexp⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hq := state_nonneg Em hv
  have hA := hF.amp
  have h := hF.mat
  set r := (L / 256) ^ (2 * P.δ) with hr
  set U : W → Mots (Fin n) (T.HH (Fin n)) := fun w => motT T n L (z w) with hU
  obtain ⟨u, hu, hvu, hun, hut'⟩ : ∃ u : Sq W (T.HH (Fin n)), (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y') (u w)) ∧ ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖u‖ ≤ 2 * q ∧
      ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 4 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := state_approx Em hc.le hL0.le hv
  set e := Real.exp (-(c₃ * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have hX : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have hec : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ e := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hX))
  have hec₂ : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ e := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hX))
  set G := Real.exp (L ^ (1 / 25 : ℝ)) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hvu' : ‖v - u‖ ≤ q * e := hvu.trans (mul_le_mul_of_nonneg_left hec hq)
  have hut : ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 4 * (q * e) ^ 2 := fun s => (hut' s).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hec hq) 2) (by norm_num))
  -- the mass
  have hmass : massC (radB P K) K n * A * (L ^ P.δ) ^ (5 * n) ≤ Cm * A * L ^ (5 * n₁ * P.δ) := by
    have h1 : massC (radB P K) K n ≤ Cm := Finset.single_le_sum (f := fun n => massC (radB P K) K n) (fun n _ => massC_nonneg _ K n) (Finset.mem_range.2 (by omega))
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hA) (pow_scale hL1 hδ hn) (by positivity) (mul_nonneg hCm0 hA)
  set D := Cm * A * L ^ (5 * n₁ * P.δ) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the moved vectors
  have hmv := fun (a : Fin n → Par) (ha : ‖a‖ ≤ r) (w : W) => hmove n (z w) (B w) a (u w) Y' al hal hn ha (hBz w) (hu w).1 hY (hu w).2
  have htail := cut_tail Em (r := r) h U (fun w => nbhd (L ^ (1 / 4 : ℝ) / 4) (B w)) (fun w => nbhd (L ^ (1 / 4 : ℝ) / 4) (B' w)) (fun w w' h0 => by rw [hBB w w' h0]) u (fun w => tl Em (B w) (u w))
    (zero_le_one.trans hG1) he0.le hq hun hut fun a ha w => (hmv a ha w).2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hec₂ (norm_nonneg _)) _)
  have hdist : ‖cutS r U F v - cutS r U F u‖ ≤ D * (q * e) := by
    rw [← cutS_sub h]
    exact (cutS_norm h U r _).trans (mul_le_mul hmass hvu' (norm_nonneg _) hD0)
  -- the numbers
  set E := Real.exp (-(c₃ / 2 * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hfin : D * (q * (G * e)) ≤ Q * E / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hA hq)
    have h2 := mul_le_mul_of_nonneg_right hQ hE0.le
    have h3 : 16 * (D * (q * (G * e))) = A * q * (16 * Cm * L ^ (5 * n₁ * P.δ) * G * e) := by rw [hD]; ring
    linarith
  have hGe : q * e ≤ q * (G * e) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0.le hG1) hq
  have ha : D * (q * e) ≤ Q * E / 16 := (mul_le_mul_of_nonneg_left hGe hD0).trans hfin
  have hb : D * (4 * q * (G * e + e)) ≤ Q * E / 2 := by
    have h1 : D * (4 * q * (G * e + e)) = 4 * (D * (q * (G * e))) + 4 * (D * (q * e)) := by ring
    linarith
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hnorm
  have hQE : 0 ≤ Q * E := by positivity
  have hm0 : 0 ≤ massC (radB P K) K n * A * (L ^ P.δ) ^ (5 * n) := mul_nonneg (mul_nonneg (massC_nonneg _ _ _) hA) (by positivity)
  have hsum : ∀ s : Finset W', ∑ w' ∈ s, tl Em (nbhd (L ^ (1 / 4 : ℝ) / 4) (B' w')) (cutS r U F u w') ^ 2 ≤ (Q * E / 2) ^ 2 := fun s =>
    (htail s).trans (pow_le_pow_left₀ (mul_nonneg hm0 (by positivity)) ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans hb) 2)
  refine isState_of_approx Em (I := Idx.pts W' n) (y := cutS r U F u) (a := Q * E / 16) (b := Q * E / 2) hQ0 (fun w' => ?_) hnorm (fun w' => ?_) (by positivity) (hdist.trans ha) (fun s => ?_) ?_
  · -- occupied
    have h1 := diag_cutS_zero h U r (ContinuousLinearMap.id ℂ _ - T.occ) v (fun a _ w => ?_) w'
    · exact (sub_eq_zero.1 h1).symm
    · have h2 : T.occ ((U w).G a (v w)) = (U w).G a (v w) := (expoN_occ (z w) L a (v w)).trans (congrArg _ (hv.occupied w))
      rw [sub_apply, h2]; exact sub_self _
  · -- energies
    intro g hg h0
    exact diag_cutS_zero h U r (cfc g (T.stepH (Fin n))) u (fun a ha w => (hmv a ha w).1 g hg h0) w'
  · exact hsum s
  · nlinarith [sq_nonneg (Q * E)]

end

end BlkSt
end IsingCompleteness
