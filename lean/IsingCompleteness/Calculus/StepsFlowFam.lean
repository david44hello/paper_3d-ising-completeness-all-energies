-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsFlowPart
public import IsingCompleteness.Calculus.StepsFlowEv

/-!
# Analysis, synthesis and the evolution in time

`ana_evol`: the parts of an evolved state are the evolved parts. `syn_evol`: the synthesis of evolved parts is the evolved synthesis. The errors of the single names are squared and summed; there are at most `e^{n L^{1/40}}` names for one component.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsFlow
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB StepsOne
open Steps (FrameB NIx stp inner pReg evol_norm evol_occ occ_norm_le evolF_apply evolF_norm commute_evol evol_energies fam_sum_sq_le fam_norm_le fam_mem sum_sigma_le ends_norm_le)

section low
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The approximant of low energy of a state, with the bounds for its norms and tails. -/
theorem low_data {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : IsState Em c L Y q B v) : ∃ u : T.Fam I, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧
    ‖v - u‖ ≤ q * sml c L ∧ (∀ s : Finset I.W, ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 4 * q ^ 2) ∧ ∀ s : Finset I.W, ∑ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 4 * (q * sml c L) ^ 2 := by
  obtain ⟨u, hu, hvu'⟩ := state_low Em h
  have hq := state_nonneg Em h
  have hvu : ‖v - u‖ ≤ q * sml c L := hvu'
  have he1 : sml c L ≤ 1 := sml_le_one hc hL
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [h.norm]
  refine ⟨u, hu, hvu, fun s => (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2]), fun s => ?_⟩
  have h1 : ∀ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 2 * tl Em (B w) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
    have h2 := tl_le Em (B w) (u w) (v w)
    rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
    exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 : ∑ w ∈ s, tl Em (B w) (v w) ^ 2 ≤ (q * sml c L) ^ 2 := state_tail Em h s
  have h5 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
  linarith

/-- The same for plain families. -/
theorem low_pts {W : Type} {n : ℕ} {c L Y q : ℝ} {B : W → Set (Fin n × Plane)} {v : Pl T W n} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : IsState Em c L Y q (I := Idx.pts W n) B v) : ∃ u : Pl T W n,
    (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧
    ‖v - u‖ ≤ q * sml c L ∧ (∀ s : Finset W, ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 4 * q ^ 2) ∧ ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (u w) ^ 2 ≤ 4 * (q * sml c L) ^ 2 := low_data Em (I := Idx.pts W n) hc hL h

/-- The sum of the squares of the errors of single names. -/
theorem err_sum {α : Type} (s : Finset α) (x t : α → ℝ) {a k e q : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e) (hke : k * e ≤ a) (hx : ∑ i ∈ s, x i ^ 2 ≤ 4 * q ^ 2) (ht : ∑ i ∈ s, t i ^ 2 ≤ 4 * (q * e) ^ 2) :
    ∑ i ∈ s, (a * x i + 4 * k * t i) ^ 2 ≤ 136 * a ^ 2 * q ^ 2 := by
  have h1 : ∀ i ∈ s, (a * x i + 4 * k * t i) ^ 2 ≤ 2 * a ^ 2 * x i ^ 2 + 32 * k ^ 2 * t i ^ 2 := fun i _ => (sq_split _ _).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : (k * e) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg hk he) hke 2
  calc _ ≤ 2 * a ^ 2 * (4 * q ^ 2) + 32 * k ^ 2 * (4 * (q * e) ^ 2) := add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = 8 * a ^ 2 * q ^ 2 + 128 * (k * e) ^ 2 * q ^ 2 := by ring
    _ ≤ 8 * a ^ 2 * q ^ 2 + 128 * a ^ 2 * q ^ 2 := by gcongr
    _ = _ := by ring

theorem sml_half (c L : ℝ) : (sml (c / 2) L)⁻¹ * sml c L = sml (c / 2) L := by
  unfold sml
  rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring

/-- Exponentially small errors beat the numbers of the names. -/
theorem ev_names (N c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ q : ℝ, Real.exp (N * L ^ (1 / 40 : ℝ)) * (136 * sml c L ^ 2 * q ^ 2) ≤ (q * sml (c / 2) L) ^ 2 := by
  filter_upwards [ev_state 136 N c hc] with L h
  refine ⟨h.1, fun q => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg q)
  calc _ = q ^ 2 * (136 * Real.exp (N * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2) := by unfold sml; ring
    _ ≤ _ := h1
    _ = _ := by unfold sml; ring

end low

/-! ### The two estimates -/

section fam
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

set_option maxHeartbeats 800000 in
/-- **The parts of an evolved state are the evolved parts.** -/
theorem ana_evol (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r q τ : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → L ^ (1 / 4 : ℝ) ≤ r → |τ| ≤ 1 → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) r Set.univ) v →
      ‖anaP Em 𝒟 hm hb hn (T.evolF I τ v) - evP T _ n τ (anaP Em 𝒟 hm hb hn v)‖ ≤ (1 + 2 * Real.sqrt (2 * P.n₀.factorial)) * q * sml (c / 160) L := by
  have hYm : T.m ≤ 41 / 40 * P.Y := by rw [← hm]; linarith [P.Y_large, P.m_pos]
  filter_upwards [part_evol Em hIn hω P.n₀ 𝒟.ε₁ (41 / 40 * P.Y) (c / 2) hYm (half_pos hc), ev_names P.n₀ (c / 80) (by positivity)] with L hpart hnum
  intro 𝒯 I 𝒩 hb n hn r q τ v hfit hcard hr hτ hv
  obtain ⟨hL1, hnum⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu, hu2, hut⟩ := low_data Em hc.le hL0 hv
  rw [show c / 2 / 40 = c / 80 by ring] at hpart
  rw [show c / 80 / 2 = c / 160 by ring] at hnum
  set D := Real.sqrt (2 * P.n₀.factorial) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hana : ∀ x : T.Fam I, ‖anaP Em 𝒟 hm hb hn x‖ ≤ D * ‖x‖ := fun x => (anaP_norm Em 𝒟 hm hb hn x).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hn) (by norm_num))) (norm_nonneg _))
  have hs := sml_pos (c / 160) L
  have hs1 : sml c L ≤ sml (c / 160) L := sml_mono (by linarith) hL0
  have hs2 : (sml (c / 2) L)⁻¹ * sml c L ≤ sml (c / 80) L := by rw [sml_half]; exact sml_mono (by linarith) hL0
  -- the approximant
  have h1 : ‖anaP Em 𝒟 hm hb hn (T.evolF I τ u) - evP T _ n τ (anaP Em 𝒟 hm hb hn u)‖ ≤ q * sml (c / 160) L := by
    refine fam_norm_le (by positivity) fun s => ?_
    let g : I.W → ℝ := fun w => (sml (c / 80) L * ‖u w‖ + 4 * (sml (c / 2) L)⁻¹ * tl Em (inner 𝒯 (𝒩 w) r Set.univ) (u w)) ^ 2
    have h2 : ∀ x ∈ s, ‖(anaP Em 𝒟 hm hb hn (T.evolF I τ u) - evP T _ n τ (anaP Em 𝒟 hm hb hn u)) x‖ ^ 2 ≤ g x.1 := fun x _ => by
      have h3 : (anaP Em 𝒟 hm hb hn (T.evolF I τ u) - evP T _ n τ (anaP Em 𝒟 hm hb hn u)) x = Em.part x.2.fac x.2.cell (T.evol τ (u x.1)) - T.evol τ (Em.part x.2.fac x.2.cell (u x.1)) := by
        rw [lp.coeFn_sub, Pi.sub_apply, evP_apply, anaP_apply, anaP_apply, evolF_apply, ends_evol, ends_id 𝒟 hm le_rfl (hu x.1).1 (hu x.1).2]
      rw [h3]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpart 𝒯 (I.ι x.1) (𝒩 x.1) n x.2 hfit (hcard x.1) hn τ r (u x.1) hτ hr (hu x.1).1 (hu x.1).2) 2
    refine (Finset.sum_le_sum h2).trans ?_
    obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => sq_nonneg _
    refine (hs'.trans ?_).trans (hnum q)
    calc ∑ w ∈ s', ∑ _p : Names 𝒯 (𝒩 w) n, g w ≤ ∑ w ∈ s', Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * g w := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_names_le (hcard w) hL0 hn) (sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (err_sum s' (fun w => ‖u w‖) (fun w => tl Em (inner 𝒯 (𝒩 w) r Set.univ) (u w)) (inv_nonneg.2 (sml_pos _ _).le) (sml_pos _ _).le hs2 (hu2 s') (hut s')) (Real.exp_pos _).le
  -- the rest
  have h2 : ‖anaP Em 𝒟 hm hb hn (T.evolF I τ (v - u)) - evP T _ n τ (anaP Em 𝒟 hm hb hn (v - u))‖ ≤ 2 * D * q * sml (c / 160) L := by
    have h3 := hana (T.evolF I τ (v - u))
    have h4 := hana (v - u)
    rw [evolF_norm] at h3
    refine (norm_sub_le _ _).trans ?_
    rw [evP_norm]
    calc _ ≤ D * ‖v - u‖ + D * ‖v - u‖ := add_le_add h3 h4
      _ = 2 * D * ‖v - u‖ := by ring
      _ ≤ 2 * D * (q * sml (c / 160) L) := mul_le_mul_of_nonneg_left (hvu.trans (mul_le_mul_of_nonneg_left hs1 hq)) (by positivity)
      _ = _ := by ring
  have e1 : anaP Em 𝒟 hm hb hn (T.evolF I τ v) - evP T _ n τ (anaP Em 𝒟 hm hb hn v) = (anaP Em 𝒟 hm hb hn (T.evolF I τ u) - evP T _ n τ (anaP Em 𝒟 hm hb hn u)) +
      (anaP Em 𝒟 hm hb hn (T.evolF I τ (v - u)) - evP T _ n τ (anaP Em 𝒟 hm hb hn (v - u))) := by simp only [map_sub]; abel
  rw [e1]
  calc _ ≤ q * sml (c / 160) L + 2 * D * q * sml (c / 160) L := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **The synthesis of evolved parts is the evolved synthesis.** -/
theorem syn_evol (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (Y c : ℝ) (hY : 0 ≤ Y) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r q τ : ℝ) (y : Pl T (NIx 𝒯 𝒩 n) n), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → L ^ (1 / 4 : ℝ) ≤ r → |τ| ≤ 1 → IsState Em c L Y q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 r Set.univ) y →
      ‖synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ y)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n y))‖ ≤ (1 + 2 * Real.sqrt 2) * q * sml (c / 256000) L := by
  classical
  filter_upwards [read_motion_gen Em hIn hω P.n₀ 𝒟.ε₁ Y (c / 2) hY (half_pos hc), ev_names P.n₀ (c / 128000) (by positivity)] with L hread hnum
  intro 𝒯 J 𝒩 hb n hn r q τ y hfit hcard hr hτ hy
  obtain ⟨hL1, hnum⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq : 0 ≤ q := state_nonneg Em hy
  obtain ⟨u, hu, hyu, hu2, hut⟩ := low_pts Em (W := NIx 𝒯 𝒩 n) (B := fun x => pReg x.2 r Set.univ) hc.le hL0 hy
  rw [show c / 2 / 64000 = c / 128000 by ring] at hread
  rw [show c / 128000 / 2 = c / 256000 by ring] at hnum
  have hs := sml_pos (c / 256000) L
  have hs1 : sml c L ≤ sml (c / 256000) L := sml_mono (by linarith) hL0
  have hs2 : (sml (c / 2) L)⁻¹ * sml c L ≤ sml (c / 128000) L := by rw [sml_half]; exact sml_mono (by linarith) hL0
  set a₀ : ℂ := (n.factorial : ℂ)⁻¹ with ha₀
  have ha₀1 : ‖a₀‖ ≤ 1 := by
    rw [ha₀, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
  let b : Vec3 := (0, 0, -τ)
  have hbn : ‖b‖ ≤ L ^ (1 / 40 : ℝ) := by
    refine le_trans ?_ (Real.one_le_rpow hL1 (by norm_num))
    refine norm_prod_le_iff.2 ⟨by simp [b], norm_prod_le_iff.2 ⟨by simp [b], ?_⟩⟩
    change ‖-τ‖ ≤ 1
    rw [norm_neg]; exact hτ
  let g : NIx 𝒯 𝒩 n → ℝ := fun x => sml (c / 128000) L * ‖u x‖ + 4 * (sml (c / 2) L)⁻¹ * tl Em (pReg x.2 r Set.univ) (u x)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := sml_pos (c / 128000) L
    have := sml_pos (c / 2) L
    have := tl_nonneg Em (pReg x.2 r Set.univ) (u x)
    positivity
  have hsyn := synP_norm Em 𝒟 hm hb hn
  -- the approximant
  have h1 : ‖synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ u)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n u))‖ ≤ q * sml (c / 256000) L := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h2 : ∀ z ∈ s, ‖(synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ u)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n u))) z‖ ^ 2 ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * ∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩ ^ 2 := fun z _ => by
      have h3 : (synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ u)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n u))) z =
          a₀ • 𝒟.ends T (J.ι z) (∑ p : Names 𝒯 (𝒩 z) n, (Em.readH p.fac p.cell (T.occ ((full 𝒩 n (evP T _ n τ u)) ⟨z, p⟩)) - T.evol τ (Em.readH p.fac p.cell (T.occ ((full 𝒩 n u) ⟨z, p⟩))))) := by
        rw [lp.coeFn_sub, Pi.sub_apply, evolF_apply, synP_apply, synP_apply, map_smul, ← ends_evol, map_sum (T.evol τ), Finset.sum_sub_distrib, map_sub, smul_sub]
      have h4 : ∀ p : Names 𝒯 (𝒩 z) n, ‖Em.readH p.fac p.cell (T.occ ((full 𝒩 n (evP T _ n τ u)) ⟨z, p⟩)) - T.evol τ (Em.readH p.fac p.cell (T.occ ((full 𝒩 n u) ⟨z, p⟩)))‖ ≤ g ⟨z, p⟩ := fun p => by
        rw [full_apply, full_apply]
        by_cases hp : Function.Surjective p.fac
        · have h5 := (hread 𝒯 (J.ι z) (𝒩 z) n p hfit (hcard z) hn hp).2 (fun _ => b) r (u ⟨z, p⟩) (u ⟨z, p⟩) hr (hu ⟨z, p⟩).1 (hu ⟨z, p⟩).2 fun _ => hbn
          rw [sub_self, norm_zero, mul_zero, add_zero, norm_sub_rev] at h5
          rw [ite_eq_left hp, ite_eq_left hp, evP_apply, evol_occ, show T.occ (u ⟨z, p⟩) = u ⟨z, p⟩ from (hu ⟨z, p⟩).1]
          exact h5
        · rw [ite_eq_right hp, ite_eq_right hp, map_zero, map_zero, map_zero, sub_self, norm_zero]
          exact hg0 _
      rw [h3, norm_smul]
      have h5 := (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((ends_norm_le 𝒟 (J.ι z) (∑ p : Names 𝒯 (𝒩 z) n, (Em.readH p.fac p.cell (T.occ ((full 𝒩 n (evP T _ n τ u)) ⟨z, p⟩)) -
        T.evol τ (Em.readH p.fac p.cell (T.occ ((full 𝒩 n u) ⟨z, p⟩)))))).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => h4 p)))
      refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h5 2).trans (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      rw [Finset.card_univ]; exact card_names_le (hcard z) hL0 hn
    refine (Finset.sum_le_sum h2).trans (le_trans ?_ (hnum q))
    rw [← Finset.mul_sum, Finset.sum_sigma' s (fun _ => Finset.univ) fun z p => g ⟨z, p⟩ ^ 2]
    exact mul_le_mul_of_nonneg_left (err_sum _ (fun x => ‖u x‖) (fun x => tl Em (pReg x.2 r Set.univ) (u x)) (inv_nonneg.2 (sml_pos _ _).le) (sml_pos _ _).le hs2 (hu2 _) (hut _)) (Real.exp_pos _).le
  -- the rest
  have h2 : ‖synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ (y - u))) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n (y - u)))‖ ≤ 2 * Real.sqrt 2 * q * sml (c / 256000) L := by
    have h3 := (hsyn (full 𝒩 n (evP T _ n τ (y - u)))).trans (mul_le_mul_of_nonneg_left (full_norm 𝒩 n _) (Real.sqrt_nonneg 2))
    have h4 := (hsyn (full 𝒩 n (y - u))).trans (mul_le_mul_of_nonneg_left (full_norm 𝒩 n _) (Real.sqrt_nonneg 2))
    rw [evP_norm] at h3
    refine (norm_sub_le _ _).trans ?_
    rw [evolF_norm]
    calc _ ≤ Real.sqrt 2 * ‖y - u‖ + Real.sqrt 2 * ‖y - u‖ := add_le_add h3 h4
      _ = 2 * Real.sqrt 2 * ‖y - u‖ := by ring
      _ ≤ 2 * Real.sqrt 2 * (q * sml (c / 256000) L) := mul_le_mul_of_nonneg_left (hyu.trans (mul_le_mul_of_nonneg_left hs1 hq)) (by positivity)
      _ = _ := by ring
  have e1 : synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ y)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n y)) = (synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ u)) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n u))) +
      (synP Em 𝒟 hm hb hn (full 𝒩 n (evP T _ n τ (y - u))) - T.evolF J τ (synP Em 𝒟 hm hb hn (full 𝒩 n (y - u)))) := by simp only [map_sub]; abel
  rw [e1]
  calc _ ≤ q * sml (c / 256000) L + 2 * Real.sqrt 2 * q * sml (c / 256000) L := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

end fam

end StepsFlow
end IsingCompleteness
