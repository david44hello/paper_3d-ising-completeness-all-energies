-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneFam
public import IsingCompleteness.Calculus.StepsOneTot

/-!
# The parts of a state add up to the state, and motions of all parts

`id_parts`: the synthesis of the parts that use every factor gives the state back. `syn_tot`: the synthesis commutes with the integrals `∫ h(a) U(a) da` of translations of the factors. `syn_evol`, `ana_evol`: synthesis and analysis commute with small times.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter LimB Steps

section basics
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The analysis of a state, without the set in the plane. -/
theorem ana_st (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r q : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → 3 * stp L ≤ r → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) r Set.univ) v →
      IsState Em (c / 2) L (26 / 25 * P.Y) (Real.sqrt (2 * P.n₀.factorial) * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 (r - 3 * stp L) Set.univ) (anaP Em 𝒟 hm hb hn v) := by
  filter_upwards [ana_state Em 𝒟 hIn hω hm c hc, ev_gain P.Y (26 / 25) (Steps.Y_pos P) (by norm_num), eventually_ge_atTop 1] with L h hg hL 𝒯 I 𝒩 hb n hn r q v hfit hcard hr hv
  have h1 := h 𝒯 I 𝒩 hb n hn r (41 / 40 * P.Y) q Set.univ v hfit hcard hr le_rfl hv
  exact state_mono Em h1 (by linarith) le_rfl (hg _ le_rfl).2 le_rfl fun x p hp => ⟨hp.1, trivial⟩

end basics

section parts
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The synthesis of the parts that use every factor. -/
noncomputable def sumP {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (v : T.Fam I) : T.Fam I :=
  ∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v))

theorem ana_le {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) : ‖anaP Em 𝒟 hm hb hn v‖ ≤ Real.sqrt (2 * P.n₀.factorial) * ‖v‖ := by
  refine (anaP_norm Em 𝒟 hm hb hn v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  have : (n.factorial : ℝ) ≤ P.n₀.factorial := by exact_mod_cast Nat.factorial_le hn
  linarith

theorem sumP_sub {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (v u : T.Fam I) : sumP Em 𝒟 hm hb (v - u) = sumP Em 𝒟 hm hb v - sumP Em 𝒟 hm hb u := by
  unfold sumP
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [map_sub]

theorem sumP_norm {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (v : T.Fam I) : ‖sumP Em 𝒟 hm hb v‖ ≤ (P.n₀ + 1) * (Real.sqrt 2 * Real.sqrt (2 * P.n₀.factorial)) * ‖v‖ := by
  unfold sumP
  have h1 : ∀ n : Fin (P.n₀ + 1), ‖synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v))‖ ≤ Real.sqrt 2 * (Real.sqrt (2 * P.n₀.factorial) * ‖v‖) := fun n =>
    (synP_norm Em 𝒟 hm hb _ _).trans (mul_le_mul_of_nonneg_left ((full_norm 𝒩 n _).trans (ana_le Em 𝒟 hm hb _ v)) (Real.sqrt_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => h1 n).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **A state is the synthesis of its parts** that use every factor. -/
theorem id_parts (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩)
    (q : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 8) Set.univ) v →
      ‖sumP Em 𝒟 hm hb v - v‖ ≤ C * q * sml (c / 2) L := by
  classical
  have hY := Steps.Y_pos P
  have hm0 := P.m_pos
  have hn₀ : 41 / 40 * P.Y < (P.n₀ + 1) * T.m := by
    have h1 : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _
    rw [div_le_iff₀ hm0] at h1
    rw [← hm]; nlinarith
  obtain ⟨c₂, d₀, C₂, hc₂, hparts⟩ := parts_sum Em hIn hω (41 / 40 * P.Y) P.n₀ P.n₀ hn₀
  obtain ⟨L₁, hL₁, hfr⟩ := numbers_frame 𝒟.ε₁ d₀
  obtain ⟨L₂, hL₂, hfr2⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  set Cs : ℝ := (P.n₀ + 1) * (Real.sqrt 2 * Real.sqrt (2 * P.n₀.factorial)) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨Cs + (P.n₀ + 1) * Real.sqrt 2 + (4 * |C₂| + 4) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max L₁ L₂), part_miss Em hIn hω P.n₀ 𝒟.ε₁, ev_state 4 P.n₀ c hc, ev_dom (2 / c) (1 / 20) (1 / 27) (by norm_num) (by norm_num), ev_dom (c / c₂) (1 / 9) (1 / 20) (by norm_num) (by norm_num)]
    with L hLm hmiss hnum g₁ g₂ 𝒯 I 𝒩 hb q v hfit hcard hv
  obtain ⟨hL1, herr, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hlog := Real.log_nonneg hL1
  obtain ⟨hd, hcd, hsd⟩ := hfr L ((le_max_left _ _).trans hLm)
  have hLe := (hfr2 L ((le_max_right _ _).trans hLm)).1
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := state_low Em hv
  change ‖v - u‖ ≤ q * sml c L at hvu
  have hsp := sml_pos c L
  have hsp2 := sml_pos (c / 2) L
  have hs1 : sml c L ≤ 1 := sml_le_one hc.le hL0
  have hs2 : sml c L ≤ sml (c / 2) L := sml_mono (by linarith) hL0
  have he := err_pos L
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [hv.norm]
  have hu2 : ∀ s : Finset I.W, ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s => (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  let R : ∀ w : I.W, Set (I.ι w × Plane) := fun w => inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 8) Set.univ
  have hut : ∀ s : Finset I.W, ∑ w ∈ s, tl Em (R w) (u w) ^ 2 ≤ 4 * (q * sml c L) ^ 2 := fun s => by
    have h1 : ∀ w ∈ s, tl Em (R w) (u w) ^ 2 ≤ 2 * tl Em (R w) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (R w) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 : ∑ w ∈ s, tl Em (R w) (v w) ^ 2 ≤ (q * sml c L) ^ 2 := state_tail Em hv s
    have h5 := (fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  have hends : ∀ w, 𝒟.ends T (I.ι w) (u w) = u w := fun w => ends_id 𝒟 hm le_rfl (hu w).1 (hu w).2
  -- the names that miss a factor
  let a : ∀ n : Fin (P.n₀ + 1), Pl T (NIx 𝒯 𝒩 n) n := fun n => anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) u
  let Sg : T.Fam I := ∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (a n)
  have b₂ : ‖sumP Em 𝒟 hm hb u - Sg‖ ≤ (P.n₀ + 1) * Real.sqrt 2 * (q * sml (c / 2) L) := by
    have h1 : ∀ n : Fin (P.n₀ + 1), ‖full 𝒩 n (a n) - a n‖ ≤ q * sml (c / 2) L := fun n => by
      refine fam_norm_le (by positivity) fun s => ?_
      have h2 : ∀ x ∈ s, ‖(full 𝒩 n (a n) - a n) x‖ ^ 2 ≤ (fun w => (err L * ‖u w‖) ^ 2) x.1 := fun x _ => by
        rw [lp.coeFn_sub, Pi.sub_apply, full_apply]
        by_cases hs : Function.Surjective x.2.fac
        · rw [ite_eq_left hs, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [ite_eq_right hs, zero_sub, norm_neg]
          have h3 : (a n) x = Em.part x.2.fac x.2.cell (u x.1) := (anaP_apply Em 𝒟 hm hb _ u x).trans (by rw [hends])
          rw [h3]
          exact pow_le_pow_left₀ (norm_nonneg _) (hmiss 𝒯 (I.ι x.1) (𝒩 x.1) n x.2 (u x.1) hfit (hcard x.1) (Nat.lt_succ_iff.1 n.2) hs (hu x.1).1) 2
      refine (Finset.sum_le_sum h2).trans ((names_const hL0 hcard (Nat.lt_succ_iff.1 n.2) (fun w => (err L * ‖u w‖) ^ 2) (4 * q ^ 2 * sml c L ^ 2) (fun w => sq_nonneg _) (fun s' => ?_) s).trans ?_)
      · simp only [mul_pow]
        rw [← Finset.mul_sum]
        have h3 : err L ^ 2 ≤ sml c L ^ 2 := pow_le_pow_left₀ he.le herr 2
        calc _ ≤ sml c L ^ 2 * (4 * q ^ 2) := mul_le_mul h3 (hu2 s') (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
          _ = _ := by ring
      · have h3 : 4 * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * sml c L ^ 2 ≤ sml (c / 2) L ^ 2 := hexp
        calc _ = q ^ 2 * (4 * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * sml c L ^ 2) := by ring
          _ ≤ q ^ 2 * sml (c / 2) L ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
          _ = _ := by ring
    have h2 : sumP Em 𝒟 hm hb u - Sg = ∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (full 𝒩 n (a n) - a n) := by
      unfold sumP
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => (map_sub _ _ _).symm
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => (synP_norm Em 𝒟 hm hb _ _).trans (mul_le_mul_of_nonneg_left (h1 n) (Real.sqrt_nonneg _))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- the sum of all parts
  have b₃ : ‖Sg - u‖ ≤ (4 * |C₂| + 4) * (q * sml (c / 2) L) := by
    set X := Real.exp ((L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ)) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have hXs : X * sml c L ≤ sml (c / 2) L := by
      have e : (L ^ (1 / 3 : ℝ)) ^ (1 / 9 : ℝ) = L ^ (1 / 27 : ℝ) := by rw [← Real.rpow_mul hL0]; norm_num
      rw [hX, e]; unfold sml; rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left g₁.2 (show 0 ≤ c / 2 by positivity)
      have e2 : c / 2 * (2 / c * (1 + Real.log L + L ^ (1 / 27 : ℝ))) = 1 + Real.log L + L ^ (1 / 27 : ℝ) := by field_simp
      rw [e2] at h1
      linarith
    have hYs : Real.exp (-(c₂ * (L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ))) ≤ sml c L := by
      have e : (L ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) = L ^ (1 / 9 : ℝ) := by rw [← Real.rpow_mul hL0]; norm_num
      rw [e]; unfold sml
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 := mul_le_mul_of_nonneg_left g₂.2 hc₂.le
      have e2 : c₂ * (c / c₂ * (1 + Real.log L + L ^ (1 / 20 : ℝ))) = c * (1 + Real.log L + L ^ (1 / 20 : ℝ)) := by field_simp
      rw [e2] at h1
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    have key : ∀ z, ‖(Sg - u) z‖ ≤ |C₂| * X * tl Em (R z) (u z) + sml c L * ‖u z‖ := fun z => by
      have ht := tl_nonneg Em (R z) (u z)
      have hu0 := norm_nonneg (u z)
      by_cases hcz : Fintype.card (I.ι z) ≤ P.n₀
      · have e1 : (Sg - u) z = 𝒟.ends T (I.ι z) ((∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (𝒩 z) n, Em.readH p.fac p.cell (Em.part p.fac p.cell (u z))) - u z) := by
          have e2 : Sg z = ∑ n : Fin (P.n₀ + 1), (synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (a n)) z := by
            change (∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (a n)) z = _
            rw [lp.coeFn_sum, Finset.sum_apply]
          rw [lp.coeFn_sub, Pi.sub_apply, e2, map_sub, hends, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [synP_apply, map_smul]
          congr 2
          refine Finset.sum_congr rfl fun p _ => ?_
          have h3 : (a n) ⟨z, p⟩ = Em.part p.fac p.cell (u z) := (anaP_apply Em 𝒟 hm hb _ u ⟨z, p⟩).trans (by rw [hends])
          rw [h3, part_occupied]
        rw [e1]
        refine (ends_norm_le 𝒟 _ _).trans ?_
        rw [norm_sub_rev]
        have h4 := hparts 𝒯 (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) (tl Em (R z) (u z)) (I.ι z) (𝒩 z) (u z) hd (hsd L hL0 hLe) hfit ((hcard z).trans hcd) hcz (hu z).1 (hu z).2
          (norm_sub_KE_mono S (fun x hx => hx.1) _)
        refine h4.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hX0.le) ht) (mul_le_mul_of_nonneg_right hYs hu0))
      · have hz : u z = 0 := eq_zero_of_energies (hu z).1 (hu z).2 (lt_of_le_of_lt (by linarith) (n₀_large (I.ι z) hm (not_le.1 hcz)))
        have h3 : (Sg - u) z = 0 := by
          rw [lp.coeFn_sub, Pi.sub_apply, hz, sub_zero]
          change (∑ n : Fin (P.n₀ + 1), synP Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (a n)) z = 0
          rw [lp.coeFn_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun n _ => ?_
          rw [synP_apply, ends_zero 𝒟 _ hm (not_le.1 hcz), _root_.zero_apply, smul_zero]
        rw [h3, norm_zero]; positivity
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ z ∈ s, ‖(Sg - u) z‖ ^ 2 ≤ 2 * (|C₂| ^ 2 * X ^ 2 * tl Em (R z) (u z) ^ 2) + 2 * (sml c L ^ 2 * ‖u z‖ ^ 2) := fun z _ => ((pow_le_pow_left₀ (norm_nonneg _) (key z) 2).trans (sq_split _ _)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have k1 := mul_le_mul_of_nonneg_left (hut s) (show 0 ≤ |C₂| ^ 2 * X ^ 2 by positivity)
    have k2 := mul_le_mul_of_nonneg_left (hu2 s) (sq_nonneg (sml c L))
    have k3 : |C₂| ^ 2 * X ^ 2 * (4 * (q * sml c L) ^ 2) ≤ 4 * |C₂| ^ 2 * (q ^ 2 * sml (c / 2) L ^ 2) := by
      calc _ = 4 * |C₂| ^ 2 * (q ^ 2 * (X * sml c L) ^ 2) := by ring
        _ ≤ _ := by gcongr
    have k4 : sml c L ^ 2 * (4 * q ^ 2) ≤ 4 * (q ^ 2 * sml (c / 2) L ^ 2) := by
      calc _ = 4 * (q ^ 2 * sml c L ^ 2) := by ring
        _ ≤ _ := by gcongr
    have k5 : 0 ≤ q ^ 2 * sml (c / 2) L ^ 2 := by positivity
    have k6 := abs_nonneg C₂
    calc _ ≤ 2 * (4 * |C₂| ^ 2 * (q ^ 2 * sml (c / 2) L ^ 2)) + 2 * (4 * (q ^ 2 * sml (c / 2) L ^ 2)) := by linarith
      _ = (8 * |C₂| ^ 2 + 8) * (q ^ 2 * sml (c / 2) L ^ 2) := by ring
      _ ≤ (4 * |C₂| + 4) ^ 2 * (q ^ 2 * sml (c / 2) L ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) k5
      _ = _ := by ring
  have e1 : sumP Em 𝒟 hm hb v - v = sumP Em 𝒟 hm hb (v - u) + (sumP Em 𝒟 hm hb u - Sg) + (Sg - u) + (u - v) := by rw [sumP_sub]; abel
  rw [e1]
  have b₁ : ‖sumP Em 𝒟 hm hb (v - u)‖ ≤ Cs * (q * sml (c / 2) L) := (sumP_norm Em 𝒟 hm hb _).trans (mul_le_mul_of_nonneg_left (hvu.trans (mul_le_mul_of_nonneg_left hs2 hq)) hCs0)
  have b₄ : ‖u - v‖ ≤ q * sml (c / 2) L := by rw [norm_sub_rev]; exact hvu.trans (mul_le_mul_of_nonneg_left hs2 hq)
  calc _ ≤ Cs * (q * sml (c / 2) L) + (P.n₀ + 1) * Real.sqrt 2 * (q * sml (c / 2) L) + (4 * |C₂| + 4) * (q * sml (c / 2) L) + q * sml (c / 2) L := (norm_add_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add b₁ b₂) b₃)) b₄)
    _ = _ := by ring

end parts

/-! ### Synthesis and motions -/

section motions
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The component of the synthesis as a sum of bounded operators. -/
theorem synL_sum {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (n : ℕ) (z : J.W) (x : Names 𝒯 (𝒩 z) n → T.HH (Fin n)) :
    synL Em 𝒟 (𝒩 := 𝒩) n z x = ∑ p : Names 𝒯 (𝒩 z) n, (((n.factorial : ℂ)⁻¹) • (𝒟.ends T (J.ι z)).comp ((Em.readH p.fac p.cell).comp T.occ)) (x p) := by
  change ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (𝒩 z) n, Em.readH q.fac q.cell (T.occ (x q))) = _
  rw [map_sum, Finset.smul_sum]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Synthesis and integrals of translations** of the factors. -/
theorem syn_tot (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) (N k : ℕ) (h : 𝓢(Fin k → Vec3, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z))
    (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀) (r Y' q : ℝ) (e : ∀ z, J.ι z → Fin k) (D : T.Fam J →L[ℂ] T.Fam J) (y x : Pl T (NIx 𝒯 𝒩 n) n), (∀ u z, D u z = totI T h (e z) (u z)) → 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) →
      (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → L ^ (1 / 4 : ℝ) ≤ r → Y' ≤ 21 / 20 * P.Y → IsState Em c L Y' q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 r Set.univ) y → (∀ p, x p = totI T h (e p.1 ∘ p.2.fac) (y p)) →
        ‖D (synP Em 𝒟 hm hb hn (full 𝒩 n y)) - synP Em 𝒟 hm hb hn (full 𝒩 n x)‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  classical
  set I₁ := ∫ a, ‖h a‖ with hI₁
  set I₂ := ∫ a, ‖a‖ ^ (40 * N) * ‖h a‖ with hI₂
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ => by positivity
  refine ⟨2 * I₁ + 4 * I₂, by positivity, ?_⟩
  filter_upwards [syn_motion Em 𝒟 hIn hω hm c hc, ev_negl (c / 256000) (by positivity) N] with L hmot hneg 𝒯 J 𝒩 hb n hn r Y' q e D y x hD hfit hcard hr hY' hy hx
  obtain ⟨hL1, hneg⟩ := hneg
  have hL0 : 0 < L := by linarith
  obtain ⟨G, hG, hGb⟩ := hmot 𝒯 J 𝒩 hb n hn r Y' q y hfit hcard hr hY' hy
  have hq := state_nonneg Em hy
  have hyq : ‖y‖ ≤ q := hy.norm
  have hLN : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  set ρ := L ^ (1 / 40 : ℝ) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hL1 (by norm_num)
  have hρN : (ρ ^ (40 * N))⁻¹ = L ^ (-(N : ℝ)) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
    congr 1; push_cast; ring
  have hsN : sml (c / 256000) L ≤ L ^ (-(N : ℝ)) := le_trans (le_mul_of_one_le_left (sml_pos _ _).le (Real.one_le_rpow hL1 (by norm_num))) hneg
  have hG0 : ∀ z, 0 ≤ G z := fun z => (norm_nonneg _).trans (hGb z (fun _ => 0) fun i => by rw [norm_zero]; positivity)
  let A : T.Fam J := synP Em 𝒟 hm hb hn (full 𝒩 n y)
  let s₂ : J.W → ℝ := fun z => ∑ p : Names 𝒯 (𝒩 z) n, ‖y ⟨z, p⟩‖ ^ 2
  have hs₂ : ∀ z, 0 ≤ s₂ z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAn : ∀ z, ‖A z‖ ≤ Real.sqrt (2 * s₂ z) := fun z => by
    refine Real.le_sqrt_of_sq_le ((synL_bound Em 𝒟 hm hb hn z fun p => (full 𝒩 n y) ⟨z, p⟩).trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by norm_num)
    rw [full_apply]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hMn : ∀ z (b : J.ι z → Vec3), ‖synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z b)‖ ≤ Real.sqrt (2 * s₂ z) := fun z b => by
    refine Real.le_sqrt_of_sq_le ((synL_bound Em 𝒟 hm hb hn z (mvN y z b)).trans ?_)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (mvN_norm y z b p) 2) (by norm_num)
  -- one component
  have key : ∀ z, ‖(D A - synP Em 𝒟 hm hb hn (full 𝒩 n x)) z‖ ≤ I₁ * G z + L ^ (-(N : ℝ)) * I₂ * (2 * Real.sqrt (2 * s₂ z)) := fun z => by
    let Φ : Names 𝒯 (𝒩 z) n → T.HH (Fin n) →L[ℂ] T.HH (J.ι z) := fun p => ((n.factorial : ℂ)⁻¹) • (𝒟.ends T (J.ι z)).comp ((Em.readH p.fac p.cell).comp T.occ)
    have hi1 := totI_int T h (e z) (A z)
    have hmvi : ∀ p : Names 𝒯 (𝒩 z) n, Integrable fun a => h a • mvN y z (a ∘ e z) p := fun p => by
      unfold mvN
      by_cases hs : Function.Surjective p.fac
      · simp only [ite_eq_left hs]; exact totI_int T h (e z ∘ p.fac) (y ⟨z, p⟩)
      · simp only [ite_eq_right hs, smul_zero]; exact integrable_zero _ _ _
    have hi2 : Integrable fun a => h a • synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z (a ∘ e z)) := by
      have h2 := integrable_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) => (Φ p).integrable_comp (hmvi p)
      refine h2.congr (Eventually.of_forall fun a => ?_)
      simp only [synL_sum, Finset.smul_sum, map_smul]
      rfl
    have e2 : (synP Em 𝒟 hm hb hn (full 𝒩 n x)) z = ∫ a, h a • synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z (a ∘ e z)) := by
      rw [synP_eq, synL_sum]
      have h2 : ∀ p : Names 𝒯 (𝒩 z) n, (full 𝒩 n x) ⟨z, p⟩ = ∫ a, h a • mvN y z (a ∘ e z) p := fun p => by
        rw [full_apply]
        unfold mvN
        by_cases hs : Function.Surjective p.fac
        · simp only [ite_eq_left hs]; exact hx ⟨z, p⟩
        · simp only [ite_eq_right hs, smul_zero, integral_zero]
      calc _ = ∑ p : Names 𝒯 (𝒩 z) n, ∫ a, (Φ p) (h a • mvN y z (a ∘ e z) p) := Finset.sum_congr rfl fun p _ => by rw [h2, ContinuousLinearMap.integral_comp_comm _ (hmvi p)]
        _ = ∫ a, ∑ p : Names 𝒯 (𝒩 z) n, (Φ p) (h a • mvN y z (a ∘ e z) p) := (integral_finsetSum _ fun p _ => (Φ p).integrable_comp (hmvi p)).symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun a => by simp only [synL_sum, Finset.smul_sum, map_smul]; rfl)
    have e1 : (D A - synP Em 𝒟 hm hb hn (full 𝒩 n x)) z = ∫ a, (h a • mvH T (a ∘ e z) (A z) - h a • synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z (a ∘ e z))) := by
      rw [integral_sub hi1 hi2, ← e2, lp.coeFn_sub, Pi.sub_apply, hD]; rfl
    rw [e1]
    set H := 2 * Real.sqrt (2 * s₂ z) with hH
    have hH0 : 0 ≤ H := by positivity
    have hpt : ∀ a : Fin k → Vec3, ‖h a • mvH T (a ∘ e z) (A z) - h a • synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z (a ∘ e z))‖ ≤ ‖h a‖ * G z + L ^ (-(N : ℝ)) * H * (‖a‖ ^ (40 * N) * ‖h a‖) := fun a => by
      rw [← smul_sub, norm_smul]
      have hha := norm_nonneg (h a)
      by_cases ha : ‖a‖ ≤ ρ
      · refine (mul_le_mul_of_nonneg_left (hGb z (a ∘ e z) fun i => (norm_le_pi_norm a (e z i)).trans ha) hha).trans (le_add_of_nonneg_right (by positivity))
      · push Not at ha
        have h2 : ‖mvH T (a ∘ e z) (A z) - synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z (a ∘ e z))‖ ≤ H := by
          refine (norm_sub_le _ _).trans ?_
          rw [mvH_norm, hH, two_mul]; exact add_le_add (hAn z) (hMn z _)
        have h3 : 1 ≤ L ^ (-(N : ℝ)) * ‖a‖ ^ (40 * N) := by
          rw [← hρN, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_left₀ (by positivity) ha.le _
        calc ‖h a‖ * _ ≤ ‖h a‖ * H := mul_le_mul_of_nonneg_left h2 hha
          _ ≤ (L ^ (-(N : ℝ)) * ‖a‖ ^ (40 * N)) * (‖h a‖ * H) := le_mul_of_one_le_left (by positivity) h3
          _ = L ^ (-(N : ℝ)) * H * (‖a‖ ^ (40 * N) * ‖h a‖) := by ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hha (hG0 z))
    have hj1 : Integrable fun a => ‖h a‖ * G z := h.integrable.norm.mul_const _
    have hj2 : Integrable fun a => L ^ (-(N : ℝ)) * H * (‖a‖ ^ (40 * N) * ‖h a‖) := (h.integrable_pow_mul volume (40 * N)).const_mul _
    refine (norm_integral_le_of_norm_le (hj1.add hj2) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_add' hj1 hj2, integral_mul_const, integral_const_mul]
    ring
  have hss : ∀ s : Finset J.W, ∑ z ∈ s, s₂ z ≤ q ^ 2 := fun s => by
    have h1 : ∑ z ∈ s, s₂ z = ∑ x ∈ s.sigma fun _ => Finset.univ, ‖y x‖ ^ 2 := Finset.sum_sigma' s (fun _ => Finset.univ) fun z p => ‖y ⟨z, p⟩‖ ^ 2
    rw [h1]
    exact (fam_sum_sq_le y _).trans (pow_le_pow_left₀ (norm_nonneg _) hyq 2)
  refine fam_norm_le (by positivity) fun s => ?_
  have h1 : ∀ z ∈ s, ‖(D A - synP Em 𝒟 hm hb hn (full 𝒩 n x)) z‖ ^ 2 ≤ 2 * (I₁ ^ 2 * G z ^ 2) + 2 * ((L ^ (-(N : ℝ)) * I₂) ^ 2 * (8 * s₂ z)) := fun z _ => by
    refine ((pow_le_pow_left₀ (norm_nonneg _) (key z) 2).trans (sq_split _ _)).trans (le_of_eq ?_)
    have h2 := Real.sq_sqrt (show 0 ≤ 2 * s₂ z by have := hs₂ z; positivity)
    rw [mul_pow, mul_pow (L ^ (-(N : ℝ)) * I₂), mul_pow 2, h2]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have k1 := mul_le_mul_of_nonneg_left (hG s) (sq_nonneg I₁)
  have k2 := mul_le_mul_of_nonneg_left (hss s) (show 0 ≤ (L ^ (-(N : ℝ)) * I₂) ^ 2 * 8 by positivity)
  have k3 : I₁ ^ 2 * (q * sml (c / 256000) L) ^ 2 ≤ I₁ ^ 2 * (q * L ^ (-(N : ℝ))) ^ 2 := by have := sml_pos (c / 256000) L; gcongr
  have k4 : 0 ≤ I₁ * I₂ * (q * L ^ (-(N : ℝ))) ^ 2 := by positivity
  have k5 : 0 ≤ I₁ ^ 2 * (q * L ^ (-(N : ℝ))) ^ 2 := by positivity
  calc _ ≤ 2 * (I₁ ^ 2 * (q * L ^ (-(N : ℝ))) ^ 2) + 2 * ((L ^ (-(N : ℝ)) * I₂) ^ 2 * 8 * q ^ 2) := by linarith
    _ = (2 * I₁ ^ 2 + 16 * I₂ ^ 2) * (q * L ^ (-(N : ℝ))) ^ 2 := by ring
    _ ≤ (2 * I₁ + 4 * I₂) ^ 2 * (q * L ^ (-(N : ℝ))) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hI₁0 hI₂0, sq_nonneg I₁]) (sq_nonneg _)
    _ = _ := by ring

end motions

end StepsOne
end IsingCompleteness
