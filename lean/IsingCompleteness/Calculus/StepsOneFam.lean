-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneMot
public import IsingCompleteness.Calculus.StepsOneImage

/-!
# Synthesis, analysis and motions

`syn_motion`: the synthesis of a state of the blocks commutes with translations by vectors `b i` for every factor, up to `q e^{-c' L^{1/20}}`, with one error for all translations of length at most `L^{1/40}`. `part_miss`: the parts of an occupied vector for names that miss a factor are small.
 `ana_evol`: the analysis commutes with small times.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

/-! ### Sums over names -/

section sums
variable {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ}

/-- Sums over the names of one component, squared and summed over the components. -/
theorem names_sq {L : ℝ} {N₀ : ℕ} (hL : 0 ≤ L) (hcard : ∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) (hn : n ≤ N₀) (g : NIx 𝒯 𝒩 n → ℝ) (G : ℝ) (hG : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, g x ^ 2 ≤ G)
    (s : Finset J.W) : ∑ z ∈ s, (∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩) ^ 2 ≤ Real.exp (N₀ * L ^ (1 / 40 : ℝ)) * G := by
  classical
  have h1 : ∀ z ∈ s, (∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩) ^ 2 ≤ Real.exp (N₀ * L ^ (1 / 40 : ℝ)) * ∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩ ^ 2 := fun z _ => by
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [Finset.card_univ]; exact card_names_le (hcard z) hL hn
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sigma' s (fun _ => Finset.univ) fun z p => g ⟨z, p⟩ ^ 2]
  exact mul_le_mul_of_nonneg_left (hG _) (Real.exp_pos _).le

/-- Sums over names of terms that depend on the component only. -/
theorem names_const {L : ℝ} {N₀ : ℕ} (hL : 0 ≤ L) (hcard : ∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) (hn : n ≤ N₀) (g : J.W → ℝ) (G : ℝ) (hg : ∀ w, 0 ≤ g w) (hG : ∀ s' : Finset J.W, ∑ w ∈ s', g w ≤ G)
    (s : Finset (NIx 𝒯 𝒩 n)) : ∑ x ∈ s, g x.1 ≤ Real.exp (N₀ * L ^ (1 / 40 : ℝ)) * G := by
  obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => hg _
  refine hs'.trans ?_
  calc ∑ w ∈ s', ∑ _p : Names 𝒯 (𝒩 w) n, g w ≤ ∑ w ∈ s', Real.exp (N₀ * L ^ (1 / 40 : ℝ)) * g w := Finset.sum_le_sum fun w _ => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_names_le (hcard w) hL hn) (hg w)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG s') (Real.exp_pos _).le

end sums

theorem sml_inv_mul (c L : ℝ) : (sml (c / 2) L)⁻¹ * sml c L = sml (c / 2) L := by
  unfold sml
  rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring

theorem sq_three (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

section syn
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The first and the last step commute with translations. -/
theorem ends_mv {ι : Type} [Fintype ι] (b : ι → Vec3) (x : T.HH ι) : 𝒟.ends T ι (mvH T b x) = mvH T b (𝒟.ends T ι x) := by
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mvH_occ]
  split_ifs
  · rfl
  · exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A (T.occ x)) ((commute_mvH b).cfc_real (ofEnergy 𝒟.φ)).eq

open Classical in
/-- The translated parts of one component, for the names that use every factor. -/
noncomputable def mvN {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (y : Pl T (NIx 𝒯 𝒩 n) n) (z : J.W) (b : J.ι z → Vec3) (q : Names 𝒯 (𝒩 z) n) : T.HH (Fin n) :=
  if Function.Surjective q.fac then mvH T (b ∘ q.fac) (y ⟨z, q⟩) else 0

theorem mvN_norm {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (y : Pl T (NIx 𝒯 𝒩 n) n) (z : J.W) (b : J.ι z → Vec3) (q : Names 𝒯 (𝒩 z) n) : ‖mvN y z b q‖ ≤ ‖y ⟨z, q⟩‖ := by
  unfold mvN
  split_ifs
  · rw [mvH_norm]
  · rw [norm_zero]; exact norm_nonneg _

theorem synP_eq {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (hb : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : Pl T (NIx 𝒯 𝒩 n) n) (z : J.W) :
    (synP Em 𝒟 hm hb hn y) z = synL Em 𝒟 (𝒩 := 𝒩) n z fun q => y ⟨z, q⟩ := rfl

set_option maxHeartbeats 800000 in
/-- **The synthesis of a state commutes with translations of the factors.** -/
theorem syn_motion (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r Y' q : ℝ) (y : Pl T (NIx 𝒯 𝒩 n) n), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → L ^ (1 / 4 : ℝ) ≤ r → Y' ≤ 21 / 20 * P.Y →
      IsState Em c L Y' q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 r Set.univ) y → ∃ G : J.W → ℝ, (∀ s : Finset J.W, ∑ z ∈ s, G z ^ 2 ≤ (q * sml (c / 256000) L) ^ 2) ∧
        ∀ (z : J.W) (b : J.ι z → Vec3), (∀ i, ‖b i‖ ≤ L ^ (1 / 40 : ℝ)) → ‖mvH T b ((synP Em 𝒟 hm hb hn (full 𝒩 n y)) z) - synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z b)‖ ≤ G z := by
  classical
  have hY := Steps.Y_pos P
  filter_upwards [read_motion_gen Em hIn hω P.n₀ 𝒟.ε₁ (21 / 20 * P.Y) (c / 2) (by positivity) (half_pos hc), ev_state 252 P.n₀ (c / 128000) (by positivity)] with L hread hnum
  intro 𝒯 J 𝒩 hb n hn r Y' q y hfit hcard hr hY' hy
  obtain ⟨hL1, -, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq := state_nonneg Em hy
  obtain ⟨u, hu, hyu, -, hyt⟩ := pts_low (W := NIx 𝒯 𝒩 n) (n := n) Em hy
  have hyo : ∀ x, T.occ (y x) = y x := fun x => hy.occupied x
  change ‖y - u‖ ≤ q * sml c L at hyu
  let R : NIx 𝒯 𝒩 n → Set (Fin n × Plane) := fun x => pReg x.2 r Set.univ
  have hyt' : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, tl Em (R x) (y x) ^ 2 ≤ (q * sml c L) ^ 2 := hyt
  have hsp := sml_pos c L
  have hsp2 := sml_pos (c / 2) L
  have hs1 : sml c L ≤ 1 := sml_le_one hc.le hL0
  -- the error of one name
  set c₁ := c / 128000 with hc₁
  have hs1p := sml_pos c₁ L
  set g : NIx 𝒯 𝒩 n → ℝ := fun x => sml c₁ L * ‖u x‖ + 4 * (sml (c / 2) L)⁻¹ * tl Em (R x) (u x) + 4 * ‖(y - u) x‖ with hg
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le y (y - u)
    rw [sub_sub_cancel] at h1
    have h2 : ‖y‖ ≤ q := hy.norm
    nlinarith
  have hu2 : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, ‖u x‖ ^ 2 ≤ 4 * q ^ 2 := fun s => (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hd2 : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, ‖(y - u) x‖ ^ 2 ≤ (q * sml c L) ^ 2 := fun s => (fam_sum_sq_le (y - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hyu 2)
  have hut : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, tl Em (R x) (u x) ^ 2 ≤ 4 * (q * sml c L) ^ 2 := fun s => by
    have h1 : ∀ x ∈ s, tl Em (R x) (u x) ^ 2 ≤ 2 * tl Em (R x) (y x) ^ 2 + 2 * ‖(y - u) x‖ ^ 2 := fun x _ => by
      have h2 := tl_le Em (R x) (u x) (y x)
      rw [norm_sub_rev, show ‖y x - u x‖ = ‖(y - u) x‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [hyt' s, hd2 s]
  have hgs : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, g x ^ 2 ≤ 252 * (q ^ 2 * sml c₁ L ^ 2) := fun s => by
    have h1 : ∀ x ∈ s, g x ^ 2 ≤ 3 * (sml c₁ L ^ 2 * ‖u x‖ ^ 2) + 3 * (16 * ((sml (c / 2) L)⁻¹) ^ 2 * tl Em (R x) (u x) ^ 2) + 3 * (16 * ‖(y - u) x‖ ^ 2) := fun x _ => (sq_three _ _ _).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have k1 := mul_le_mul_of_nonneg_left (hu2 s) (sq_nonneg (sml c₁ L))
    have k2 := mul_le_mul_of_nonneg_left (hut s) (show 0 ≤ 16 * ((sml (c / 2) L)⁻¹) ^ 2 by positivity)
    have k3 := hd2 s
    have k4 : 16 * ((sml (c / 2) L)⁻¹) ^ 2 * (4 * (q * sml c L) ^ 2) = 64 * (q ^ 2 * sml (c / 2) L ^ 2) := by
      have h2 := sml_inv_mul c L
      calc _ = 64 * (q ^ 2 * ((sml (c / 2) L)⁻¹ * sml c L) ^ 2) := by ring
        _ = _ := by rw [h2]
    rw [k4] at k2
    have k5 : sml (c / 2) L ^ 2 ≤ sml c₁ L ^ 2 := pow_le_pow_left₀ hsp2.le (sml_mono (by rw [hc₁]; linarith) hL0) 2
    have k6 : sml c L ^ 2 ≤ sml c₁ L ^ 2 := pow_le_pow_left₀ hsp.le (sml_mono (by rw [hc₁]; linarith) hL0) 2
    have k7 := mul_le_mul_of_nonneg_left k5 (sq_nonneg q)
    have k8 := mul_le_mul_of_nonneg_left k6 (sq_nonneg q)
    have k9 : (q * sml c L) ^ 2 = q ^ 2 * sml c L ^ 2 := by ring
    rw [k9] at k3
    calc _ ≤ 3 * (sml c₁ L ^ 2 * (4 * q ^ 2)) + 3 * (64 * (q ^ 2 * sml (c / 2) L ^ 2)) + 3 * (16 * (q ^ 2 * sml c L ^ 2)) := by linarith
      _ ≤ _ := by linarith
  refine ⟨fun z => ∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩, fun s => ?_, fun z b hbz => ?_⟩
  · refine (names_sq hL0 hcard hn g _ hgs s).trans ?_
    have h1 : 252 * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * sml c₁ L ^ 2 ≤ sml (c₁ / 2) L ^ 2 := hexp
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
    rw [show c / 256000 = c₁ / 2 by rw [hc₁]; ring]
    calc _ = q ^ 2 * (252 * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * sml c₁ L ^ 2) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  · set a₀ : ℂ := (n.factorial : ℂ)⁻¹ with ha₀
    have ha₀1 : ‖a₀‖ ≤ 1 := by
      rw [ha₀, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
    have e1 : (synP Em 𝒟 hm hb hn (full 𝒩 n y)) z = a₀ • 𝒟.ends T (J.ι z) (∑ p : Names 𝒯 (𝒩 z) n, if Function.Surjective p.fac then Em.readH p.fac p.cell (y ⟨z, p⟩) else 0) := by
      rw [synP_apply]
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [full_apply]
      by_cases hs : Function.Surjective p.fac
      · rw [ite_eq_left hs, ite_eq_left hs, hyo]
      · rw [ite_eq_right hs, ite_eq_right hs]; simp
    have e2 : synL Em 𝒟 (𝒩 := 𝒩) n z (mvN y z b) = a₀ • 𝒟.ends T (J.ι z) (∑ p : Names 𝒯 (𝒩 z) n, if Function.Surjective p.fac then Em.readH p.fac p.cell (mvH T (b ∘ p.fac) (y ⟨z, p⟩)) else 0) := by
      change a₀ • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (𝒩 z) n, Em.readH q.fac q.cell (T.occ (mvN y z b q))) = _
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold mvN
      by_cases hs : Function.Surjective p.fac
      · rw [ite_eq_left hs, ite_eq_left hs, mvH_occ, hyo]
      · rw [ite_eq_right hs, ite_eq_right hs]; simp
    rw [e1, e2, map_smul, ← ends_mv, ← smul_sub, ← map_sub, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((ends_norm_le 𝒟 _ _).trans ?_)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hg0 : 0 ≤ g ⟨z, p⟩ := by have := tl_nonneg Em (R ⟨z, p⟩) (u ⟨z, p⟩); positivity
    by_cases hs : Function.Surjective p.fac
    · rw [ite_eq_left hs, ite_eq_left hs]
      have h1 := (hread 𝒯 (J.ι z) (𝒩 z) n p hfit (hcard z) hn hs).2 b r (y ⟨z, p⟩) (u ⟨z, p⟩) hr (hu ⟨z, p⟩).1 (energiesIn_mono (Set.Iic_subset_Iic.2 hY') (hu ⟨z, p⟩).2) hbz
      rw [show c / 2 / 64000 = c₁ by rw [hc₁]; ring] at h1
      exact h1
    · rw [ite_eq_right hs, ite_eq_right hs, map_zero, sub_zero, norm_zero]; exact hg0

end syn

/-! ### Names that miss a factor -/

section miss
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Long times in one factor annihilate occupied vectors. -/
theorem heat_one_factor {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (k : ℕ) {v : T.HH ι} (hv : T.Occupied v) : ‖T.heatH (fun i => if i = j then (k : ℝ) else 0) v‖ ≤ Real.exp (-T.m) ^ k * ‖v‖ := by
  have h1 : T.heatH (fun i => if i = j then (k : ℝ) else 0) v = HT.map (fun i => (T.heat (if i = j then (k : ℝ) else 0)).comp (offVac T)) v := by
    conv_lhs => rw [← show T.occ v = v from hv]
    rw [ScalingLimit.heatH, occ_eq]
    exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A v) (HT.map_comp _ _)
  rw [h1]
  refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) v
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h2 : ‖(T.heat (if j = j then (k : ℝ) else 0)).comp (offVac T)‖ ≤ Real.exp (-T.m) ^ k := by
    rw [ite_eq_left rfl]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
    exact (heat_nat_gap k (inner_vac_offVac T ψ)).trans (mul_le_mul_of_nonneg_left (offVac_norm_le T ψ) (by positivity))
  have h3 : ∏ i ∈ Finset.univ.erase j, ‖(T.heat (if i = j then (k : ℝ) else 0)).comp (offVac T)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
    rw [one_mul]
    exact (norm_heat_le T (by split_ifs <;> positivity) _).trans (offVac_norm_le T ψ)
  calc _ ≤ Real.exp (-T.m) ^ k * 1 := mul_le_mul h2 h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- **The parts for names that miss a factor are small.** -/
theorem part_miss (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε₀ : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (v : T.HH ι),
    𝒯.Fits (ε₀ * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → ¬ Function.Surjective p.fac → T.Occupied v → ‖Em.part p.fac p.cell v‖ ≤ err L * ‖v‖ := by
  classical
  have hm := T.m_pos
  filter_upwards [exists_cut Em hIn hω N₀ ε₀ T.m] with L ⟨hL, hlog, hcut⟩ 𝒯 ι _ 𝒩 n p v hfit hcard hn hsurj hv
  obtain ⟨F, Λ, b₀, -, -, -, -, hN⟩ := hcut T.m le_rfl le_rfl
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have he := err_pos L
  set d := L ^ (1 / 3 : ℝ) with hd
  set B := ownCells p.cell with hB
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < d := by positivity
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  obtain ⟨j, hj⟩ := not_forall.1 hsurj
  have hj' : ∀ i, p.fac i ≠ j := fun i hi => hj ⟨i, hi⟩
  set a := ContinuousLinearMap.adjoint (Em.readH p.fac p.cell) v with ha
  have h0 : ‖Em.part p.fac p.cell v‖ ≤ ‖a‖ := occ_norm_le T _ _
  set f := Em.emb _ a with hf
  have hfn : ‖f‖ = ‖a‖ := (Em.emb _).norm_map a
  set K := S.Kread ω p.fac B f with hK
  have hKn : ‖K‖ ≤ 2 * ‖a‖ := by rw [← hfn]; exact N.read.norm f
  -- `‖a‖²` as a scalar product
  have h1 : ((‖a‖ ^ 2 : ℝ) : ℂ) = ⟪Em.emb _ v, K⟫_ℂ := by
    have h2 : ⟪a, a⟫_ℂ = ⟪v, Em.readH p.fac p.cell a⟫_ℂ := by
      conv_lhs => rw [ha]
      rw [ContinuousLinearMap.adjoint_inner_left]
    have h3 : ⟪v, Em.readH p.fac p.cell a⟫_ℂ = ⟪Em.emb _ v, K⟫_ℂ := by
      rw [readH_apply, ← inner_conj_symm, back_inner, inner_conj_symm]
    rw [← h3, ← h2, inner_self_eq_norm_sq_to_K]; simp
  have h2 : ∀ k : ℕ, ‖a‖ ^ 2 ≤ err L * ‖v‖ * ‖a‖ + Real.exp (-T.m) ^ k * (‖v‖ * (2 * ‖a‖)) := fun k => by
    set t : ι → ℝ := fun i => if i = j then (k : ℝ) else 0 with ht
    have ht0 : ∀ i, 0 ≤ t i := fun i => by rw [ht]; simp only; split_ifs <;> positivity
    have htf : t ∘ p.fac = fun _ => 0 := funext fun i => ite_eq_right (hj' i)
    have h3 := N.read.heat t f
    have h4 : S.Kheat ω (t ∘ p.fac) (S.KE ω B f) = S.KE ω B f := by
      rw [htf]
      have h5 : S.Kheat ω (fun _ : Fin n => (0 : ℝ)) = S.KE ω (Set.univ : Set (Fin n × Plane)) := by
        obtain ⟨k₀, hk₀⟩ := row_facts T hIn.lattice
        unfold ScalingSequence.Kheat ScalingSequence.KE
        refine Ultra.map_congr _ _ (LimB.opBdd_heat S _) (LimB.opBdd_EB S _) (tendsto_const_nhds.congr' ?_)
        filter_upwards [hω (eventually_ge_atTop k₀)] with l hl
        have h6 := (hk₀ l hl (Fin n)).heat_zero
        have h7 : (fun _ : Fin n => ⌈(0 : ℝ) * S.R l⌉₊) = fun _ => 0 := funext fun _ => by rw [zero_mul, Nat.ceil_zero]
        rw [h7, h6, sub_self, norm_zero]
      rw [h5]; exact KE_apply' S (Set.subset_univ B) f
    rw [h4, N.read'.sub B hBB f, hfn] at h3
    have h5 : ⟪Em.emb _ v, S.Kheat ω t K⟫_ℂ = ⟪Em.emb _ (T.heatH t v), K⟫_ℂ := by
      rw [Em.emb_heat ι t v ht0, ← ContinuousLinearMap.adjoint_inner_left, Kheat_adj hIn.lattice hω]
    have h6 : ((‖a‖ ^ 2 : ℝ) : ℂ) = -⟪Em.emb _ v, S.Kheat ω t K - K⟫_ℂ + ⟪Em.emb _ (T.heatH t v), K⟫_ℂ := by
      rw [h1, inner_sub_right, h5]; ring
    have h7 := congrArg norm h6
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h7
    rw [h7]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(Em.emb _).norm_map]
      calc ‖v‖ * ‖S.Kheat ω t K - K‖ ≤ ‖v‖ * (err L * ‖a‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = _ := by ring
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [(Em.emb _).norm_map]
      calc ‖T.heatH t v‖ * ‖K‖ ≤ (Real.exp (-T.m) ^ k * ‖v‖) * (2 * ‖a‖) := mul_le_mul (heat_one_factor j k hv) hKn (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have h3 : ‖a‖ ^ 2 ≤ err L * ‖v‖ * ‖a‖ := by
    have h4 : Tendsto (fun k : ℕ => err L * ‖v‖ * ‖a‖ + Real.exp (-T.m) ^ k * (‖v‖ * (2 * ‖a‖))) atTop (nhds (err L * ‖v‖ * ‖a‖ + 0 * (‖v‖ * (2 * ‖a‖)))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_const _).const_add _
    rw [zero_mul, add_zero] at h4
    exact ge_of_tendsto' h4 h2
  refine h0.trans ?_
  rcases (norm_nonneg a).eq_or_lt with h4 | h4
  · rw [← h4]; positivity
  · rw [pow_two] at h3; exact le_of_mul_le_mul_right h3 h4

end miss

end StepsOne
end IsingCompleteness
