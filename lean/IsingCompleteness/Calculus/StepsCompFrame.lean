-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsCompEnergy
public import IsingCompleteness.Calculus.StepsCompPerm
public import IsingCompleteness.Calculus.StepsCompRead

/-!
# The analysis of a synthesis

A symmetric family of vectors of clusters that is close to a state, and that the cutoff of the energy does not change, is found again by the analysis of its synthesis. The errors are squared and summed over the components, so negligible errors stay negligible.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps LimB

section frame
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ}

/-- The synthesis in one component, without the last step. -/
noncomputable def rd (f : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n)) : T.HH ι := ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (f n p)

theorem rd_sub (f g : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n)) : rd Em (fun n p => f n p - g n p) = rd Em f - rd Em g := by
  unfold rd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => map_sub _ _ _

theorem fac_le_one (n : ℕ) : ‖((n.factorial : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)

theorem sum_fin_sq {V : Type} [NormedAddCommGroup V] (f : Fin (n₀ + 1) → V) : ‖∑ n, f n‖ ^ 2 ≤ (n₀ + 1) * ∑ n, ‖f n‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin]; push_cast; ring

theorem rd_norm (hs : ∀ n ≤ n₀, ∀ y : Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n), (∀ p, T.Occupied (y p)) → ‖∑ p, Em.readH p.fac p.cell (y p)‖ ^ 2 ≤ 2 * n.factorial * ∑ p, ‖y p‖ ^ 2)
    (f : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n)) (hf : ∀ n p, T.Occupied (f n p)) : ‖rd Em f‖ ^ 2 ≤ 2 * (n₀ + 1) * ∑ n, ∑ p, ‖f n p‖ ^ 2 := by
  refine (sum_fin_sq _).trans ?_
  have h1 : ∀ n : Fin (n₀ + 1), ‖(((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (f n p)‖ ^ 2 ≤ 2 * ∑ p, ‖f n p‖ ^ 2 := fun n => by
    have h2 := hs n (Nat.lt_succ_iff.1 n.2) (f n) (hf n)
    have hf1 : (1 : ℝ) ≤ (n : ℕ).factorial := by exact_mod_cast (n : ℕ).factorial_pos
    have hS : 0 ≤ ∑ p, ‖f n p‖ ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := h2
      _ ≤ ((n : ℕ).factorial : ℝ) ^ 2 * (2 * ∑ p, ‖f n p‖ ^ 2) := by nlinarith [mul_nonneg hS (by linarith : (0 : ℝ) ≤ (n : ℕ).factorial)]
  calc _ ≤ (n₀ + 1 : ℝ) * ∑ n : Fin (n₀ + 1), 2 * ∑ p, ‖f n p‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h1 n) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

end frame

section main
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem occ_ends {ν : Type} [Fintype ν] (x : T.HH ν) : T.Occupied (𝒟.ends T ν x) := ends_occupied 𝒟 ν x

theorem occ_sub {ν : Type} [Fintype ν] {x y : T.HH ν} (hx : T.Occupied x) (hy : T.Occupied y) : T.Occupied (x - y) := by
  change T.occ _ = _
  rw [map_sub, show T.occ x = x from hx, show T.occ y = y from hy]

set_option maxHeartbeats 6400000 in
/-- **The analysis of the synthesis** gives the family back. `δ` bounds the distance to a state and the effect of the cutoff of the energy. -/
theorem ana_syn (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩)
    (r q δ Y' : ℝ) (X : Set Plane) (y y' : ∀ n : Fin (P.n₀ + 1), lp (fun _ : NIx 𝒯 𝒩 (n : ℕ) => T.HH (Fin n)) 2), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → 2 * stp L ≤ r → 0 ≤ δ →
      (∀ n x, T.Occupied (y n x)) → (∀ (n : Fin (P.n₀ + 1)) (x : NIx 𝒯 𝒩 (n : ℕ)), ¬ Function.Surjective x.2.fac → y n x = 0) → (∀ (n : Fin (P.n₀ + 1)) (z : J.W) (p : Names 𝒯 (𝒩 z) (n : ℕ)) (π : Equiv.Perm (Fin n)), (HT.reindex π (y n ⟨z, p⟩) : T.HH (Fin n)) = y n ⟨z, namesPerm π p⟩) →
      (∀ n : Fin (P.n₀ + 1), IsState Em c L Y' q (I := Idx.pts (NIx 𝒯 𝒩 (n : ℕ)) n) (fun x => pReg x.2 r X) (y' n)) → (∀ n, ‖y n - y' n‖ ≤ δ) → (∀ n : Fin (P.n₀ + 1), ‖endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n‖ ≤ δ) →
        ∀ m : Fin (P.n₀ + 1), ‖anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 m.2) (∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (y n)) - y m‖ ≤ C₀ * (δ + q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) := by
  classical
  obtain ⟨cs, ds, Cs, hcs, hsyn⟩ := part_synthesis Em hIn hω P.n₀ P.n₀
  obtain ⟨Cr, hCr, hread⟩ := read_ends Em 𝒟 hIn hω hm
  obtain ⟨L₀, hL₀, hnum⟩ := numbers_frame 𝒟.ε₁ ds
  obtain ⟨L₃, -, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  set N₁ : ℝ := (P.n₀ : ℝ) + 1 with hN₁
  have hN1 : 0 < N₁ := by positivity
  set K₂ : ℝ := 3 * N₁ * (2 * Cr ^ 2 + 24) with hK₂
  set K₁ : ℝ := 16 * P.n₀.factorial * K₂ + 6 * |Cs| with hK₁
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨Real.sqrt (K₁ * N₁ * 4), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hread, ev_state 2 P.n₀ c hc, eventually_ge_atTop (max L₀ L₃), ev_dom (c / cs) (1 / 3) (1 / 20) (by norm_num) (by norm_num)] with L hread hexp hLm hdom
  intro 𝒯 J 𝒩 hb r q δ Y' X y y' hfit hcard hr hδ hyo hys hyp hy' hyd hye m
  obtain ⟨hL1, herr, hexp⟩ := hexp
  have hL0 : 0 < L := by linarith
  obtain ⟨hds, hex, hsz⟩ := hnum L ((le_max_left _ _).trans hLm)
  have hLe := (hfr L ((le_max_right _ _).trans hLm)).1
  have hsz := hsz L hL0.le hLe
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hr0 : 0 ≤ r := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  set E := Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) with hE
  have he0 : 0 < e := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  have hre := err_pos L
  set M := Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set κ := Real.exp (-(cs * d)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκE : κ ≤ E ^ 2 := by
    rw [hκ, hE, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hdom.2 hcs.le
    have h2 : cs * (c / cs * (1 + Real.log L + L ^ (1 / 20 : ℝ))) = c * (1 + Real.log L + L ^ (1 / 20 : ℝ)) := by field_simp
    rw [h2] at h1
    have h3 := mul_nonneg hc.le (Real.log_nonneg hL1)
    push_cast
    nlinarith
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hq : 0 ≤ q := state_nonneg Em (hy' 0)
  -- the numbers of one name
  let G : ∀ n : Fin (P.n₀ + 1), NIx 𝒯 𝒩 (n : ℕ) → ℝ := fun n x => ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2
  have hG0 : ∀ n x, 0 ≤ G n x := fun n x => by
    change 0 ≤ ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2
    positivity
  have g1 : ∀ n x, ‖y n x - y' n x‖ ^ 2 ≤ G n x := fun n x => by
    have h1 : ‖y n x - y' n x‖ ^ 2 = ‖(y n - y' n) x‖ ^ 2 := by rw [lp.coeFn_sub, Pi.sub_apply]
    have h2 : 0 ≤ ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := by positivity
    have h3 : G n x = ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := rfl
    rw [h1, h3]; linarith
  have g2 : ∀ n x, ‖y n x - y' n x‖ ^ 2 + ‖𝒟.ends T (Fin n) (y n x) - y n x‖ ^ 2 ≤ G n x := fun n x => by
    have h1 : ‖y n x - y' n x‖ ^ 2 = ‖(y n - y' n) x‖ ^ 2 := by rw [lp.coeFn_sub, Pi.sub_apply]
    have h1' : ‖𝒟.ends T (Fin n) (y n x) - y n x‖ ^ 2 = ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 := by rw [lp.coeFn_sub, Pi.sub_apply, endsF_apply]
    have h2 : 0 ≤ M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := by positivity
    have h3 : G n x = ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := rfl
    rw [h1, h1', h3]; linarith
  have g3 : ∀ n x, M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + ‖y n x - y' n x‖ ^ 2 ≤ G n x := fun n x => by
    have h1 : ‖y n x - y' n x‖ ^ 2 = ‖(y n - y' n) x‖ ^ 2 := by rw [lp.coeFn_sub, Pi.sub_apply]
    have h2 : 0 ≤ ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + κ * ‖y n x‖ ^ 2 := by positivity
    have h3 : G n x = ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := rfl
    rw [h1, h3]; linarith
  have g4 : ∀ n x, κ * ‖y n x‖ ^ 2 ≤ G n x := fun n x => by
    have h2 : 0 ≤ ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) := by positivity
    have h3 : G n x = ‖(y n - y' n) x‖ ^ 2 + ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 + M * (err L ^ 2 * ‖y' n x‖ ^ 2 + tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ‖y n x‖ ^ 2 := rfl
    rw [h3]; linarith
  have hyn : ∀ n, ‖y n‖ ≤ q + δ := fun n => by
    have h1 : ‖y' n‖ ≤ q := (hy' n).norm
    have h2 : y n = y' n + (y n - y' n) := by abel
    rw [h2]; exact (norm_add_le _ _).trans (add_le_add h1 (hyd n))
  have hGs : ∀ n : Fin (P.n₀ + 1), ∀ s : Finset (NIx 𝒯 𝒩 (n : ℕ)), ∑ x ∈ s, G n x ≤ 4 * (δ + q * E) ^ 2 := fun n s => by
    have h1 := (fam_sum_sq_le (y n - y' n) s).trans (pow_le_pow_left₀ (norm_nonneg _) (hyd n) 2)
    have h2 := (fam_sum_sq_le (endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) s).trans (pow_le_pow_left₀ (norm_nonneg _) (hye n) 2)
    have h3 : ∑ x ∈ s, ‖y' n x‖ ^ 2 ≤ q ^ 2 := (fam_sum_sq_le (y' n) s).trans (pow_le_pow_left₀ (norm_nonneg _) (hy' n).norm 2)
    have h4 : ∑ x ∈ s, tl Em (pReg x.2 r X) (y' n x) ^ 2 ≤ (q * e) ^ 2 := state_tail Em (hy' n) s
    have h5 := (fam_sum_sq_le (y n) s).trans (pow_le_pow_left₀ (norm_nonneg _) (hyn n) 2)
    have e1 : ∑ x ∈ s, G n x = ∑ x ∈ s, ‖(y n - y' n) x‖ ^ 2 + ∑ x ∈ s, ‖(endsF 𝒟 T (NIx 𝒯 𝒩 (n : ℕ)) n (y n) - y n) x‖ ^ 2 +
        M * (err L ^ 2 * ∑ x ∈ s, ‖y' n x‖ ^ 2 + ∑ x ∈ s, tl Em (pReg x.2 r X) (y' n x) ^ 2) + κ * ∑ x ∈ s, ‖y n x‖ ^ 2 := by
      simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1]
    have h6 : err L ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hre.le herr 2
    have h7 : M * (err L ^ 2 * ∑ x ∈ s, ‖y' n x‖ ^ 2 + ∑ x ∈ s, tl Em (pReg x.2 r X) (y' n x) ^ 2) ≤ q ^ 2 * E ^ 2 := by
      calc _ ≤ M * (e ^ 2 * q ^ 2 + (q * e) ^ 2) := by gcongr
        _ = q ^ 2 * (2 * M * e ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    have h8 : κ * ∑ x ∈ s, ‖y n x‖ ^ 2 ≤ 2 * q ^ 2 * E ^ 2 + 2 * δ ^ 2 := by
      have h9 : E ^ 2 ≤ 1 := pow_le_one₀ hE0.le hE1
      calc _ ≤ E ^ 2 * (q + δ) ^ 2 := by gcongr
        _ ≤ E ^ 2 * (2 * q ^ 2 + 2 * δ ^ 2) := mul_le_mul_of_nonneg_left (Steps.sq_split _ _) (sq_nonneg _)
        _ = 2 * q ^ 2 * E ^ 2 + E ^ 2 * (2 * δ ^ 2) := by ring
        _ ≤ _ := by have : E ^ 2 * (2 * δ ^ 2) ≤ 1 * (2 * δ ^ 2) := mul_le_mul_of_nonneg_right h9 (by positivity)
                    linarith
    have h9 : 0 ≤ δ * (q * E) := by positivity
    nlinarith [sq_nonneg (q * E)]
  -- one component
  set v : T.Fam J := ∑ n : Fin (P.n₀ + 1), syn Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (y n) with hv
  have key : ∀ z : J.W, ∑ p : Names 𝒯 (𝒩 z) (m : ℕ), ‖Em.part p.fac p.cell (𝒟.ends T (J.ι z) (v z)) - y m ⟨z, p⟩‖ ^ 2 ≤ K₁ * ∑ n : Fin (P.n₀ + 1), ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), G n ⟨z, p⟩ := fun z => by
    set Γ := ∑ n : Fin (P.n₀ + 1), ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), G n ⟨z, p⟩ with hΓ
    have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun p _ => hG0 _ _
    by_cases hz : Fintype.card (J.ι z) ≤ P.n₀
    swap
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun p _ => ?_)) (mul_nonneg hK₁0 hΓ0)
      have h1 : y m ⟨z, p⟩ = 0 := hys m ⟨z, p⟩ fun hs => hz (by
        have h2 := Fintype.card_le_of_surjective _ hs
        rw [Fintype.card_fin] at h2
        exact h2.trans (Nat.lt_succ_iff.1 m.2))
      rw [ends_zero 𝒟 _ hm (not_le.1 hz), h1, _root_.zero_apply, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
    let a : ∀ n : Fin (P.n₀ + 1), Names 𝒯 (𝒩 z) (n : ℕ) → T.HH (Fin n) := fun n p => y n ⟨z, p⟩
    let b : ∀ n : Fin (P.n₀ + 1), Names 𝒯 (𝒩 z) (n : ℕ) → T.HH (Fin n) := fun n p => if Function.Surjective p.fac then y' n ⟨z, p⟩ else 0
    have bs : ∀ n p, Function.Surjective p.fac → b n p = y' n ⟨z, p⟩ := fun n p h => if_pos h
    have bn : ∀ n p, ¬ Function.Surjective p.fac → b n p = 0 := fun n p h => if_neg h
    have an : ∀ n p, ¬ Function.Surjective p.fac → a n p = 0 := fun n p h => hys n ⟨z, p⟩ h
    have hao : ∀ n p, T.Occupied (a n p) := fun n p => hyo n _
    have hbo : ∀ n p, T.Occupied (b n p) := fun n p => by
      by_cases h : Function.Surjective p.fac
      · rw [bs n p h]; exact (hy' n).occupied ⟨z, p⟩
      · rw [bn n p h]; exact map_zero _
    have hsy := fun n (hn : n ≤ P.n₀) => hb.synth n hn z hz
    set Sz := rd Em a with hSz
    have hvz : v z = 𝒟.ends T (J.ι z) Sz := by
      have h1 : v z = ∑ n : Fin (P.n₀ + 1), (syn Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) (y n)) z := by rw [hv, lp.coeFn_sum, Finset.sum_apply]
      rw [h1, hSz]
      unfold rd
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine (syn_apply Em 𝒟 hm hb _ (y n) z).trans ?_
      rw [map_smul]
      congr 2
      exact Finset.sum_congr rfl fun p _ => congrArg _ (hyo n ⟨z, p⟩)
    -- the last step does nothing
    have hab : ‖rd Em (fun n p => a n p - b n p)‖ ^ 2 ≤ 2 * N₁ * Γ := by
      refine (rd_norm Em hsy _ fun n p => occ_sub (hao n p) (hbo n p)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun p _ => ?_) (by positivity))
      by_cases h : Function.Surjective p.fac
      · simp only [bs n p h]; exact g1 n ⟨z, p⟩
      · simp only [bn n p h, an n p h, sub_zero, norm_zero]; rw [zero_pow two_ne_zero]; exact hG0 _ _
    have hbe : ‖rd Em (fun n p => 𝒟.ends T (Fin n) (b n p) - b n p)‖ ^ 2 ≤ 2 * N₁ * (8 * Γ) := by
      refine (rd_norm Em hsy _ fun n p => occ_sub (occ_ends 𝒟 _) (hbo n p)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hΓ, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h : Function.Surjective p.fac
      · simp only [bs n p h]
        have h1 : 𝒟.ends T (Fin n) (y' n ⟨z, p⟩) - y' n ⟨z, p⟩ = (𝒟.ends T (Fin n) (y n ⟨z, p⟩) - y n ⟨z, p⟩) - (𝒟.ends T (Fin n) (y n ⟨z, p⟩ - y' n ⟨z, p⟩) - (y n ⟨z, p⟩ - y' n ⟨z, p⟩)) := by rw [map_sub]; abel
        have h2 := ends_norm_le 𝒟 (Fin n) (y n ⟨z, p⟩ - y' n ⟨z, p⟩)
        have h3 : ‖𝒟.ends T (Fin n) (y' n ⟨z, p⟩) - y' n ⟨z, p⟩‖ ≤ ‖𝒟.ends T (Fin n) (y n ⟨z, p⟩) - y n ⟨z, p⟩‖ + 2 * ‖y n ⟨z, p⟩ - y' n ⟨z, p⟩‖ := by
          rw [h1]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
          linarith
        have h4 := (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (Steps.sq_split _ _)
        have h5 := g2 n ⟨z, p⟩
        have h6 := sq_nonneg ‖𝒟.ends T (Fin n) (y n ⟨z, p⟩) - y n ⟨z, p⟩‖
        nlinarith
      · simp only [bn n p h, map_zero, sub_zero, norm_zero]; rw [zero_pow two_ne_zero]; exact mul_nonneg (by norm_num) (hG0 _ _)
    set R := ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (b n p)) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) (b n p))) with hR
    have hRn : ‖R‖ ^ 2 ≤ N₁ * (2 * Cr ^ 2 * Γ) := by
      refine (sum_fin_sq _).trans (mul_le_mul_of_nonneg_left ?_ hN1.le)
      rw [hΓ, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h1 : ∀ p : Names 𝒯 (𝒩 z) (n : ℕ), ‖𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (b n p)) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) (b n p))‖ ^ 2 ≤ 2 * Cr ^ 2 * (err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2) := fun p => by
        by_cases h : Function.Surjective p.fac
        · rw [bs n p h]
          have h2 := hread 𝒯 (J.ι z) (𝒩 z) n p r X (y' n ⟨z, p⟩) hfit (Nat.lt_succ_iff.1 n.2) hr h ((hy' n).occupied ⟨z, p⟩)
          refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
          rw [mul_pow]
          calc _ ≤ Cr ^ 2 * (2 * (err L * ‖y' n ⟨z, p⟩‖) ^ 2 + 2 * tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2) := mul_le_mul_of_nonneg_left (Steps.sq_split _ _) (sq_nonneg _)
            _ = _ := by ring
        · rw [bn n p h]
          simp only [map_zero, sub_zero, norm_zero]
          rw [zero_pow two_ne_zero]; positivity
      have h2 : ‖∑ p : Names 𝒯 (𝒩 z) (n : ℕ), (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (b n p)) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) (b n p)))‖ ^ 2 ≤
          M * ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), 2 * Cr ^ 2 * (err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
        refine mul_le_mul ?_ (Finset.sum_le_sum fun p _ => h1 p) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        rw [Finset.card_univ]; exact card_names_le (hcard z) hL0.le (Nat.lt_succ_iff.1 n.2)
      have h3 : ‖(((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (b n p)) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) (b n p)))‖ ^ 2 ≤
          ‖∑ p : Names 𝒯 (𝒩 z) (n : ℕ), (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (b n p)) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) (b n p)))‖ ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (fac_le_one _)
      refine h3.trans (h2.trans ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have h4 := g3 n ⟨z, p⟩
      have h5 := sq_nonneg ‖y n ⟨z, p⟩ - y' n ⟨z, p⟩‖
      calc _ = 2 * Cr ^ 2 * (M * (err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdec : 𝒟.ends T (J.ι z) Sz - Sz = R + rd Em (fun n p => 𝒟.ends T (Fin n) (b n p) - b n p) + (𝒟.ends T (J.ι z) (rd Em fun n p => a n p - b n p) - rd Em fun n p => a n p - b n p) := by
      have h1 : 𝒟.ends T (J.ι z) (rd Em b) = R + rd Em fun n p => 𝒟.ends T (Fin n) (b n p) := by
        rw [hR]
        unfold rd
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, ← smul_add, map_sum, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun p _ => (sub_add_cancel _ _).symm
      have h2 : rd Em (fun n p => 𝒟.ends T (Fin n) (b n p) - b n p) = rd Em (fun n p => 𝒟.ends T (Fin n) (b n p)) - rd Em b := rd_sub Em _ _
      have h3 : rd Em (fun n p => a n p - b n p) = Sz - rd Em b := rd_sub Em _ _
      rw [h2, h3, map_sub, h1]; abel
    have hSS : ‖𝒟.ends T (J.ι z) Sz - Sz‖ ^ 2 ≤ K₂ * Γ := by
      set u₁ := rd Em (fun n p => 𝒟.ends T (Fin n) (b n p) - b n p) with hu₁
      set u₂ := rd Em (fun n p => a n p - b n p) with hu₂
      have h1 : ‖𝒟.ends T (J.ι z) Sz - Sz‖ ≤ ‖R‖ + ‖u₁‖ + 2 * ‖u₂‖ := by
        rw [hdec]
        refine (norm_add₃_le).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
        linarith [ends_norm_le 𝒟 (J.ι z) u₂]
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      have h2 : (‖R‖ + ‖u₁‖ + 2 * ‖u₂‖) ^ 2 ≤ 3 * (‖R‖ ^ 2 + ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2) := by
        nlinarith [sq_nonneg (‖R‖ - ‖u₁‖), sq_nonneg (‖R‖ - 2 * ‖u₂‖), sq_nonneg (‖u₁‖ - 2 * ‖u₂‖)]
      refine h2.trans ?_
      calc _ ≤ 3 * (N₁ * (2 * Cr ^ 2 * Γ) + 2 * N₁ * (8 * Γ) + 4 * (2 * N₁ * Γ)) := by gcongr
        _ = K₂ * Γ := by rw [hK₂]; ring
    -- the parts of the synthesis
    have htl : ∀ n p, tl Em (ownCells p.cell) (a n p) ^ 2 ≤ 2 * G n ⟨z, p⟩ := fun n p => by
      have h1 := tl_le Em (ownCells p.cell) (y n ⟨z, p⟩) (y' n ⟨z, p⟩)
      have h2 := tl_mono Em (pReg_sub p hr0 X) (y' n ⟨z, p⟩)
      have h3 := (pow_le_pow_left₀ (tl_nonneg Em _ _) (h1.trans (add_le_add h2 le_rfl)) 2).trans (Steps.sq_split _ _)
      have h4 := g3 n ⟨z, p⟩
      have h5 : tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2 ≤ M * (err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2) := by
        have h6 : tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2 ≤ err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2 := le_add_of_nonneg_left (by positivity)
        exact h6.trans (le_mul_of_one_le_left (by positivity) hM1)
      change tl Em (ownCells p.cell) (y n ⟨z, p⟩) ^ 2 ≤ _
      have h4' : M * (err L ^ 2 * ‖y' n ⟨z, p⟩‖ ^ 2 + tl Em (pReg p r X) (y' n ⟨z, p⟩) ^ 2) + ‖y n ⟨z, p⟩ - y' n ⟨z, p⟩‖ ^ 2 ≤ G n ⟨z, p⟩ := h4
      linarith
    have hparts : ∑ p : Names 𝒯 (𝒩 z) (m : ℕ), ‖Em.part p.fac p.cell Sz - a m p‖ ^ 2 ≤ 3 * |Cs| * Γ := by
      have hsum0 : 0 ≤ ∑ n, ∑ p, tl Em (ownCells p.cell) (a n p) ^ 2 := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun p _ => sq_nonneg _
      have h1 := hsyn 𝒯 _ d (J.ι z) (𝒩 z) hds hsz hfit ((hcard z).trans hex) hz (Real.sqrt (∑ n, ∑ p, tl Em (ownCells p.cell) (a n p) ^ 2)) a hao
        (fun n p π p' hp' => by
          have h2 : p' = namesPerm π p := Subtype.ext hp'
          rw [h2]; exact hyp n z p π) (by rw [Real.sq_sqrt hsum0]; exact le_rfl)
      rw [Real.sq_sqrt hsum0] at h1
      have h2 := Finset.single_le_sum (f := fun m : Fin (P.n₀ + 1) => ∑ p : Names 𝒯 (𝒩 z) (m : ℕ), ‖Em.part p.fac p.cell Sz - a m p‖ ^ 2) (fun m _ => Finset.sum_nonneg fun p _ => sq_nonneg _) (Finset.mem_univ m)
      refine h2.trans (h1.trans ?_)
      have h3 : ∑ n, ∑ p, tl Em (ownCells p.cell) (a n p) ^ 2 ≤ 2 * Γ := by
        rw [hΓ, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => htl n p
      have h4 : κ * ∑ n, ∑ p, ‖a n p‖ ^ 2 ≤ Γ := by
        rw [hΓ, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => g4 n ⟨z, p⟩
      have h5 : 0 ≤ κ * ∑ n, ∑ p, ‖a n p‖ ^ 2 := mul_nonneg hκ0.le (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun p _ => sq_nonneg _)
      calc _ ≤ |Cs| * (∑ n, ∑ p, tl Em (ownCells p.cell) (a n p) ^ 2 + κ * ∑ n, ∑ p, ‖a n p‖ ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
        _ ≤ |Cs| * (2 * Γ + Γ) := by gcongr
        _ = _ := by ring
    -- together
    rw [hvz]
    set w := 𝒟.ends T (J.ι z) (𝒟.ends T (J.ι z) Sz) - Sz with hw
    have hwn : ‖w‖ ^ 2 ≤ 4 * (K₂ * Γ) := by
      have h1 : w = 𝒟.ends T (J.ι z) (𝒟.ends T (J.ι z) Sz - Sz) + (𝒟.ends T (J.ι z) Sz - Sz) := by rw [hw, map_sub]; abel
      have h2 : ‖w‖ ≤ 2 * ‖𝒟.ends T (J.ι z) Sz - Sz‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        linarith [ends_norm_le 𝒟 (J.ι z) (𝒟.ends T (J.ι z) Sz - Sz)]
      calc ‖w‖ ^ 2 ≤ (2 * ‖𝒟.ends T (J.ι z) Sz - Sz‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = 4 * ‖𝒟.ends T (J.ι z) Sz - Sz‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSS (by norm_num)
    have hp := hb.parts m (Nat.lt_succ_iff.1 m.2) z hz w
    have hmf : ((m : ℕ).factorial : ℝ) ≤ P.n₀.factorial := by exact_mod_cast Nat.factorial_le (Nat.lt_succ_iff.1 m.2)
    have h1 : ∀ p : Names 𝒯 (𝒩 z) (m : ℕ), ‖Em.part p.fac p.cell (𝒟.ends T (J.ι z) (𝒟.ends T (J.ι z) Sz)) - y m ⟨z, p⟩‖ ^ 2 ≤ 2 * ‖Em.part p.fac p.cell w‖ ^ 2 + 2 * ‖Em.part p.fac p.cell Sz - a m p‖ ^ 2 := fun p => by
      have h2 : Em.part p.fac p.cell (𝒟.ends T (J.ι z) (𝒟.ends T (J.ι z) Sz)) - y m ⟨z, p⟩ = Em.part p.fac p.cell w + (Em.part p.fac p.cell Sz - a m p) := by
        rw [hw, map_sub]
        change _ = Em.part p.fac p.cell (𝒟.ends T (J.ι z) (𝒟.ends T (J.ι z) Sz)) - Em.part p.fac p.cell Sz + (Em.part p.fac p.cell Sz - y m ⟨z, p⟩)
        abel
      rw [h2]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (Steps.sq_split _ _)
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ 2 * (2 * P.n₀.factorial * (4 * (K₂ * Γ))) + 2 * (3 * |Cs| * Γ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hp.trans ?_) (by norm_num)) (mul_le_mul_of_nonneg_left hparts (by norm_num))
          exact mul_le_mul (by linarith) hwn (sq_nonneg _) (by positivity)
      _ = K₁ * Γ := by rw [hK₁]; ring
  -- all components
  refine fam_norm_le (by positivity) fun s => ?_
  obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x : NIx 𝒯 𝒩 (m : ℕ) => ‖Em.part x.2.fac x.2.cell (𝒟.ends T (J.ι x.1) (v x.1)) - y m x‖ ^ 2) fun x => sq_nonneg _
  have e1 : ∀ x : NIx 𝒯 𝒩 (m : ℕ), ‖(anaP Em 𝒟 hm hb (Nat.lt_succ_iff.1 m.2) v - y m) x‖ ^ 2 = ‖Em.part x.2.fac x.2.cell (𝒟.ends T (J.ι x.1) (v x.1)) - y m x‖ ^ 2 := fun x => by
    rw [lp.coeFn_sub, Pi.sub_apply, anaP_apply]
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  refine hs'.trans ((Finset.sum_le_sum fun z _ => key z).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, sqrt_mul_sq (by positivity)]
  have h1 : ∀ n : Fin (P.n₀ + 1), ∑ z ∈ s', ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), G n ⟨z, p⟩ ≤ 4 * (δ + q * E) ^ 2 := fun n => by
    rw [Finset.sum_sigma' s' (fun _ => Finset.univ) fun z p => G n ⟨z, p⟩]
    exact hGs n _
  calc K₁ * ∑ n : Fin (P.n₀ + 1), ∑ z ∈ s', ∑ p : Names 𝒯 (𝒩 z) (n : ℕ), G n ⟨z, p⟩ ≤ K₁ * ∑ _n : Fin (P.n₀ + 1), 4 * (δ + q * E) ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h1 n) hK₁0
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end main

end IsingCompleteness.StepsComp
