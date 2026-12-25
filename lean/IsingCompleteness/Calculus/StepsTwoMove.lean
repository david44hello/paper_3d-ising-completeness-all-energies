-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoFine

/-!
# Two cuttings: moved parts of a family

`tile_main` for the components of a family that is close to occupied vectors on the finer cells. The errors are square summable and exponentially small.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section move
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem fineSum_add (N₀ : ℕ) (L' : ℝ) {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {ι κ' : Type} [Fintype ι] [Fintype κ'] {𝒩 : Finset (ι × 𝒯.Z)} (𝒩₁ : Finset (ι × 𝒯₁.Z)) {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (t : Fin n → κ')
    (a : Fin n → Vec3 × (ℝ × ℝ)) (v w : T.HH ι) : fineSum Em N₀ L' θ 𝒩₁ p t a (v + w) = fineSum Em N₀ L' θ 𝒩₁ p t a v + fineSum Em N₀ L' θ 𝒩₁ p t a w := by
  classical
  unfold fineSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · simp only [map_add]
  · rw [add_zero]

/-- A bound for the sum over the pieces of any vector. -/
theorem fineSum_norm {N₀ : ℕ} {ε A₀ b L : ℝ} (hT : TileE Em N₀ ε A₀ b L) (L' : ℝ) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) (hfit₁ : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ))) {ι κ' : Type} [Fintype ι] [Fintype κ']
    {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} (hcard : (𝒩₁.card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) {n : ℕ} (hn : n ≤ N₀) (p : Names 𝒯 (ι := ι) 𝒩 n) {t : Fin n → κ'} (hst : SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells p.cell))
    (a : Fin n → Vec3 × (ℝ × ℝ)) (v : T.HH ι) : ‖fineSum Em N₀ L' θ 𝒩₁ p t a v‖ ≤ (N₀ + 1) * (((N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ))) ^ N₀ * (4 * ‖v‖)) := by
  classical
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hL0 := hT.pos
  have hB1 : 1 ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  have hcs : ((subL θ 𝒩₁ p).card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
    have h1 : ((subL θ 𝒩₁ p).card : ℝ) ≤ n * 𝒩₁.card := by exact_mod_cast card_subL θ 𝒩₁ p
    have h2 : (n : ℝ) ≤ N₀ + 1 := by have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
                                     linarith
    exact h1.trans (mul_le_mul h2 hcard (Nat.cast_nonneg _) (by positivity))
  unfold fineSum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n' _ => (?_ : _ ≤ ((N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ))) ^ N₀ * (4 * ‖v‖))).trans (le_of_eq ?_))
  · have hn' : (n' : ℕ) ≤ N₀ := Nat.lt_succ_iff.1 n'.2
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : ((n' : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (n' : ℕ).factorial_pos)
    refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => (?_ : _ ≤ 4 * ‖v‖)).trans ?_))
    · split_ifs with hs
      · have Nts : RowF Em A₀ L b (t ∘ s.fac) (ownCells s.cell) := hT.row _ _ _ _ (cov_cells hT.cov s hfit₁ hn') (sep_comp hθ hfit₁ p hst s)
        have h2 := readH_norm Nts (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v))
        rw [Blk.expoN_norm] at h2
        have h3 : ‖Em.part (p.fac ∘ s.fac) s.cell v‖ ≤ 2 * ‖v‖ := part_norm hT (pcomp p s) hfit₁ hn' v
        linarith
      · rw [norm_zero]; positivity
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact tw_card_names.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcs _).trans (pow_le_pow_right₀ hB1 hn'))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The arithmetic of the squares. -/
theorem move_arith {Z₀ q₀ Z₁ e E V B q : ℝ} (hq₀ : 0 ≤ q₀) (he : 0 ≤ e) (hE : 0 ≤ E) (heE : e ≤ E) (hqE : q₀ ≤ E) (hV : 1 ≤ V) (hZ₀ : Z₀ ^ 2 ≤ V) (hZ₁ : Z₁ ^ 2 ≤ 64 * B ^ 2 * V) (h : 3 * (5 + 64 * B ^ 2) * V * E ≤ 1) :
    3 * Z₀ ^ 2 * (q * e) ^ 2 + 3 * q₀ ^ 2 * (2 * q) ^ 2 + 3 * Z₁ ^ 2 * (q * e) ^ 2 ≤ q ^ 2 * E := by
  have heE2 : e ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ he heE 2
  have hqE2 : q₀ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hq₀ hqE 2
  have hq2 := sq_nonneg q
  calc 3 * Z₀ ^ 2 * (q * e) ^ 2 + 3 * q₀ ^ 2 * (2 * q) ^ 2 + 3 * Z₁ ^ 2 * (q * e) ^ 2 = q ^ 2 * (3 * (Z₀ ^ 2 * e ^ 2 + 4 * q₀ ^ 2 + Z₁ ^ 2 * e ^ 2)) := by ring
    _ ≤ q ^ 2 * (3 * (V * E ^ 2 + 4 * (V * E ^ 2) + 64 * B ^ 2 * V * E ^ 2)) := by
        have l1 : Z₀ ^ 2 * e ^ 2 ≤ V * E ^ 2 := mul_le_mul hZ₀ heE2 (by positivity) (by positivity)
        have l2 : q₀ ^ 2 ≤ V * E ^ 2 := hqE2.trans (le_mul_of_one_le_left (by positivity) hV)
        have l3 : Z₁ ^ 2 * e ^ 2 ≤ 64 * B ^ 2 * V * E ^ 2 := mul_le_mul hZ₁ heE2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hq2
    _ = q ^ 2 * ((3 * (5 + 64 * B ^ 2) * V * E) * E) := by ring
    _ ≤ q ^ 2 * (1 * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hE) hq2
    _ = _ := by rw [one_mul]

variable {P : CalcParam} (𝒟 : OpData P)

set_option maxHeartbeats 800000 in
/-- **The moved parts of a family are sums of moved pieces.** -/
theorem fine_motion (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ε A₁ b δ : ℝ) (hb : T.m ≤ b) (hbN : b < (P.n₀ + 1) * T.m) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (c : ℝ) (hc : 0 < c) :
    ∃ c₃ > 0, ∀ᶠ L : ℝ in atTop, ∀ (L' : ℝ) (𝒯 𝒯₁ : Cutting) (θ : 𝒯₁.Z → 𝒯.Z) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)) (q b' : ℝ) (F : ℝ → ℝ) (v u : T.Fam I), L ≤ L' → L' ≤ 2 * L →
      𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → Refines 𝒯₁ 𝒯 θ → (∀ w, ((𝒩₁ w).card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) → FSt Em c L q 𝒯₁ 𝒩₁ v u → Cl T.m A₁ L b' F → b' ≤ b →
        (∀ w, Nonempty (I.ι w) → 𝒟.ends T (I.ι w) (u w) = funOf F (T.stepH (I.ι w)) (u w)) →
          ∃ ε' : I.W → ℝ, (∀ w, 0 ≤ ε' w) ∧ (∀ s : Finset I.W, ∑ w ∈ s, ε' w ^ 2 ≤ (q * Real.exp (-(c₃ * L ^ (1 / 20 : ℝ)))) ^ 2) ∧ ∀ n ≤ P.n₀, ∀ (w : I.W) (κ' : Type) [Fintype κ'] (p : Names 𝒯 (𝒩 w) n) (t : Fin n → κ') (a : Fin n → Vec3 × (ℝ × ℝ)),
            SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells p.cell) → (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) →
              ‖Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))) - fineSum Em P.n₀ L' θ (𝒩₁ w) p t a (𝒟.ends T (I.ι w) (v w))‖ ≤ ε' w := by
  have hm := T.m_pos
  set N₀ := P.n₀ with hN₀
  obtain ⟨c₀, hc₀, C₀, hC₀, hmain⟩ := tile_main Em hIn hω N₀ ε A₁ b δ hb hbN hδ hδ1
  set c' := min c c₀ with hc'
  have hc'0 : 0 < c' := lt_min hc hc₀
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  set B₀ : ℝ := (N₀ + 1) ^ (N₀ + 1) with hB₀
  have hB₀1 : 1 ≤ B₀ := one_le_pow₀ (by linarith)
  refine ⟨c' / 2, by positivity, ?_⟩
  filter_upwards [hmain, ev_tileE Em hIn hω N₀ ε A₁ b (by linarith), tw_ev_exp (3 * (5 + 64 * B₀ ^ 2)) (2 * C₀ + 4 * N₀) c' (1 / 20) (1 / 40) hc'0 (by norm_num) (by norm_num)] with L hmain hT ⟨hL, hnum⟩
  intro L' 𝒯 𝒯₁ θ I 𝒩 𝒩₁ q b' F v u hLL hLL' hfit hfit₁ hθ hcard hv hF hb' hends
  have hL0 : 0 < L := by linarith
  have hq := hv.size
  set X := L ^ (1 / 40 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Z₀ := Real.exp (C₀ * X) with hZ₀
  set q₀ := Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) with hq₀
  set Z₁ : ℝ := 8 * B₀ * Real.exp (2 * N₀ * X) with hZ₁
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have hZ₀0 : 0 < Z₀ := Real.exp_pos _
  have hq₀0 : 0 < q₀ := Real.exp_pos _
  have hZ₁0 : 0 < Z₁ := by positivity
  have he0 : 0 < e := Real.exp_pos _
  have hZ₁' : 4 + 4 * ((N₀ + 1) * (((N₀ + 1) * Real.exp (2 * X)) ^ N₀)) ≤ Z₁ := by
    have h1 : (N₀ + 1) * (((N₀ + 1) * Real.exp (2 * X)) ^ N₀) = B₀ * Real.exp (2 * N₀ * X) := by
      rw [mul_pow, ← Real.exp_nat_mul, hB₀, pow_succ]
      rw [show (N₀ : ℝ) * (2 * X) = 2 * N₀ * X by ring]; ring
    have h2 : 1 ≤ B₀ * Real.exp (2 * N₀ * X) := one_le_mul_of_one_le_of_one_le hB₀1 (Real.one_le_exp (by positivity))
    rw [h1, hZ₁]; linarith
  refine ⟨fun w => Z₀ * tw_tl Em (inn 𝒯₁ (𝒩₁ w) (L ^ (1 / 3 : ℝ) / 16)) (u w) + q₀ * ‖u w‖ + Z₁ * ‖(v - u) w‖, fun w => ?_, fun s => ?_, fun n hn w κ' _ p t a hst ha => ?_⟩
  · have := tw_tl_nonneg Em (inn 𝒯₁ (𝒩₁ w) (L ^ (1 / 3 : ℝ) / 16)) (u w)
    positivity
  · have h1 : ∀ w ∈ s, (Z₀ * tw_tl Em (inn 𝒯₁ (𝒩₁ w) (L ^ (1 / 3 : ℝ) / 16)) (u w) + q₀ * ‖u w‖ + Z₁ * ‖(v - u) w‖) ^ 2 ≤
        3 * Z₀ ^ 2 * tw_tl Em (inn 𝒯₁ (𝒩₁ w) (L ^ (1 / 3 : ℝ) / 16)) (u w) ^ 2 + 3 * q₀ ^ 2 * ‖u w‖ ^ 2 + 3 * Z₁ ^ 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := fun x y z => by nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
      refine (h3 _ _ _).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have k1 := mul_le_mul_of_nonneg_left (hv.tails s) (show 0 ≤ 3 * Z₀ ^ 2 by positivity)
    have hun := hv.norm_u Em hc.le hL0.le
    have k2 := mul_le_mul_of_nonneg_left ((fam_sum_sq_le u s).trans (pow_le_pow_left₀ (norm_nonneg _) hun 2)) (show 0 ≤ 3 * q₀ ^ 2 by positivity)
    have k3 := mul_le_mul_of_nonneg_left ((fam_sum_sq_le (v - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hv.near 2)) (show 0 ≤ 3 * Z₁ ^ 2 by positivity)
    refine (add_le_add (add_le_add k1 k2) k3).trans ?_
    -- the numbers
    set E := Real.exp (-(c' * L ^ (1 / 20 : ℝ))) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hX20 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
    have heE : e ≤ E := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hX20))
    have hqE : q₀ ≤ E := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hX20))
    have hE2 : Real.exp (-(c' / 2 * L ^ (1 / 20 : ℝ))) ^ 2 = E := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    set V := Real.exp ((2 * C₀ + 4 * N₀) * X) with hV
    have hV1 : 1 ≤ V := Real.one_le_exp (by positivity)
    have hNX := mul_nonneg hN0 hX0
    have hCX := mul_nonneg hC₀ hX0
    have hZ₀V : Z₀ ^ 2 ≤ V := by
      have k4 : Z₀ ^ 2 = Real.exp (2 * (C₀ * X)) := by rw [hZ₀, ← Real.exp_nat_mul]; norm_num
      rw [k4]; exact Real.exp_le_exp.2 (by linarith)
    have hZ₁V : Z₁ ^ 2 ≤ 64 * B₀ ^ 2 * V := by
      have k4 : Z₁ ^ 2 = 64 * B₀ ^ 2 * Real.exp (4 * (N₀ * X)) := by
        rw [hZ₁, mul_pow, mul_pow, ← Real.exp_nat_mul]
        rw [show ((2 : ℕ) : ℝ) * (2 * N₀ * X) = 4 * (N₀ * X) by push_cast; ring]; norm_num
      rw [k4]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    rw [mul_pow q (Real.exp (-(c' / 2 * L ^ (1 / 20 : ℝ)))), hE2]
    exact move_arith hq₀0.le he0.le hE0.le heE hqE hV1 hZ₀V hZ₁V hnum
  · have h1 := hmain L' 𝒯 𝒯₁ θ (I.ι w) κ' (𝒩 w) (𝒩₁ w) n p t a F b' (u w) (𝒟.ends T (I.ι w) (u w)) hLL hLL' hfit hfit₁ hθ (hcard w) hn hst ha hF hb' fun hn0 => hends w ⟨p.fac ⟨0, hn0⟩⟩
    set d := 𝒟.ends T (I.ι w) ((v - u) w) with hd
    have hdn : ‖d‖ ≤ ‖(v - u) w‖ := ends_norm_le 𝒟 _ _
    have e1 : 𝒟.ends T (I.ι w) (v w) = 𝒟.ends T (I.ι w) (u w) + d := by
      rw [hd, ← map_add, lp.coeFn_sub, Pi.sub_apply, add_sub_cancel]
    have Nt := hT.row _ _ t _ (cov_cells hT.cov p hfit hn) hst
    have h2 : ‖Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell d))‖ ≤ 4 * ‖d‖ := by
      have k1 := readH_norm Nt (T.expoN p.base L' a (Em.part p.fac p.cell d))
      rw [Blk.expoN_norm] at k1
      linarith [part_norm hT p hfit hn d]
    have h3 := fineSum_norm Em hT L' hθ hfit₁ (hcard w) hn p hst a d
    have e2 : Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w)))) - fineSum Em N₀ L' θ (𝒩₁ w) p t a (𝒟.ends T (I.ι w) (v w)) =
        (Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell (𝒟.ends T (I.ι w) (u w)))) - fineSum Em N₀ L' θ (𝒩₁ w) p t a (𝒟.ends T (I.ι w) (u w))) +
          (Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell d)) - fineSum Em N₀ L' θ (𝒩₁ w) p t a d) := by
      rw [e1, fineSum_add]; simp only [map_add]; abel
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans ((add_le_add h2 h3).trans ?_)))
    calc _ = (4 + 4 * ((N₀ + 1) * (((N₀ + 1) * Real.exp (2 * X)) ^ N₀))) * ‖d‖ := by ring
      _ ≤ Z₁ * ‖(v - u) w‖ := mul_le_mul hZ₁' hdn (norm_nonneg _) hZ₁0.le

end move

end Steps
end IsingCompleteness
