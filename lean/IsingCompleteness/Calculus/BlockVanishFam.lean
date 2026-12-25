-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanishDat
public import IsingCompleteness.Calculus.BlockStateGen
public import IsingCompleteness.Calculus.BlockStateFam

/-!
# From one vector to families

The moments of the densities of a matrix of functions have bounded sums over the rows and the columns. So bounds for every member of a family give a bound for the family, by the Schur test. A state is a family of localized vectors.
-/

@[expose] public section

namespace IsingCompleteness.Van
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps Blk BlkSt

/-! ### Sums of moments -/

section
variable {n : ℕ}

/-- The moment of the density of `F`. -/
noncomputable def mF (F : (Fin n → Pt) → ℂ) (k : ℕ) : ℝ := momF F (ContinuousLinearMap.id ℝ (Fin n → BPar)) k

theorem mF_nonneg (F : (Fin n → Pt) → ℂ) (k : ℕ) : 0 ≤ mF F k := momF_nonneg _ _ _

/-- The weight costs powers of the scale of the profile. -/
theorem weight_prof (k j : ℕ) {lam : ℝ} (hl : 1 ≤ lam) (a : Fin n → BPar) : (1 + ‖cL n a‖) ^ k * prof (k + j) lam a ≤ ((1 + ‖cL n‖) * lam) ^ k * prof j lam a := by
  have hl0 : 0 < lam := by linarith
  set t := ‖lam⁻¹ • a‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have ha : ‖a‖ = lam * t := by rw [ht, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  have h1 : 1 + ‖cL n a‖ ≤ (1 + ‖cL n‖) * lam * (1 + t) := by
    have h2 := (cL n).le_opNorm a
    rw [ha] at h2
    have h3 := norm_nonneg (cL n)
    nlinarith [mul_nonneg h3 hl0.le, mul_nonneg hl0.le ht0, mul_nonneg h3 (mul_nonneg hl0.le ht0)]
  have h1t : 0 < 1 + t := by positivity
  have h4 : (1 + t) ^ k * prof (k + j) lam a = prof j lam a := by
    unfold prof
    rw [← ht, Real.rpow_neg h1t.le, Real.rpow_neg h1t.le, Real.rpow_natCast, Real.rpow_natCast, pow_add]
    field_simp
  calc (1 + ‖cL n a‖) ^ k * prof (k + j) lam a ≤ ((1 + ‖cL n‖) * lam * (1 + t)) ^ k * prof (k + j) lam a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 k) (prof_nonneg _ _ _)
    _ = ((1 + ‖cL n‖) * lam) ^ k * ((1 + t) ^ k * prof (k + j) lam a) := by rw [mul_pow]; ring
    _ = _ := by rw [h4]

/-- The sum of the moments of finitely many functions, from a bound of the sum of the densities. -/
theorem sum_mom {J : Type} (s : Finset J) (f : J → (Fin n → Pt) → ℂ) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (hs : ∀ j, HasCompactSupport (f j)) (k : ℕ) {lam B : ℝ} (hl : 1 ≤ lam) (hB : 0 ≤ B)
    (h : ∀ a, ∑ j ∈ s, ‖hatF (f j) a‖ ≤ B * prof (k + (5 * n + 1)) lam a) : ∑ j ∈ s, mF (f j) k ≤ (1 + ‖cL n‖) ^ k * B * profC (Fin n) (5 * n + 1) * lam ^ (k + 5 * n) := by
  have hl0 : 0 < lam := by linarith
  have hp := prof_integrable (ν := Fin n) (M := 5 * n + 1) (by simp) hl0
  have hi := fun j => hatF_mom (hf j) (hs j) (ContinuousLinearMap.id ℝ (Fin n → BPar)) k
  have e1 : ∑ j ∈ s, mF (f j) k = ∫ a, ∑ j ∈ s, (1 + ‖cL n a‖) ^ k * ‖hatF (f j) a‖ := (integral_finsetSum s fun j _ => hi j).symm
  rw [e1]
  refine (integral_mono (integrable_finsetSum s fun j _ => hi j) (hp.const_mul (B * ((1 + ‖cL n‖) * lam) ^ k)) fun a => ?_).trans (le_of_eq ?_)
  · simp only
    rw [← Finset.mul_sum]
    calc (1 + ‖cL n a‖) ^ k * ∑ j ∈ s, ‖hatF (f j) a‖ ≤ (1 + ‖cL n a‖) ^ k * (B * prof (k + (5 * n + 1)) lam a) := mul_le_mul_of_nonneg_left (h a) (by positivity)
      _ = B * ((1 + ‖cL n a‖) ^ k * prof (k + (5 * n + 1)) lam a) := by ring
      _ ≤ B * (((1 + ‖cL n‖) * lam) ^ k * prof (5 * n + 1) lam a) := mul_le_mul_of_nonneg_left (weight_prof k _ hl a) hB
      _ = _ := by ring
  · rw [integral_const_mul, prof_integral _ hl0, Fintype.card_fin, mul_pow, pow_add]
    ring

/-- The constant in the bounds of the moments. -/
noncomputable def momK (R : ℝ) (K : ℕ → ℝ) (n k : ℕ) : ℝ := (1 + ‖cL n‖) ^ k * hatC R K n (k + (5 * n + 1)) * profC (Fin n) (5 * n + 1)

theorem momK_nonneg (R : ℝ) (K : ℕ → ℝ) (n k : ℕ) : 0 ≤ momK R K n k := mul_nonneg (mul_nonneg (by positivity) (hatC_nonneg _ _ _ _)) (profC_nonneg _)

variable {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ}

theorem mom_row (h : IsMat R K lam A z z' F) (hl : 1 ≤ lam) (k : ℕ) (w : W) (s : Finset W') : ∑ w' ∈ s, mF (F w w') k ≤ momK R K n k * A * lam ^ (k + 5 * n) :=
  (sum_mom s (F w) (h.smooth w) (h.compact w) k hl (mul_nonneg (hatC_nonneg _ _ _ _) h.amp) fun a => h.hat_row _ w s a).trans (le_of_eq (by unfold momK; ring))

theorem mom_col (h : IsMat R K lam A z z' F) (hl : 1 ≤ lam) (k : ℕ) (w' : W') (s : Finset W) : ∑ w ∈ s, mF (F w w') k ≤ momK R K n k * A * lam ^ (k + 5 * n) :=
  (sum_mom s (fun w => F w w') (fun w => h.smooth w w') (fun w => h.compact w w') k hl (mul_nonneg (hatC_nonneg _ _ _ _) h.amp) fun a => h.hat_col _ w' s a).trans (le_of_eq (by unfold momK; ring))

theorem mom_le (h : IsMat R K lam A z z' F) (hl : 1 ≤ lam) (k : ℕ) (w : W) (w' : W') : mF (F w w') k ≤ momK R K n k * A * lam ^ (k + 5 * n) := by
  have := mom_row h hl k w {w'}
  rwa [Finset.sum_singleton] at this

end

/-! ### The Schur test for numbers -/

section
variable {W W' : Type}

theorem schur_real {b : W → W' → ℝ} {B Q : ℝ} (hb0 : ∀ w w', 0 ≤ b w w') (hB : 0 ≤ B) (hr : ∀ w, ∀ s : Finset W', ∑ w' ∈ s, b w w' ≤ B) (hc : ∀ w', ∀ s : Finset W, ∑ w ∈ s, b w w' ≤ B)
    {a : W → ℝ} (ha : ∀ w, 0 ≤ a w) (hQ : 0 ≤ Q) (haQ : ∀ s : Finset W, ∑ w ∈ s, a w ^ 2 ≤ Q ^ 2) :
    (∀ w', Summable fun w => b w w' * a w) ∧ ∀ s' : Finset W', ∑ w' ∈ s', (∑' w, b w w' * a w) ^ 2 ≤ (B * Q) ^ 2 := by
  have h1 : ∀ w, a w ≤ Q := fun w => by
    have := haQ {w}
    rw [Finset.sum_singleton] at this
    exact le_of_sq_le_sq this hQ
  have hs : ∀ w', Summable fun w => b w w' * a w := fun w' => by
    refine summable_of_sum_le (c := B * Q) (fun w => mul_nonneg (hb0 w w') (ha w)) fun s => ?_
    calc ∑ w ∈ s, b w w' * a w ≤ ∑ w ∈ s, b w w' * Q := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h1 w) (hb0 w w')
      _ = (∑ w ∈ s, b w w') * Q := by rw [Finset.sum_mul]
      _ ≤ B * Q := mul_le_mul_of_nonneg_right (hc w' s) hQ
  refine ⟨hs, fun s' => ?_⟩
  refine le_of_tendsto' (tendsto_finsetSum s' fun w' _ => (hs w').hasSum.pow 2) fun X => ?_
  have hn : ∀ w w', ‖((b w w' : ℝ) : ℂ)‖ = b w w' := fun w w' => by rw [Complex.norm_real, Real.norm_of_nonneg (hb0 w w')]
  have h2 := schur_num (f := fun w w' => ((b w w' : ℝ) : ℂ)) hB (fun w s => by simp only [hn]; exact hr w s) (fun w' s => by simp only [hn]; exact hc w' s) X s' fun w => ((a w : ℝ) : ℂ)
  have e1 : ∀ w', ‖∑ w ∈ X, ((b w w' : ℝ) : ℂ) * ((a w : ℝ) : ℂ)‖ ^ 2 = (∑ w ∈ X, b w w' * a w) ^ 2 := fun w' => by
    have : ∑ w ∈ X, ((b w w' : ℝ) : ℂ) * ((a w : ℝ) : ℂ) = ((∑ w ∈ X, b w w' * a w : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ w, ‖((a w : ℝ) : ℂ)‖ ^ 2 = a w ^ 2 := fun w => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e1, e2] at h2
  refine h2.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (haQ X) (by positivity)

variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ}

/-- **Bounds for the members give a bound for the family.** -/
theorem fam_schur (y : T.Fam (Idx.pts W' n)) (t : W → W' → T.HH (Fin n)) (ht : ∀ w', HasSum (fun w => t w w') (y w')) {b : W → W' → ℝ} {B Q : ℝ} (hb0 : ∀ w w', 0 ≤ b w w') (hB : 0 ≤ B)
    (hr : ∀ w, ∀ s : Finset W', ∑ w' ∈ s, b w w' ≤ B) (hc : ∀ w', ∀ s : Finset W, ∑ w ∈ s, b w w' ≤ B) {a : W → ℝ} (ha : ∀ w, 0 ≤ a w) (hQ : 0 ≤ Q) (haQ : ∀ s : Finset W, ∑ w ∈ s, a w ^ 2 ≤ Q ^ 2)
    (hta : ∀ w w', ‖t w w'‖ ≤ b w w' * a w) : ‖y‖ ≤ B * Q := by
  obtain ⟨h1, h2⟩ := schur_real hb0 hB hr hc ha hQ haQ
  refine fam_norm_le (mul_nonneg hB hQ) fun s => le_trans (Finset.sum_le_sum fun w' _ => ?_) (h2 s)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h3 : ‖∑' w, t w w'‖ ≤ ∑' w, b w w' * a w := tsum_of_norm_bounded (h1 w').hasSum fun w => hta w w'
  rwa [(ht w').tsum_eq] at h3

end

/-! ### The members of a state -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- A state is close to a family of localized vectors. -/
theorem state_lev {W : Type} {n : ℕ} {z : W → Fin n → Plane} {c L Y q ρ : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) {v : T.Fam (Idx.pts W n)} (h : IsState Em c L Y q (ptReg z ρ) v) :
    ∃ (u : T.Fam (Idx.pts W n)) (N : W → ℝ), (∀ w, Lev (ι := Fin n) Em (z w) Y ρ (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * N w) (N w) (u w)) ∧ ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧
      (∀ w, 0 ≤ N w) ∧ ∀ s : Finset W, ∑ w ∈ s, N w ^ 2 ≤ (4 * q) ^ 2 := by
  obtain ⟨u, hu, hvu, hun, htl⟩ := state_approx Em hc hL h
  have hq := state_nonneg Em h
  set x := c * L ^ (1 / 20 : ℝ) with hx
  have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let t : W → ℝ := fun w => tl (ι := Fin n) Em (balls (z w) fun _ => ρ) (u w)
  let N : W → ℝ := fun w => ‖u w‖ + Real.exp x * t w
  have ht0 : ∀ w, 0 ≤ t w := fun w => tl_nonneg (ι := Fin n) Em _ _
  have htl' : ∀ s : Finset W, ∑ w ∈ s, t w ^ 2 ≤ 4 * (q * Real.exp (-x)) ^ 2 := htl
  have hN0 : ∀ w, 0 ≤ N w := fun w => add_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (ht0 w))
  refine ⟨u, N, fun w => ⟨(hu w).1, (hu w).2, ?_, le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (ht0 w))⟩, hvu, hN0, fun s => ?_⟩
  · change t w ≤ Real.exp (-x) * (‖u w‖ + Real.exp x * t w)
    rw [mul_add, ← mul_assoc, hex, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  · have h1 : ∀ w ∈ s, N w ^ 2 ≤ 2 * ‖u w‖ ^ 2 + 2 * (Real.exp x ^ 2 * t w ^ 2) := fun w _ => by
      change (‖u w‖ + Real.exp x * t w) ^ 2 ≤ _
      nlinarith [sq_nonneg (‖u w‖ - Real.exp x * t w)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ w ∈ s, ‖u w‖ ^ 2 ≤ (2 * q) ^ 2 := (fam_sum_sq_le u s).trans (pow_le_pow_left₀ (norm_nonneg _) hun 2)
    have h3 : Real.exp x ^ 2 * ∑ w ∈ s, t w ^ 2 ≤ 4 * q ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (htl' s) (by positivity)).trans (le_of_eq ?_)
      calc Real.exp x ^ 2 * (4 * (q * Real.exp (-x)) ^ 2) = 4 * q ^ 2 * (Real.exp (-x) * Real.exp x) ^ 2 := by ring
        _ = 4 * q ^ 2 := by rw [hex]; ring
    linarith

end

/-! ### Uniform constants -/

/-- One constant for all numbers of clusters up to `n₁`. -/
theorem unif_n {P : ℕ → ℝ → ℝ → Prop} (h : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, P n C L) (n₁ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ n ≤ n₁, ∃ C' : ℝ, 0 ≤ C' ∧ C' ≤ C ∧ P n C' L := by
  choose C hC h using h
  refine ⟨∑ n ∈ Finset.range (n₁ + 1), C n, Finset.sum_nonneg fun n _ => hC n, ?_⟩
  have h1 : ∀ᶠ L : ℝ in atTop, ∀ n ∈ Finset.range (n₁ + 1), P n (C n) L := (Filter.eventually_all_finset _).2 fun n _ => h n
  filter_upwards [h1] with L hL n hn
  have hm : n ∈ Finset.range (n₁ + 1) := Finset.mem_range.2 (by omega)
  exact ⟨C n, hC n, Finset.single_le_sum (f := C) (fun i _ => hC i) hm, hL n hm⟩

/-- One bound for the constants of the moments. -/
theorem unif_mom (R : ℝ) (K : ℕ → ℝ) (n₁ k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ n₁, momK R K n k ≤ B :=
  ⟨∑ n ∈ Finset.range (n₁ + 1), momK R K n k, Finset.sum_nonneg fun n _ => momK_nonneg _ _ _ _, fun n hn =>
    Finset.single_le_sum (f := fun n => momK R K n k) (fun i _ => momK_nonneg _ _ _ _) (Finset.mem_range.2 (by omega))⟩

/-! ### The operators of a matrix on localized vectors -/

section
variable {S : ScalingSequence} (T : ScalingLimit S) {n : ℕ} {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ}

/-- The data of an entry of a matrix. -/
noncomputable def entD (h : IsMat R K lam A z z' F) (w : W) (w' : W') : Dat (Quant.Par n) (Bd (T.HH (Fin n))) := datL (T.HH (Fin n)) (h.smooth w w') (h.compact w w') (ContinuousLinearMap.id ℝ _)

theorem entD_op (h : IsMat R K lam A z z' F) (w : W) (w' : W') (y : Fin n → Plane) {L : ℝ} (hL : L ≠ 0) (x : T.HH (Fin n)) : (entD T h w w').op (Gam T y L hL) x = T.quant y L (F w w') x := by
  rw [entD, op_datL, quant_spec T (h.hat_integrable w w')]; rfl

theorem entD_comm (h : IsMat R K lam A z z' F) (w : W) (w' : W') (y : Fin n → Plane) {L : ℝ} (hL : L ≠ 0) : (entD T h w w').Comm (Gam T y L hL) := comm_datL _ _ _ y L hL

theorem entD_mom (h : IsMat R K lam A z z' F) (w : W) (w' : W') (k : ℕ) : (entD T h w w').momN k ≤ mF (F w w') k := mom_datL _ _ _ _ k

theorem sym_id (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {f : (Fin n → Pt) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (l : Quant.Par n) :
    (datL X hf hs (ContinuousLinearMap.id ℝ (Fin n → BPar))).sym l = f (eP (Fin n) l) • (1 : Bd X) :=
  sym_datL X hf hs (ContinuousLinearMap.id ℝ (Fin n → BPar)) (Λ := id) (fun _ _ => rfl) l

theorem entD_sym (h : IsMat R K lam A z z' F) (w : W) (w' : W') (l : Quant.Par n) : (entD T h w w').sym l = F w w' (eP (Fin n) l) • (1 : Bd (T.HH (Fin n))) :=
  sym_id (T.HH (Fin n)) (h.smooth w w') (h.compact w w') l

theorem eP_cont (n : ℕ) : Continuous (eP (Fin n)) := (eP (Fin n)).toLinearMap.continuous_of_finiteDimensional

theorem entD_van (h : IsMat R K lam A z z' F) (w : W) (w' : W') {l : Quant.Par n} (hl : ∀ᶠ l' in nhds (eP (Fin n) l), F w w' l' = 0) : (entD T h w w').VanAt l := by
  filter_upwards [(eP_cont n).continuousAt.eventually hl] with l' hl'
  rw [entD_sym, hl', zero_smul]

/-- The values of the operator of a matrix. -/
theorem blk_hasSum (h : IsMat R K lam A z z' F) (L : ℝ) (v : T.Fam (Idx.pts W n)) (w' : W') : HasSum (fun w => T.quant (z w) L (F w w') (v w)) ((blkOp T z L F v) w') := by
  obtain ⟨h1, h2⟩ := (blk_apply_aux T (L := L) h).2 v w'
  rw [h2]
  exact h1.of_norm.hasSum

/-- An entry that is zero gives the operator zero. -/
theorem quant_zero (y : Fin n → Plane) (L : ℝ) (h : IsMat R K lam A z z' F) {w : W} {w' : W'} (h0 : F w w' = 0) (x : T.HH (Fin n)) : T.quant y L (F w w') x = 0 := by
  rw [quant_spec T (h.hat_integrable w w'), h0]
  have : ∀ a, hatF (0 : (Fin n → Pt) → ℂ) a = 0 := fun a => by simp [hatF]
  simp [this]

end

end IsingCompleteness.Van
