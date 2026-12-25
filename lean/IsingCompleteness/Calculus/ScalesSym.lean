-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Defs

/-!
# Symbols at the scales between two scales

For a derivative with `b` factors in the positions and `N - b` others the ratio of the sizes at two scales is a power of the ratio of the scales, and the bound `K N A L^{δ N}` is a power too. So at a scale in between one of the two bounds is enough for every `b`. The `2^N` ways to
choose the factors in the positions give the factor `2^N` of the constants.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Scales

/-- The dilation of the positions by the factor `r`. -/
noncomputable def dilPos (r : ℝ) (hr : r ≠ 0) (n : ℕ) : (Fin n → Pt) ≃L[ℝ] (Fin n → Pt) :=
  ContinuousLinearEquiv.piCongrRight fun _ => (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ Graf.V2).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)))

theorem dilPos_apply (r : ℝ) (hr : r ≠ 0) (n : ℕ) (u : Fin n → Pt) (c : Fin n) : dilPos r hr n u c = ((u c).1, (u c).2.1, r • (u c).2.2) := rfl

/-- The derivatives at the scale `r L` are the derivatives at the scale `L` in dilated directions. -/
theorem iter_dil {r : ℝ} (hr : r ≠ 0) (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) (m : Fin N → Fin n → Pt) :
    iteratedFDeriv ℝ N (fun u => F (movePts (r * L) l u)) 0 m = iteratedFDeriv ℝ N (fun u => F (movePts L l u)) 0 fun i => dilPos r hr n (m i) := by
  have h1 : (fun u => F (movePts (r * L) l u)) = (fun u => F (movePts L l u)) ∘ dilPos r hr n := by
    funext u
    simp only [Function.comp_apply]
    congr 1
    funext c
    simp only [movePts, dilPos_apply, smul_smul, mul_comm L r]
  have h2 := (dilPos r hr n).iteratedFDerivWithin_comp_right (fun u => F (movePts L l u)) (s := Set.univ) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) N
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero] at h2
  rw [h1, h2]
  rfl

/-- The part of a direction in the energies and momenta, and the part in the positions. -/
def dirA {n : ℕ} (u : Fin n → Pt) : Fin n → Pt := fun c => ((u c).1, (u c).2.1, 0)

/-- The part of a direction in the positions. -/
def dirB {n : ℕ} (u : Fin n → Pt) : Fin n → Pt := fun c => (0, 0, (u c).2.2)

theorem dirA_add_dirB {n : ℕ} (u : Fin n → Pt) : dirA u + dirB u = u := by
  funext c
  simp [dirA, dirB]

theorem dirA_norm {n : ℕ} (u : Fin n → Pt) : ‖dirA u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun c => le_trans ?_ (norm_le_pi_norm u c)
  simp only [dirA, Prod.norm_def, norm_zero]
  exact max_le (le_max_left _ _) ((max_le (le_max_left _ _) ((norm_nonneg _).trans (le_max_left _ _))).trans (le_max_right _ _))

theorem dirB_norm {n : ℕ} (u : Fin n → Pt) : ‖dirB u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun c => le_trans ?_ (norm_le_pi_norm u c)
  simp only [dirB, Prod.norm_def, norm_zero]
  exact max_le ((norm_nonneg _).trans (le_max_left _ _)) ((max_le ((norm_nonneg _).trans (le_max_left _ _)) (le_max_right _ _)).trans (le_max_right _ _))

theorem dil_dirA {r : ℝ} (hr : r ≠ 0) {n : ℕ} (u : Fin n → Pt) : dilPos r hr n (dirA u) = dirA u := by
  funext c
  rw [dilPos_apply]
  simp [dirA]

theorem dil_dirB {r : ℝ} (hr : r ≠ 0) {n : ℕ} (u : Fin n → Pt) : dilPos r hr n (dirB u) = r • dirB u := by
  funext c
  rw [dilPos_apply]
  simp [dirB]

/-- A derivative with the directions in the positions outside of `s`. -/
theorem iter_split {r : ℝ} (hr : 0 < r) (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) (m : Fin N → Fin n → Pt) (s : Finset (Fin N)) :
    ‖iteratedFDeriv ℝ N (fun u => F (movePts (r * L) l u)) 0 (s.piecewise (fun i => dirA (m i)) fun i => dirB (m i))‖ ≤ r ^ sᶜ.card * symDeriv L N F l * ∏ i, ‖m i‖ := by
  rw [iter_dil hr.ne']
  have h1 : (fun i => dilPos r hr.ne' n (s.piecewise (fun i => dirA (m i)) (fun i => dirB (m i)) i)) =
      fun i => (if i ∈ s then (1 : ℝ) else r) • s.piecewise (fun i => dirA (m i)) (fun i => dirB (m i)) i := by
    funext i
    by_cases hi : i ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, dil_dirA, ite_eq_left hi, one_smul]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, dil_dirB, ite_eq_right hi]
  have h2 : ∏ i : Fin N, (if i ∈ s then (1 : ℝ) else r) = r ^ sᶜ.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext i; simp
  rw [h1, ContinuousMultilinearMap.map_smul_univ, h2, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
  by_cases hi : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]; exact dirA_norm _
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact dirB_norm _

/-- The derivatives at the scale `M`, estimated for every choice of the factors in the positions at one of the two scales. -/
theorem symDeriv_between {L M L' : ℝ} (hL : 0 < L) (hM : 0 < M) (hL' : 0 < L') (a : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) :
    symDeriv M N F l ≤ ∑ s : Finset (Fin N), if (sᶜ.card : ℝ) ≤ a then (M / L) ^ sᶜ.card * symDeriv L N F l else (M / L') ^ sᶜ.card * symDeriv L' N F l := by
  have h0 : ∀ R, 0 ≤ symDeriv R N F l := fun R => norm_nonneg _
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun s _ => ?_) fun m => ?_
  · split_ifs
    · exact mul_nonneg (by positivity) (h0 _)
    · exact mul_nonneg (by positivity) (h0 _)
  have h1 : m = (fun i => dirA (m i)) + fun i => dirB (m i) := by
    funext i; exact (dirA_add_dirB (m i)).symm
  conv_lhs => rw [h1, ContinuousMultilinearMap.map_add_univ]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have e1 : M / L * L = M := div_mul_cancel₀ _ hL.ne'
  have e2 : M / L' * L' = M := div_mul_cancel₀ _ hL'.ne'
  split_ifs
  · have := iter_split (div_pos hM hL) L N F l m s
    rwa [e1] at this
  · have := iter_split (div_pos hM hL') L' N F l m s
    rwa [e2] at this

/-- One of the two bounds is enough. -/
theorem pow_between {L M L' Q a X X' : ℝ} (hL : 0 < L) (hM : L ≤ M) (hM' : M ≤ L') (hX : X ≤ Q * L ^ a) (hX' : X' ≤ Q * L' ^ a) (hX0 : 0 ≤ X) (k : ℕ) :
    (if (k : ℝ) ≤ a then (M / L) ^ k * X else (M / L') ^ k * X') ≤ Q * M ^ a := by
  have hM0 : 0 < M := hL.trans_le hM
  have hL'0 : 0 < L' := hM0.trans_le hM'
  have hQ : 0 ≤ Q := by
    have h1 := hX0.trans hX
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hL a)
  have key : ∀ R, 0 < R → (M / R) ^ k ≤ (M / R) ^ a → (M / R) ^ k * (Q * R ^ a) ≤ Q * M ^ a := fun R hR h => by
    have h2 : (M / R) ^ a * R ^ a = M ^ a := by rw [← Real.mul_rpow (by positivity) hR.le, div_mul_cancel₀ _ hR.ne']
    calc (M / R) ^ k * (Q * R ^ a) ≤ (M / R) ^ a * (Q * R ^ a) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = Q * ((M / R) ^ a * R ^ a) := by ring
      _ = _ := by rw [h2]
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans (key L hL ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hL).2 hM) h
  · refine (mul_le_mul_of_nonneg_left hX' (by positivity)).trans (key L' hL'0 ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hL'0).2 hM') (not_le.1 h).le

/-- The sums of the derivatives at the scale `M`. -/
theorem sum_between {ι : Type} (S : Finset ι) {L M L' Q a : ℝ} (hL : 0 < L) (hM : L ≤ M) (hM' : M ≤ L') (N : ℕ) {n : ℕ} (F : ι → (Fin n → Pt) → ℂ) (l : Fin n → Pt)
    (h : ∑ i ∈ S, symDeriv L N (F i) l ≤ Q * L ^ a) (h' : ∑ i ∈ S, symDeriv L' N (F i) l ≤ Q * L' ^ a) : ∑ i ∈ S, symDeriv M N (F i) l ≤ 2 ^ N * Q * M ^ a := by
  have hM0 : 0 < M := hL.trans_le hM
  have hL'0 : 0 < L' := hM0.trans_le hM'
  refine (Finset.sum_le_sum fun i _ => symDeriv_between hL hM0 hL'0 a N (F i) l).trans ?_
  rw [Finset.sum_comm]
  have key : ∀ s ∈ (Finset.univ : Finset (Finset (Fin N))), (∑ i ∈ S, if (sᶜ.card : ℝ) ≤ a then (M / L) ^ sᶜ.card * symDeriv L N (F i) l else (M / L') ^ sᶜ.card * symDeriv L' N (F i) l) ≤ Q * M ^ a := by
    intro s _
    refine le_trans (le_of_eq ?_) (pow_between hL hM hM' h h' (Finset.sum_nonneg fun i _ => norm_nonneg _) sᶜ.card)
    split_ifs
    · rw [Finset.mul_sum]
    · rw [Finset.mul_sum]
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Scales

end IsingCompleteness
