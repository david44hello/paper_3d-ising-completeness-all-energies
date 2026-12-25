-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitWeights

/-!
# The noise, the window functions and the constants of the clusters exist
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

theorem exists_noise : Nonempty Graf.Noise := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ∀ x, b.normed volume x ≠ 0 ↔ |x| < 1 := fun x => by
    rw [← Function.mem_support, b.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs]
  exact ⟨{ den := b.normed volume
           smooth := b.contDiff_normed
           even := fun x => b.normed_neg x
           pos := fun x => by rw [← hs x]; exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (b.nonneg_normed x) h.symm⟩
           nonneg := b.nonneg_normed
           mass := b.integral_normed }⟩

/-- A smooth function on the line with support in `[-1, 1]` whose squares add up to one over the integer translations. -/
noncomputable def win (t : ℝ) : ℝ := Real.sin (Real.pi / 2 * Real.smoothTransition (t + 1)) * Real.cos (Real.pi / 2 * Real.smoothTransition t)

theorem win_smooth : ContDiff ℝ (⊤ : ℕ∞) win := by
  have h : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.smoothTransition (t + 1) := h.comp (contDiff_id.add contDiff_const)
  exact (Real.contDiff_sin.comp (contDiff_const.mul h1)).mul (Real.contDiff_cos.comp (contDiff_const.mul h))

theorem win_eq_zero {t : ℝ} (h : 1 ≤ |t|) : win t = 0 := by
  unfold win
  rcases le_abs.1 h with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1, mul_one, Real.cos_pi_div_two, mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0), mul_zero, Real.sin_zero, zero_mul]

theorem win_sum (t : ℝ) : HasSum (fun k : ℤ => win (t - k) ^ 2) 1 := by
  have h1 : ∑ k ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), win (t - k) ^ 2 = 1 := by
    rw [Finset.sum_pair (by omega)]
    have h2 := Int.floor_le t
    have h3 := Int.lt_floor_add_one t
    push_cast
    unfold win
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - ⌊t⌋ + 1), Real.smoothTransition.zero_of_nonpos (by linarith : t - (⌊t⌋ + 1) ≤ 0),
      show t - (⌊t⌋ + 1) + 1 = t - ⌊t⌋ by ring, mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_zero, one_mul, mul_one]
    exact Real.cos_sq_add_sin_sq _
  rw [← h1]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [win_eq_zero, sq, zero_mul]
  by_contra h4
  obtain ⟨h5, h6⟩ := abs_lt.1 (not_le.1 h4)
  refine hk ?_
  have h7 : k ≤ ⌊t⌋ + 1 := by
    have : (k : ℝ) < ⌊t⌋ + 1 + 1 := by linarith [Int.lt_floor_add_one t]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have h8 : ⌊t⌋ ≤ k := by
    have : (⌊t⌋ : ℝ) < k + 1 := by linarith [Int.floor_le t]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem exists_cut (σ : ℝ) (hσ : 0 < σ) : ∃ Z : Cut, Z.σ = σ := by
  obtain ⟨θ⟩ := exists_noise
  refine ⟨{ θ := θ
            σ := σ
            ϖ := fun x => win (x 0) * win (x 1)
            σ_pos := hσ
            smooth := (win_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul (win_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
            support := fun x hx => ?_
            sum_sq := fun x => ?_ }, rfl⟩
  · by_contra h0
    have h1 : |x 0| < 1 := not_le.1 fun h => h0 (by rw [win_eq_zero h, zero_mul])
    have h2 : |x 1| < 1 := not_le.1 fun h => h0 (by rw [win_eq_zero h, mul_zero])
    have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h4 : x 0 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h1
    have h5 : x 1 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h2
    nlinarith
  · have h1 := (win_sum (x 0)).mul (win_sum (x 1)) ((win_sum (x 0)).summable.mul_of_nonneg (win_sum (x 1)).summable (fun _ => sq_nonneg _) fun _ => sq_nonneg _)
    rw [mul_one] at h1
    rw [← h1.tsum_eq]
    exact tsum_congr fun z => by simp [mul_pow]

/-- **The constants of the clusters.** -/
theorem exists_farH (m Y : ℝ) (hm : 0 < m) (hY : m ≤ Y) : ∃ (Z : Cut) (c C : ℝ), FarH Z m Y c C := by
  obtain ⟨σ₀, c, C, hσ, hc, hC, hg⟩ := Graf.relevant_geometry (m / 2) (2 * Y) (by linarith) (by linarith)
  let M : ℝ := (⌈2 * Y / m⌉₊ : ℝ) + 1
  have hM : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * Y / m⌉₊]
  -- the constants of the merging do not depend on the density, but they are chosen after it
  obtain ⟨Z₀, -⟩ := exists_cut 1 one_pos
  obtain ⟨σ₁, c₁, hσ₁, hc₁, hmg⟩ := Graf.merge Z₀.θ (m / 2) (2 * Y) (by linarith) (by linarith)
  let σ := min σ₀ (σ₁ / M)
  have hσp : 0 < σ := lt_min hσ (by positivity)
  let Z : Cut := { Z₀ with σ := σ, σ_pos := hσp }
  refine ⟨Z, min (min c c₁) 1, max C 1, hm, hY, lt_min (lt_min hc hc₁) one_pos, min_le_right _ _, le_max_right _ _, fun ι _ _ r l a hr hl hs h0 i j => ?_, ?_⟩
  · have h1 := hg ι r Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) a hr Z.σ_pos (min_le_left _ _) ⟨hl, hs⟩ (Graf.relevant_of_weight Z.θ r Z.σ Z.σ_pos _ _ a h0) i j
    have h2 : ∀ i, Graf.pos (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) i = (l i).2.2 := fun i => by
      unfold Graf.pos
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (by linarith [hl i])), one_smul]
    rw [h2, h2] at h1
    exact ⟨fun h => (h1.1 h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le), fun h => (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hr.le).trans (h1.2 h)⟩
  · intro ε hε0 n n' π E k E' k' hπ hE hEs hmer hd
    have hMp : 0 < M := by linarith
    have h3 : M * Z.σ ≤ σ₁ := by
      calc M * σ ≤ M * (σ₁ / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = σ₁ := by field_simp
    refine (hmg (Fin n) (Fin n') π ε (M * Z.σ) E k E' k' hπ hε0 (mul_pos hMp hσp) h3 ⟨hE, hEs⟩ hmer fun i j hij => (hd i j hij).trans ?_).1
    have h4 : min (min c c₁) 1 ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
    have h5 : 0 < min (min c c₁) 1 := lt_min (lt_min hc hc₁) one_pos
    exact mul_le_mul_of_nonneg_right (by linarith) hε0.le

end IsingCompleteness
