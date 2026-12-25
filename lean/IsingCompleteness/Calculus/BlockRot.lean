-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockElem
public import IsingCompleteness.Calculus.BlockSpec

/-!
# Rotations as products of unequal boosts

A rotation by the angle `θ` is a product of four boosts with the rapidities `a, b, β, d`, where `β` may be much larger than `√θ`: then `b` and `d` are of the size `θ / β`, and `a + β` is of the size `θ² / β`. On a vector on which the boosts of rapidity `t` make a difference of the size
`t M`, also after a boost by `β`, the rotation makes a difference of the size `θ M / β`. So no cells are needed for the localization of the angular momentum.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

theorem arsinh_lip (x y : ℝ) : |Real.arsinh x - Real.arsinh y| ≤ |x - y| := by
  set A := Real.arsinh x with hA
  set B := Real.arsinh y with hB
  have h1 : x - y = 2 * Real.cosh ((A + B) / 2) * Real.sinh ((A - B) / 2) := by
    rw [← Real.sinh_arsinh x, ← Real.sinh_arsinh y, ← hA, ← hB]
    have e1 : A = (A + B) / 2 + (A - B) / 2 := by ring
    have e2 : B = (A + B) / 2 - (A - B) / 2 := by ring
    conv_lhs => rw [e1, e2]
    rw [Real.sinh_add, Real.sinh_sub]
    ring_nf
  rw [h1, abs_mul, abs_mul, abs_two, abs_of_pos (Real.cosh_pos _)]
  have h2 : |(A - B) / 2| ≤ |Real.sinh ((A - B) / 2)| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have h3 := Real.one_le_cosh ((A + B) / 2)
  have h4 : |(A - B) / 2| = |A - B| / 2 := by rw [abs_div, abs_two]
  nlinarith [abs_nonneg (Real.sinh ((A - B) / 2))]

/-- Four unequal boosts. -/
theorem rot_unequal (θ β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 4) (hθ : |θ| ≤ β / 4) : ∃ a b d : ℝ, (∀ x, rotMap θ x = boostMap 0 a (boostMap 1 b (boostMap 0 β (boostMap 1 d x)))) ∧
    |b| ≤ |θ| / β ∧ |d| ≤ 4 * |θ| / β ∧ |a + β| ≤ 4 * θ ^ 2 / β := by
  have hθ1 : |θ| ≤ 1 / 16 := by linarith
  have hθ2 : θ ^ 2 ≤ 1 / 256 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hc0 : 0 < Real.cos θ := by linarith
  have hsβ : β ≤ Real.sinh β := Real.self_le_sinh_iff.2 hβ.le
  have hsβ0 : 0 < Real.sinh β := by linarith
  have hchβ : Real.cosh β ≤ 2 := by
    have h1 := Real.cosh_le_exp_half_sq β
    have h2 : Real.exp (β ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      exact le_of_sq_le_sq h4 (by norm_num)
    linarith
  have hshβ : Real.sinh β ≤ 2 * β := by
    have h1 : Real.sinh β - Real.sinh 0 ≤ 2 * (β - 0) := by
      refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 (1 / 4 : ℝ)) Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn (fun y hy => ?_) 0 (by norm_num) β ⟨hβ.le, hβ1⟩ hβ.le
      rw [interior_Icc] at hy
      rw [Real.deriv_sinh]
      have h2 := Real.cosh_le_exp_half_sq y
      have h3 : Real.exp (y ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by nlinarith [hy.1, hy.2])
      have h4 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      linarith [le_of_sq_le_sq h4 (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using h1
  set σ := Real.sin θ / Real.sinh β with hσ
  have hσb : |σ| ≤ |θ| / β := by
    rw [hσ, abs_div, abs_of_pos hsβ0]
    exact div_le_div₀ (abs_nonneg _) Real.abs_sin_le_abs hβ hsβ
  have hσ1 : |σ| ≤ 1 / 4 := hσb.trans (by rw [div_le_iff₀ hβ]; linarith)
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
  refine ⟨_, Real.arsinh σ, _, fun x => grp_rot_four (Real.arsinh σ) β θ (by rw [Real.sinh_arsinh, hσ, div_mul_cancel₀ _ hsβ0.ne']) hc0 x, (abs_arsinh_le σ).trans hσb, ?_, ?_⟩
  · refine (abs_arsinh_le _).trans ?_
    rw [Real.sinh_arsinh, abs_div, abs_neg, abs_mul, abs_of_pos (Real.cosh_pos β), abs_of_pos hc0, div_le_iff₀ hc0]
    have h1 : |σ| * Real.cosh β ≤ |θ| / β * 2 := mul_le_mul hσb hchβ (Real.cosh_pos _).le (by positivity)
    have h2 : 0 ≤ |θ| / β := by positivity
    have h3 : 4 * |θ| / β = 4 * (|θ| / β) := by ring
    rw [h3]
    nlinarith
  · have h1 : β = Real.arsinh (Real.sinh β) := (Real.arsinh_sinh β).symm
    have h2 : -(Real.cosh (Real.arsinh σ) * Real.sinh β) / Real.cos θ = -(Real.cosh (Real.arsinh σ) * Real.sinh β / Real.cos θ) := by ring
    rw [h2, Real.arsinh_neg, neg_add_eq_sub]
    conv_lhs => rw [h1]
    rw [Real.sinh_arsinh]
    refine (arsinh_lip _ _).trans ?_
    rw [Real.cosh_arsinh]
    set w := √(1 + σ ^ 2) with hw
    have hw1 : 1 ≤ w := by rw [hw]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg σ])
    have hw2 : w ≤ 1 + σ ^ 2 / 2 := by rw [hw]; exact Real.sqrt_one_add_le (by nlinarith [sq_nonneg σ])
    have hc1 := Real.cos_le_one θ
    have h3 : 0 ≤ w * Real.sinh β / Real.cos θ - Real.sinh β := by
      rw [sub_nonneg, le_div_iff₀ hc0]
      nlinarith
    rw [abs_sub_comm, abs_of_nonneg h3]
    have h4 : w * Real.sinh β / Real.cos θ - Real.sinh β = Real.sinh β * ((w - Real.cos θ) / Real.cos θ) := by field_simp
    have h5 : (w - Real.cos θ) / Real.cos θ ≤ σ ^ 2 + θ ^ 2 := by
      rw [div_le_iff₀ hc0]
      nlinarith [sq_nonneg σ, sq_nonneg θ]
    have h6 : σ ^ 2 ≤ θ ^ 2 / β ^ 2 := by
      rw [← sq_abs, ← sq_abs θ, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hσb 2
    have h7 : θ ^ 2 ≤ θ ^ 2 / β ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : β ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg θ]
    rw [h4]
    calc Real.sinh β * ((w - Real.cos θ) / Real.cos θ) ≤ 2 * β * (θ ^ 2 / β ^ 2 + θ ^ 2 / β ^ 2) :=
          mul_le_mul hshβ (h5.trans (add_le_add h6 h7)) (div_nonneg (by linarith) hc0.le) (by positivity)
      _ = 4 * θ ^ 2 / β := by field_simp; ring

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν] [DecidableEq ν] (z : ν → Plane) (i : ν)

/-- The rotation of a cluster as a product of its boosts. -/
theorem elF_rot {θ a b c d : ℝ} (h : ∀ x, rotMap θ x = boostMap 0 a (boostMap 1 b (boostMap 0 c (boostMap 1 d x)))) (x : T.HH ν) :
    (elF T z (i, 5)).op θ x = (elF T z (i, 3)).op a ((elF T z (i, 4)).op b ((elF T z (i, 3)).op c ((elF T z (i, 4)).op d x))) := by
  have h1 : (elG T (z i) 5).op θ = ((elG T (z i) 3).op a).comp (((elG T (z i) 4).op b).comp (((elG T (z i) 3).op c).comp ((elG T (z i) 4).op d))) := by
    simp only [elG_op]
    rw [← T.mot_comp (elz_poin _ _ _) (elz_poin _ _ _), ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp (elz_poin _ _ _)),
      ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp (elz_poin _ _ _)))]
    refine congrArg T.mot (funext fun x => ?_)
    simp only [Function.comp_apply, elz, elm, add_neg_cancel_right, h]
  simp only [elF, facG_op]
  rw [h1, ← atF_comp, ← atF_comp, ← atF_comp]
  rfl

/-- **The difference that a small rotation makes**: `M` is the level of the boosts, `e` the change by their averages, also after a boost by `β`. -/
theorem rot_diff {θ β M e : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 4) (hθ : |θ| ≤ β / 4) (hM : 0 < M) (y : T.HH ν) (h0 : ∀ κ : Fin 6, κ = 3 ∨ κ = 4 → ‖y - smo (spd (elF T z (i, κ)) M⁻¹) 0 y‖ ≤ e)
    (h1 : ‖(elF T z (i, 3)).op β y - smo (spd (elF T z (i, 4)) M⁻¹) 0 ((elF T z (i, 3)).op β y)‖ ≤ e) :
    ‖(elF T z (i, 5)).op θ y - y‖ ≤ 6 * e + 9 * cG 1 * ‖y‖ * (|θ| / β * M) := by
  obtain ⟨a, b, d, hr, hb, hd, ha⟩ := rot_unequal θ β hβ hβ1 hθ
  have hcG := cG_nonneg 1
  have hdiff : ∀ (κ : Fin 6) (t : ℝ) (x : T.HH ν), ‖x - smo (spd (elF T z (i, κ)) M⁻¹) 0 x‖ ≤ e → ‖(elF T z (i, κ)).op t x - x‖ ≤ 2 * e + cG 1 * ‖x‖ * (|t| * M) := fun κ t x hx => by
    have h2 := op_diff (spd (elF T z (i, κ)) M⁻¹) x (M * t)
    have h3 : (spd (elF T z (i, κ)) M⁻¹).op (M * t) = (elF T z (i, κ)).op t := by
      change (elF T z (i, κ)).op (M⁻¹ * (M * t)) = _
      rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    rw [h3, abs_mul, abs_of_pos hM, mul_comm M] at h2
    linarith
  set B0 := (elF T z (i, 3)).op with hB0
  set B1 := (elF T z (i, 4)).op with hB1
  have hsplit : (elF T z (i, 5)).op θ y - y = B0 a (B1 b (B0 β (B1 d y - y))) + (B0 a (B1 b (B0 β y) - B0 β y) + (B0 (a + β) y - y)) := by
    have h4 : B0 (a + β) y = B0 a (B0 β y) := by rw [hB0, (elF T z (i, 3)).add]; rfl
    rw [elF_rot T z i hr, h4]
    simp only [map_sub]
    abel
  rw [hsplit]
  have n1 : ‖B0 a (B1 b (B0 β (B1 d y - y)))‖ ≤ 2 * e + cG 1 * ‖y‖ * (|d| * M) := by
    rw [(elF T z (i, 3)).norm, (elF T z (i, 4)).norm, (elF T z (i, 3)).norm]
    exact hdiff 4 d y (h0 4 (Or.inr rfl))
  have n2 : ‖B0 a (B1 b (B0 β y) - B0 β y)‖ ≤ 2 * e + cG 1 * ‖y‖ * (|b| * M) := by
    rw [(elF T z (i, 3)).norm]
    refine (hdiff 4 b _ h1).trans (le_of_eq ?_)
    rw [hB0, (elF T z (i, 3)).norm]
  have n3 := hdiff 3 (a + β) y (h0 3 (Or.inl rfl))
  have h5 : |a + β| ≤ 4 * (|θ| / β) := by
    refine ha.trans ?_
    have h6 : 4 * θ ^ 2 / β = 4 * (|θ| / β) * |θ| := by rw [← sq_abs]; ring
    rw [h6]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h7 : |d| ≤ 4 * (|θ| / β) := hd.trans (le_of_eq (by ring))
  refine (norm_add_le _ _).trans ((add_le_add n1 ((norm_add_le _ _).trans (add_le_add n2 n3))).trans ?_)
  have h8 : 0 ≤ cG 1 * ‖y‖ := by positivity
  have h9 : (|d| + |b| + |a + β|) * M ≤ 9 * (|θ| / β) * M := mul_le_mul_of_nonneg_right (by linarith) hM.le
  have h10 := mul_le_mul_of_nonneg_left h9 h8
  linarith

/-- The vectors on which the averages of the boosts are the identity up to `e`, after at most `m` motions of a set `G`. -/
def TameB (G : Set (T.HH ν →L[ℂ] T.HH ν)) (M : ℝ) : ℕ → ℝ → T.HH ν → Prop
  | 0, e, y => ∀ κ : Fin 6, κ = 3 ∨ κ = 4 → ‖y - smo (spd (elF T z (i, κ)) M⁻¹) 0 y‖ ≤ e
  | m + 1, e, y => TameB G M m e y ∧ ∀ g ∈ G, TameB G M m e (g y)

variable {T z i}

theorem TameB.sub {G : Set (T.HH ν →L[ℂ] T.HH ν)} {M : ℝ} (m : ℕ) : ∀ {e e' : ℝ} {y y' : T.HH ν}, TameB T z i G M m e y → TameB T z i G M m e' y' → TameB T z i G M m (e + e') (y - y') := by
  induction m with
  | zero =>
    intro e e' y y' h h' κ hκ
    have e1 : y - y' - smo (spd (elF T z (i, κ)) M⁻¹) 0 (y - y') = (y - smo (spd (elF T z (i, κ)) M⁻¹) 0 y) - (y' - smo (spd (elF T z (i, κ)) M⁻¹) 0 y') := by rw [map_sub]; abel
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add (h κ hκ) (h' κ hκ))
  | succ m ih =>
    intro e e' y y' h h'
    refine ⟨ih h.1 h'.1, fun g hg => ?_⟩
    rw [map_sub]
    exact ih (h.2 g hg) (h'.2 g hg)

theorem TameB.zero {G : Set (T.HH ν →L[ℂ] T.HH ν)} {M : ℝ} {m : ℕ} {e : ℝ} {y : T.HH ν} (h : TameB T z i G M m e y) : TameB T z i G M 0 e y := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih h.1

/-- The iterated differences of the rotations. The set `G` contains the boosts by `β` and by the parameters of the rotations. -/
theorem rot_diffs {β M θ₁ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 4) (hM : 0 < M) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ β / 4) {G : Set (T.HH ν →L[ℂ] T.HH ν)} (hG : (elF T z (i, 3)).op β ∈ G)
    (hR : ∀ θ : ℝ, |θ| ≤ θ₁ → (elF T z (i, 5)).op θ ∈ G) (n : ℕ) : ∀ (e : ℝ) (y : T.HH ν), 0 ≤ e → TameB T z i G M (n + 1) e y → ∀ l : List ℝ, l.length = n → (∀ s ∈ l, s ∈ Set.Icc (0 : ℝ) 1) →
      ‖diffs (spd (elF T z (i, 5)) θ₁) l y‖ ≤ (9 * cG 1 * (θ₁ / β * M)) ^ n * ‖y‖ + 12 ^ n * (1 + 9 * cG 1 * (θ₁ / β * M)) ^ n * e := by
  have hcG := cG_nonneg 1
  set q := 9 * cG 1 * (θ₁ / β * M) with hq
  have hq0 : 0 ≤ q := by positivity
  induction n with
  | zero =>
    intro e y he _ l hl _
    rw [List.length_eq_zero_iff.1 hl]
    simp only [diffs, pow_zero, one_mul]
    linarith
  | succ n ih =>
    intro e y he h l hl hs
    obtain ⟨s, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hs1 := hs s (by simp)
    have hθs : |θ₁ * s| ≤ θ₁ := by
      rw [abs_mul, abs_of_nonneg hθ₁, abs_of_nonneg hs1.1]; exact mul_le_of_le_one_right hθ₁ hs1.2
    have hop : (spd (elF T z (i, 5)) θ₁).op s y = (elF T z (i, 5)).op (θ₁ * s) y := rfl
    have h1 : TameB T z i G M (n + 1) (e + e) ((spd (elF T z (i, 5)) θ₁).op s y - y) := by
      rw [hop]; exact TameB.sub _ (h.2 _ (hR _ hθs)) h.1
    have h2 := ih (e + e) _ (by linarith) h1 l' (by simpa using hl) fun s' hs' => hs s' (by simp [hs'])
    have h3 : ‖(spd (elF T z (i, 5)) θ₁).op s y - y‖ ≤ 6 * e + q * ‖y‖ := by
      rw [hop]
      have h4 := rot_diff T z i hβ hβ1 (hθs.trans hθ) hM y h.zero ((h.2 _ hG).zero 4 (Or.inr rfl))
      refine h4.trans ?_
      have h5 : |θ₁ * s| / β * M ≤ θ₁ / β * M := by gcongr
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 9 * cG 1 * ‖y‖)
      rw [hq]; linarith
    have hqn : q ^ n ≤ (1 + q) ^ n := pow_le_pow_left₀ hq0 (by linarith) n
    have h12 : (1 : ℝ) ≤ 12 ^ n := one_le_pow₀ (by norm_num)
    have h1q : 0 ≤ (1 + q) ^ n := by positivity
    calc _ ≤ q ^ n * ‖(spd (elF T z (i, 5)) θ₁).op s y - y‖ + 12 ^ n * (1 + q) ^ n * (e + e) := h2
      _ ≤ q ^ n * (6 * e + q * ‖y‖) + 12 ^ n * (1 + q) ^ n * (e + e) := by gcongr
      _ = q ^ (n + 1) * ‖y‖ + (6 * (q ^ n * e) + 2 * (12 ^ n * ((1 + q) ^ n * e))) := by ring
      _ ≤ q ^ (n + 1) * ‖y‖ + 12 ^ (n + 1) * (1 + q) ^ (n + 1) * e := by
        refine add_le_add le_rfl ?_
        have a1 : q ^ n * e ≤ (1 + q) ^ n * e := mul_le_mul_of_nonneg_right hqn he
        have a2 : (1 + q) ^ n * e ≤ 12 ^ n * ((1 + q) ^ n * e) := le_mul_of_one_le_left (by positivity) h12
        have a3 : 12 ^ n * ((1 + q) ^ n * e) ≤ 12 ^ n * ((1 + q) ^ (n + 1) * e) := by
          have : (1 + q) ^ n ≤ (1 + q) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          gcongr
        calc _ ≤ 8 * (12 ^ n * ((1 + q) ^ (n + 1) * e)) := by linarith
          _ ≤ 12 * (12 ^ n * ((1 + q) ^ (n + 1) * e)) := by
            have : 0 ≤ 12 ^ n * ((1 + q) ^ (n + 1) * e) := by positivity
            linarith
          _ = _ := by ring

/-- **The tail of the rotations.** -/
theorem rot_tail {β M θ₁ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 4) (hM : 0 < M) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ β / 4) {G : Set (T.HH ν →L[ℂ] T.HH ν)} (hG : (elF T z (i, 3)).op β ∈ G)
    (hR : ∀ θ : ℝ, |θ| ≤ θ₁ → (elF T z (i, 5)).op θ ∈ G) (n : ℕ) {e : ℝ} {y : T.HH ν} (he : 0 ≤ e) (h : TameB T z i G M (n + 1) e y) :
    ‖y - smo (spd (elF T z (i, 5)) θ₁) 0 y‖ ≤ (1 + cG 0) * 10 ^ n * ((9 * cG 1 * (θ₁ / β * M)) ^ n * ‖y‖ + 12 ^ n * (1 + 9 * cG 1 * (θ₁ / β * M)) ^ n * e) :=
  tail_of_diffs n fun l hl hs => rot_diffs hβ hβ1 hM hθ₁ hθ hG hR n e y he h l hl hs

end

end Blk

end IsingCompleteness
