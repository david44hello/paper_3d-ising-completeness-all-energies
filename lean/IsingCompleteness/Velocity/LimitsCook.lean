-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsStep
public import IsingCompleteness.Velocity.LimitsReal
public import IsingCompleteness.Velocity.LimitsFun

/-!
# The propagation estimate and the method of Cook

`f` is a function of the configuration that does not decrease along the motion. Its values on a controlled vector `u`, corrected by a multiple of `t^{-δ/2}`, are a bounded function that increases in steps of one by at least
`(t + 1)⁻¹ ⟨der f⟩` (`pot_step`). The matrix elements of a symbol whose derivative along the motion is bounded by `der f` change by at most the increments of these functions for the two vectors (`cook_step`).
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-! ### Powers of the time -/

theorem step_h {t τ : ℝ} (ht : 1 ≤ t) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 ≤ τ / (t + τ) ∧ τ / (t + τ) ≤ 1 / t ∧ τ / (t + τ) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) ht0]
    nlinarith
  · rw [div_le_one (by linarith)]
    linarith

theorem pow_step {t τ k : ℝ} (ht : 1 ≤ t) (h0 : 0 ≤ τ) (hk0 : 0 < k) (hk1 : k ≤ 1) :
    k * (τ / (t + τ)) * t ^ (-k) ≤ t ^ (-k) - (t + τ) ^ (-k) ∧ t ^ (-k) - (t + τ) ^ (-k) ≤ τ / (t + τ) * t ^ (-k) := by
  have ht0 : 0 < t := by linarith
  have hts : 0 < t + τ := by linarith
  set h := τ / (t + τ) with hh
  have h2 : 1 - h = t / (t + τ) := by rw [hh]; field_simp; ring
  have h3 : 0 < 1 - h := by rw [h2]; positivity
  have h4 : h ≥ 0 := by positivity
  have h5 : (t + τ) ^ (-k) = (1 - h) ^ k * t ^ (-k) := by
    rw [h2, Real.div_rpow ht0.le hts.le, Real.rpow_neg ht0.le, Real.rpow_neg hts.le]
    have : t ^ k ≠ 0 := (Real.rpow_pos_of_pos ht0 k).ne'
    field_simp
  have h6 : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht0.le _
  have h7 : (1 - h) ^ k ≤ 1 - k * h := by
    have := rpow_one_add_le_one_add_mul_self (s := -h) (by linarith) hk0.le hk1
    calc (1 - h) ^ k = (1 + -h) ^ k := by ring_nf
      _ ≤ 1 + k * -h := this
      _ = _ := by ring
  have h8 : 1 - h ≤ (1 - h) ^ k := by
    have := Real.rpow_le_rpow_of_exponent_ge h3 (by linarith : 1 - h ≤ 1) hk1
    rwa [Real.rpow_one] at this
  rw [h5]
  constructor <;> nlinarith

/-- Small terms, in units of `(t + 1)⁻¹ t^{-δ/2}`. -/
theorem small_terms (P : CalcParam) {t : ℝ} (ht : 1 ≤ t) : (1 / (t + 1)) ^ 2 ≤ 1 / (t + 1) * t ^ (-(P.δ / 2)) ∧ t ^ (-(3 / 2) : ℝ) ≤ 2 * (1 / (t + 1)) * t ^ (-(P.δ / 2)) ∧ t ^ (-(3 / 2) : ℝ) ≤ 1 / t ∧
    t ^ (-(3 / 2) : ℝ) ≤ t ^ (-(P.δ / 2)) ∧ 0 ≤ t ^ (-(P.δ / 2)) ∧ t ^ (-(P.δ / 2)) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hδ := delta_le P
  have hδ0 := P.δ_pos
  have h1 : t⁻¹ ≤ t ^ (-(P.δ / 2)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h2 : 1 / (t + 1) ≤ t⁻¹ := by rw [one_div]; exact inv_anti₀ ht0 (by linarith)
  have h3 : 0 < 1 / (t + 1) := by positivity
  have h4 : t⁻¹ ≤ 2 * (1 / (t + 1)) := by
    rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ ht0 (by linarith)]
    linarith
  have h5 : t ^ (-(3 / 2) : ℝ) = t⁻¹ * t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
    norm_num
  have h6 : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-(P.δ / 2)) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h7 : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
  have h8 : 0 ≤ t ^ (-(P.δ / 2)) := Real.rpow_nonneg ht0.le _
  have h9 : t ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h10 : 0 < t⁻¹ := inv_pos.2 ht0
  refine ⟨?_, ?_, ?_, Real.rpow_le_rpow_of_exponent_le ht (by linarith), h8, Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) h3.le
  · rw [h5]
    exact mul_le_mul h4 h6 h7 (by positivity)
  · rw [h5, one_div t]
    exact mul_le_of_le_one_right h10.le h9

/-! ### Linear combinations -/

section
variable {P : CalcParam} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dg_lin (f g k : ∀ n, (Fin n → Pt) → ℝ) (a b : ℝ) : dg ι (fun n l => f n l + (a * g n l + b * k n l)) = fun w z n o t l => dg ι f w z n o t l + ((a : ℂ) * dg ι g w z n o t l + (b : ℂ) * dg ι k w z n o t l) := by
  classical
  funext w z n o t l
  rw [dg_apply w z n o t l, dg_apply w z n o t l, dg_apply w z n o t l, dg_apply w z n o t l]
  split_ifs
  · push_cast; ring
  · ring

theorem dif_dg (h : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ) : dif h (dg ι f) = dg ι fun n l => f n (adv h l) - f n l := by
  classical
  funext w z n o t l
  simp only [dif, advS]
  rw [dg_apply w z n o t l, dg_apply w z n o t l, dg_apply w z n o t (adv h l)]
  split_ifs
  · push_cast; ring
  · ring

theorem VS.sbK {I J : Idx} {Λ : Sym I J} (h : VS P Λ) : ∃ (K : ℕ → ℝ) (E : ℝ), SB P K E P.ε₀ P.ε₂ 1 Λ := by
  obtain ⟨K, E, r, s, h1, h2, h3, h4⟩ := h
  exact ⟨K, E, h4.mono (fun _ => le_rfl) le_rfl h1.le h3.le le_rfl⟩

/-- A linear combination with small coefficients. -/
theorem SB.lin {I J : Idx} {K : ℕ → ℝ} {E r s h a b B : ℝ} {Λ₁ Λ₂ Λ₃ : Sym I J} (h0 : 0 ≤ h) (hB : 1 ≤ B) (ha : |a| ≤ B * h) (hb : |b| ≤ B * h) (h1 : SB P K E r s h Λ₁) (h2 : SB P K E r s 1 Λ₂) (h3 : SB P K E r s 1 Λ₃) :
    SB P (fun N => B * (K N + (K N + K N))) E r s h (fun w z n o t l => Λ₁ w z n o t l + ((a : ℂ) * Λ₂ w z n o t l + (b : ℂ) * Λ₃ w z n o t l)) := by
  have g1 : SB P K E r s (B * h) Λ₁ := h1.mono (fun _ => le_rfl) le_rfl le_rfl le_rfl (by nlinarith)
  have g2 : SB P K E r s (B * h) (fun w z n o t l => (a : ℂ) * Λ₂ w z n o t l) := (h2.smul (a : ℂ)).mono (fun _ => le_rfl) le_rfl le_rfl le_rfl (by rw [Complex.norm_real, Real.norm_eq_abs, mul_one]; exact ha)
  have g3 : SB P K E r s (B * h) (fun w z n o t l => (b : ℂ) * Λ₃ w z n o t l) := (h3.smul (b : ℂ)).mono (fun _ => le_rfl) le_rfl le_rfl le_rfl (by rw [Complex.norm_real, Real.norm_eq_abs, mul_one]; exact hb)
  exact (g1.add (g2.add g3)).rescale (by linarith) h0

theorem SB.zero {I J : Idx} {K : ℕ → ℝ} {E r s h : ℝ} {Λ : Sym I J} (h0 : 0 ≤ h) (h1 : SB P K E r s 1 Λ) : SB P K E r s h (fun _ _ _ _ _ _ => (0 : ℂ) : Sym I J) where
  amp := h0
  pos := h1.pos
  perm _ _ _ _ _ _ _ := rfl
  smooth _ _ _ _ _ := contDiffOn_const
  bound N w z n o t l _ := by
    rw [iteratedFDeriv_fun_zero]
    simpa using mul_nonneg (h1.pos N) h0
  supp _ _ _ _ _ _ _ h := absurd rfl h
  merge _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  occupied _ _ _ _ _ _ h := absurd rfl h
  sep _ _ _ _ _ _ _ h := absurd rfl h

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {I J : Idx}

theorem Ctrl.smul {c Y' q t₁ : ℝ} {u : T.Fam I} (h : Ctrl Em P c Y' q t₁ u) (a : ℂ) : Ctrl Em P c Y' (‖a‖ * q) t₁ (a • u) := fun t ht => by
  obtain ⟨v, hv, hv'⟩ := h t ht
  refine ⟨a • v, hv.smul a, ?_⟩
  rw [map_smul, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv' (norm_nonneg _)

theorem me_smul (Λ : Sym I J) (t : ℝ) (w : T.Fam J) (u : T.Fam I) (a b : ℝ) : me 𝒞 Λ t ((a : ℂ) • w) ((b : ℂ) • u) = a * b * me 𝒞 Λ t w u := by
  simp only [me, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- The matrix elements of a linear combination. -/
theorem me_lin [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E A₁ A₂ A₃ a b : ℝ) (Λ₁ Λ₂ Λ₃ : Sym I J), SB P K E P.ε₀ P.ε₂ A₁ Λ₁ → SB P K E P.ε₀ P.ε₂ A₂ Λ₂ → SB P K E P.ε₀ P.ε₂ A₃ Λ₃ → ∀ (w : T.Fam J) (u : T.Fam I),
    me 𝒞 (fun w z n o t l => Λ₁ w z n o t l + ((a : ℂ) * Λ₂ w z n o t l + (b : ℂ) * Λ₃ w z n o t l)) t w u = me 𝒞 Λ₁ t w u + (a * me 𝒞 Λ₂ t w u + b * me 𝒞 Λ₃ t w u) := by
  obtain ⟨t1, ht1, h1⟩ := opt_smul' 𝒞 (I := I) (J := J) K
  obtain ⟨t2, ht2, h2⟩ := opt_add' 𝒞 (I := I) (J := J) K
  obtain ⟨t3, ht3, h3⟩ := opt_add' 𝒞 (I := I) (J := J) fun N => K N + K N
  refine ⟨max t1 (max t2 t3), ht1.trans (le_max_left _ _), fun t ht E A₁ A₂ A₃ a b Λ₁ Λ₂ Λ₃ g1 g2 g3 w u => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  have hB : InBall P t (wide P t I) := inBall_wide (by linarith) I
  have k2 := g2.smul (a : ℂ)
  have k3 := g3.smul (b : ℂ)
  have e1 : opt 𝒞 t (fun w z n o t l => (a : ℂ) * Λ₂ w z n o t l) = (a : ℂ) • opt 𝒞 t Λ₂ := h1 t ht.1 _ E _ _ A₂ a Λ₂ hB le_rfl le_rfl g2
  have e2 : opt 𝒞 t (fun w z n o t l => (b : ℂ) * Λ₃ w z n o t l) = (b : ℂ) • opt 𝒞 t Λ₃ := h1 t ht.1 _ E _ _ A₃ b Λ₃ hB le_rfl le_rfl g3
  have e3 : opt 𝒞 t (fun w z n o t l => (a : ℂ) * Λ₂ w z n o t l + (b : ℂ) * Λ₃ w z n o t l) = opt 𝒞 t (fun w z n o t l => (a : ℂ) * Λ₂ w z n o t l) + opt 𝒞 t (fun w z n o t l => (b : ℂ) * Λ₃ w z n o t l) :=
    h2 t ht.2.1 _ E _ _ _ _ _ _ hB le_rfl le_rfl k2 k3
  have k4 := (k2.mono (fun _ => le_rfl) le_rfl le_rfl le_rfl (le_max_left _ (‖(b : ℂ)‖ * A₃))).add (k3.mono (fun _ => le_rfl) le_rfl le_rfl le_rfl (le_max_right (‖(a : ℂ)‖ * A₂) _))
  have k1 : SB P (fun N => K N + K N) E P.ε₀ P.ε₂ A₁ Λ₁ := g1.mono (fun N => by linarith [g1.pos N]) le_rfl le_rfl le_rfl le_rfl
  have e4 : opt 𝒞 t (fun w z n o t l => Λ₁ w z n o t l + ((a : ℂ) * Λ₂ w z n o t l + (b : ℂ) * Λ₃ w z n o t l)) = opt 𝒞 t Λ₁ + opt 𝒞 t (fun w z n o t l => (a : ℂ) * Λ₂ w z n o t l + (b : ℂ) * Λ₃ w z n o t l) :=
    h3 t ht.2.2 _ E _ _ _ _ _ _ hB le_rfl le_rfl k1 k4
  simp only [me]
  rw [e4, e3, e1, e2]
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]

/-- The matrix elements may be computed with the approximating states. -/
theorem me_approx [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E A : ℝ) (Λ : Sym I J), SB P K E P.ε₀ P.ε₂ A Λ → ∀ (u v : T.Fam I) (w v' : T.Fam J) (q q' : ℝ),
    ‖T.evolF I t u - v‖ ≤ q * t ^ (-(3 / 2) : ℝ) → ‖T.evolF J t w - v'‖ ≤ q' * t ^ (-(3 / 2) : ℝ) → ‖v'‖ ≤ q' → ‖u‖ ≤ 2 * q →
      |me 𝒞 Λ t w u - (⟪v', opt 𝒞 t Λ v⟫_ℂ).re| ≤ C * A * (q * q') * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, t₀, hC, ht₀, h⟩ := me_bound 𝒞 (I := I) (J := J) K
  refine ⟨3 * C, t₀, by positivity, ht₀, fun t ht E A Λ hΛ u v w v' q q' h1 h2 h3 h4 => ?_⟩
  have h5 := (h t ht E A Λ hΛ).1
  have hr : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hA := hΛ.amp
  have hq : 0 ≤ q := by linarith [norm_nonneg u]
  have hq' : 0 ≤ q' := (norm_nonneg _).trans h3
  have e1 : me 𝒞 Λ t w u - (⟪v', opt 𝒞 t Λ v⟫_ℂ).re = (⟪T.evolF J t w - v', opt 𝒞 t Λ (T.evolF I t u)⟫_ℂ + ⟪v', opt 𝒞 t Λ (T.evolF I t u - v)⟫_ℂ).re := by
    rw [me, ← Complex.sub_re]
    congr 1
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [e1]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h6 := (opt 𝒞 t Λ).le_of_opNorm_le h5 (T.evolF I t u)
  have h7 := (opt 𝒞 t Λ).le_of_opNorm_le h5 (T.evolF I t u - v)
  rw [evolF_norm] at h6
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  have g1 : ‖⟪T.evolF J t w - v', opt 𝒞 t Λ (T.evolF I t u)⟫_ℂ‖ ≤ q' * t ^ (-(3 / 2) : ℝ) * (C * A * (2 * q)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h2 (h6.trans (mul_le_mul_of_nonneg_left h4 hCA)) (norm_nonneg _) (by positivity))
  have g2 : ‖⟪v', opt 𝒞 t Λ (T.evolF I t u - v)⟫_ℂ‖ ≤ q' * (C * A * (q * t ^ (-(3 / 2) : ℝ))) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h3 (h7.trans (mul_le_mul_of_nonneg_left h1 hCA)) (norm_nonneg _) hq')
  refine (add_le_add g1 g2).trans (le_of_eq (by ring))

/-- Nonnegative functions have almost nonnegative values. -/
theorem ctrl_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E A : ℝ) (F : ∀ n, (Fin n → Pt) → ℝ), SB P K E P.ε₀ P.ε₂ A (dg ι F) → (∀ n, ∀ l ∈ RS P n, 0 ≤ F n l) →
    ∀ (u : T.Fam (Idx.single ι)) (Y' q t₁ : ℝ), Y' ≤ P.Y → Ctrl Em P c Y' q t₁ u → t₁ ≤ t → -(C * A * q ^ 2 * t ^ (-(P.δ / 2))) ≤ me 𝒞 (dg ι F) t u u := by
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := opt_nonneg 𝒞 (I := Idx.single ι) K c hc
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := me_approx 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  refine ⟨C1 + C2, max t1 t2, by positivity, ht1.trans (le_max_left _ _), fun t ht E A F hF hF0 u Y' q t₁ hY hu ht' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨v, hv, hv'⟩ := hu t ht'
  have ht0 : 1 ≤ t := by linarith
  have g1 := h1 t ht.1 E _ _ A (dg ι F) v Y' q le_rfl le_rfl hF (dg_nonneg hF0) hY (hv.mono_reg (core_sub_wide (by linarith) _))
  have g2 := h2 t ht.2 E A _ hF u v u v q q hv' hv' hv.norm hu.norm_le
  obtain ⟨-, -, -, h3, -, -⟩ := small_terms P ht0
  have h4 : C2 * A * (q * q) * t ^ (-(3 / 2) : ℝ) ≤ C2 * A * (q * q) * t ^ (-(P.δ / 2)) := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hC2 hF.amp) (mul_self_nonneg q))
  have h5 := (abs_le.1 g2).1
  have h6 : (C1 + C2) * A * q ^ 2 * t ^ (-(P.δ / 2)) = C1 * A * q ^ 2 * t ^ (-(P.δ / 2)) + C2 * A * (q * q) * t ^ (-(P.δ / 2)) := by ring
  rw [h6]
  linarith

theorem cs_arith {m m1 m2 x x1 x2 D C1 C2 C3 C4 A q q' r r' : ℝ} (hD : 0 ≤ D) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4) (hA : 0 ≤ A) (hr' : 0 ≤ r') (hr : r ≤ r') (hr0 : 0 ≤ r)
    (k1 : |x| ≤ D * (x1 + x2) + C1 * A * (q + q') ^ 2 * r') (k2 : |m - x| ≤ C2 * A * (q * q') * r) (k3 : |m1 - x1| ≤ C3 * A * (q * q) * r) (k4 : |m2 - x2| ≤ C4 * A * (q' * q') * r) :
    |m| ≤ D * (m1 + m2) + (2 * C1 + C2 + D * (C3 + C4)) * A * (q ^ 2 + q' ^ 2) * r' := by
  have e0 : 0 ≤ q ^ 2 + q' ^ 2 := by positivity
  have e1 : (q + q') ^ 2 ≤ 2 * (q ^ 2 + q' ^ 2) := by nlinarith [sq_nonneg (q - q')]
  have e2 : q * q' ≤ q ^ 2 + q' ^ 2 := by nlinarith [sq_nonneg (q - q')]
  have e3 : q * q ≤ q ^ 2 + q' ^ 2 := by nlinarith [sq_nonneg q']
  have e4 : q' * q' ≤ q ^ 2 + q' ^ 2 := by nlinarith [sq_nonneg q]
  have aux : ∀ C s : ℝ, 0 ≤ C → s ≤ q ^ 2 + q' ^ 2 → C * A * s * r ≤ C * A * (q ^ 2 + q' ^ 2) * r' := fun C s hC hs =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg hC hA)) hr0).trans (mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hC hA) e0))
  have a1 : C1 * A * (q + q') ^ 2 * r' ≤ C1 * A * (2 * (q ^ 2 + q' ^ 2)) * r' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (mul_nonneg h1 hA)) hr'
  have a2 := aux C2 _ h2 e2
  have a3 := aux C3 _ h3 e3
  have a4 := aux C4 _ h4 e4
  have b3 := abs_le.1 k3
  have b4 := abs_le.1 k4
  have b5 : D * (x1 + x2) ≤ D * (m1 + m2 + (C3 * A * (q ^ 2 + q' ^ 2) * r' + C4 * A * (q ^ 2 + q' ^ 2) * r')) := mul_le_mul_of_nonneg_left (by linarith [b3.1, b4.1]) hD
  have b6 := abs_sub_abs_le_abs_sub m x
  have b7 : D * (m1 + m2) + (2 * C1 + C2 + D * (C3 + C4)) * A * (q ^ 2 + q' ^ 2) * r' = D * (m1 + m2 + (C3 * A * (q ^ 2 + q' ^ 2) * r' + C4 * A * (q ^ 2 + q' ^ 2) * r')) + C1 * A * (2 * (q ^ 2 + q' ^ 2)) * r' + C2 * A * (q ^ 2 + q' ^ 2) * r' := by ring
  rw [b7]
  linarith

/-- The Cauchy-Schwarz inequality for controlled vectors. -/
theorem ctrl_cs (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (K : ℕ → ℝ) (E c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (A : ℝ) (p : ∀ n, (Fin n → Pt) → ℝ) (Λ : Sym (Idx.single ι) (Idx.single κ)),
    SB P K E P.ε₀ P.ε₂ A (dg ι p) → SB P K E P.ε₀ P.ε₂ A (dg κ p) → SB P K E P.ε₀ P.ε₂ A Λ → (∀ n, ∀ l ∈ RS P n, 0 ≤ p n l) → (∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ≤ p n l) →
      ∀ (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) (Y' q q' t₁ t₂ : ℝ), Y' ≤ P.Y → Ctrl Em P c Y' q t₁ u → Ctrl Em P c Y' q' t₂ w → t₁ ≤ t → t₂ ≤ t →
        |me 𝒞 Λ t w u| ≤ (labels P ι + labels P κ) * (me 𝒞 (dg ι p) t u u + me 𝒞 (dg κ p) t w w) + C * A * (q ^ 2 + q' ^ 2) * t ^ (-(P.δ / 2)) := by
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := opt_cs 𝒞 ι κ K E c hc
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := me_approx 𝒞 (I := Idx.single ι) (J := Idx.single κ) K
  obtain ⟨C3, t3, hC3, ht3, h3⟩ := me_approx 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨C4, t4, hC4, ht4, h4⟩ := me_approx 𝒞 (I := Idx.single κ) (J := Idx.single κ) K
  set D := labels P ι + labels P κ with hD
  have hD1 : 0 ≤ D := by linarith [labels_one P ι, labels_one P κ]
  refine ⟨2 * C1 + C2 + D * (C3 + C4), max t1 (max t2 (max t3 t4)), by positivity, ht1.trans (le_max_left _ _), fun t ht A p Λ g1 g2 g3 hp hΛ u w Y' q q' t₁ t₂ hY hu hw ht' ht'' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨v, hv, hv'⟩ := hu t ht'
  obtain ⟨v₂, hv₂, hv₂'⟩ := hw t ht''
  have ht0 : 1 ≤ t := by linarith
  have k1 := h1 t ht.1 A p Λ v v₂ Y' q q' g1 g2 g3 hp hΛ hY (hv.mono_reg (core_sub_wide (by linarith) _)) (hv₂.mono_reg (core_sub_wide (by linarith) _))
  have k2 := h2 t ht.2.1 E A _ g3 u v w v₂ q q' hv' hv₂' hv₂.norm hu.norm_le
  have k3 := h3 t ht.2.2.1 E A _ g1 u v u v q q hv' hv' hv.norm hu.norm_le
  have k4 := h4 t ht.2.2.2 E A _ g2 w v₂ w v₂ q' q' hv₂' hv₂' hv₂.norm hw.norm_le
  obtain ⟨-, -, -, h5, h6, -⟩ := small_terms P ht0
  exact cs_arith hD1 hC1 hC2 hC3 hC4 g1.amp h6 h5 (Real.rpow_nonneg (by linarith) _) k1 k2 k3 k4

end

end IsingCompleteness.Vel
