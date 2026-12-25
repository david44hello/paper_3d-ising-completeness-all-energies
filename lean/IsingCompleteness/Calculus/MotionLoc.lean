-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionHH

/-!
# States with explicit errors, and one step of a small motion

`St Em ε Y q B v`: the vector `v` of the product of the copies `ι` is orthogonal to the vacuum, has energies at most `Y`, norm at most `q`, and its part outside of the region `B` is at most `ε q`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Elementary bounds -/

theorem poly_exp (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ 4 * Real.exp (-(c * s)) ≤ C * Real.exp (-(c / 2 * s)) := by
  refine ⟨max 1 (24 / (c / 2) ^ 4 * Real.exp (c / 2)), le_max_left _ _, fun s hs => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c / 2 * (1 + s)) (by positivity) 4
  have h1 : (1 + s) ^ 4 ≤ 24 / (c / 2) ^ 4 * Real.exp (c / 2) * Real.exp (c / 2 * s) := by
    rw [mul_assoc, ← Real.exp_add, show c / 2 + c / 2 * s = c / 2 * (1 + s) by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    norm_num [Nat.factorial] at h
    linarith
  calc (1 + s) ^ 4 * Real.exp (-(c * s)) ≤ 24 / (c / 2) ^ 4 * Real.exp (c / 2) * Real.exp (c / 2 * s) * Real.exp (-(c * s)) := by gcongr
    _ = 24 / (c / 2) ^ 4 * Real.exp (c / 2) * Real.exp (-(c / 2 * s)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The error of the two constants theorem in a simple form. -/
theorem two_const_error (a c₀ C₂ : ℝ) (ha : 0 < a) (hc₀ : 0 < c₀) (hC₂ : 0 < C₂) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d P τ : ℝ, 1 ≤ d → 1 ≤ P → |τ| ≤ Real.sqrt d →
    (min 1 (C₂ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(a * d)))) ^ (c₀ / (1 + |τ|)) ≤ C * P * Real.exp (-(c * Real.sqrt d)) := by
  set c₁ := min c₀ 1 with hc₁
  have hc1 : 0 < c₁ := lt_min hc₀ one_pos
  obtain ⟨C₄, hC₄, h4⟩ := poly_exp (a * c₁ / 2) (by positivity)
  refine ⟨(C₂ * 49 + 1) * C₄, a * c₁ / 2 / 2, by positivity, by positivity, fun d P τ hd hP hτ => ?_⟩
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hd
  have hsd : s ^ 2 = d := Real.sq_sqrt (by linarith)
  set X := C₂ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(a * d)) with hX
  have hX0 : 0 < X := by positivity
  set κ := c₁ / (1 + s) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith [min_le_right c₀ 1]
  have hκ' : κ ≤ c₀ / (1 + |τ|) := by
    rw [hκ, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul (min_le_left _ _) (by linarith) (by positivity) hc₀.le
  have hm0 : 0 < min 1 X := lt_min one_pos hX0
  have hZ1 : 1 ≤ (C₂ * 49 + 1) * (1 + s) ^ 4 * P := by
    have h1 : 1 ≤ (1 + s) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ C₂ * 49 + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) hP
  have hXZ : X ≤ (C₂ * 49 + 1) * (1 + s) ^ 4 * P * Real.exp (-(a * d)) := by
    have h1 : (1 + d) ^ 2 ≤ (1 + s) ^ 4 := by
      rw [show (1 + s) ^ 4 = ((1 + s) ^ 2) ^ 2 by ring]
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      nlinarith
    have h2 : C₂ * (49 * (1 + d) ^ 2 * P) ≤ (C₂ * 49 + 1) * (1 + s) ^ 4 * P := by
      calc C₂ * (49 * (1 + d) ^ 2 * P) = C₂ * 49 * (1 + d) ^ 2 * P := by ring
        _ ≤ (C₂ * 49 + 1) * (1 + s) ^ 4 * P := by gcongr; linarith
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hκd : c₁ / 2 * s ≤ d * κ := by
    rw [hκ, ← hsd, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hc1 (show 0 < s by linarith)]
  calc (min 1 X) ^ (c₀ / (1 + |τ|)) ≤ (min 1 X) ^ κ := Real.rpow_le_rpow_of_exponent_ge hm0 (min_le_left _ _) hκ'
    _ ≤ X ^ κ := Real.rpow_le_rpow hm0.le (min_le_right _ _) hκ0.le
    _ ≤ ((C₂ * 49 + 1) * (1 + s) ^ 4 * P * Real.exp (-(a * d))) ^ κ := Real.rpow_le_rpow hX0.le hXZ hκ0.le
    _ = ((C₂ * 49 + 1) * (1 + s) ^ 4 * P) ^ κ * Real.exp (-(a * d)) ^ κ := Real.mul_rpow (by positivity) (Real.exp_pos _).le
    _ ≤ ((C₂ * 49 + 1) * (1 + s) ^ 4 * P) * Real.exp (-(a * c₁ / 2 * s)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact (Real.rpow_le_rpow_of_exponent_le hZ1 hκ1).trans_eq (Real.rpow_one _)
        · rw [← Real.exp_mul]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hκd ha.le
          nlinarith
    _ = (C₂ * 49 + 1) * P * ((1 + s) ^ 4 * Real.exp (-(a * c₁ / 2 * s))) := by ring
    _ ≤ (C₂ * 49 + 1) * P * (C₄ * Real.exp (-(a * c₁ / 2 / 2 * s))) := mul_le_mul_of_nonneg_left (h4 s (by linarith)) (by positivity)
    _ = _ := by ring

section

/-- A bound for all scalar products is a bound of the norm. -/
theorem norm_le_of_inner {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {v : X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : X, ‖x‖ ≤ 1 → ‖⟪x, v⟫_ℂ‖ ≤ C) : ‖v‖ ≤ C := by
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · have h1 := h (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne'])
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_pos h0, sq, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul] at h1
    exact h1

/-- The two constants theorem for a function of size `M`; the constant is the same for all spaces. -/
theorem two_seg_scaled' : ∃ c : ℝ, 0 < c ∧ ∀ (h : ℂ → ℂ) (M x₀ d : ℝ), 0 ≤ M → 0 < x₀ → 2 ≤ d → DifferentiableOn ℂ h {z | 0 < z.re} →
    (∀ z, 0 < z.re → ‖h z‖ ≤ M) → (∀ x : ℝ, 0 < x → ‖h x‖ ≤ x₀ * M) → ∀ t : ℝ, |t| ≤ d → ‖h (1 + t * Complex.I)‖ ≤ (min 1 x₀) ^ (c / (1 + |t|)) * M := by
  obtain ⟨c, hc, H⟩ := two_constants_segment (X := ℂ)
  refine ⟨c, hc, fun h M x₀ d hM hx₀ hd hdiff hb hr t ht => ?_⟩
  have h1 : 0 < (1 + t * Complex.I : ℂ).re := by simp
  rcases hM.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact (hb _ h1).trans_eq h0.symm
  · have h2 := H (fun z => (M : ℂ)⁻¹ • h z) (min 1 x₀) d (lt_min one_pos hx₀) (min_le_left _ _) hd (hdiff.const_smul ((M : ℂ)⁻¹)) (fun z hz => ?_) (fun x hx _ => ?_) t ht
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_comm M] at h2
      exact h2
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_one]
      exact hb z hz
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0]
      rcases min_cases 1 x₀ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · rw [mul_one]; exact hb _ (by simpa using hx)
      · rw [mul_comm]; exact hr x hx

theorem two_seg_scaled : ∃ c : ℝ, 0 < c ∧ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (h : ℂ → X) (M x₀ d : ℝ), 0 ≤ M → 0 < x₀ → 2 ≤ d → DifferentiableOn ℂ h {z | 0 < z.re} →
    (∀ z, 0 < z.re → ‖h z‖ ≤ M) → (∀ x : ℝ, 0 < x → ‖h x‖ ≤ x₀ * M) → ∀ t : ℝ, |t| ≤ d → ‖h (1 + t * Complex.I)‖ ≤ (min 1 x₀) ^ (c / (1 + |t|)) * M := by
  obtain ⟨c, hc, H⟩ := two_seg_scaled'
  refine ⟨c, hc, fun X _ _ h M x₀ d hM hx₀ hd hdiff hb hr t ht => ?_⟩
  refine norm_le_of_inner (mul_nonneg (Real.rpow_nonneg (le_min zero_le_one hx₀.le) _) hM) fun x hx => ?_
  have h1 : ∀ z, ‖⟪x, h z⟫_ℂ‖ ≤ ‖h z‖ := fun z => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  exact H (fun z => ⟪x, h z⟫_ℂ) M x₀ d hM hx₀ hd ((innerSL ℂ x).differentiable.comp_differentiableOn hdiff) (fun z hz => (h1 z).trans (hb z hz)) (fun y hy => (h1 _).trans (hr y hy)) t ht

/-- The same for a strip. -/
theorem two_strip_scaled' : ∃ c : ℝ, 0 < c ∧ ∀ (h : ℂ → ℂ) (M x₀ : ℝ), 0 ≤ M → 0 < x₀ → DifferentiableOn ℂ h {z | |z.re| < 1} →
    (∀ z, |z.re| < 1 → ‖h z‖ ≤ M) → (∀ x : ℝ, |x| < 1 → ‖h x‖ ≤ x₀ * M) → ‖h Complex.I‖ ≤ (min 1 x₀) ^ c * M := by
  obtain ⟨c, hc, _, H⟩ := two_constants_strip (X := ℂ) 1 one_pos
  refine ⟨c, hc, fun h M x₀ hM hx₀ hdiff hb hr => ?_⟩
  rcases hM.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact (hb _ (by simp)).trans_eq h0.symm
  · have h2 := H (fun z => (M : ℂ)⁻¹ • h z) (min 1 x₀) 1 (lt_min one_pos hx₀) (min_le_left _ _) one_pos (hdiff.const_smul ((M : ℂ)⁻¹)) (fun z hz => ?_) (fun x hx => ?_) Complex.I (by simp) (by simp)
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_comm M] at h2
      exact h2
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_one]
      exact hb z hz
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, inv_mul_le_iff₀ h0]
      rcases min_cases 1 x₀ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · rw [mul_one]; exact hb _ (by simpa using hx)
      · rw [mul_comm]; exact hr x hx

theorem two_strip_scaled : ∃ c : ℝ, 0 < c ∧ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (h : ℂ → X) (M x₀ : ℝ), 0 ≤ M → 0 < x₀ → DifferentiableOn ℂ h {z | |z.re| < 1} →
    (∀ z, |z.re| < 1 → ‖h z‖ ≤ M) → (∀ x : ℝ, |x| < 1 → ‖h x‖ ≤ x₀ * M) → ‖h Complex.I‖ ≤ (min 1 x₀) ^ c * M := by
  obtain ⟨c, hc, H⟩ := two_strip_scaled'
  refine ⟨c, hc, fun X _ _ h M x₀ hM hx₀ hdiff hb hr => ?_⟩
  refine norm_le_of_inner (mul_nonneg (Real.rpow_nonneg (le_min zero_le_one hx₀.le) _) hM) fun x hx => ?_
  have h1 : ∀ z, ‖⟪x, h z⟫_ℂ‖ ≤ ‖h z‖ := fun z => (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  exact H (fun z => ⟪x, h z⟫_ℂ) M x₀ hM hx₀ ((innerSL ℂ x).differentiable.comp_differentiableOn hdiff) (fun z hz => (h1 z).trans (hb z hz)) (fun y hy => (h1 _).trans (hr y hy))

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- `v` is a state of size `q` on the region `B` with relative error `ε` and energies at most `Y`. -/
structure St {ι : Type} [Fintype ι] (ε Y q : ℝ) (B : Set (ι × Plane)) (v : T.HH ι) : Prop where
  vac : ⟪T.vacN ι, v⟫_ℂ = 0
  energy : EnergiesIn (T.stepH ι) (Set.Iic Y) v
  norm : ‖v‖ ≤ q
  tail : ‖Em.emb ι v - S.KE ω B (Em.emb ι v)‖ ≤ ε * q

variable {Em}

theorem St.q_nonneg {ι : Type} [Fintype ι] {ε Y q : ℝ} {B : Set (ι × Plane)} {v : T.HH ι} (h : St Em ε Y q B v) : 0 ≤ q := (norm_nonneg _).trans h.norm

theorem St.mono {ι : Type} [Fintype ι] {ε ε' Y Y' q : ℝ} {B B' : Set (ι × Plane)} {v : T.HH ι} (h : St Em ε Y q B v) (hε : ε ≤ ε') (hY : Y ≤ Y') (hB : B ⊆ B') : St Em ε' Y' q B' v :=
  ⟨h.vac, EnergiesIn.mono h.energy (Set.Iic_subset_Iic.2 hY), h.norm, (KE_tail_mono hB _).trans (h.tail.trans (mul_le_mul_of_nonneg_right hε h.q_nonneg))⟩

/-- **(5.1)**: `v = e^{-nH} w`, where `w` is close to a function on a slightly larger region. -/
theorem smooth_back (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n : ℕ) (Y : ℝ) : ∃ C c d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ι : Type) [Fintype ι] (P d ε q : ℝ) (A : Set (ι × Plane)) (v : T.HH ι), d₀ ≤ d → Cov P A → 0 ≤ ε → St Em ε Y q A v →
      ∃ (w : T.HH ι) (f : S.KK ω ι), (T.stepH ι ^ n) w = v ∧ S.KE ω (nbhd d A) f = f ∧ ‖f‖ ≤ C * q ∧ ‖Em.emb ι w - f‖ ≤ C * (ε + P * Real.exp (-(c * Real.sqrt d))) * q := by
  have hm := T.m_pos
  set γ := T.m / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  set Y₁ := max Y γ with hY₁
  obtain ⟨Λ, F, hΛ, hF, hFE⟩ := exists_exp_cutoff γ Y₁ n hγ0 (le_max_right _ _)
  obtain ⟨C, c, d₀, hC, hc, H⟩ := Kql_fun (S := S) (ω := ω) hIn hω (γ / 2) (Y₁ + 1) (by positivity) (by linarith [le_max_right Y γ])
  have hΛ0 : 0 < Λ := by linarith
  have hg := continuous_ofEnergy hF
  have hgb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |ofEnergy F x| ≤ Λ := fun x _ => by
    unfold ofEnergy
    split_ifs
    · rw [abs_zero]; exact hΛ0.le
    · exact gevrey_abs_le hF _
  refine ⟨Λ + C * Λ ^ 3, c / Real.sqrt Λ, max 1 d₀, by nlinarith [pow_pos hΛ0 3], by positivity, le_max_left _ _, fun ι _ P d ε q A v hd hA hε hv => ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hq := hv.q_nonneg
  have hP : 1 ≤ P := hA.1
  let g₀ := funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A (Em.emb ι v))
  have e0 : Em.emb ι (fc (ofEnergy F) (T.stepH ι) v) = funOf F (S.Kheat ω fun _ : ι => 1) (Em.emb ι v) := emb_fc Em hIn hω hg v
  have hnv : ‖Em.emb ι v‖ ≤ q := by rw [LinearIsometry.norm_map]; exact hv.norm
  have hg₀ : ‖g₀‖ ≤ Λ * q := (norm_fc_le (Kheat_one_pos hIn hω) Kheat_one_norm hΛ0.le hgb _).trans (mul_le_mul_of_nonneg_left ((norm_KE_le A _).trans hnv) hΛ0.le)
  refine ⟨fc (ofEnergy F) (T.stepH ι) v, S.KE ω (nbhd d A) g₀, ?_, KE_idem _ _, ?_, ?_⟩
  · rw [← fc_pow stepH_pos, fc_mul (continuous_pow n) hg]
    refine fc_eq_self stepH_pos (energies_gap Em hIn hω hγ0 (by linarith) hv.vac hv.energy) ((continuous_pow n).mul hg) fun E hE => ?_
    unfold ofEnergy
    rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, hFE E ⟨hE.1, hE.2.trans (le_max_left _ _)⟩, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  · refine (norm_KE_le _ _).trans (hg₀.trans (mul_le_mul_of_nonneg_right ?_ hq))
    linarith [mul_pos hC (pow_pos hΛ0 3)]
  · rw [e0]
    have h1 : ‖funOf F (S.Kheat ω fun _ : ι => 1) (Em.emb ι v) - g₀‖ ≤ Λ * (ε * q) := by
      change ‖funOf F (S.Kheat ω fun _ : ι => 1) (Em.emb ι v) - funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A (Em.emb ι v))‖ ≤ _
      rw [← map_sub]
      exact (norm_fc_le (Kheat_one_pos hIn hω) Kheat_one_norm hΛ0.le hgb _).trans (mul_le_mul_of_nonneg_left hv.tail hΛ0.le)
    have h2 := H ι P d Λ F A ((le_max_right _ _).trans hd) hΛ hF hA (Em.emb ι v)
    simp only at h2
    have h3 : Real.sqrt (d / Λ) = Real.sqrt d / Real.sqrt Λ := Real.sqrt_div (by linarith) Λ
    rw [h3, mul_div_assoc', ← div_mul_eq_mul_div] at h2
    calc _ ≤ ‖funOf F (S.Kheat ω fun _ : ι => 1) (Em.emb ι v) - g₀‖ + ‖g₀ - S.KE ω (nbhd d A) g₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Λ * (ε * q) + C * P * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * q := add_le_add h1 (h2.trans (by gcongr))
      _ ≤ (Λ + C * Λ ^ 3) * (ε * q) + (Λ + C * Λ ^ 3) * (P * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * q) := by
          refine add_le_add ?_ ?_
          · gcongr; linarith [mul_pos hC (pow_pos hΛ0 3)]
          · calc C * P * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * q = C * Λ ^ 3 * (P * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * q) := by ring
              _ ≤ _ := by gcongr; linarith
      _ = _ := by ring

/-! ### The evolution in time, with a time for every factor -/

/-- `e^{-i ∑ τ_i H_i}`. -/
noncomputable def evolN (T : ScalingLimit S) {ι : Type} [Fintype ι] (τ : ι → ℝ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U (0, 0, -τ i)

theorem norm_evolN {ι : Type} [Fintype ι] (τ : ι → ℝ) (v : T.HH ι) : ‖evolN T τ v‖ = ‖v‖ := HT.norm_map_of_isometry _ (fun _ => T.U_norm _) v

theorem evolN_comm {ι : Type} [Fintype ι] (τ : ι → ℝ) (v : T.HH ι) : T.stepH ι (evolN T τ v) = evolN T τ (T.stepH ι v) := stepH_comm (fun _ => heat_U 1 zero_le_one _) v

theorem evolN_vac {ι : Type} [Fintype ι] (τ : ι → ℝ) (v : T.HH ι) : ⟪T.vacN ι, evolN T τ v⟫_ℂ = ⟪T.vacN ι, v⟫_ℂ := vac_perp (fun _ => HR.U_vac T _) (fun _ => T.U_norm _) v

/-- The operators `⊗ e^{-(a_i ζ + b_i) H_i}`. -/
noncomputable def heatAB (T : ScalingLimit S) {ι : Type} [Fintype ι] (a b : ι → ℝ) (ζ : ℂ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => heatC T (a i * ζ + b i)

theorem differentiableOn_heatAB {ι : Type} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + b i = 1) (v : T.HH ι) :
    DifferentiableOn ℂ (fun ζ => heatAB T a b ζ v) {z | 0 < z.re} := by
  classical
  let M : ContinuousMultilinearMap ℂ (fun _ : ι => T.H →L[ℂ] T.H) (T.HH ι →L[ℂ] T.HH ι) :=
    (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).mkContinuous 1 fun A => (HT.norm_map_le A).trans_eq (one_mul _).symm
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ => fun i : ι => heatC T (a i * ζ + b i)) {z | 0 < z.re} := differentiableOn_pi.2 fun i ζ hζ => by
    have h0 : 0 < ((a i : ℂ) * ζ + b i).re := by
      have hζ' : 0 < ζ.re := hζ
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      rcases (ha i).eq_or_lt with h | h
      · have := hab i
        rw [← h] at this ⊢
        linarith
      · nlinarith [mul_pos h hζ', hb i]
    obtain ⟨D, hD⟩ := hasDerivAt_heatC (T := T) h0
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (a i : ℂ) * ζ + b i) ζ := by fun_prop
    exact (hD.differentiableAt.comp ζ h2).differentiableWithinAt
  have h2 : Differentiable ℂ (fun A : ι → T.H →L[ℂ] T.H => M A) := fun A => (M.hasStrictFDerivAt A).hasFDerivAt.differentiableAt
  have h3 : DifferentiableOn ℂ (fun ζ : ℂ => M fun i : ι => heatC T (a i * ζ + b i)) {z | 0 < z.re} := h2.comp_differentiableOn h1
  exact h3.clm_apply (differentiableOn_const v)

/-- One sign of the times: the part of the evolved vector outside of a neighborhood. -/
theorem evol_tail_sign (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ι : Type) [Fintype ι] (P d ε q t : ℝ) (τ : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), d₀ ≤ d → Cov P A → 0 ≤ ε → |t| ≤ Real.sqrt d → (∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τ i = a * t) →
      St Em ε Y q A v → ‖Em.emb ι (evolN T τ v) - S.KE ω (nbhd (2 * d) A) (Em.emb ι (evolN T τ v))‖ ≤ C * (ε + P * Real.exp (-(c * Real.sqrt d))) * q := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, H1⟩ := smooth_back (Em := Em) hIn.lattice hω 2 Y
  obtain ⟨C₂, d₂, hC₂, hd₂, H2⟩ := Kql (S := S) (ω := ω) hIn.lattice hω
  obtain ⟨c₀, hc₀, H3⟩ := two_seg_scaled
  obtain ⟨C₃, c₃, hC₃, hc₃, H4⟩ := two_const_error (T.m / 2) c₀ C₂ (by positivity) hc₀ hC₂
  refine ⟨C₁ + C₁ * C₃, min c₁ c₃, max 2 (max d₁ d₂), by nlinarith [mul_pos (show 0 < C₁ by linarith) hC₃], lt_min hc₁ hc₃, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _),
    fun ι _ P d ε q t τ A v hd hA hε ht hτ hv => ?_⟩
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hq := hv.q_nonneg
  have hP : 1 ≤ P := hA.1
  have hs : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  choose a ha hτa using hτ
  let b : ι → ℝ := fun i => 1 - a i
  obtain ⟨w, f, hw, hf, hfn, hwf⟩ := H1 ι P d ε q A v ((le_max_left _ _).trans ((le_max_right _ _).trans hd)) hA hε hv
  have hAb : Bornology.IsBounded (Prod.snd '' nbhd d A) := by
    obtain ⟨_, p, _, hp⟩ := hA.nbhd d (by linarith)
    exact Covered.bounded hp
  obtain ⟨Q, _, hQ, _⟩ := lim_compact Em hIn hω 1 one_pos (nbhd d A) hAb
  have hu : Em.emb ι (Q f) = S.Kheat ω (fun _ => 1) f := by rw [hQ, hf]
  have hun : ‖Q f‖ ≤ C₁ * q := by
    rw [← (Em.emb ι).norm_map, hu]
    exact (norm_Kheat_le _ _).trans hfn
  -- the evolved vector as a value of the analytic function
  have e1 : ∀ x : T.HH ι, evolN T τ (T.stepH ι x) = heatAB T a b (1 + t * Complex.I) x := by
    intro x
    have e : (evolN T τ).comp (T.stepH ι) = heatAB T a b (1 + t * Complex.I) := by
      refine (HT.map_comp _ _).trans (congrArg HT.map (funext fun i => ?_))
      have h1 : heatC T ((a i : ℂ) * (1 + t * Complex.I) + (b i : ℝ)) = heatC T ((τ i : ℝ) * Complex.I + 1) := by
        congr 1
        rw [hτa i]
        simp only [b]
        push_cast
        ring
      have h2 := heatC_add (T := T) (ζ := (τ i : ℝ) * Complex.I) (ζ' := ((1 : ℝ) : ℂ)) (by simp) (by simp)
      rw [heatC_im, heatC_real 1 zero_le_one] at h2
      rw [h2, h1, Complex.ofReal_one]
    exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L x) e
  have hv2 : v = T.stepH ι (T.stepH ι w) := by rw [← hw, pow_two]; rfl
  have hdiff : ‖T.stepH ι w - Q f‖ ≤ C₁ * (ε + P * Real.exp (-(c₁ * Real.sqrt d))) * q := by
    rw [← (Em.emb ι).norm_map, map_sub, emb_step, hu, ← map_sub]
    exact (norm_Kheat_le _ _).trans hwf
  have hre : ∀ {ζ : ℂ}, 0 < ζ.re → ∀ i, 0 ≤ ((a i : ℂ) * ζ + (b i : ℝ)).re := fun {ζ} hζ i => by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    exact add_nonneg (mul_nonneg (ha i).1 hζ.le) (sub_nonneg.2 (ha i).2)
  have hABn : ∀ {ζ : ℂ}, 0 < ζ.re → ∀ x : T.HH ι, ‖heatAB T a b ζ x‖ ≤ ‖x‖ := fun {ζ} hζ x =>
    (ContinuousLinearMap.le_of_opNorm_le _ (norm_map_le_one fun i => norm_heatC_le (hre hζ i)) x).trans_eq (one_mul _)
  have h1I : 0 < (1 + t * Complex.I : ℂ).re := by simp
  set N := nbhd (2 * d) A with hN
  let L : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ _ - S.KE ω N).comp (Em.emb ι).toContinuousLinearMap
  have hL : ∀ x, L x = Em.emb ι x - S.KE ω N (Em.emb ι x) := fun x => rfl
  have hLn : ∀ x, ‖L x‖ ≤ ‖x‖ := fun x => by rw [hL]; exact (norm_sub_KE_le N _).trans_eq (LinearIsometry.norm_map _ _)
  -- the two constants theorem
  have hmain := H3 (S.KK ω ι) (fun ζ => L (heatAB T a b ζ (Q f))) (C₁ * q) (C₂ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * d))) d (by positivity) (by positivity) hd2
    (L.differentiable.comp_differentiableOn (differentiableOn_heatAB (fun i => (ha i).1) (fun i => sub_nonneg.2 (ha i).2) (fun i => add_sub_cancel _ _) (Q f)))
    (fun ζ hζ => (hLn _).trans ((hABn hζ _).trans hun)) (fun x hx => ?_) t (ht.trans hs)
  · have h5 := H4 d P t (by linarith) hP ht
    have h6 : Em.emb ι (evolN T τ v) - Em.emb ι (heatAB T a b (1 + t * Complex.I) (Q f)) = Em.emb ι (heatAB T a b (1 + t * Complex.I) (T.stepH ι w - Q f)) := by
      rw [hv2, e1, ← map_sub, ← map_sub]
    have hmin1 : Real.exp (-(c₁ * Real.sqrt d)) ≤ Real.exp (-(min c₁ c₃ * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
    have hmin2 : Real.exp (-(c₃ * Real.sqrt d)) ≤ Real.exp (-(min c₁ c₃ * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
    calc _ ≤ ‖Em.emb ι (evolN T τ v) - Em.emb ι (heatAB T a b (1 + t * Complex.I) (Q f))‖ + ‖L (heatAB T a b (1 + t * Complex.I) (Q f))‖ := KE_tail_le N _ _
      _ ≤ C₁ * (ε + P * Real.exp (-(c₁ * Real.sqrt d))) * q + C₃ * P * Real.exp (-(c₃ * Real.sqrt d)) * (C₁ * q) := by
          refine add_le_add ?_ (hmain.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
          rw [h6, LinearIsometry.norm_map]
          exact (hABn h1I _).trans hdiff
      _ ≤ C₁ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * q + C₃ * P * Real.exp (-(min c₁ c₃ * Real.sqrt d)) * (C₁ * q) := by gcongr
      _ ≤ C₁ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * q + C₃ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * (C₁ * q) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hC₃.le
      _ = _ := by ring
  · -- real times
    have h7 : ∀ i, 0 ≤ a i * x + b i := fun i => add_nonneg (mul_nonneg (ha i).1 hx.le) (sub_nonneg.2 (ha i).2)
    have h8 : heatAB T a b (x : ℂ) (Q f) = T.heatH (fun i => a i * x + b i) (Q f) := by
      refine congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L (Q f)) (congrArg HT.map (funext fun i => ?_))
      rw [← heatC_real _ (h7 i)]
      push_cast
      rfl
    have h9 : Em.emb ι (heatAB T a b (x : ℂ) (Q f)) = S.Kheat ω (fun i => a i * x + b i + 1) (S.KE ω (nbhd d A) f) := by
      rw [h8, Em.emb_heat ι _ _ h7, hu, hf]
      have := Kheat_add (T := T) hIn.lattice hω (fun i => a i * x + b i) h7 1 f
      rw [Nat.cast_one] at this
      exact this
    have h10 := (H2 ι (49 * (1 + d) ^ 2 * P) d (nbhd d A) ((le_max_right _ _).trans ((le_max_right _ _).trans hd)) (hA.nbhd d (by linarith)) f).1 (fun i => a i * x + b i + 1)
    rw [← h9] at h10
    change ‖Em.emb ι _ - S.KE ω N (Em.emb ι _)‖ ≤ _
    refine (KE_tail_mono (A := nbhd d (nbhd d A)) ?_ _).trans (h10.trans ?_)
    · exact (nbhd_nbhd d d A).trans (nbhd_mono (by linarith) subset_rfl)
    · exact mul_le_mul_of_nonneg_left hfn (by positivity)

end

end IsingCompleteness.Mot
