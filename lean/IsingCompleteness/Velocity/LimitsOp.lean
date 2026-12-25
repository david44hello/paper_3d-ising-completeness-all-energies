-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsState

/-!
# The operators of bounded symbols of the velocities at one time

`opt 𝒞 t Λ` is the operator of `Λ.scaled t` for states on the balls of radius `4 t^{1 + δ}`. The rules come from the properties of the calculus: norms, sums, products, adjoints, positivity, localization, and one step of the
evolution. All constants are uniform in the symbols with given constants.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-- The regions of the states: balls of radius `3 t^{1 + δ}`. -/
def core (P : CalcParam) (t : ℝ) (I : Idx) : Reg I := fun _ => {x | dist x.2 0 ≤ 3 * t ^ (1 + P.δ)}

/-- All regions lie in a ball of radius `16 t^{1 + δ}`. -/
def InBall (P : CalcParam) (t : ℝ) {I : Idx} (B : Reg I) : Prop := ∀ w, B w ⊆ {x | dist x.2 0 ≤ 16 * t ^ (1 + P.δ)}

section
variable {P : CalcParam} {I J J' : Idx}

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have h1 := P.δ_small
  have h2 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by have := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le; linarith)
  nlinarith [P.δ_pos]

theorem inBall_wide {t : ℝ} (ht : 0 ≤ t) (I : Idx) : InBall P t (wide P t I) := fun w x hx => by
  have h1 : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg ht _
  have h2 : dist x.2 0 ≤ 4 * t ^ (1 + P.δ) := hx
  change dist x.2 0 ≤ 16 * t ^ (1 + P.δ)
  linarith

theorem core_sub_wide {t : ℝ} (ht : 0 ≤ t) (I : Idx) (w : I.W) : core P t I w ⊆ wide P t I w := fun x hx => by
  have h1 : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg ht _
  have h2 : dist x.2 0 ≤ 3 * t ^ (1 + P.δ) := hx
  change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
  linarith

theorem inBall_core {t : ℝ} (ht : 0 ≤ t) (I : Idx) : InBall P t (core P t I) := fun w => (core_sub_wide ht I w).trans (inBall_wide ht I w)

theorem inBall_cell {t : ℝ} (ht : 16 * t ^ (1 + P.δ) ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))) {B : Reg I} (h : InBall P t B) : IsCell t B :=
  fun w => ⟨fun _ => 0, fun _ hx => (h w hx).trans ht⟩

theorem inBall_tame {t : ℝ} (ht : 16 * t ^ (1 + P.δ) ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))) {B : Reg I} (h : InBall P t B) (w : I.W) : B w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * t ^ (1 / 100 : ℝ))} :=
  fun _ hx => (h w hx).trans ht

theorem isSym_monoK {K K' : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (hK : ∀ N, K N ≤ K' N) : IsSym P K' L A Ψ := by
  have h1 : ∀ N : ℕ, K N * A * L ^ (P.δ * N) ≤ K' N * A * L ^ (P.δ * N) := fun N =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK N) h.amp) (Real.rpow_nonneg h.scale_pos.le _)
  exact { h with row := fun N w n o l hl s => (h.row N w n o l hl s).trans (h1 N), col := fun N z n t l hl s => (h.col N z n t l hl s).trans (h1 N) }

/-! ### Schur's test -/

theorem schur {α β : Type*} (X : Finset α) (Z : Finset β) (M : α → β → ℂ) (a : α → ℂ) {R : ℝ} (hR : 0 ≤ R) (h1 : ∀ z ∈ Z, ∑ x ∈ X, ‖M x z‖ ≤ R) (h2 : ∀ x ∈ X, ∑ z ∈ Z, ‖M x z‖ ≤ R) :
    ∑ z ∈ Z, ‖∑ x ∈ X, M x z * a x‖ ^ 2 ≤ R ^ 2 * ∑ x ∈ X, ‖a x‖ ^ 2 := by
  have h3 : ∀ z ∈ Z, ‖∑ x ∈ X, M x z * a x‖ ^ 2 ≤ R * ∑ x ∈ X, ‖M x z‖ * ‖a x‖ ^ 2 := fun z hz => by
    have h4 : ‖∑ x ∈ X, M x z * a x‖ ≤ ∑ x ∈ X, ‖M x z‖ * ‖a x‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_mul_le _ _)
    have h5 : (∑ x ∈ X, ‖M x z‖ * ‖a x‖) ^ 2 ≤ (∑ x ∈ X, ‖M x z‖) * ∑ x ∈ X, ‖M x z‖ * ‖a x‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul X (fun _ _ => norm_nonneg _) (fun _ _ => by positivity) fun x _ => by ring
    calc _ ≤ (∑ x ∈ X, ‖M x z‖ * ‖a x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ _ := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 z hz) (Finset.sum_nonneg fun _ _ => by positivity)
  calc _ ≤ ∑ z ∈ Z, R * ∑ x ∈ X, ‖M x z‖ * ‖a x‖ ^ 2 := Finset.sum_le_sum h3
    _ = R * ∑ x ∈ X, (∑ z ∈ Z, ‖M x z‖) * ‖a x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ R * ∑ x ∈ X, R * ‖a x‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (h2 x hx) (by positivity)) hR
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem symDeriv_zero {n : ℕ} (L : ℝ) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv L 0 F l = ‖F l‖ := by
  rw [symDeriv, norm_iteratedFDeriv_zero]
  congr 2
  funext c
  simp [movePts]

theorem isSym_sup {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (h : IsSym P K L A Ψ) (hK : 0 ≤ K 0) : Ψ.SupLE P (K 0 * A) := by
  refine ⟨mul_nonneg hK h.amp, fun n l hl X X' a => ?_⟩
  have hL : L ^ (P.δ * ((0 : ℕ) : ℝ)) = 1 := by simp
  have key := schur (X.sigma fun w => (Finset.univ : Finset (Fin n → I.ι w))) (X'.sigma fun z => (Finset.univ : Finset (Fin n → J.ι z))) (fun x z => Ψ x.1 z.1 n x.2 z.2 l) (fun x => a x.1 x.2)
    (mul_nonneg hK h.amp) (fun z hz => ?_) (fun x hx => ?_)
  · simpa only [Finset.sum_sigma] using key
  · rw [Finset.sum_sigma]
    have := h.col 0 z.1 n z.2 l hl X
    simpa only [symDeriv_zero, hL, mul_one] using this
  · rw [Finset.sum_sigma]
    have := h.row 0 x.1 n x.2 l hl X'
    simpa only [symDeriv_zero, hL, mul_one] using this

end

/-! ### The operators -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {I J J' : Idx}

/-- The operator at the time `t`. -/
noncomputable def opt (t : ℝ) (Λ : Sym I J) : T.Fam I →L[ℂ] T.Fam J := 𝒞.op t (wide P t I) (Λ.scaled t)

/-- What holds for all large times. -/
theorem good_times (P : CalcParam) (r : ℝ) (hr : 0 ≤ r) (E : ℝ) : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 16 * t ^ (1 + P.δ) ≤ Real.exp (2 * t ^ (1 / 100 : ℝ)) ∧ E ≤ t ^ P.δ ∧
    (∀ (I : Idx) (B : Reg I), InBall P t B → IsCell t B) ∧ ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J), InBall P t B → Tame P r t B Ψ := by
  obtain ⟨L₀, hL₀⟩ := Tame.of_ball P r hr
  filter_upwards [eventually_ge_atTop 1, ev_exp (1 + P.δ) 16 two_pos (by norm_num : (0 : ℝ) < 1 / 100), ev_pow P.δ_pos E, eventually_ge_atTop L₀] with t h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun I B hB => inBall_cell h2 hB, fun I J B Ψ hB => hL₀ t h4 I J B Ψ (inBall_tame h2 hB)⟩

theorem image_in {K : ℕ → ℝ} {E r s A t ρ : ℝ} {Λ : Sym I J} (h : SB P K E r s A Λ) (ht : 1 ≤ t) (hρ : 0 ≤ ρ) (hE : E + ρ ≤ t ^ P.δ) (w z n o u l) (hl : Room P.m P.Y (1 / 6) l) (h0 : Λ.scaled t w z n o u l ≠ 0) (i : Fin n) :
    IsingCompleteness.nbhd (ρ * t) {(u i, toPlane (l i).2.2)} ⊆ {x | dist x.2 0 ≤ t ^ (1 + P.δ)} := by
  have ht0 : 0 < t := by linarith
  have h1 := h.supp w z n o u (scl t l) (scl_mem_iff.2 hl) h0 i
  have h2 : ‖(l i).2.2‖ ≤ E * t := by
    have h3 : ‖t⁻¹ • (l i).2.2‖ ≤ E := h1
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0, mul_comm] at h3
  have h4 : dist (toPlane (l i).2.2) 0 ≤ ‖(l i).2.2‖ := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_le (PiLp.norm_apply_le _ 0) (PiLp.norm_apply_le _ 1)
  rintro x ⟨y, hy, hxy⟩
  have h5 : y = toPlane (l i).2.2 := congrArg Prod.snd (mem_singleton_iff.1 hy)
  subst h5
  change dist x.2 0 ≤ t ^ (1 + P.δ)
  have h6 := dist_triangle x.2 (toPlane (l i).2.2) 0
  have h7 : t ^ (1 + P.δ) = t * t ^ P.δ := by rw [Real.rpow_add ht0, Real.rpow_one]
  rw [h7]
  nlinarith

/-- **Norms.** Here the time in the symbol may be larger than the scale, and the regions are arbitrary in a ball. -/
theorem opt_norm' [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ t' ≥ t, ∀ (B : Reg I) (E r s A : ℝ) (Λ : Sym I J), InBall P t B → P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ →
    ‖𝒞.op t B (Λ.scaled t')‖ ≤ C * A := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨C, L₀, hC⟩ := 𝒞.norm_le fun N => M * K N
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨|M * K 0| + |C|, t₀, by positivity, ht₀, fun t h1 t' h2 B E r s A Λ hB hr hs h => ?_⟩
  obtain ⟨⟨h3, -, -, h4⟩, h5⟩ := ht t h1
  have h6 := (hM K E r s A Λ h hr hs t t' h3 h2).1
  have h7 := hC t h5 I J _ A _ B h6 (h4.1 I B hB) (h4.2 I J B _ hB) (isSym_sup h6 (mul_nonneg (by linarith) (h.pos 0)))
  refine h7.trans ?_
  have h8 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by linarith [P.δ_pos])
  have h9 : 0 ≤ t ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  have h10 : C * A * t ^ (-(P.δ / 4)) ≤ |C| * A := by
    calc _ ≤ |C| * A * t ^ (-(P.δ / 4)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h.amp) h9
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg C) h.amp) h8
  have h11 := mul_le_mul_of_nonneg_right (le_abs_self (M * K 0)) h.amp
  linarith

/-- **Sums.** -/
theorem opt_add' [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (B : Reg I) (E r s A A' : ℝ) (Λ Λ' : Sym I J), InBall P t B → P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ → SB P K E r s A' Λ' →
    𝒞.op t B (Sym.scaled (fun w z n o u l => Λ w z n o u l + Λ' w z n o u l) t) = 𝒞.op t B (Λ.scaled t) + 𝒞.op t B (Λ'.scaled t) := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨L₀, hC⟩ := 𝒞.add fun N => M * K N
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨t₀, ht₀, fun t h1 B E r s A A' Λ Λ' hB hr hs h h' => ?_⟩
  obtain ⟨⟨h3, -, -, h4⟩, h5⟩ := ht t h1
  exact hC t h5 B (Λ.scaled t) (Λ'.scaled t) A A' (hM K E r s A Λ h hr hs t t h3 le_rfl).1 (hM K E r s A' Λ' h' hr hs t t h3 le_rfl).1 (h4.1 I B hB) (h4.2 I J B _ hB) (h4.2 I J B _ hB)

theorem opt_smul' [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (B : Reg I) (E r s A : ℝ) (a : ℂ) (Λ : Sym I J), InBall P t B → P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ →
    𝒞.op t B (Sym.scaled (fun w z n o u l => a * Λ w z n o u l) t) = a • 𝒞.op t B (Λ.scaled t) := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨L₀, hC⟩ := 𝒞.smul fun N => M * K N
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨t₀, ht₀, fun t h1 B E r s A a Λ hB hr hs h => ?_⟩
  obtain ⟨⟨h3, -, -, h4⟩, h5⟩ := ht t h1
  exact hC t h5 B a (Λ.scaled t) A (hM K E r s A Λ h hr hs t t h3 le_rfl).1 (h4.1 I B hB) (h4.2 I J B _ hB)

/-- **Products.** -/
theorem opt_comp [Finite I.W] [Finite J.W] [Finite J'.W] (K : ℕ → ℝ) (E c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E' r s r' s' A A' : ℝ) (Λ : Sym I J) (Λ' : Sym J J') (v : T.Fam I) (Y' q : ℝ),
    P.ε₀ ≤ r → P.ε₂ ≤ s → P.ε₀ ≤ r' → P.ε₂ ≤ s' → SB P K E r s A Λ → SB P K E' r' s' A' Λ' → Y' ≤ P.Y → IsState Em c t Y' q (wide P t I) v →
      ‖opt 𝒞 t Λ' (opt 𝒞 t Λ v) - opt 𝒞 t (Λ'.comp Λ) v‖ ≤ C * A * A' * q * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨M', hM1', hM'⟩ := SB.isSym (I := J) (J := J') P
  obtain ⟨C, L₀, hC⟩ := 𝒞.comp (fun N => (M + M') * |K N|) c hc
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le (E + 𝒞.r₀)).and (eventually_ge_atTop L₀))
  refine ⟨|C|, t₀, abs_nonneg C, ht₀, fun t h1 E' r s r' s' A A' Λ Λ' v Y' q hr hs hr' hs' h h' hY hv => ?_⟩
  obtain ⟨⟨h3, -, h6, h4⟩, h5⟩ := ht t h1
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hK : ∀ N, M * K N ≤ (M + M') * |K N| := fun N => mul_le_mul (by linarith) (le_abs_self _) (h.pos N) (by linarith)
  have hK' : ∀ N, M' * K N ≤ (M + M') * |K N| := fun N => mul_le_mul (by linarith) (le_abs_self _) (h.pos N) (by linarith)
  have h7 := hC t h5 I J J' (Λ.scaled t) (Λ'.scaled t) A A' (wide P t I) (wide P t J) v Y' q (isSym_monoK (hM K E r s A Λ h hr hs t t h3 le_rfl).1 hK)
    (isSym_monoK (hM' K E' r' s' A' Λ' h' hr' hs' t t h3 le_rfl).1 hK') (h4.1 I _ (inBall_wide ht0 I)) (h4.1 J _ (inBall_wide ht0 J)) hY hv
    (fun w z n o u l hl h0 _ i => (image_in h h3 𝒞.r₀_pos.le h6 w z n o u l hl h0 i).trans fun x hx => ?_) (h4.2 J J' _ _ (inBall_wide ht0 J))
  · refine h7.trans ?_
    have hA : 0 ≤ A * A' * q * t ^ (-(1 / 2) : ℝ) := mul_nonneg (mul_nonneg (mul_nonneg h.amp h'.amp) hv.q_nonneg) (Real.rpow_nonneg ht0 _)
    calc _ = C * (A * A' * q * t ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ |C| * (A * A' * q * t ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self C) hA
      _ = _ := by ring
  · have h8 : dist x.2 0 ≤ t ^ (1 + P.δ) := hx
    have h9 : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg ht0 _
    change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
    linarith

/-- **Adjoints.** -/
theorem opt_adj [Finite I.W] [Finite J.W] (K : ℕ → ℝ) (E c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (r s A : ℝ) (Λ : Sym I J) (v : T.Fam I) (b : T.Fam J) (Y' q : ℝ),
    P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ → Y' ≤ P.Y → IsState Em c t Y' q (wide P t I) v →
      ‖⟪b, opt 𝒞 t Λ v⟫_ℂ - ⟪opt 𝒞 t Λ.adj b, v⟫_ℂ‖ ≤ C * A * q * ‖b‖ * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨C, L₀, hC⟩ := 𝒞.adj (fun N => M * K N) c hc
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le (E + 𝒞.r₀)).and (eventually_ge_atTop L₀))
  refine ⟨|C|, t₀, abs_nonneg C, ht₀, fun t h1 r s A Λ v b Y' q hr hs h hY hv => ?_⟩
  obtain ⟨⟨h3, -, h6, h4⟩, h5⟩ := ht t h1
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have h7 := hC t h5 I J (Λ.scaled t) A (wide P t I) (wide P t J) v b Y' q (hM K E r s A Λ h hr hs t t h3 le_rfl).1
    (h4.1 I _ (inBall_wide ht0 I)) (h4.1 J _ (inBall_wide ht0 J)) hY hv
    (fun w z n o u l hl h0 _ i => (image_in h h3 𝒞.r₀_pos.le h6 w z n o u l hl h0 i).trans fun x hx => ?_) (h4.2 J I _ _ (inBall_wide ht0 J))
  · refine h7.trans ?_
    have hA : 0 ≤ A * q * ‖b‖ * t ^ (-(1 / 2) : ℝ) := mul_nonneg (mul_nonneg (mul_nonneg h.amp hv.q_nonneg) (norm_nonneg b)) (Real.rpow_nonneg ht0 _)
    calc _ = C * (A * q * ‖b‖ * t ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ |C| * (A * q * ‖b‖ * t ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self C) hA
      _ = _ := by ring
  · have h8 : dist x.2 0 ≤ t ^ (1 + P.δ) := hx
    have h9 : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg ht0 _
    change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
    linarith

/-- **Positivity.** -/
theorem opt_nonneg [Finite I.W] (K : ℕ → ℝ) (c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E r s A : ℝ) (Λ : Sym I I) (v : T.Fam I) (Y' q : ℝ),
    P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ → Λ.Nonneg P → Y' ≤ P.Y → IsState Em c t Y' q (wide P t I) v → -(C * A * q ^ 2 * t ^ (-(P.δ / 2))) ≤ (⟪v, opt 𝒞 t Λ v⟫_ℂ).re := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := I) P
  obtain ⟨C, L₀, hC⟩ := 𝒞.nonneg (fun N => M * K N) c hc
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and (eventually_ge_atTop L₀))
  refine ⟨|C|, t₀, abs_nonneg C, ht₀, fun t h1 E r s A Λ v Y' q hr hs h hpos hY hv => ?_⟩
  obtain ⟨⟨h3, -, -, h4⟩, h5⟩ := ht t h1
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have h7 := hC t h5 I (Λ.scaled t) A (wide P t I) v Y' q (hM K E r s A Λ h hr hs t t h3 le_rfl).1 (h4.1 I _ (inBall_wide ht0 I)) (h4.2 I I _ _ (inBall_wide ht0 I)) hY hv
    fun n l hl X a => hpos n (scl t l) (scl_mem_iff.2 hl) X a
  refine le_trans (neg_le_neg ?_) h7
  have hA : 0 ≤ A * q ^ 2 * t ^ (-(P.δ / 2)) := mul_nonneg (mul_nonneg h.amp (sq_nonneg q)) (Real.rpow_nonneg ht0 _)
  calc _ = C * (A * q ^ 2 * t ^ (-(P.δ / 2))) := by ring
    _ ≤ |C| * (A * q ^ 2 * t ^ (-(P.δ / 2))) := mul_le_mul_of_nonneg_right (le_abs_self C) hA
    _ = _ := by ring

/-- **The image is a state on a small ball**, up to a small vector. -/
theorem opt_state [Finite I.W] [Finite J.W] (K : ℕ → ℝ) (E c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (r s A : ℝ) (Λ : Sym I J) (v : T.Fam I) (Y' q : ℝ),
    P.ε₀ ≤ r → P.ε₂ ≤ s → SB P K E r s A Λ → 0 ≤ Y' → Y' ≤ P.Y → IsState Em c t Y' q (wide P t I) v →
      ∃ x : T.Fam J, IsState Em c' t (2 * Y') (C * A * q) (fun _ => {x | dist x.2 0 ≤ 2 * t ^ (1 + P.δ)}) x ∧ ‖opt 𝒞 t Λ v - x‖ ≤ C * A * q / t := by
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨c', hc', hC'⟩ := 𝒞.localize (fun N => M * K N) c hc
  obtain ⟨C, L₀, hC⟩ := hC' 1
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le (|E| + 𝒞.r₀)).and ((eventually_ge_atTop L₀).and (eventually_ge_atTop (Real.exp 1))))
  refine ⟨c', hc', |C|, t₀, abs_nonneg C, ht₀, fun t h1 r s A Λ v Y' q hr hs h hY0 hY hv => ?_⟩
  obtain ⟨⟨h3, -, h6, h4⟩, h5, h8⟩ := ht t h1
  have ht0 : (0 : ℝ) < t := by linarith
  have h6' : E + 𝒞.r₀ ≤ t ^ P.δ := by linarith [le_abs_self E]
  have h9 : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg ht0.le _
  let B' : Reg J := fun _ => {x | dist x.2 0 ≤ t ^ (1 + P.δ)}
  have hB' : InBall P t B' := fun w x hx => by
    have : dist x.2 0 ≤ t ^ (1 + P.δ) := hx
    change dist x.2 0 ≤ 16 * t ^ (1 + P.δ)
    linarith
  have hin : ∀ w z n o u l, Room P.m P.Y (1 / 6) l → Λ.scaled t w z n o u l ≠ 0 → InReg (IsingCompleteness.nbhd (𝒞.r₀ * t) (wide P t I w)) o l → InReg (B' z) u l := fun w z n o u l hl h0 _ i =>
    image_in h h3 𝒞.r₀_pos.le h6' w z n o u l hl h0 i ⟨toPlane (l i).2.2, rfl, by rw [dist_self]; exact mul_nonneg 𝒞.r₀_pos.le ht0.le⟩
  obtain ⟨u, h7, h7'⟩ := hC t h5 I J (Λ.scaled t) A (wide P t I) B' v Y' q (hM K E r s A Λ h hr hs t t h3 le_rfl).1
    (h4.1 I _ (inBall_wide ht0.le I)) (h4.1 J _ hB') hY hv hin
  have h10 : 1 ≤ Real.log t := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h8
  have h11 : 1 / Real.log t ≤ 1 := (div_le_one (by linarith)).2 h10
  have h12 : C * A * q ≤ |C| * A * q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h.amp) hv.q_nonneg
  have hE0 : 𝒞.r₀ * t ≤ t ^ (1 + P.δ) := by
    rw [Real.rpow_add ht0, Real.rpow_one]
    nlinarith [abs_nonneg E]
  have h20 : ‖opt 𝒞 t Λ v - u‖ ≤ |C| * A * q / t := by
    refine h7'.trans ?_
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h12 ht0.le
  refine ⟨u, (h7.weaken ht0.le le_rfl (by nlinarith) h12).mono_reg fun w x hx => ?_, h20⟩
  obtain ⟨y, hy, hxy⟩ := hx
  have h16 : dist y 0 ≤ t ^ (1 + P.δ) := hy
  have h17 := dist_triangle x.2 y 0
  change dist x.2 0 ≤ 2 * t ^ (1 + P.δ)
  linarith

end

end IsingCompleteness.Vel
