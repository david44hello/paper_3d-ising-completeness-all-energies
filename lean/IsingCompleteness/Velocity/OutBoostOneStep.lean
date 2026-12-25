-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutBoostSum

/-!
# One small step

The operator of the symbol `F` commutes with a boost of the rapidity `τ / t` up to `C / t` times the norm of the operator of `ξ`, on vectors that are close to localized states before and after the boost.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-- The estimate behind the step, for operators in normed spaces: `A₀`, `A₁`, `A₂` are the operators of one symbol for three regions, `D₀` and `D₂` those of the other symbol. -/
lemma step_abstract {X Z W : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup W] [NormedSpace ℂ W] (A₀ A₁ A₂ : X →L[ℂ] Z) (D₀ D₂ : X →L[ℂ] W) (σ : X →L[ℂ] X) (ρ : Z →L[ℂ] Z)
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hρ : ∀ a, ‖ρ a‖ = ‖a‖) {B R c C₁ E e : ℝ} (hB : 0 ≤ B) (hA₁ : ∀ a, ‖A₁ a‖ ≤ B * ‖a‖) (hA₂ : ∀ a, ‖A₂ a‖ ≤ B * ‖a‖) (hD₂ : ∀ a, ‖D₂ a‖ ≤ B * ‖a‖) {v u u' : X} (hR : 0 ≤ R)
    (r1 : ‖A₂ u' - A₁ u'‖ ≤ R) (r2 : ‖A₀ u - A₂ u‖ ≤ R) (r3 : ‖D₀ u - D₂ u‖ ≤ R) (hc : 0 ≤ c) (hc1 : c ≤ C₁) (h : ‖A₁ (σ u) - ρ (A₀ u)‖ ≤ c * ‖D₀ u‖ + E) (he : 0 ≤ e) (hvu : ‖v - u‖ ≤ e) (hvu' : ‖σ v - u'‖ ≤ e) :
    ‖A₂ (σ v) - ρ (A₂ v)‖ ≤ c * ‖D₂ v‖ + (C₁ * (R + B * e) + E + 4 * (B * e) + 2 * R) := by
  have huv : ‖u - v‖ ≤ e := by rw [norm_sub_rev]; exact hvu
  have j1 : ‖A₂ (σ v) - A₂ u'‖ ≤ B * e := by rw [← map_sub]; exact (hA₂ _).trans (mul_le_mul_of_nonneg_left hvu' hB)
  have j3 : ‖A₁ u' - A₁ (σ u)‖ ≤ B * (2 * e) := by
    rw [← map_sub]
    refine (hA₁ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have k1 : u' - σ u = -(σ v - u') + σ (v - u) := by rw [map_sub]; abel
    rw [k1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, hσ]; linarith
  have j5 : ‖ρ (A₀ u) - ρ (A₂ u)‖ ≤ R := by rw [← map_sub, hρ]; exact r2
  have j6 : ‖ρ (A₂ u) - ρ (A₂ v)‖ ≤ B * e := by rw [← map_sub, hρ, ← map_sub]; exact (hA₂ _).trans (mul_le_mul_of_nonneg_left huv hB)
  have j7 : ‖D₀ u‖ ≤ ‖D₂ v‖ + (R + B * e) := by
    have k1 : D₀ u = (D₀ u - D₂ u) + D₂ (u - v) + D₂ v := by rw [map_sub]; abel
    have k3 : ‖D₂ (u - v)‖ ≤ B * e := (hD₂ _).trans (mul_le_mul_of_nonneg_left huv hB)
    rw [k1]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_add_le (D₀ u - D₂ u) (D₂ (u - v))]
  have hBe : 0 ≤ B * e := mul_nonneg hB he
  have j4 : ‖A₁ (σ u) - ρ (A₀ u)‖ ≤ c * ‖D₂ v‖ + C₁ * (R + B * e) + E := by
    have k4 := mul_le_mul_of_nonneg_left j7 hc
    have k5 := mul_le_mul_of_nonneg_right hc1 (add_nonneg hR hBe)
    rw [mul_add] at k4
    linarith
  have hsum : A₂ (σ v) - ρ (A₂ v) = (A₂ (σ v) - A₂ u') + (A₂ u' - A₁ u') + (A₁ u' - A₁ (σ u)) + (A₁ (σ u) - ρ (A₀ u)) + (ρ (A₀ u) - ρ (A₂ u)) + (ρ (A₂ u) - ρ (A₂ v)) := by abel
  rw [hsum]
  have l1 := norm_add_le ((A₂ (σ v) - A₂ u') + (A₂ u' - A₁ u') + (A₁ u' - A₁ (σ u)) + (A₁ (σ u) - ρ (A₀ u)) + (ρ (A₀ u) - ρ (A₂ u))) (ρ (A₂ u) - ρ (A₂ v))
  have l2 := norm_add_le ((A₂ (σ v) - A₂ u') + (A₂ u' - A₁ u') + (A₁ u' - A₁ (σ u)) + (A₁ (σ u) - ρ (A₀ u))) (ρ (A₀ u) - ρ (A₂ u))
  have l3 := norm_add_le ((A₂ (σ v) - A₂ u') + (A₂ u' - A₁ u') + (A₁ u' - A₁ (σ u))) (A₁ (σ u) - ρ (A₀ u))
  have l4 := norm_add_le ((A₂ (σ v) - A₂ u') + (A₂ u' - A₁ u')) (A₁ u' - A₁ (σ u))
  have l5 := norm_add_le (A₂ (σ v) - A₂ u') (A₂ u' - A₁ u')
  linarith

/-- The constants of the step. -/
lemma step_arith {C₁ C₂ B t Wn e q X : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B) (ht : 0 < t) (hWn : 0 ≤ Wn) (he : 0 ≤ e) (heX : e ≤ q * X) :
    C₁ / t * Wn + (C₁ * (C₂ * e + B * e) + C₁ * q * X + 4 * (B * e) + 2 * (C₂ * e)) ≤
      (C₁ + (C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂)) / t * Wn + (C₁ + (C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂)) * q * X := by
  have hD : 0 ≤ C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂ := by positivity
  have hX : 0 ≤ q * X := he.trans heX
  have h1 : C₁ / t * Wn ≤ (C₁ + (C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂)) / t * Wn := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ht.le) hWn
  have h2 : (C₁ * (C₂ + B) + 4 * B + 2 * C₂) * e ≤ (C₁ * (C₂ + B) + 4 * B + 2 * C₂) * (q * X) := mul_le_mul_of_nonneg_left heX (by positivity)
  have h3 : 0 ≤ C₁ * (q * X) := mul_nonneg hC₁ hX
  have h4 : C₁ * (C₂ * e + B * e) + C₁ * q * X + 4 * (B * e) + 2 * (C₂ * e) = (C₁ * (C₂ + B) + 4 * B + 2 * C₂) * e + C₁ * (q * X) := by ring
  have h5 : (C₁ + (C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂)) * q * X = (C₁ * (C₂ + B) + 4 * B + 2 * C₂) * (q * X) + C₁ * (q * X) + C₁ * (q * X) := by ring
  rw [h4, h5]
  linarith

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {n : ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P)

/-- The regions `R` lie in the ball that is allowed for cells. -/
def InCell (L : ℝ) {I : Idx} (R : Reg I) : Prop := ∀ w, R w ⊆ {x | dist x.2 0 ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}

lemma InCell.cell {L : ℝ} {I : Idx} {R : Reg I} (h : InCell L R) : IsCell L R := fun w => ⟨fun _ => 0, h w⟩

/-- The operators do not depend on the regions. -/
lemma region_err (K : ℕ → ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ (I J : Idx) (Ψ : Sym I J) (R R' : Reg I) (a : T.Fam I) (Y' q : ℝ), IsSym P K t 1 Ψ → InCell t R → InCell t R' → Y' ≤ P.Y → 0 ≤ q → IsState Em 1 t Y' q R a → IsState Em 1 t Y' q R' a →
    ‖𝒞.op t R Ψ a - 𝒞.op t R' Ψ a‖ ≤ C * (q * (t ^ 2)⁻¹) := by
  obtain ⟨C₂, t₂, h2⟩ := 𝒞.region K 1 one_pos 2
  obtain ⟨t₄, h4⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|C₂|, max 1 (max t₂ t₄), abs_nonneg _, fun t ht I J Ψ R R' a Y' q hΨ hR hR' hY hq ha ha' => ?_⟩
  have e0 : 1 ≤ t := (le_max_left _ _).trans ht
  have e2 : t₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have e4 : t₄ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  refine (h2 t e2 I J Ψ 1 R R' a Y' q hΨ hR.cell hR'.cell (h4 t e4 _ _ _ _ hR) (h4 t e4 _ _ _ _ hR') hY ha ha').trans ?_
  have k2 : t ^ (-((2 : ℕ) : ℝ)) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  rw [mul_one, k2, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)

/-- The operators are bounded. -/
lemma bound_all (K : ℕ → ℝ) : ∃ B t₀ : ℝ, 0 ≤ B ∧ ∀ t ≥ t₀, ∀ (I J : Idx) (Ψ : Sym I J) (R : Reg I) (a : T.Fam I), IsSym P K t 1 Ψ → InCell t R → ‖𝒞.op t R Ψ a‖ ≤ B * ‖a‖ := by
  obtain ⟨C₃, t₃, h3⟩ := 𝒞.norm_le K
  obtain ⟨t₄, h4⟩ := Tame.of_ball P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|K 0| + |C₃|, max 1 (max t₃ t₄), by positivity, fun t ht I J Ψ R a hΨ hR => ?_⟩
  have e0 : 1 ≤ t := (le_max_left _ _).trans ht
  have e3 : t₃ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have e4 : t₄ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  refine (ContinuousLinearMap.le_of_opNorm_le _ (h3 t e3 I J Ψ 1 _ R hΨ hR.cell (h4 t e4 _ _ _ _ hR) hΨ.supLE) a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have k1 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos e0 (by linarith [P.δ_pos])
  have k2 : 0 ≤ t ^ (-(P.δ / 4)) := by positivity
  rw [mul_one, mul_one]
  nlinarith [le_abs_self C₃, abs_nonneg C₃]

/-- The three regions of the step. -/
lemma three_regions (P : CalcParam) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ I : Idx, (∀ w, ball0 (2 * t ^ (1 + P.δ)) I w ⊆ Reg.nbhd (t ^ (1 / 4 : ℝ)) (ball0 (2 * t ^ (1 + P.δ)) I) w) ∧
    (∀ w, Reg.nbhd (t ^ (1 / 4 : ℝ)) (ball0 (2 * t ^ (1 + P.δ)) I) w ⊆ wide P t I w) ∧ InCell t (wide P t I) := by
  obtain ⟨t₅, h5⟩ := eventually_atTop.1 (eventually_cell P.δ 4)
  refine ⟨max 1 t₅, fun t ht I => ?_⟩
  have e0 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hp2 : t ^ (1 / 4 : ℝ) ≤ t ^ (1 + P.δ) := Real.rpow_le_rpow_of_exponent_le e0 (by linarith [P.δ_pos])
  have hp3 : 0 ≤ t ^ (1 / 4 : ℝ) := by positivity
  refine ⟨fun w p hp => ⟨p.2, hp, by rw [dist_self]; exact hp3⟩, fun w p hp => ?_, fun w p hp => ?_⟩
  · obtain ⟨p', hp', hd⟩ := hp
    have hp'' : dist p' 0 ≤ 2 * t ^ (1 + P.δ) := hp'
    change dist p.2 0 ≤ 4 * t ^ (1 + P.δ)
    have := dist_triangle p.2 p' 0
    linarith
  · exact le_trans (show dist p.2 0 ≤ 4 * t ^ (1 + P.δ) from hp) (h5 t ((le_max_right _ _).trans ht))

/-- **One small step.** -/
theorem one_step {K : ℕ → ℝ} (hK : ∀ N, 0 ≤ K N) : ∃ C t₀ : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ (F : Sym (Idx.single (Fin n)) Idx.one) (ξ : ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ), IsSym P K t 1 F → Flat P K t 1 F →
    IsSym P K t 1 (dgS ξ) → Flat P K t 1 (dgS ξ) → (∀ k o u l, Room P.m P.Y (1 / 6) l → F () () k o u l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K 0 * t) →
    (∀ k (o : Fin k → Fin n) (u : Fin k → Unit) l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in nhds l, F () () k o u l' = F () () k o u l) ∨ ∀ᶠ l' in nhds l, ξ k o l' = 1) →
    ∀ (Y' q τ : ℝ) (j : Fin 2) (v u u' : T.Fam (Idx.single (Fin n))), Y' ≤ P.Y → 0 ≤ q → |τ| ≤ 1 → IsState Em 1 t Y' q (ball0 (2 * t ^ (1 + P.δ)) _) u → IsState Em 1 t Y' q (ball0 (2 * t ^ (1 + P.δ)) _) u' →
    ‖v - u‖ ≤ q * (t ^ 2)⁻¹ → ‖T.boostStep _ j t τ v - u'‖ ≤ q * (t ^ 2)⁻¹ →
      ‖𝒞.op t (wide P t _) F (T.boostStep _ j t τ v) - T.boostStep _ j t τ (𝒞.op t (wide P t _) F v)‖ ≤ C / t * ‖𝒞.op t (wide P t _) (dgS ξ) v‖ + C * q * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C₁, t₁, hC₁, h1⟩ := step_comm 𝒞 hK
  obtain ⟨C₂, t₂, hC₂, h2⟩ := region_err 𝒞 K
  obtain ⟨B, t₃, hB, h3⟩ := bound_all 𝒞 K
  obtain ⟨t₄, h4⟩ := three_regions P
  refine ⟨C₁ + (C₁ * (C₂ + B) + C₁ + 4 * B + 2 * C₂), max (max 1 t₁) (max t₂ (max t₃ t₄)), by positivity, fun t ht F ξ hF hFf hξ hξf hs hg Y' q τ j v u u' hY hq hτ hu hu' hvu hvu' => ?_⟩
  have e0 : 1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have e1 : t₁ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have e2 : t₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have e3 : t₃ ≤ t := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have e4 : t₄ ≤ t := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have ht0 : 0 < t := by linarith
  obtain ⟨s01, s12, i2⟩ := h4 t e4 (Idx.single (Fin n))
  have s02 := fun w => (s01 w).trans (s12 w)
  have i1 : InCell t (Reg.nbhd (t ^ (1 / 4 : ℝ)) (ball0 (2 * t ^ (1 + P.δ)) (Idx.single (Fin n)))) := fun w => (s12 w).trans (i2 w)
  have i0 : InCell t (ball0 (2 * t ^ (1 + P.δ)) (Idx.single (Fin n))) := fun w => (s02 w).trans (i2 w)
  have hE : 0 ≤ q * (t ^ 2)⁻¹ := by positivity
  have key := step_abstract (𝒞.op t (ball0 (2 * t ^ (1 + P.δ)) _) F) (𝒞.op t (Reg.nbhd (t ^ (1 / 4 : ℝ)) (ball0 (2 * t ^ (1 + P.δ)) _)) F) (𝒞.op t (wide P t _) F) (𝒞.op t (ball0 (2 * t ^ (1 + P.δ)) _) (dgS ξ))
    (𝒞.op t (wide P t _) (dgS ξ)) (T.boostStep (Idx.single (Fin n)) j t τ) (T.boostStep Idx.one j t τ) (norm_boostStep _ j t τ) (norm_boostStep _ j t τ) hB (fun a => h3 t e3 _ _ F _ a hF i1) (fun a => h3 t e3 _ _ F _ a hF i2)
    (fun a => h3 t e3 _ _ (dgS ξ) _ a hξ i2) (v := v) (u := u) (u' := u') (mul_nonneg hC₂ hE) (h2 t e2 _ _ F _ _ u' Y' q hF i2 i1 hY hq (isState_mono Em s02 hu') (isState_mono Em s01 hu'))
    (h2 t e2 _ _ F _ _ u Y' q hF i0 i2 hY hq hu (isState_mono Em s02 hu)) (h2 t e2 _ _ (dgS ξ) _ _ u Y' q hξ i0 i2 hY hq hu (isState_mono Em s02 hu)) (div_nonneg hC₁ ht0.le) (div_le_self hC₁ e0)
    (h1 t e1 (Fin n) Unit F ξ u Y' q τ j hF hFf hξ hξf hτ hY hq hu hs hg) hE hvu hvu'
  have hle2 : (t ^ 2)⁻¹ ≤ t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht0.le]; exact Real.rpow_le_rpow_of_exponent_le e0 (by norm_num)
  exact key.trans (step_arith hC₁ hC₂ hB ht0 (norm_nonneg _) hE (mul_le_mul_of_nonneg_left hle2 hq))

end

end IsingCompleteness.VelMain.OutBoost
