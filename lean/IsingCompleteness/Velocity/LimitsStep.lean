-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsBlock

/-!
# One step of the evolution

`(5.4)`: the operator of `Γ` at the time `t + τ` in the moving frame is the operator at the time `t` plus the operator of the difference `Γ ∘ adv h - Γ`, `h = τ / (t + τ)`, up to `t^{-3/2}`.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-- The change of the symbol in the step `h`. -/
noncomputable def dif {I J : Idx} (h : ℝ) (Γ : Sym I J) : Sym I J := fun w z n o t l => advS h Γ w z n o t l - Γ w z n o t l

theorem advS_zero {I J : Idx} (Γ : Sym I J) : advS 0 Γ = Γ := by
  funext w z n o t l
  simp only [advS, adv_zero]

/-- The flow of the symbol at the time `t + τ`, seen at the time `t`. -/
theorem flow_scaled {I J : Idx} (Γ : Sym I J) {t τ : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ) : (Γ.scaled (t + τ)).flow τ = Sym.scaled (fun w z n o u l => Γ w z n o u l + dif (τ / (t + τ)) Γ w z n o u l) t := by
  funext w z n o u l
  have h0 : t + τ ≠ 0 := by positivity
  simp only [Sym.flow, Sym.scaled, dif, add_sub_cancel, advS]
  congr 1
  funext c
  simp only [adv, smul_add, smul_smul]
  have h1 : (t + τ)⁻¹ = (1 - τ / (t + τ)) * t⁻¹ := by field_simp; ring
  have h2 : (t + τ)⁻¹ * (τ / (l c).1) = τ / (t + τ) * (l c).1⁻¹ := by ring
  rw [h2, ← h1]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P) {I J : Idx}

/-- **One step.** -/
theorem opt_step [Finite I.W] [Finite J.W] {Γ : Sym I J} (hΓ : VS P Γ) (c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (τ : ℝ) (v : T.Fam I) (Y' q : ℝ), 0 ≤ τ → τ ≤ 1 → Y' ≤ P.Y → IsState Em c t Y' q (core P t I) v →
    ‖opt 𝒞 (t + τ) Γ (T.evolF I τ v) - T.evolF J τ (opt 𝒞 t Γ v + opt 𝒞 t (dif (τ / (t + τ)) Γ) v)‖ ≤ C * q * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨K, E, h₀, hh₀, hh₁, hK⟩ := hΓ.adv
  obtain ⟨M, hM1, hM⟩ := SB.isSym (I := I) (J := J) P
  obtain ⟨c₁, hc₁, L₁, h1⟩ := 𝒞.motion c hc
  obtain ⟨C2, L₂, h2⟩ := 𝒞.scale (fun N => M * K N) c₁ hc₁ 2
  obtain ⟨C3, L₃, h3⟩ := 𝒞.region (fun N => M * K N) c₁ hc₁ 2
  obtain ⟨C4, L₄, h4⟩ := 𝒞.flow (fun N => M * K N) c hc
  obtain ⟨C5, L₅, h5⟩ := 𝒞.region (fun N => M * K N) c hc 2
  obtain ⟨t₆, ht₆, h6⟩ := opt_add' 𝒞 (I := I) (J := J) K
  obtain ⟨t₀, ht₀, ht⟩ := ev_all ((good_times P 𝒞.r₀ 𝒞.r₀_pos.le 0).and ((eventually_ge_atTop (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max t₆ (1 / h₀)))))))).and (ev_exp 1 2 one_pos (by norm_num : (0 : ℝ) < 1 / 40))))
  refine ⟨|C2| + |C3| + |C4| + |C5|, t₀, by positivity, ht₀, fun t h7 τ v Y' q hτ0 hτ1 hY hv => ?_⟩
  obtain ⟨⟨ht1, -, -, hcell, htame⟩, hL, hexp⟩ := ht t h7
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := hL
  have ht0 : (0 : ℝ) < t := by linarith
  have hq := hv.q_nonneg
  set h := τ / (t + τ) with hh
  have hhp : 0 ≤ h := by positivity
  have hhl : h ≤ h₀ := by
    have h8 : 1 / h₀ * h₀ = 1 := by field_simp
    have h9 : 1 ≤ t * h₀ := by nlinarith
    rw [hh, div_le_iff₀ (by linarith)]
    nlinarith
  have hsb := hK h hhp hhl
  have hsb0 : SB P K E P.ε₀ P.ε₂ 1 Γ := by
    have := (hK 0 le_rfl hh₀.le).1
    rwa [advS_zero] at this
  have hsbd : SB P K E P.ε₀ P.ε₂ h (dif h Γ) := hsb.2
  -- powers
  have hpow0 : 0 < t ^ (1 + P.δ) := Real.rpow_pos_of_pos ht0 _
  have hpow1 : t ^ (1 / 4 : ℝ) ≤ t ^ (1 + P.δ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [P.δ_pos])
  have hpow2 : t ^ (1 + P.δ) ≤ (t + τ) ^ (1 + P.δ) := Real.rpow_le_rpow ht0.le (by linarith) (by linarith [P.δ_pos])
  have hpow3 : (t + τ) ^ (1 + P.δ) ≤ 4 * t ^ (1 + P.δ) := by
    have e1 : (t + τ) ^ (1 + P.δ) ≤ (2 * t) ^ (1 + P.δ) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [P.δ_pos])
    have e2 : (2 : ℝ) ^ (1 + P.δ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [delta_le P])
    rw [Real.mul_rpow two_pos.le ht0.le] at e1
    have e3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [e3] at e2
    exact e1.trans (mul_le_mul_of_nonneg_right e2 hpow0.le)
  -- regions
  let W : Reg I := wide P (t + τ) I
  let W' : Reg I := Reg.nbhd (t ^ (1 / 4 : ℝ)) (core P t I)
  have hW : InBall P t W := fun w x hx => by
    have : dist x.2 0 ≤ 4 * (t + τ) ^ (1 + P.δ) := hx
    change dist x.2 0 ≤ 16 * t ^ (1 + P.δ)
    linarith
  have hW'4 : ∀ w, ∀ x ∈ W' w, dist x.2 0 ≤ 4 * t ^ (1 + P.δ) := fun w x hx => by
    obtain ⟨y, hy, hxy⟩ := hx
    have e1 : dist y 0 ≤ 3 * t ^ (1 + P.δ) := hy
    have := dist_triangle x.2 y 0
    linarith
  have hW' : InBall P t W' := fun w x hx => by
    change dist x.2 0 ≤ 16 * t ^ (1 + P.δ)
    linarith [hW'4 w x hx]
  have hWW : ∀ w, W' w ⊆ W w := fun w x hx => by
    change dist x.2 0 ≤ 4 * (t + τ) ^ (1 + P.δ)
    linarith [hW'4 w x hx]
  have hcore : InBall P t (core P t I) := inBall_core ht0.le I
  have hwide : InBall P t (wide P t I) := inBall_wide ht0.le I
  -- symbols
  have s1 := (hM K E _ _ 1 Γ hsb0 le_rfl le_rfl t (t + τ) ht1 (by linarith)).1
  have s2 := (hM K E _ _ 1 Γ hsb0 le_rfl le_rfl (t + τ) (t + τ) (by linarith) le_rfl).1
  have hflow := flow_scaled Γ ht0 hτ0
  have hadd : (fun w z n o u l => Γ w z n o u l + dif h Γ w z n o u l) = advS h Γ := by
    funext w z n o u l
    simp only [dif, add_sub_cancel]
  have s3 : IsSym P (fun N => M * K N) t 1 ((Γ.scaled (t + τ)).flow τ) := by
    rw [hflow, hadd]
    exact (hM K E _ _ 1 _ hsb.1 le_rfl le_rfl t t ht1 le_rfl).1
  -- states
  have v1 : IsState Em c₁ t Y' q W' (T.evolF I τ v) := h1 t hL1 I (core P t I) v Y' q τ (hcell I _ hcore) hY (by rw [abs_of_nonneg hτ0]; exact hτ1) hv
  have v2 : IsState Em c₁ t Y' q W (T.evolF I τ v) := v1.mono_reg hWW
  have v3 : IsState Em c t Y' q (wide P t I) v := hv.mono_reg (core_sub_wide ht0.le I)
  have hexp' : t + τ ≤ Real.exp (t ^ (1 / 40 : ℝ)) := by
    rw [Real.rpow_one, one_mul] at hexp
    linarith
  have htame' : ∀ M, t ≤ M → M ≤ t + τ → Tame P 𝒞.r₀ M W (Γ.scaled (t + τ)) := fun M hM _ => (ht M (le_trans h7 hM)).1.2.2.2.2 I J W _ fun w x hx =>
    (show dist x.2 0 ≤ 16 * t ^ (1 + P.δ) from hW w hx).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le hM (by linarith [P.δ_pos])) (by norm_num))
  have e1 := h2 t hL2 (t + τ) I J (Γ.scaled (t + τ)) 1 W _ Y' q (by linarith) hexp' s1 s2 (hcell I _ hW) htame' hY v2
  have e2 := h3 t hL3 I J (Γ.scaled (t + τ)) 1 W W' _ Y' q s1 (hcell I _ hW) (hcell I _ hW') (htame I J _ _ hW) (htame I J _ _ hW') hY v2 v1
  have e3 := h4 t hL4 I J (Γ.scaled (t + τ)) 1 τ (core P t I) v Y' q s1 s3 (by rw [abs_of_nonneg hτ0]; exact hτ1) (hcell I _ hcore) (htame I J _ _ hW') (htame I J _ _ hcore) hY hv
  have e4 := h5 t hL5 I J ((Γ.scaled (t + τ)).flow τ) 1 (core P t I) (wide P t I) v Y' q s3 (hcell I _ hcore) (hcell I _ hwide) (htame I J _ _ hcore) (htame I J _ _ hwide) hY hv v3
  have e5 : 𝒞.op t (wide P t I) ((Γ.scaled (t + τ)).flow τ) v = opt 𝒞 t Γ v + opt 𝒞 t (dif h Γ) v := by
    rw [hflow, h6 t hL6 (wide P t I) E _ _ 1 h Γ (dif h Γ) hwide le_rfl le_rfl hsb0 hsbd]
    rfl
  have hr : t ^ (-((2 : ℕ) : ℝ)) ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hr0 : 0 ≤ t ^ (-((2 : ℕ) : ℝ)) := Real.rpow_nonneg ht0.le _
  have hr1 : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
  have small : ∀ C : ℝ, C * 1 * q * t ^ (-((2 : ℕ) : ℝ)) ≤ |C| * q * t ^ (-(3 / 2) : ℝ) := fun C => by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hq) hr hr0 (by positivity)
  have e3' : C4 * 1 * q * t ^ (-(3 / 2) : ℝ) ≤ |C4| * q * t ^ (-(3 / 2) : ℝ) := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C4) hq) hr1
  rw [← e5]
  set a1 := 𝒞.op (t + τ) W (Γ.scaled (t + τ)) (T.evolF I τ v)
  set a2 := 𝒞.op t W (Γ.scaled (t + τ)) (T.evolF I τ v)
  set a3 := 𝒞.op t W' (Γ.scaled (t + τ)) (T.evolF I τ v)
  set a4 := 𝒞.op t (core P t I) ((Γ.scaled (t + τ)).flow τ) v
  set a5 := 𝒞.op t (wide P t I) ((Γ.scaled (t + τ)).flow τ) v
  have e6 : opt 𝒞 (t + τ) Γ (T.evolF I τ v) - T.evolF J τ a5 = (a1 - a2) + (a2 - a3) + (a3 - T.evolF J τ a4) + T.evolF J τ (a4 - a5) := by
    rw [map_sub]
    change a1 - _ = _
    abel
  rw [e6]
  have n1 := norm_add_le ((a1 - a2) + (a2 - a3) + (a3 - T.evolF J τ a4)) (T.evolF J τ (a4 - a5))
  have n2 := norm_add_le ((a1 - a2) + (a2 - a3)) (a3 - T.evolF J τ a4)
  have n3 := norm_add_le (a1 - a2) (a2 - a3)
  rw [evolF_norm] at n1
  have f1 := e1.trans (small C2)
  have f2 := e2.trans (small C3)
  have f3 := e3.trans e3'
  have f4 := e4.trans (small C5)
  have hsum : (|C2| + |C3| + |C4| + |C5|) * q * t ^ (-(3 / 2) : ℝ) = |C2| * q * t ^ (-(3 / 2) : ℝ) + |C3| * q * t ^ (-(3 / 2) : ℝ) + |C4| * q * t ^ (-(3 / 2) : ℝ) + |C5| * q * t ^ (-(3 / 2) : ℝ) := by ring
  rw [hsum]
  linarith

/-! ### Controlled vectors -/

/-- The vector `u` is controlled from the time `t₁` on: `e^{-itH} u` is a state of size `q`, up to `q t^{-3/2}`. -/
def Ctrl (Em : T.Embedding ω) (P : CalcParam) (c Y' q t₁ : ℝ) {I : Idx} (u : T.Fam I) : Prop := ∀ t ≥ t₁, ∃ v : T.Fam I, IsState Em c t Y' q (core P t I) v ∧ ‖T.evolF I t u - v‖ ≤ q * t ^ (-(3 / 2) : ℝ)

theorem Ctrl.q_nonneg {c Y' q t₁ : ℝ} {u : T.Fam I} (h : Ctrl Em P c Y' q t₁ u) : 0 ≤ q := by
  obtain ⟨v, hv, -⟩ := h t₁ le_rfl
  exact hv.q_nonneg

theorem Ctrl.norm_le {c Y' q t₁ : ℝ} {u : T.Fam I} (h : Ctrl Em P c Y' q t₁ u) : ‖u‖ ≤ 2 * q := by
  obtain ⟨v, hv, hv'⟩ := h (max t₁ 1) (le_max_left _ _)
  have h1 : (max t₁ 1) ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)
  have h2 := norm_sub_norm_le (T.evolF I (max t₁ 1) u) v
  rw [evolF_norm] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 h.q_nonneg
  linarith [hv.norm]

theorem Ctrl.mono {c Y' q t₁ t₂ : ℝ} {u : T.Fam I} (h : Ctrl Em P c Y' q t₁ u) (h12 : t₁ ≤ t₂) : Ctrl Em P c Y' q t₂ u := fun t ht => h t (h12.trans ht)

/-- The matrix elements of the operators in the moving frame. -/
noncomputable def me (𝒞 : Calculus Em P) (Γ : Sym I J) (t : ℝ) (w : T.Fam J) (u : T.Fam I) : ℝ := (⟪T.evolF J t w, opt 𝒞 t Γ (T.evolF I t u)⟫_ℂ).re

/-- One step for controlled vectors. -/
theorem ctrl_step [Finite I.W] [Finite J.W] {Γ : Sym I J} (hΓ : VS P Γ) (c : ℝ) (hc : 0 < c) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ (u : T.Fam I) (w : T.Fam J) (Y' q t₁ : ℝ), Y' ≤ P.Y → Ctrl Em P c Y' q t₁ u →
    ∀ t ≥ t₀, t₁ ≤ t → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif (τ / (t + τ)) Γ) t w u| ≤ C * q * ‖w‖ * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C1, t1, hC1, ht1, h1⟩ := opt_step 𝒞 hΓ c hc
  obtain ⟨K, E, h₀, hh₀, hh₁, hK⟩ := hΓ.adv
  obtain ⟨C2, t2, hC2, ht2, h2⟩ := opt_norm' 𝒞 (I := I) (J := J) K
  refine ⟨C1 + 3 * C2, max t1 (max t2 (1 / h₀)), by positivity, ht1.trans (le_max_left _ _), fun u w Y' q t₁ hY hu t ht ht' τ hτ0 hτ1 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨v, hv, hv'⟩ := hu t ht'
  have ht0 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  set h := τ / (t + τ) with hh
  have hhp : 0 ≤ h := by positivity
  have hhl : h ≤ h₀ := by
    have h8 : 1 / h₀ * h₀ = 1 := by field_simp
    have h9 : 1 ≤ t * h₀ := by nlinarith [ht.2.2]
    rw [hh, div_le_iff₀ (by linarith)]
    nlinarith
  have hh1 : h ≤ 1 := by linarith
  have hsb0 : SB P K E P.ε₀ P.ε₂ 1 Γ := by
    have := (hK 0 le_rfl hh₀.le).1
    rwa [advS_zero] at this
  have hsbd : SB P K E P.ε₀ P.ε₂ h (dif h Γ) := (hK h hhp hhl).2
  have a1 := h1 t ht.1 τ v Y' q hτ0 hτ1 hY hv
  have b1 : ‖opt 𝒞 (t + τ) Γ‖ ≤ C2 * 1 := h2 (t + τ) (by linarith [ht.2.1]) (t + τ) le_rfl _ E _ _ 1 Γ (inBall_wide (by linarith) I) le_rfl le_rfl hsb0
  have b2 : ‖opt 𝒞 t Γ‖ ≤ C2 * 1 := h2 t ht.2.1 t le_rfl _ E _ _ 1 Γ (inBall_wide (by linarith) I) le_rfl le_rfl hsb0
  have b3 : ‖opt 𝒞 t (dif h Γ)‖ ≤ C2 * 1 := (h2 t ht.2.1 t le_rfl _ E _ _ h _ (inBall_wide (by linarith) I) le_rfl le_rfl hsbd).trans (mul_le_mul_of_nonneg_left hh1 hC2)
  rw [mul_one] at b1 b2 b3
  set x := T.evolF I t u - v with hx
  have hxu : T.evolF I t u = v + x := by rw [hx]; abel
  have hxu' : T.evolF I (t + τ) u = T.evolF I τ v + T.evolF I τ x := by rw [← map_add, ← hxu, ← evolF_add, add_comm]
  have key : ‖opt 𝒞 (t + τ) Γ (T.evolF I (t + τ) u) - T.evolF J τ (opt 𝒞 t Γ (T.evolF I t u) + opt 𝒞 t (dif h Γ) (T.evolF I t u))‖ ≤ (C1 + 3 * C2) * q * t ^ (-(3 / 2) : ℝ) := by
    have e1 : opt 𝒞 (t + τ) Γ (T.evolF I (t + τ) u) - T.evolF J τ (opt 𝒞 t Γ (T.evolF I t u) + opt 𝒞 t (dif h Γ) (T.evolF I t u)) =
        (opt 𝒞 (t + τ) Γ (T.evolF I τ v) - T.evolF J τ (opt 𝒞 t Γ v + opt 𝒞 t (dif h Γ) v)) + (opt 𝒞 (t + τ) Γ (T.evolF I τ x) - T.evolF J τ (opt 𝒞 t Γ x + opt 𝒞 t (dif h Γ) x)) := by
      rw [hxu', hxu]
      simp only [map_add]
      abel
    have n1 : ‖opt 𝒞 (t + τ) Γ (T.evolF I τ x)‖ ≤ C2 * ‖x‖ := by
      have := (opt 𝒞 (t + τ) Γ).le_of_opNorm_le b1 (T.evolF I τ x)
      rwa [evolF_norm] at this
    have n2 := (opt 𝒞 t Γ).le_of_opNorm_le b2 x
    have n3 := (opt 𝒞 t (dif h Γ)).le_of_opNorm_le b3 x
    have n4 : ‖opt 𝒞 (t + τ) Γ (T.evolF I τ x) - T.evolF J τ (opt 𝒞 t Γ x + opt 𝒞 t (dif h Γ) x)‖ ≤ 3 * C2 * ‖x‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [evolF_norm]
      have := norm_add_le (opt 𝒞 t Γ x) (opt 𝒞 t (dif h Γ) x)
      linarith
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add a1 (n4.trans (mul_le_mul_of_nonneg_left hv' (by positivity)))).trans (le_of_eq (by ring)))
  have e2 : me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif h Γ) t w u =
      (⟪T.evolF J (t + τ) w, opt 𝒞 (t + τ) Γ (T.evolF I (t + τ) u) - T.evolF J τ (opt 𝒞 t Γ (T.evolF I t u) + opt 𝒞 t (dif h Γ) (T.evolF I t u))⟫_ℂ).re := by
    have e3 : T.evolF J (t + τ) w = T.evolF J τ (T.evolF J t w) := by rw [← evolF_add, add_comm]
    rw [inner_sub_right, Complex.sub_re]
    conv_rhs => rw [e3, evolF_inner, inner_add_right, Complex.add_re, ← e3]
    simp only [me]
    ring
  rw [e2]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [evolF_norm]
  calc ‖w‖ * _ ≤ ‖w‖ * ((C1 + 3 * C2) * q * t ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left key (norm_nonneg w)
    _ = _ := by ring

/-- The matrix elements are bounded. -/
theorem me_bound [Finite I.W] [Finite J.W] (K : ℕ → ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ (E A : ℝ) (Λ : Sym I J), SB P K E P.ε₀ P.ε₂ A Λ → ‖opt 𝒞 t Λ‖ ≤ C * A ∧
    ∀ (u : T.Fam I) (w : T.Fam J), |me 𝒞 Λ t w u| ≤ C * A * (‖w‖ * ‖u‖) := by
  obtain ⟨C, t₀, hC, ht₀, h⟩ := opt_norm' 𝒞 (I := I) (J := J) K
  refine ⟨C, t₀, hC, ht₀, fun t ht E A Λ hΛ => ?_⟩
  have h1 : ‖opt 𝒞 t Λ‖ ≤ C * A := h t ht t le_rfl _ E _ _ A Λ (inBall_wide (by linarith) I) le_rfl le_rfl hΛ
  refine ⟨h1, fun u w => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h2 := (opt 𝒞 t Λ).le_of_opNorm_le h1 (T.evolF I t u)
  rw [evolF_norm] at h2 ⊢
  calc ‖w‖ * _ ≤ ‖w‖ * (C * A * ‖u‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
    _ = _ := by ring

end

end IsingCompleteness.Vel
