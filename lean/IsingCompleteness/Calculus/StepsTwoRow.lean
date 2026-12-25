-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoBase

/-!
# Two cuttings: the facts of the rows for one product map

The same facts as `NameFacts`, for any product map with separated pieces, for all cutoffs of the energy whose Gevrey constant is at most a small power of the scale. Product maps can be composed, and the projection to occupied vectors is compatible with them up to small errors.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### Numbers -/

/-- Errors of the functions of the energy with a Gevrey constant of the order `L^{1/100}`. -/
theorem tw_ev_gevrey (C c A : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ p t Λ : ℝ, 0 ≤ p → p ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → 1 ≤ Λ → Λ ≤ A * L ^ (1 / 100 : ℝ) → L ^ (1 / 4 : ℝ) / 16 ≤ t →
    C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (t / Λ))) ≤ Real.exp (-L ^ (1 / 11 : ℝ)) := by
  filter_upwards [ev_dom (4 / c * (|C| + 7)) (23 / 200) (1 / 11) (by norm_num) (by norm_num), ev_dom |A| (1 / 50) (1 / 100) (by norm_num) (by norm_num)] with L h h' p t Λ hp hpL hΛ hΛL ht
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have hΛ0 : 0 < Λ := by linarith
  have h1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ L ^ (1 / 11 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h3 : Λ ≤ L ^ (1 / 50 : ℝ) := by
    refine hΛL.trans (le_trans ?_ h'.2)
    have h0 : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
    calc A * L ^ (1 / 100 : ℝ) ≤ |A| * L ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self A) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A)
  have h4 : L ^ (23 / 200 : ℝ) / 4 ≤ Real.sqrt (t / Λ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, le_div_iff₀ hΛ0]
    have e1 : (L ^ (23 / 200 : ℝ)) ^ 2 = L ^ (23 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have e2 : L ^ (23 / 100 : ℝ) * L ^ (1 / 50 : ℝ) = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    rw [e1]
    calc L ^ (23 / 100 : ℝ) / 4 ^ 2 * Λ ≤ L ^ (23 / 100 : ℝ) / 4 ^ 2 * L ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = L ^ (1 / 4 : ℝ) / 16 := by rw [← e2]; ring
      _ ≤ t := ht
  have h5 : (|C| + 7) * (1 + Real.log L + L ^ (1 / 11 : ℝ)) ≤ c * Real.sqrt (t / Λ) := by
    have h6 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ c / 4 by positivity)
    calc _ = c / 4 * (4 / c * (|C| + 7) * (1 + Real.log L + L ^ (1 / 11 : ℝ))) := by field_simp
      _ ≤ c / 4 * L ^ (23 / 200 : ℝ) := h6
      _ = c * (L ^ (23 / 200 : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc.le
  have h7 : Λ ^ 3 ≤ Real.exp (3 * L ^ (1 / 11 : ℝ)) := by
    have h8 : Λ ≤ Real.exp (L ^ (1 / 11 : ℝ)) := h3.trans ((Real.rpow_le_rpow_of_exponent_le hL (show (1 / 50 : ℝ) ≤ 1 / 11 by norm_num)).trans (by linarith [Real.add_one_le_exp (L ^ (1 / 11 : ℝ))]))
    calc _ ≤ Real.exp (L ^ (1 / 11 : ℝ)) ^ 3 := pow_le_pow_left₀ hΛ0.le h8 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc _ ≤ Real.exp |C| * Real.exp (3 * L ^ (1 / 40 : ℝ)) * Real.exp (3 * L ^ (1 / 11 : ℝ)) * Real.exp (-(c * Real.sqrt (t / Λ))) := by
        gcongr
        exact le_exp_abs C
    _ = Real.exp (|C| + 3 * L ^ (1 / 40 : ℝ) + 3 * L ^ (1 / 11 : ℝ) - c * Real.sqrt (t / Λ)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hlog])

/-- A region that is covered by few balls at the scale `L`. -/
def Cov (L : ℝ) {ι : Type} (A : Set (ι × Plane)) : Prop := ∃ P : ℕ, Covered P A ∧ (P : ℝ) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ))

theorem covered_bounded {ι : Type} {P : ℕ} {A : Set (ι × Plane)} (h : Covered P A) : Bornology.IsBounded (Prod.snd '' A) := by
  obtain ⟨z, hz⟩ := h
  refine ((Set.finite_range fun j => (z j).2).isBounded.cthickening (δ := 1)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, -, hj⟩ := hz x hx
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨j, rfl⟩ hj

/-- The cutoffs of the energy that occur at the scale `L`. -/
def Cl (m A₀ L b : ℝ) (F : ℝ → ℝ) : Prop := (∃ Λ, 1 ≤ Λ ∧ Λ ≤ A₀ * L ^ (1 / 100 : ℝ) ∧ F ∈ Gevrey Λ (m / 4) b) ∧ ∀ E, 0 ≤ F E ∧ F E ≤ 1

theorem gevrey_mono {A a b b' : ℝ} {F : ℝ → ℝ} (h : F ∈ Gevrey A a b) (hb : b ≤ b') : F ∈ Gevrey A a b' := ⟨h.1, h.2.1.trans (Set.Icc_subset_Icc le_rfl hb), h.2.2⟩

theorem Cl.mono {m A₀ L b b' : ℝ} {F : ℝ → ℝ} (h : Cl m A₀ L b F) (hb : b ≤ b') : Cl m A₀ L b' F := by
  obtain ⟨⟨Λ, h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨Λ, h1, h2, gevrey_mono h3 hb⟩, h4⟩

/-! ### One product map -/

section row
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- What the rows give for one product map at the scale `L`; the pieces have distance at least `L^{1/3}`. -/
structure RowF (A₀ L b : ℝ) {ν κ : Type} [Fintype ν] [Fintype κ] (β : ν → κ) (B : Set (ν × Plane)) : Prop where
  read : ReadFacts S ω β B (L ^ (1 / 3 : ℝ)) (err L)
  read' : ReadFacts S ω β (nbhd (L ^ (1 / 3 : ℝ) / 3) B) (L ^ (1 / 3 : ℝ) / 3) (err L)
  norm'' : ∀ f, ‖S.Kread ω β (nbhd (L ^ (1 / 3 : ℝ) / 3 / 3) (nbhd (L ^ (1 / 3 : ℝ) / 3) B)) f‖ ≤ 2 * ‖f‖
  energy : ∀ F, Cl T.m A₀ L b F → ∀ f, ‖funOf F (KH1 S ω κ) (S.Kread ω β B f) - S.Kread ω β (nbhd (L ^ (1 / 3 : ℝ) / 3) B) (funOf F (KH1 S ω ν) (S.KE ω B f))‖ ≤ err L * ‖f‖
  cut : ∀ (R : Set (κ × Plane)), Cov L (liftReg β R) → ∀ Q ⊆ nbhd (L ^ (1 / 3 : ℝ) / 3) B, (∀ x ∈ nbhd (L ^ (1 / 3 : ℝ) / 3) B, x ∉ Q → ∀ y, (x.1, y) ∈ liftReg β R → stp L ≤ dist x.2 y) →
    ∀ f, ‖S.KE ω (nbhd (L ^ (1 / 3 : ℝ) / 3) B) (S.KE ω (liftReg β R) f) - S.KE ω Q (S.KE ω (liftReg β R) f)‖ ≤ err L * ‖f‖
  loc : ∀ F, Cl T.m A₀ L b F → ∀ A ⊆ B, ∀ f, ‖funOf F (KH1 S ω ν) (S.KE ω A f) - S.KE ω (nbhd (stp L) A) (funOf F (KH1 S ω ν) (S.KE ω A f))‖ ≤ err L * ‖f‖
  occ : ∀ A ⊆ B, ∀ x : T.HH ν, tw_tl Em (nbhd (stp L) A) (T.occ x) ≤ 2 ^ Fintype.card ν * (err L * ‖x‖ + tw_tl Em A x)
  bdd : Bornology.IsBounded (Prod.snd '' B)

/-- **The facts of the rows hold for all product maps** with separated pieces at the scale `L`. -/
theorem row_all (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (b A₀ : ℝ) (hb : T.m / 4 < b) : ∀ᶠ L : ℝ in atTop, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (B : Set (ν × Plane)),
    Cov L B → SeparatedBy β (L ^ (1 / 3 : ℝ)) B → RowF Em A₀ L b β B := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := K_read (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, hd₂, h₂⟩ := K_read_fun (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₃, d₃, hC₃, hd₃, h₃⟩ := K_cut (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₄, c₄, d₄, hC₄, hc₄, h₄⟩ := K_fun_local (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₅, d₅, hC₅, hd₅, h₅⟩ := occ_local Em hIn hω
  filter_upwards [ev_scale (max (max d₁ d₂) (max d₃ (max d₄ d₅))), ev_read C₁ (T.m / 18) (by positivity), ev_dist C₁ (T.m / 6) (by positivity), ev_read C₂ c₂ hc₂, tw_ev_gevrey C₂ c₂ A₀ hc₂,
    ev_dist C₃ (T.m / 2) (by positivity), tw_ev_gevrey C₄ c₄ A₀ hc₄, ev_dist C₅ (T.m / 2) (by positivity)] with L g₀ g₂ g₃ g₄ g₅ g₆ g₇ g₈
  intro ν κ _ _ β B ⟨P, hP, hPL⟩ hs₀
  have hL : 1 ≤ L := g₀.1
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set t := L ^ (1 / 4 : ℝ) / 16 with ht
  have htL : stp L = t := rfl
  have ht0 : 0 < t := by positivity
  have hdt : t ≤ d / 3 / 3 := by
    have : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have h0 : 0 < L ^ (1 / 4 : ℝ) := by positivity
    rw [ht]; linarith
  have hdL : d ≤ L := by
    calc d ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
  have hdd := g₀.2
  have b₁ : d₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans hdd)
  have b₂ : d₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hdd)
  have b₃ : d₃ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hdd)
  have b₄ : d₄ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdd))
  have b₅ : d₅ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdd))
  have h4L : 1 ≤ 4 * L := by linarith
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hceil : ∀ x : ℝ, 0 ≤ x → x ≤ L → (2 * ⌈x / 3⌉₊ + 1 : ℝ) ^ 2 ≤ (4 * L) ^ 2 := fun x hx hxL => by
    have := (Nat.ceil_lt_add_one (show 0 ≤ x / 3 by positivity)).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have small : ∀ {Q : ℕ}, (Q : ℝ) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → (Q : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := fun {Q} h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h4L)).trans h
  have hP₀ := small hPL
  set P₁ : ℕ := P * (2 * ⌈d / 3⌉₊ + 1) ^ 2 with hP₁
  have hP₁' : (P₁ : ℝ) ≤ P * (4 * L) ^ 2 := by
    rw [hP₁]; push_cast
    exact mul_le_mul_of_nonneg_left (hceil d (by positivity) hdL) hP0
  have hP₁e : (P₁ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) :=
    hP₁'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4L (by norm_num)) hP0).trans hPL)
  set P₂ : ℕ := P₁ * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 with hP₂
  have hP₂e : (P₂ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hPL
    rw [hP₂]; push_cast
    calc (P₁ : ℝ) * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 ≤ (P * (4 * L) ^ 2) * (4 * L) ^ 2 := mul_le_mul hP₁' (hceil (d / 3) (by positivity) (by linarith)) (by positivity) (by positivity)
      _ = _ := by ring
  have hc₁ : Covered P₁ (nbhd (d / 3) B) := Clus.Covered.nbhd' hP (Nat.le_ceil _)
  have hc₂' : Covered P₂ (nbhd (d / 3 / 3) (nbhd (d / 3) B)) := Clus.Covered.nbhd' hc₁ (Nat.le_ceil _)
  have hs₁ := separated_nbhd hs₀
  have hs₂ := separated_nbhd hs₁
  have conv : ∀ {B : Set (ν × Plane)} {D e e' : ℝ}, e ≤ e' → ReadFacts S ω β B D e → ReadFacts S ω β B D e' := fun he h =>
    ⟨h.norm, h.sub, fun f g => (h.inner f g).trans (by gcongr), fun t f => (h.heat t f).trans (by gcongr), fun X f => (h.reg X f).trans (by gcongr)⟩
  have r₀ := h₁ _ _ β P d _ (by linarith) hP hs₀ (g₂ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL)
  have r₁ := h₁ _ _ β P₁ (d / 3) _ (by linarith) hc₁ hs₁ (g₂ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith) (by linarith))
  have r₂ := h₁ _ _ β P₂ (d / 3 / 3) _ (by linarith) hc₂' hs₂ (g₂ P₂ (d / 3 / 3) (Nat.cast_nonneg _) hP₂e (by linarith) (by linarith))
  refine ⟨conv (g₃ P d (Nat.cast_nonneg _) hP₀ (by linarith)) r₀, conv (g₃ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith)) r₁, r₂.norm, fun F hF f => ?_, fun R hR Q hQ hfar f => ?_, fun F hF A hA f => ?_, fun A hA x => ?_, covered_bounded hP⟩
  · obtain ⟨⟨Λ, hΛ, hΛL, hF⟩, -⟩ := hF
    exact (h₂ _ _ β P d Λ F _ (by linarith) hΛ hF hP hs₀ (g₄ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL) f).trans (mul_le_mul_of_nonneg_right (g₅ P d Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL (by linarith)) (norm_nonneg _))
  · obtain ⟨R', hR', hRn⟩ := hR
    exact (h₃ _ R' t _ _ Q b₃ hR' hQ hfar f).trans (mul_le_mul_of_nonneg_right (g₆ R' t (Nat.cast_nonneg _) (small hRn) le_rfl) (norm_nonneg _))
  · obtain ⟨⟨Λ, hΛ, hΛL, hF⟩, -⟩ := hF
    exact (h₄ _ P t Λ F A b₄ hΛ hF (covered_mono hA hP) f).trans (mul_le_mul_of_nonneg_right (g₇ P t Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL le_rfl) (norm_nonneg _))
  · have h6 := h₅ _ P t A x b₅ (covered_mono hA hP)
    exact h6.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right (g₈ P t (Nat.cast_nonneg _) hP₀ le_rfl) (norm_nonneg _)) _) (by positivity))

/-! ### Composition -/

/-- **Product maps can be composed** on the ultraproduct. -/
theorem K_read_comp (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∀ᶠ L : ℝ in atTop, ∀ (ν κ κ' : Type) [Fintype ν] [Fintype κ] [Fintype κ'] (β : ν → κ) (β' : κ → κ') (B : Set (ν × Plane)) (B' : Set (κ × Plane)),
    Cov L B → SeparatedBy β (L ^ (1 / 3 : ℝ)) B → Cov L B' → SeparatedBy β' (L ^ (1 / 3 : ℝ)) B' → B ⊆ liftReg β B' → ∀ f : S.KK ω ν, S.Kread ω β' B' (S.Kread ω β B f) = S.Kread ω (β' ∘ β) B f := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := prop_products T hIn.lattice (T.m / 2) (half_pos hm) (half_lt_self hm)
  filter_upwards [ev_scale (3 * d₀), ev_read C (T.m / 6) (by positivity)] with L g₀ g₂
  intro ν κ κ' _ _ _ β β' B B' ⟨P, hP, hPL⟩ hs ⟨P', hP', hPL'⟩ hs' hB f
  have hL : 1 ≤ L := g₀.1
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  have hdt : L ^ (1 / 4 : ℝ) / 16 ≤ d := by
    have : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have h0 : 0 < L ^ (1 / 4 : ℝ) := by positivity
    linarith
  have hdL : d ≤ L := by
    calc d ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
  have h4L : 1 ≤ 4 * L := by linarith
  have small : ∀ {Q : ℕ}, (Q : ℝ) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → C * Q * Real.exp (-(T.m / 2 * (d / 3))) ≤ 1 / 2 := fun {Q} hQ => by
    have h1 := g₂ Q d (Nat.cast_nonneg _) ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h4L)).trans hQ) hdt hdL
    refine le_trans ?_ h1
    rw [show T.m / 2 * (d / 3) = T.m / 6 * d by ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ?_)) hC.le) (Real.exp_pos _).le
    have : (0 : ℝ) ≤ ⌈d / 3⌉₊ := Nat.cast_nonneg _
    linarith
  have hd0 : d₀ ≤ d := by linarith [g₀.2]
  have h1 : ∀ k ≥ k₀, _ := fun k hk => h k hk ν κ β P d B hd0 hP hs (small hPL)
  have h2 : ∀ k ≥ k₀, _ := fun k hk => h k hk κ κ' β' P' d B' hd0 hP' hs' (small hPL')
  have h3 : ∀ k ≥ k₀, _ := fun k hk => read_comp S k β β' B B' hB (h1 k hk).1 (h2 k hk).1
  have b1 : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (h1 k hk).2.1
  have b2 : Ultra.OpBdd fun k => S.readN k β' B' := opBdd_of_large (C := 2) (k₀ := k₀) fun k hk => (h2 k hk).2.1
  have b3 : Ultra.OpBdd fun k => S.readN k (β' ∘ β) B := opBdd_of_large (C := 4) (k₀ := k₀) fun k hk => by
    rw [← (h3 k hk).2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (2 : ℝ) * 2 := mul_le_mul (h2 k hk).2.1 (h1 k hk).2.1 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  unfold ScalingSequence.Kread
  rw [Ultra.map_mk _ b1 x hx, Ultra.map_mk _ b2 _ (b1.apply hx), Ultra.map_mk _ b3 x hx]
  refine mk_eq_of_ev (b2.apply (b1.apply hx)) (b3.apply hx) ?_
  filter_upwards [hω (eventually_ge_atTop k₀)] with k hk
  exact congrArg (fun A : S.L2 ν k →L[ℂ] S.L2 κ' k => A (x k)) (h3 k hk).2

end row

end Steps
end IsingCompleteness
