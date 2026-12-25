-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsAna

/-!
# The parts of a state, with a sharp bound of the energies

The energies of the parts exceed the energies of the state by a factor `1 + L^{-1/100}` at most, up to exponentially small parts. The proofs are those of `StepsState.lean` and `StepsAna.lean`, where the factor is `1 + 1 / (16 log L)`: the Gevrey constants of the cutoffs may be small powers of the scale.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

/-- Errors of the functions of the energy with a Gevrey constant that is at most a small power. -/
theorem ev_gevreyS (C c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ p t Λ : ℝ, 0 ≤ p → p ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → 1 ≤ Λ → Λ ≤ L ^ (1 / 50 : ℝ) → L ^ (1 / 4 : ℝ) / 16 ≤ t →
    C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (t / Λ))) ≤ Real.exp (-L ^ (1 / 11 : ℝ)) := by
  filter_upwards [ev_dom (4 / c * (|C| + 7)) (23 / 200) (1 / 11) (by norm_num) (by norm_num)] with L h p t Λ hp hpL hΛ hΛL ht
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have hΛ0 : 0 < Λ := by linarith
  have h1 : L ^ (1 / 40 : ℝ) ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ L ^ (1 / 11 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h3 : Λ ≤ L ^ (1 / 50 : ℝ) := hΛL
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

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **The facts of the rows hold for all names of all cuttings** that fit to the scale, for cutoffs of the energy with Gevrey constants that are at most a small power. -/
theorem name_factsS (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε b : ℝ) (hb : T.m / 4 < b) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (Λ : ℝ) (F : ℝ → ℝ),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → 1 ≤ Λ → Λ ≤ L ^ (1 / 50 : ℝ) → F ∈ Gevrey Λ (T.m / 4) b → NameFacts Em (err L) p (L ^ (1 / 3 : ℝ)) (stp L) F := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := K_read (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, hd₂, h₂⟩ := K_read_fun (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₃, d₃, hC₃, hd₃, h₃⟩ := K_cut (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₄, c₄, d₄, hC₄, hc₄, h₄⟩ := K_fun_local (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₅, d₅, hC₅, hd₅, h₅⟩ := occ_local Em hIn hω
  filter_upwards [ev_scale (max (max d₁ d₂) (max d₃ (max d₄ d₅))), ev_cover N₀ ε, ev_read C₁ (T.m / 18) (by positivity), ev_dist C₁ (T.m / 6) (by positivity), ev_read C₂ c₂ hc₂, ev_gevreyS C₂ c₂ hc₂,
    ev_dist C₃ (T.m / 2) (by positivity), ev_gevreyS C₄ c₄ hc₄, ev_dist C₅ (T.m / 2) (by positivity)] with L g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈
  intro 𝒯 ι _ 𝒩 n p Λ F hfit hcard hn hΛ hΛL hF
  have hL : 1 ≤ L := g₀.1
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set t := L ^ (1 / 4 : ℝ) / 16 with ht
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
  -- the numbers of balls
  obtain ⟨P, hP, hPn⟩ := covered_cells p hfit
  set q := 25 * (1 + max (ε * L) 1) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hE1 : 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
  have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
  have hbase : (N₀ : ℝ) * q * Real.exp (L ^ (1 / 40 : ℝ)) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := g₁
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have h4L : 1 ≤ 4 * L := by linarith
  have hceil : ∀ x : ℝ, 0 ≤ x → x ≤ L → (2 * ⌈x / 3⌉₊ + 1 : ℝ) ^ 2 ≤ (4 * L) ^ 2 := fun x hx hxL => by
    have := (Nat.ceil_lt_add_one (show 0 ≤ x / 3 by positivity)).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hPq : (P : ℝ) ≤ N₀ * q := hPn.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnN hq0)
  have hNq : 0 ≤ (N₀ : ℝ) * q := by positivity
  have hP₀ : (P : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P : ℝ) ≤ N₀ * q * 1 * 1 := by simpa using hPq
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  set P₁ : ℕ := P * (2 * ⌈d / 3⌉₊ + 1) ^ 2 with hP₁
  have hP₁' : (P₁ : ℝ) ≤ N₀ * q * (4 * L) ^ 2 := by
    rw [hP₁]; push_cast
    exact mul_le_mul hPq (hceil d (by positivity) hdL) (by positivity) hNq
  have hP₁e : (P₁ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P₁ : ℝ) ≤ N₀ * q * 1 * (4 * L) ^ 2 := by simpa using hP₁'
      _ ≤ _ := by gcongr <;> norm_num
  set P₂ : ℕ := P₁ * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 with hP₂
  have hP₂e : (P₂ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    rw [hP₂]; push_cast
    calc (P₁ : ℝ) * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 ≤ (N₀ * q * (4 * L) ^ 2) * (4 * L) ^ 2 := mul_le_mul hP₁' (hceil (d / 3) (by positivity) (by linarith)) (by positivity) (by positivity)
      _ = N₀ * q * 1 * (4 * L) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have hc₁ : Covered P₁ (nbhd (d / 3) (ownCells p.cell)) := Clus.Covered.nbhd' hP (Nat.le_ceil _)
  have hc₂' : Covered P₂ (nbhd (d / 3 / 3) (nbhd (d / 3) (ownCells p.cell))) := Clus.Covered.nbhd' hc₁ (Nat.le_ceil _)
  have hs₀ := separated_cells p hfit
  have hs₁ := separated_nbhd hs₀
  have hs₂ := separated_nbhd hs₁
  have conv : ∀ {β : Fin n → ι} {B : Set (Fin n × Plane)} {D e e' : ℝ}, e ≤ e' → ReadFacts S ω β B D e → ReadFacts S ω β B D e' := fun he h =>
    ⟨h.norm, h.sub, fun f g => (h.inner f g).trans (by gcongr), fun t f => (h.heat t f).trans (by gcongr), fun X f => (h.reg X f).trans (by gcongr)⟩
  have r₀ := h₁ _ _ p.fac P d _ (by linarith) hP hs₀ (g₂ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL)
  have r₁ := h₁ _ _ p.fac P₁ (d / 3) _ (by linarith) hc₁ hs₁ (g₂ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith) (by linarith))
  have r₂ := h₁ _ _ p.fac P₂ (d / 3 / 3) _ (by linarith) hc₂' hs₂ (g₂ P₂ (d / 3 / 3) (Nat.cast_nonneg _) hP₂e (by linarith) (by linarith))
  refine ⟨conv (g₃ P d (Nat.cast_nonneg _) hP₀ (by linarith)) r₀, conv (g₃ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith)) r₁, r₂.norm, fun f => ?_, fun r X hr A hA Q hQ hfar f => ?_, fun A hA f => ?_, fun A hA f => ?_, fun A hA b => ?_⟩
  · exact (h₂ _ _ p.fac P d Λ F _ (by linarith) hΛ hF hP hs₀ (g₄ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL) f).trans (mul_le_mul_of_nonneg_right (g₅ P d Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL (by linarith)) (norm_nonneg _))
  · obtain ⟨R, hR, hRn⟩ := covered_lift p hr X hfit
    have hRe : (R : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
      refine le_trans ?_ hbase
      calc (R : ℝ) ≤ q * (N₀ * Real.exp (L ^ (1 / 40 : ℝ))) := hRn.trans (by gcongr)
        _ = N₀ * q * Real.exp (L ^ (1 / 40 : ℝ)) * 1 := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
    exact (h₃ _ R t _ _ Q b₃ (covered_mono hA hR) hQ hfar f).trans (mul_le_mul_of_nonneg_right (g₆ R t (Nat.cast_nonneg _) hRe le_rfl) (norm_nonneg _))
  · exact (h₄ _ P t Λ F A b₄ hΛ hF (covered_mono hA hP) f).trans (mul_le_mul_of_nonneg_right (g₇ P t Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL le_rfl) (norm_nonneg _))
  · exact (h₄ _ P t Λ F _ b₄ hΛ hF (Clus.Covered.img (covered_mono hA hP) p.fac) f).trans (mul_le_mul_of_nonneg_right (g₇ P t Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL le_rfl) (norm_nonneg _))
  · have h6 := h₅ _ P t A b b₅ (covered_mono hA hP)
    rw [Fintype.card_fin] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right (g₈ P t (Nat.cast_nonneg _) hP₀ le_rfl) (norm_nonneg _)) _) (by positivity))

/-- The allowance for the energy in one step, sharp up to a small power of the scale. -/
noncomputable def gainS (L : ℝ) : ℝ := 1 + L ^ (-(1 / 100) : ℝ)

theorem gainS_ge {L : ℝ} (h : 1 ≤ L) : 1 ≤ gainS L := by
  unfold gainS; have : 0 < L ^ (-(1 / 100) : ℝ) := by positivity
  linarith

/-- The cutoff for energies up to `Y'`, with the facts of the rows. -/
theorem exists_cutS (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ Y' : ℝ, T.m ≤ Y' → Y' ≤ Y → ∃ (F : ℝ → ℝ) (Λ b : ℝ), F ∈ Gevrey Λ (T.m / 4) b ∧ b = gainS L * Y' ∧
    (∀ E, 0 ≤ F E ∧ F E ≤ 1) ∧ (∀ E, T.m / 2 ≤ E → E ≤ Y' → F E = 1) ∧ ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n),
      𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → NameFacts Em (err L) p (L ^ (1 / 3 : ℝ)) (stp L) F := by
  have hm := T.m_pos
  obtain ⟨A₀, hA₀, hcut⟩ := exists_sharp T.m hm
  have h1 := name_factsS Em hIn hω N₀ ε (2 * |Y| + T.m) (by linarith [abs_nonneg Y])
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop (max 2 A₀)] with L h2 hL1 h3
  have hL0 : 0 < L := by linarith
  refine ⟨hL1, fun Y' hY1 hY2 => ?_⟩
  set X := L ^ (1 / 100 : ℝ) with hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans h3
  have hXA : A₀ ≤ X := (le_max_right _ _).trans h3
  set η := L ^ (-(1 / 100) : ℝ) with hη
  have hηX : η = X⁻¹ := by rw [hη, hX, Real.rpow_neg hL0.le]
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hηX, one_div]; exact inv_anti₀ (by norm_num) hX2
  obtain ⟨F, hF, hF01, hF1⟩ := hcut Y' η hY1 hη0 hη1
  have hΛ : A₀ / η = A₀ * X := by rw [hηX, div_inv_eq_mul]
  have hX2' : L ^ (1 / 50 : ℝ) = X * X := by rw [hX, ← Real.rpow_add hL0]; norm_num
  refine ⟨F, A₀ / η, (1 + η) * Y', hF, rfl, hF01, hF1, fun 𝒯 ι _ 𝒩 n p hfit hcard hn => ?_⟩
  refine h2 𝒯 ι 𝒩 n p (A₀ / η) F hfit hcard hn ?_ ?_ ⟨hF.1, hF.2.1.trans (Set.Icc_subset_Icc le_rfl ?_), hF.2.2⟩
  · rw [hΛ]; nlinarith
  · rw [hΛ, hX2']; exact mul_le_mul_of_nonneg_right hXA (by linarith)
  · have h4 : Y' ≤ |Y| := hY2.trans (le_abs_self Y)
    nlinarith [abs_nonneg Y]

/-- **A part of a localized vector of bounded energy** is close to a localized vector of bounded energy. -/
theorem part_stateS (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (r Y' δ : ℝ) (X : Set Plane) (v : T.HH ι),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → 3 * stp L ≤ r → Y' ≤ Y → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y') v →
      ‖Em.emb ι v - S.KE ω (inner 𝒯 𝒩 r X) (Em.emb ι v)‖ ≤ δ →
        ∃ y : T.HH (Fin n), T.Occupied y ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic (gainS L * Y')) y ∧ ‖y‖ ≤ 2 * ‖v‖ ∧ ‖Em.part p.fac p.cell v - y‖ ≤ 2 * δ + 6 * err L * ‖v‖ ∧
          ‖Em.emb _ y - S.KE ω (pReg p (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (Em.emb _ y)‖ ≤ 2 ^ N₀ * (4 * err L) * ‖v‖ := by
  have hm := T.m_pos
  filter_upwards [exists_cutS Em hIn hω N₀ ε (max Y T.m)] with L ⟨hL1, hcut⟩
  intro 𝒯 ι _ 𝒩 n p r Y' δ X v hfit hcard hn hr hY hv hE hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  by_cases hv0 : v = 0
  · refine ⟨0, map_zero _, fun g _ _ => map_zero _, by simp, ?_, ?_⟩
    · rw [hv0, map_zero]; simpa using hδ0
    · simp only [map_zero, sub_zero, norm_zero]; positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no factors, so no cells
    have hn0 : IsEmpty (Fin n) := ⟨fun i => isEmptyElim (p.fac i)⟩
    have hY0 : 0 ≤ Y' := by
      by_contra h
      push Not at h
      exact hv0 (eq_zero_of_energies hv hE (by rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]; exact h))
    obtain ⟨F, Λ, b, -, -, -, -, hN⟩ := hcut T.m le_rfl (le_max_right _ _)
    have hr0 := (hN 𝒯 ι 𝒩 n p hfit hcard hn).read
    refine ⟨Em.part p.fac p.cell v, part_occupied Em _ _ _, empty_energies (mul_nonneg (by linarith [gainS_ge hL1]) hY0) _, ?_, ?_, ?_⟩
    · rw [part_apply]
      refine (occ_norm_le T _ _).trans ((back_norm Em _).trans ?_)
      rw [← (Em.emb ι).norm_map v]
      exact adjoint_norm_le (by norm_num) hr0.norm _
    · rw [sub_self, norm_zero]; positivity
    · rw [empty_local, sub_self, norm_zero]; positivity
  -- the energies are at least the gap
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hYm : T.m ≤ Y' := by
    by_contra h
    push Not at h
    exact hv0 (eq_zero_of_energies hv hE (by nlinarith))
  obtain ⟨F, Λ, b, hF, hb, hF01, hF1, hN⟩ := hcut Y' hYm (hY.trans (le_max_left _ _))
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hm4 : 0 < T.m / 4 := by positivity
  set t := stp L with ht
  set d := L ^ (1 / 3 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have htd : t < 2 * d / 3 := by
    have h1 : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : t = L ^ (1 / 4 : ℝ) / 16 := rfl
    rw [h2]; linarith
  have hr1 : 0 ≤ r := by linarith
  set B := ownCells p.cell with hB
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  set Q := pReg p (r - t) (Metric.cthickening t X) with hQ
  set Q₁ := pReg p (r - t - t) (Metric.cthickening (t + t) X) with hQ₁
  have hQB : Q ⊆ B := pReg_sub p (by linarith) _
  have hQ₁B : Q₁ ⊆ B := pReg_sub p (by linarith) _
  have hff : funOf F (KH1 S ω ι) (Em.emb ι v) = Em.emb ι v := by rw [← emb_funOf Em hm4 hF, funOf_id hm4 hF hF1 hv hE]
  obtain ⟨g, hg, h1, h2⟩ := part_core (β := p.fac) (B := B) (B' := nbhd (d / 3) B) (B'' := nbhd (d / 3 / 3) (nbhd (d / 3) B)) he.le (funOf_isSelfAdjoint F _) (funOf_isSelfAdjoint F _)
    (funOf_K_norm hIn.lattice hω hF01) N.read'.norm N.norm'' (N.read'.sub B hBB) (R := inner 𝒯 𝒩 r X) (Q := Q) (Q₁ := Q₁) (N.read'.reg _) N.energy
    (N.cut r X hr1 _ subset_rfl Q (hQB.trans hBB) (near_cells p hr1 hs0 htd X hfit)) hQ₁B (fun f => (norm_sub_KE_mono S (pReg_nbhd p hs0 hs0 X) _).trans (N.loc Q hQB f)) hff hδ
  rw [(Em.emb ι).norm_map] at hg h1 h2
  obtain ⟨y, hy, hyE⟩ := exists_low Em hIn hω hm4 hF (bounded_sub p hfit hQB) g
  rw [← hy] at h1 h2
  have hyn : ‖y‖ ≤ 2 * ‖v‖ := by
    rw [← (Em.emb _).norm_map y, hy]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans ((norm_KE_apply_le S _ _).trans hg)
  refine ⟨T.occ y, occupied_occ T _ y, by rw [← hb]; exact occ_energies hyE, (occ_norm_le T _ y).trans hyn, ?_, ?_⟩
  · rw [part_apply, ← map_sub]
    refine (occ_norm_le T _ _).trans ?_
    have h3 : Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v)) - y =
        Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v) - Em.emb _ y) := by rw [map_sub, back_emb]
    rw [h3]; exact (back_norm Em _).trans h1
  · have h3 := N.occ Q₁ hQ₁B y
    have h4 : nbhd t Q₁ ⊆ pReg p (r - 3 * t) (Metric.cthickening (3 * t) X) := by
      have h5 := pReg_nbhd p (r := r - t - t) hs0 (add_nonneg hs0 hs0) X
      rwa [show r - t - t - t = r - 3 * t by ring, show t + (t + t) = 3 * t by ring] at h5
    refine (norm_sub_KE_mono S h4 _).trans (h3.trans ?_)
    have h5 : (2 : ℝ) ^ n ≤ 2 ^ N₀ := pow_le_pow_right₀ (by norm_num) hn
    calc (2 : ℝ) ^ n * (err L * ‖y‖ + ‖Em.emb _ y - S.KE ω Q₁ (Em.emb _ y)‖) ≤ 2 ^ N₀ * (err L * (2 * ‖v‖) + 2 * err L * ‖v‖) := by gcongr
      _ = _ := by ring

end one

section ana
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

set_option maxHeartbeats 1600000 in
/-- **The analysis of a state is a state** for the blocks. -/
theorem ana_stateS (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r Y' q : ℝ) (X : Set Plane) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → 3 * stp L ≤ r → Y' ≤ 41 / 40 * P.Y → IsState Em c L Y' q (fun w => inner 𝒯 (𝒩 w) r X) v →
      IsState Em (c / 2) L (gainS L * Y') (Real.sqrt (2 * P.n₀.factorial) * q) (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (ana Em 𝒟 hm hb hn v) := by
  set N₀ := P.n₀ with hN₀
  set f₀ : ℝ := 2 * N₀.factorial with hf₀
  have hf1 : 1 ≤ f₀ := by
    have : (1 : ℝ) ≤ N₀.factorial := by exact_mod_cast N₀.factorial_pos
    rw [hf₀]; linarith
  set K : ℝ := 2 * ((2 * f₀ + 2 * 400) + (2 ^ N₀ * 4) ^ 2 * 4) with hK
  have hK0 : 0 ≤ K := by positivity
  filter_upwards [part_stateS Em hIn hω N₀ 𝒟.ε₁ (41 / 40 * P.Y), ev_state K N₀ c hc] with L hpart hnum
  intro 𝒯 I 𝒩 hb n hn r Y' q X v hfit hcard hr hY hv
  obtain ⟨hL1, herr, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := state_low Em hv
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  set M := Real.exp (N₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  -- the approximants
  choose y hyo hyE hyn hyd hyt using fun x : NIx 𝒯 𝒩 n => hpart 𝒯 (I.ι x.1) (𝒩 x.1) n x.2 r Y' (tl Em (inner 𝒯 (𝒩 x.1) r X) (u x.1)) X (u x.1) hfit (hcard x.1) hn hr hY (hu x.1).1 (hu x.1).2 le_rfl
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [hv.norm]
  have hcn : ∀ w, (Fintype.card (Names 𝒯 (𝒩 w) n) : ℝ) ≤ M := fun w => card_names_le (hcard w) hL0 hn
  -- sums over names of terms that depend on the component only
  have hsum : ∀ (s : Finset (NIx 𝒯 𝒩 n)) (g : I.W → ℝ) (G : ℝ), (∀ w, 0 ≤ g w) → (∀ s' : Finset I.W, ∑ w ∈ s', g w ≤ G) → ∑ x ∈ s, g x.1 ≤ M * G := fun s g G hg hG => by
    obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => hg _
    refine hs'.trans ?_
    calc ∑ w ∈ s', ∑ _p : Names 𝒯 (𝒩 w) n, g w ≤ ∑ w ∈ s', M * g w := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcn w) (hg w)
      _ ≤ M * G := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG s') (by linarith)
  have hu2 : ∀ s' : Finset I.W, ∑ w ∈ s', ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s' => (fam_sum_sq_le u s').trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hut : ∀ s' : Finset I.W, ∑ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 4 * (q * e) ^ 2 := fun s' => by
    have h1 : ∀ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 2 * tl Em (inner 𝒯 (𝒩 w) r X) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (inner 𝒯 (𝒩 w) r X) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := state_tail Em hv s'
    have h5 := (fam_sum_sq_le (v - u) s').trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  -- the family of the approximants
  have hyS : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, ‖y x‖ ^ 2 ≤ M * (16 * q ^ 2) := fun s => by
    have h1 : ∀ x ∈ s, ‖y x‖ ^ 2 ≤ 4 * ‖u x.1‖ ^ 2 := fun x _ => by
      calc ‖y x‖ ^ 2 ≤ (2 * ‖u x.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyn x) 2
        _ = 4 * ‖u x.1‖ ^ 2 := by ring
    have h2 := hsum s (fun w => 4 * ‖u w‖ ^ 2) (16 * q ^ 2) (fun w => by positivity) fun s' => by
      rw [← Finset.mul_sum]; linarith [hu2 s']
    exact (Finset.sum_le_sum h1).trans h2
  let y' : lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 := ⟨y, fam_mem hyS⟩
  have hnf : (n.factorial : ℝ) ≤ N₀.factorial := by exact_mod_cast Nat.factorial_le hn
  have hana : ∀ v, ‖anaP Em 𝒟 hm hb hn v‖ ≤ Real.sqrt f₀ * ‖v‖ := fun v =>
    (anaP_norm Em 𝒟 hm hb hn v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hf₀]; linarith)) (norm_nonneg _))
  -- the distance
  have hdist : ‖anaP Em 𝒟 hm hb hn v - y'‖ ≤ Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e) := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ x ∈ s, ‖(anaP Em 𝒟 hm hb hn v - y') x‖ ^ 2 ≤ 2 * ‖(anaP Em 𝒟 hm hb hn (v - u)) x‖ ^ 2 + 2 * (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 := fun x _ => by
      have h2 : (anaP Em 𝒟 hm hb hn v - y') x = (anaP Em 𝒟 hm hb hn (v - u)) x + (Em.part x.2.fac x.2.cell (u x.1) - y x) := by
        have h3 : (anaP Em 𝒟 hm hb hn u) x = Em.part x.2.fac x.2.cell (u x.1) := by rw [anaP_apply, ends_id 𝒟 hm hY (hu x.1).1 (hu x.1).2]
        have h4 : (anaP Em 𝒟 hm hb hn v - y') x = anaP Em 𝒟 hm hb hn v x - y x := rfl
        have h5 : anaP Em 𝒟 hm hb hn (v - u) x = anaP Em 𝒟 hm hb hn v x - anaP Em 𝒟 hm hb hn u x := by rw [map_sub]; rfl
        rw [h4, h5, h3]; abel
      rw [h2]
      have h4 := norm_add_le ((anaP Em 𝒟 hm hb hn (v - u)) x) (Em.part x.2.fac x.2.cell (u x.1) - y x)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add_right (hyd x) _)) 2
      exact h5.trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ x ∈ s, ‖(anaP Em 𝒟 hm hb hn (v - u)) x‖ ^ 2 ≤ f₀ * (q * e) ^ 2 := by
      refine (fam_sum_sq_le _ s).trans ?_
      have h3 := (hana (v - u)).trans (mul_le_mul_of_nonneg_left hvu (Real.sqrt_nonneg _))
      calc _ ≤ (Real.sqrt f₀ * (q * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h3 : ∑ x ∈ s, (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) x.1 ≤ M * (400 * (q * e) ^ 2) := by
      refine hsum s (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2) (400 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_
      have h4 : ∀ w ∈ s', (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * err L * ‖u w‖) ^ 2 ≤ 8 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 + 72 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h5 : err L * ‖u w‖ ≤ e * ‖u w‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        have h6 := tl_nonneg Em (inner 𝒯 (𝒩 w) r X) (u w)
        have h7 : 0 ≤ err L * ‖u w‖ := mul_nonneg (err_pos L).le (norm_nonneg _)
        calc _ ≤ (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + 6 * (e * ‖u w‖)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ _ := (sq_split _ _).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left (hu2 s') (show 0 ≤ 72 * e ^ 2 by positivity)
      nlinarith [hut s', sq_nonneg (q * e)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : f₀ * (q * e) ^ 2 ≤ f₀ * M * (q * e) ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hM1) (sq_nonneg _)
    nlinarith [sq_nonneg (q * e)]
  refine pts_state Em (v := anaP Em 𝒟 hm hb hn v) (y := y') (a := Real.sqrt ((2 * f₀ + 2 * 400) * M) * (q * e)) (b := Real.sqrt ((2 ^ N₀ * 4) ^ 2 * 4 * M) * (q * e)) (by positivity) (fun x => part_occupied Em _ _ _) ?_ hyE (by positivity) hdist (fun s => ?_) ?_
  · exact (hana v).trans (mul_le_mul_of_nonneg_left hv.norm (Real.sqrt_nonneg _))
  · have h0 : ∀ x ∈ s, tl Em (pReg x.2 (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (y x) ^ 2 ≤ (2 ^ N₀ * (4 * err L) * ‖u x.1‖) ^ 2 := fun x _ => pow_le_pow_left₀ (tl_nonneg Em _ _) (hyt x) 2
    refine (Finset.sum_le_sum h0).trans ((hsum s (fun w => (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2) ((2 ^ N₀ * 4) ^ 2 * 4 * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => ?_).trans (le_of_eq ?_))
    · have h1 : ∀ w ∈ s', (2 ^ N₀ * (4 * err L) * ‖u w‖) ^ 2 ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        have h2 := pow_le_pow_left₀ (err_pos L).le herr 2
        calc _ = (2 ^ N₀ * 4) ^ 2 * err L ^ 2 * ‖u w‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 ^ N₀ * 4) ^ 2 * e ^ 2 * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (hu2 s') (by positivity)
        _ = _ := by ring
    · rw [sqrt_mul_sq (by positivity)]; ring
  · have s1 : (Real.sqrt f₀ * q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ 2 = f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc, sqrt_mul_sq (by linarith)]; ring
    rw [s1, sqrt_mul_sq (by positivity), sqrt_mul_sq (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    have h2 : 0 ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by positivity
    calc 2 * ((2 * f₀ + 2 * 400) * M * (q * e) ^ 2 + (2 ^ N₀ * 4) ^ 2 * 4 * M * (q * e) ^ 2) = q ^ 2 * (K * M * e ^ 2) := by rw [hK]; ring
      _ ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := h1
      _ ≤ f₀ * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc]; exact le_mul_of_one_le_left h2 hf1

end ana

end IsingCompleteness.StepsComp
