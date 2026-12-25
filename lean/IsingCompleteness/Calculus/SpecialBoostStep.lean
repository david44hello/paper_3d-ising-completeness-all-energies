-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostChain

/-!
# The properties of the states in small cells

Averages over small motions, differences, the replacement of the size by the norm, and the first differences, for the families `St` of localized states.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-! ### Averages in a Banach space -/

section avg
variable {E X F : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem avg_int {R : E → X →L[ℂ] X} (hn : ∀ ζ x, ‖R ζ x‖ = ‖x‖) (hc : ∀ x, Continuous fun ζ => R ζ x) {g : E → ℝ} (hg : Integrable g) (x : X) : Integrable fun ζ => g ζ • R ζ x := by
  refine (hg.norm.mul_const ‖x‖).mono' (hg.aestronglyMeasurable.smul (hc x).aestronglyMeasurable) (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, hn]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem avg_norm {R : E → X →L[ℂ] X} (hn : ∀ ζ x, ‖R ζ x‖ = ‖x‖) {g : E → ℝ} (hg : Integrable g) (x : X) : ‖∫ ζ, g ζ • R ζ x‖ ≤ (∫ ζ, |g ζ|) * ‖x‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.abs.mul_const _) (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, hn, Real.norm_eq_abs]

theorem avg_apply [CompleteSpace X] [CompleteSpace F] {R : E → X →L[ℂ] X} (hn : ∀ ζ x, ‖R ζ x‖ = ‖x‖) (hc : ∀ x, Continuous fun ζ => R ζ x) {g : E → ℝ} (hg : Integrable g) (x : X) (A : X →L[ℂ] F) :
    A (∫ ζ, g ζ • R ζ x) = ∫ ζ, g ζ • A (R ζ x) := by
  rw [← A.integral_comp_comm (avg_int hn hc hg x)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  change A (g ζ • R ζ x) = g ζ • A (R ζ x)
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- An operator with values bounded by `b` on the support gives an average bounded by `∫ |g| b`. -/
theorem avg_apply_le [CompleteSpace X] [CompleteSpace F] {R : E → X →L[ℂ] X} (hn : ∀ ζ x, ‖R ζ x‖ = ‖x‖) (hc : ∀ x, Continuous fun ζ => R ζ x) {g : E → ℝ} (hg : Integrable g) (hs : ∀ ζ, 1 < ‖ζ‖ → g ζ = 0) (x : X)
    (A : X →L[ℂ] F) {b : ℝ} (hb : ∀ ζ, ‖ζ‖ ≤ 1 → ‖A (R ζ x)‖ ≤ b) : ‖A (∫ ζ, g ζ • R ζ x)‖ ≤ (∫ ζ, |g ζ|) * b := by
  rw [avg_apply hn hc hg, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.abs.mul_const _) (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hζ : 1 < ‖ζ‖
  · rw [hs ζ hζ, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hb ζ (not_lt.1 hζ)) (abs_nonneg _)

end avg

section st
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {n : ℕ} {W : Type} [Fintype W]

theorem reg_two {m L : ℝ} (hm : 0 ≤ m) (z : Fin n → Plane) : (balls z fun _ => m * cel L) ⊆ balls z fun _ => 2 * m * cel L := fun x hx => le_trans hx (by
  have : 0 ≤ m * cel L := by
    by_cases h : 0 ≤ cel L
    · positivity
    · have h1 : dist x.2 (z x.1) ≤ m * cel L := hx
      exact dist_nonneg.trans h1
  change m * cel L ≤ 2 * m * cel L
  linarith)

/-- Differences. -/
theorem st_sub {L m Y c c' : ℝ} (hm : 0 ≤ m) (hY : 0 ≤ Y) (he : sm c L ≤ sm c' L) {z : W → Fin n → Plane} {v v' : Fml W (T.HH (Fin n))} {q : ℝ} (h : St Em L m Y c z v q) (h' : St Em L m Y c z v' q) :
    St Em L (2 * m) (1024 * Y) c' z (v - v') (4 * q) := by
  have hq := h.nonneg
  obtain ⟨hvq, u, hu, hvu, hut⟩ := h
  obtain ⟨hvq', u₂, hu₂, hvu₂, hut₂⟩ := h'
  have he0 := sm_pos c L
  have he'0 := sm_pos c' L
  refine ⟨(norm_sub_le _ _).trans (by linarith), u - u₂, fun w => ⟨?_, fun f hf h0 => ?_⟩, ?_, ?_⟩
  · change T.occ (u w - u₂ w) = u w - u₂ w
    rw [map_sub, show T.occ (u w) = u w from (hu w).1, show T.occ (u₂ w) = u₂ w from (hu₂ w).1]
  · change cfc f (T.stepH (Fin n)) (u w - u₂ w) = 0
    have h1 : ∀ E ∈ Set.Iic Y, f (Real.exp (-E)) = 0 := fun E hE => h0 E (Set.Iic_subset_Iic.2 (by linarith : Y ≤ 1024 * Y) hE)
    rw [map_sub, (hu w).2 f hf h1, (hu₂ w).2 f hf h1, sub_zero]
  · have h1 : v - v' - (u - u₂) = (v - u) - (v' - u₂) := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add hvu hvu₂).trans ?_)
    calc sm c L * q + sm c L * q = sm c L * (2 * q) := by ring
      _ ≤ sm c' L * (4 * q) := by gcongr; norm_num
  · refine (sum_sq_le (fun w => tlB_nonneg Em _ _) (fun w => (tlB_sub Em _ (u w) (u₂ w)).trans (add_le_add (tlB_mono Em (reg_two hm (z w)) _) (tlB_mono Em (reg_two hm (z w)) _))) (by positivity) (by positivity) hut hut₂).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc 2 * (sm c L * q + sm c L * q) = sm c L * (4 * q) := by ring
      _ ≤ _ := by gcongr

/-- The size may be replaced by the norm. -/
theorem st_small {L m Y c c' : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hY : 0 ≤ Y) (he : L * sm c L ≤ sm c' L) {z : W → Fin n → Plane} {v : Fml W (T.HH (Fin n))} {q q' : ℝ} (h : St Em L m Y c z v q) (hv : ‖v‖ ≤ q') (hq : L⁻¹ * q ≤ q') :
    St Em L (2 * m) (1024 * Y) c' z v q' := by
  have hq0 := h.nonneg
  obtain ⟨hvq, u, hu, hvu, hut⟩ := h
  have he0 := sm_pos c L
  have hq'0 : 0 ≤ q' := (norm_nonneg _).trans hv
  have h1 : sm c L * q ≤ sm c' L * q' := by
    have h2 : q ≤ L * q' := by rwa [inv_mul_le_iff₀ hL] at hq
    calc sm c L * q ≤ sm c L * (L * q') := by gcongr
      _ = L * sm c L * q' := by ring
      _ ≤ _ := by gcongr
  refine ⟨hv, u, fun w => ⟨(hu w).1, Steps.energiesIn_mono (Set.Iic_subset_Iic.2 (by linarith)) (hu w).2⟩, hvu.trans h1, ?_⟩
  exact (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (tlB_nonneg Em _ _) (tlB_mono Em (reg_two hm (z w)) (u w)) 2).trans (hut.trans (pow_le_pow_left₀ (by positivity) h1 2))

theorem st_u {L m Y c : ℝ} (he : sm c L ≤ 1) {z : W → Fin n → Plane} {v u : Fml W (T.HH (Fin n))} {q : ℝ} (h : St Em L m Y c z v q) (hvu : ‖v - u‖ ≤ sm c L * q) : ‖u‖ ≤ 2 * q := by
  have hq0 := h.nonneg
  have h1 := norm_sub_le v (v - u)
  rw [sub_sub_cancel] at h1
  nlinarith [h.1]

/-- **Averages** of small motions. -/
theorem st_avg {R₀ m Y c c' cl cb d₀ M₀ L : ℝ} (hR : 0 ≤ R₀) (hm : 0 ≤ m) (n₁ : ℕ) (hN : ChainNum R₀ m c c' cl cb d₀ M₀ L)
    (hlist : ∀ M ≥ M₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (z : ι → Plane) (r ε K h : ℝ) (u : T.HH ι) (l : List (Elt ι)),
      Fintype.card ι ≤ n₁ → K ≤ M ^ (1 / 500 : ℝ) → M * h ≤ K → r + 10 * M ^ (1 / 4 : ℝ) ≤ M ^ (1 + 1 / 500 : ℝ) → 0 ≤ ε → Lc Em z r ε Y u → l.length ≤ 10 → (∀ e ∈ l, Small K h e) →
        Lc Em z (r + 10 * M ^ (1 / 4 : ℝ)) (Real.exp (10 * M ^ (1 / 25 : ℝ)) * (ε + 10 * Real.exp (-(cl * M ^ (1 / 20 : ℝ))) * ‖u‖)) (1024 * Y) ((l.map (elop T z)).prod u))
    (hL0 : L ≠ 0) (z : W → Fin n → Plane) (hn₁ : n ≤ n₁) (hz : ∀ w i, ‖z w i‖ ≤ R₀ * L) {v : Fml W (T.HH (Fin n))} {q : ℝ} (hv : St Em L m Y c z v q) (t : ℝ) (g : (Fin n → E₁) → ℝ) (ht0 : 0 ≤ t) (ht : t ≤ L ^ (1 / 5000 : ℝ))
    (hg : Integrable g) (hgs : ∀ ζ, 1 < ‖ζ‖ → g ζ = 0) :
    St Em L (2 * m) (1024 * Y) c' z (∫ ζ, g ζ • (qRep T (Equiv.refl (Fin n)) 0 L hL0 W).R ((L⁻¹ * t) • ζ) v) ((∫ ζ, |g ζ|) * q) := by
  obtain ⟨k0, a1, a2, a3, a4, a5, a6, a7, a8, -, -, -, a12⟩ := hN
  have hLp : 0 < L := by linarith
  have hq := hv.nonneg
  have hv0 := hv
  obtain ⟨hvq, u, hu, hvu, hut⟩ := hv
  have he0 := sm_pos c L
  have he'0 := sm_pos c' L
  have hee : sm c L ≤ sm c' L := (le_mul_of_one_le_left he0.le k0).trans a8
  have hun := st_u Em a12 hv0 hvu
  set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL0 W with hΓ
  let R : (Fin n → E₁) → Fml W (T.HH (Fin n)) →L[ℂ] Fml W (T.HH (Fin n)) := fun ζ => Γ.R ((L⁻¹ * t) • ζ)
  have hRn : ∀ ζ x, ‖R ζ x‖ = ‖x‖ := fun ζ x => Γ.norm_R _ x
  have hRc : ∀ x, Continuous fun ζ => R ζ x := fun x => (Γ.cont_R x).comp (continuous_const_smul _)
  set I := ∫ ζ, |g ζ| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  let pr : ∀ w : W, Fml W (T.HH (Fin n)) →L[ℂ] T.HH (Fin n) := fun w => PiLp.proj 2 (fun _ : W => T.HH (Fin n)) w
  set E := Real.exp (10 * cel L ^ (1 / 25 : ℝ)) with hE
  set b := Real.exp (-(cl * cel L ^ (1 / 20 : ℝ))) with hb
  have hE0 : 0 < E := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hmem : ∀ (w : W) (ζ : Fin n → E₁), ‖ζ‖ ≤ 1 → Lc Em (z w) (2 * m * cel L) (E * (tlB Em (balls (z w) fun _ => m * cel L) (u w) + 10 * b * ‖u w‖)) (1024 * Y) (pr w (R ζ u)) := fun w ζ hζ => by
    have h1 : ‖t • ζ‖ ≤ L ^ (1 / 5000 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_right ht0 hζ).trans ht
    obtain ⟨l, hl1, hl2, hl3⟩ := move_list (T := T) hLp hR (z w) (hz w) (t • ζ) h1 a3
    have h2 : pr w (R ζ u) = (l.map (elop T (z w))).prod (u w) := by
      rw [← hl3]
      change (tRep T (Equiv.refl (Fin n)) 0 L hL0).R ((L⁻¹ * t) • ζ) (u w) = _
      rw [mul_smul]
    rw [h2]
    have hK1 : 1 ≤ (1 + 2 * R₀) * L ^ (1 / 5000 : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow k0 (by norm_num))
    exact (hlist (cel L) a6 (Fin n) (z w) (m * cel L) _ ((1 + 2 * R₀) * L ^ (1 / 5000 : ℝ)) (2 * √(L ^ (1 / 5000 : ℝ) / L)) (u w) l (by rwa [Fintype.card_fin]) a1 (a2.trans hK1) a4 (norm_nonneg _) ⟨(hu w).1, (hu w).2, le_rfl⟩ hl1.le hl2).mono
      (by linarith) le_rfl le_rfl
  have hu' : ∀ w, (∫ ζ, g ζ • R ζ u) w = ∫ ζ, g ζ • pr w (R ζ u) := fun w => avg_apply hRn hRc hg u (pr w)
  refine ⟨(avg_norm hRn hg v).trans (by gcongr), ∫ ζ, g ζ • R ζ u, fun w => ⟨?_, fun f hf h0 => ?_⟩, ?_, ?_⟩
  · have h1 := avg_apply hRn hRc hg u ((T.occ : T.HH (Fin n) →L[ℂ] T.HH (Fin n)).comp (pr w))
    change T.occ ((∫ ζ, g ζ • R ζ u) w) = (∫ ζ, g ζ • R ζ u) w
    refine h1.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun ζ => ?_)) (hu' w).symm)
    change g ζ • T.occ (pr w (R ζ u)) = g ζ • pr w (R ζ u)
    by_cases hζ : 1 < ‖ζ‖
    · rw [hgs ζ hζ, zero_smul, zero_smul]
    · rw [show T.occ (pr w (R ζ u)) = pr w (R ζ u) from (hmem w ζ (not_lt.1 hζ)).occ]
  · have h1 := avg_apply hRn hRc hg u ((cfc f (T.stepH (Fin n))).comp (pr w))
    change cfc f (T.stepH (Fin n)) ((∫ ζ, g ζ • R ζ u) w) = 0
    refine h1.trans ((integral_congr_ae (Eventually.of_forall fun ζ => ?_)).trans (integral_zero _ _))
    change g ζ • cfc f (T.stepH (Fin n)) (pr w (R ζ u)) = 0
    by_cases hζ : 1 < ‖ζ‖
    · rw [hgs ζ hζ, zero_smul]
    · rw [(hmem w ζ (not_lt.1 hζ)).energy f hf h0, smul_zero]
  · have h1 : (∫ ζ, g ζ • R ζ v) - (∫ ζ, g ζ • R ζ u) = ∫ ζ, g ζ • R ζ (v - u) := by
      rw [← integral_sub (avg_int hRn hRc hg v) (avg_int hRn hRc hg u)]
      exact integral_congr_ae (Eventually.of_forall fun ζ => by simp only [map_sub, smul_sub])
    change ‖(∫ ζ, g ζ • R ζ v) - (∫ ζ, g ζ • R ζ u)‖ ≤ _
    rw [h1]
    refine (avg_norm hRn hg _).trans ?_
    calc I * ‖v - u‖ ≤ I * (sm c' L * q) := by gcongr; exact hvu.trans (by gcongr)
      _ = sm c' L * (I * q) := by ring
  · have h1 : ∀ w, tlB Em (balls (z w) fun _ => 2 * m * cel L) ((∫ ζ, g ζ • R ζ u) w) ≤ (I * E) * tlB Em (balls (z w) fun _ => m * cel L) (u w) + (I * E * (10 * b)) * ‖u w‖ := fun w => by
      have h2 := avg_apply_le hRn hRc hg hgs u ((tlO Em (balls (z w) fun _ => 2 * m * cel L)).comp (pr w)) (fun ζ hζ => (hmem w ζ hζ).tail)
      refine h2.trans (le_of_eq ?_)
      ring
    have hu2 : ∑ w, ‖u w‖ ^ 2 ≤ (2 * q) ^ 2 := by rw [fml_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hun 2
    refine (sum_sq_le (fun w => tlB_nonneg Em _ _) h1 (by positivity) (by positivity) (sum_sq_mul (I * E) hut) (sum_sq_mul (I * E * (10 * b)) hu2)).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc 2 * (I * E * (sm c L * q) + I * E * (10 * b) * (2 * q)) = 2 * I * q * (E * (sm c L + 20 * b)) := by ring
      _ ≤ 2 * I * q * (sm c' L / 2) := by gcongr
      _ = _ := by ring

/-- **First differences** of small motions. -/
theorem st_move {R₀ m Y c c' cl cb d₀ M₀ L C : ℝ} (hR : 0 ≤ R₀) (hm : 0 < m) (hC : 0 < C) (n₁ : ℕ) (hN : ChainNum R₀ m c c' cl cb d₀ M₀ L)
    (hfirst : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (z : ι → Plane) (r ε K h : ℝ) (u : T.HH ι) (e : Elt ι),
      Fintype.card ι ≤ n₁ → d₀ ≤ r → Lc Em z r ε Y u → Small K h e → 0 ≤ K → 0 ≤ h → 0 ≤ ε → ‖elop T z e u - u‖ ≤ C * ((K + r * h) * ‖u‖ + ε + (1 + r) ^ 2 * Real.exp (-(cb * Real.sqrt r)) * ‖u‖))
    (hL0 : L ≠ 0) (z : W → Fin n → Plane) (hn : 0 < n) (hn₁ : n ≤ n₁) (hz : ∀ w i, ‖z w i‖ ≤ R₀ * L) {v : Fml W (T.HH (Fin n))} {q : ℝ} (hv : St Em L m Y c z v q) (ξ : Fin n → E₁) (hξ : ‖ξ‖ ≤ 1) :
    ‖(qRep T (Equiv.refl (Fin n)) 0 L hL0 W).R (L⁻¹ • ξ) v - v‖ ≤ (80 * C * (1 + 2 * R₀ + 2 * m) + 80 * C + 4) * (‖ξ‖ + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q := by
  obtain ⟨k0, -, -, a3, -, -, -, -, -, a9, a10, a11, a12⟩ := hN
  have hLp : 0 < L := by linarith
  have hq := hv.nonneg
  have hv0 := hv
  obtain ⟨hvq, u, hu, hvu, hut⟩ := hv
  have he0 := sm_pos c L
  have hun := st_u Em a12 hv0 hvu
  have hu2 : ∑ w, ‖u w‖ ^ 2 ≤ (2 * q) ^ 2 := by rw [fml_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hun 2
  set r := m * cel L with hr
  have hcel0 : 0 < cel L := by unfold cel; positivity
  have hr0 : 0 < r := by positivity
  set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL0 W with hΓ
  have hx0 := norm_nonneg ξ
  set x := ‖ξ‖ with hx
  set h := 2 * √(x / L) with hh
  have hh0 : 0 ≤ h := by positivity
  set A := (1 + 2 * R₀) * x + r * h with hA
  have hA0 : 0 ≤ A := by positivity
  have hrh : r * h = 2 * m * (x ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ)) := by
    rw [hr, hh, Real.sqrt_eq_rpow, Real.div_rpow hx0 hLp.le, cel]
    have : L ^ (2 / 5 : ℝ) / L ^ (1 / 2 : ℝ) = L ^ (-(1 / 10) : ℝ) := by rw [← Real.rpow_sub hLp]; norm_num
    rw [← this]; ring
  set l2 := L ^ (-2 : ℝ) with hl2
  have hl20 : 0 ≤ l2 := by positivity
  have hone : ∀ w, ‖(Γ.R (L⁻¹ • ξ) u - u) w‖ ≤ 10 * C * (A + l2) * ‖u w‖ + 10 * C * tlB Em (balls (z w) fun _ => r) (u w) := fun w => by
    obtain ⟨l, hl1, hl2, hl3⟩ := move_list (T := T) hLp hR (z w) (hz w) ξ le_rfl (by
      refine le_trans ?_ a3
      gcongr
      exact hξ.trans (Real.one_le_rpow k0 (by norm_num)))
    have h2 : (Γ.R (L⁻¹ • ξ) u - u) w = (l.map (elop T (z w))).prod (u w) - u w := by rw [← hl3]; rfl
    rw [h2]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h3 := list_diff (T := T) (z w) l (u w) _ fun e' he' => hfirst (Fin n) (z w) r (tlB Em (balls (z w) fun _ => r) (u w)) ((1 + 2 * R₀) * x) h (u w) e' (by rwa [Fintype.card_fin]) a11 ⟨(hu w).1, (hu w).2, le_rfl⟩ (hl2 e' he') (by positivity) hh0
      (norm_nonneg _)
    refine h3.trans ?_
    rw [hl1]
    have h4 : (1 + r) ^ 2 * Real.exp (-(cb * √r)) * ‖u w‖ ≤ l2 * ‖u w‖ := mul_le_mul_of_nonneg_right a10 (norm_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 hC.le
    push_cast
    linarith
  have h5 : ‖Γ.R (L⁻¹ • ξ) u - u‖ ≤ 2 * (10 * C * (A + l2) * (2 * q) + 10 * C * (sm c L * q)) :=
    fml_le hone (by positivity) (by positivity) (sum_sq_mul _ hu2) (sum_sq_mul _ hut)
  have e1 : Γ.R (L⁻¹ • ξ) v - v = (Γ.R (L⁻¹ • ξ) (v - u) - (v - u)) + (Γ.R (L⁻¹ • ξ) u - u) := by rw [map_sub]; abel
  rw [e1]
  have h6 : ‖Γ.R (L⁻¹ • ξ) (v - u) - (v - u)‖ ≤ 2 * (sm c L * q) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Γ.norm_R]; linarith
  refine (norm_add_le _ _).trans ((add_le_add h6 h5).trans ?_)
  set y := x ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have h7 : sm c L * q ≤ l2 * q := by gcongr
  calc 2 * (sm c L * q) + 2 * (10 * C * (A + l2) * (2 * q) + 10 * C * (sm c L * q)) ≤ 2 * (l2 * q) + 2 * (10 * C * (A + l2) * (2 * q) + 10 * C * (l2 * q)) := by gcongr
    _ = (40 * C * ((1 + 2 * R₀) * x + 2 * m * y) + (60 * C + 2) * l2) * q := by rw [hA, hrh]; ring
    _ ≤ (80 * C * (1 + 2 * R₀ + 2 * m) + 80 * C + 4) * (x + y + l2) * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq
      have n1 : 0 ≤ C * R₀ * x := by positivity
      have n2 : 0 ≤ C * m * x := by positivity
      have n3 : 0 ≤ C * x := by positivity
      have n4 : 0 ≤ C * R₀ * y := by positivity
      have n5 : 0 ≤ C * m * y := by positivity
      have n6 : 0 ≤ C * y := by positivity
      have n7 : 0 ≤ C * R₀ * l2 := by positivity
      have n8 : 0 ≤ C * m * l2 := by positivity
      have n9 : 0 ≤ C * l2 := by positivity
      have e2 : (80 * C * (1 + 2 * R₀ + 2 * m) + 80 * C + 4) * (x + y + l2) - (40 * C * ((1 + 2 * R₀) * x + 2 * m * y) + (60 * C + 2) * l2) =
          120 * (C * x) + 80 * (C * R₀ * x) + 160 * (C * m * x) + 4 * x + 160 * (C * y) + 160 * (C * R₀ * y) + 80 * (C * m * y) + 4 * y + 100 * (C * l2) + 160 * (C * R₀ * l2) + 160 * (C * m * l2) + 2 * l2 := by ring
      have h8 : 0 ≤ (80 * C * (1 + 2 * R₀ + 2 * m) + 80 * C + 4) * (x + y + l2) - (40 * C * ((1 + 2 * R₀) * x + 2 * m * y) + (60 * C + 2) * l2) := by rw [e2]; positivity
      linarith

/-! ### The chain -/

/-- The parameters of the states: the radius of the cells, the bound for the energies and the rate of the errors. -/
structure Prm where
  m : ℝ
  Y : ℝ
  c : ℝ
  hm : 1 ≤ m
  hY : 0 ≤ Y
  hc : 0 < c

/-- What one step from the parameters `p` to `p'` gives at the scale `L`. -/
structure StepAt (R₀ : ℝ) (n₁ : ℕ) (p p' : Prm) (K L : ℝ) : Prop where
  avg : ∀ (hL0 : L ≠ 0) (n : ℕ) (W : Type) [Fintype W] (z : W → Fin n → Plane), 0 < n → n ≤ n₁ → (∀ w i, ‖z w i‖ ≤ R₀ * L) → ∀ (v : Fml W (T.HH (Fin n))) (q : ℝ), St Em L p.m p.Y p.c z v q →
    ∀ (t : ℝ) (g : (Fin n → E₁) → ℝ), 0 ≤ t → t ≤ L ^ (1 / 5000 : ℝ) → Integrable g → (∀ ζ, 1 < ‖ζ‖ → g ζ = 0) → St Em L p'.m p'.Y p'.c z (∫ ζ, g ζ • (qRep T (Equiv.refl (Fin n)) 0 L hL0 W).R ((L⁻¹ * t) • ζ) v) ((∫ ζ, |g ζ|) * q)
  sub : ∀ (n : ℕ) (W : Type) [Fintype W] (z : W → Fin n → Plane) (v v' : Fml W (T.HH (Fin n))) (q : ℝ), St Em L p.m p.Y p.c z v q → St Em L p.m p.Y p.c z v' q → St Em L p'.m p'.Y p'.c z (v - v') (4 * q)
  small : ∀ (n : ℕ) (W : Type) [Fintype W] (z : W → Fin n → Plane) (v : Fml W (T.HH (Fin n))) (q q' : ℝ), St Em L p.m p.Y p.c z v q → ‖v‖ ≤ q' → L⁻¹ * q ≤ q' → St Em L p'.m p'.Y p'.c z v q'
  move : ∀ (hL0 : L ≠ 0) (n : ℕ) (W : Type) [Fintype W] (z : W → Fin n → Plane), 0 < n → n ≤ n₁ → (∀ w i, ‖z w i‖ ≤ R₀ * L) → ∀ (v : Fml W (T.HH (Fin n))) (q : ℝ), St Em L p.m p.Y p.c z v q →
    ∀ ξ : Fin n → E₁, ‖ξ‖ ≤ 1 → ‖(qRep T (Equiv.refl (Fin n)) 0 L hL0 W).R (L⁻¹ • ξ) v - v‖ ≤ K * (‖ξ‖ + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ)) * q

theorem step_exists (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (R₀ : ℝ) (hR : 0 ≤ R₀) (n₁ : ℕ) (p : Prm) : ∃ (p' : Prm) (K Λ : ℝ), 4 ≤ K ∧ 1 ≤ Λ ∧ ∀ L ≥ Λ, StepAt Em R₀ n₁ p p' K L := by
  obtain ⟨m, Y, c, hm, hY, hc⟩ := p
  obtain ⟨cl, M₀, hcl, hM₀, hlist⟩ := list_state Em hIn hω Y hY n₁
  obtain ⟨C, cb, d₀, hC, hcb, hd₀, hfirst⟩ := elt_first Em hIn hω Y n₁
  have hc'0 : 0 < min c cl / 4 := by have := lt_min hc hcl; positivity
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 (chain_num R₀ m c (min c cl / 4) cl cb d₀ M₀ hm hc'0 (by linarith [min_le_left c cl]) (by linarith [min_le_right c cl]) hcb)
  have hm0 : 0 < m := by linarith
  refine ⟨⟨2 * m, 1024 * Y, min c cl / 4, by linarith, by linarith, hc'0⟩, 80 * C * (1 + 2 * R₀ + 2 * m) + 80 * C + 4, max Λ 1, by nlinarith [mul_nonneg hC.le hR, mul_pos hC hm0], le_max_right _ _, fun L hL => ?_⟩
  have hN := hΛ L ((le_max_left _ _).trans hL)
  have hLp : 0 < L := by linarith [hN.one]
  have hee : sm c L ≤ sm (min c cl / 4) L := (le_mul_of_one_le_left (sm_pos _ _).le hN.one).trans hN.a8
  exact ⟨fun hL0 n W _ z _ hn₁ hz v q hv t g ht0 ht hg hgs => st_avg Em hR hm0.le n₁ hN hlist hL0 z hn₁ hz hv t g ht0 ht hg hgs, fun n W _ z v v' q hv hv' => st_sub Em hm0.le hY hee hv hv',
    fun n W _ z v q q' hv h1 h2 => st_small Em hLp hm0.le hY hN.a8 hv h1 h2, fun hL0 n W _ z hn hn₁ hz v q hv ξ hξ => st_move Em hR hm0 hC n₁ hN hfirst hL0 z hn hn₁ hz hv ξ hξ⟩

/-- **The chain.** Families of localized states in cells of radius `m₀ L^{2/5}` near the ball of radius `R₀ L` are the first set of a chain with the exponent zero. The constants do not depend on the scale, the number of the members and the cells. -/
theorem chain_exists (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (R₀ : ℝ) (hR : 0 ≤ R₀) (n₁ : ℕ) (p : Prm) : ∃ K : ℕ → ℝ, (∀ j, 1 ≤ K j) ∧ ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ L ≥ Λ₀, ∀ (hL0 : L ≠ 0) (n : ℕ) (W : Type) [Fintype W] (z : W → Fin n → Plane),
    0 < n → n ≤ n₁ → (∀ w i, ‖z w i‖ ≤ R₀ * L) → ∃ 𝒲 : ℕ → ℝ → Set (Fml W (T.HH (Fin n))), States T (Equiv.refl (Fin n)) 0 L hL0 W (1 / 10000) 0 K 𝒲 ∧ ∀ v q, St Em L p.m p.Y p.c z v q → v ∈ 𝒲 0 q := by
  choose nx K Λ hK hΛ hstep using step_exists Em hIn hω R₀ hR n₁
  let s : ℕ → Prm := fun j => nx^[j] p
  have hs : ∀ j, s (j + 1) = nx (s j) := fun j => Function.iterate_succ_apply' nx j p
  let M : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), Λ (s i)
  have hMs : ∀ j, M (j + 1) = M j + Λ (s (j + 1)) := fun j => Finset.sum_range_succ _ _
  have hM0 : M 0 = Λ p := by simp [M, s]
  have hMpos : ∀ j, Λ (s j) ≤ M j := fun j => Finset.single_le_sum (f := fun i => Λ (s i)) (fun i _ => by linarith [hΛ (s i)]) (Finset.mem_range.2 (Nat.lt_succ_self j))
  have hM1 : ∀ j, 1 ≤ M j := fun j => (hΛ _).trans (hMpos j)
  have hMm : ∀ j, M j ≤ M (j + 1) := fun j => by rw [hMs]; linarith [hΛ (s (j + 1))]
  refine ⟨fun j => K (s j) + 2 * M j ^ 2, fun j => by nlinarith [hK (s j), sq_nonneg (M j)], M 0, hM1 0, fun L hL hL0 n W _ z hn hn₁ hz => ?_⟩
  have hL1 : 1 ≤ L := (hM1 0).trans hL
  have hLp : 0 < L := by linarith
  refine ⟨fun j q => {v | ‖v‖ ≤ q ∧ (M j ≤ L → St Em L (s j).m (s j).Y (s j).c z v q)}, ⟨fun j q v hv => hv.1, fun j q v hv t g ht0 ht hg hgs => ?_, fun j q v v' hv hv' => ?_, fun j q q' v hv h1 h2 => ?_, fun j q v hv ξ hξ => ?_⟩,
    fun v q hv => ⟨hv.1, fun _ => hv⟩⟩
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.1
    set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL0 W with hΓ
    set I := ∫ ζ, |g ζ| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have hKK : I * q ≤ (K (s j) + 2 * M j ^ 2) * I * q := by
      have h3 : 1 ≤ K (s j) + 2 * M j ^ 2 := by nlinarith [hK (s j), sq_nonneg (M j)]
      have h4 : 0 ≤ I * q := by positivity
      nlinarith
    refine ⟨((avg_norm (R := fun ζ => Γ.R ((L⁻¹ * t) • ζ)) (fun ζ x => Γ.norm_R _ x) hg v).trans (mul_le_mul_of_nonneg_left hv.1 hI0)).trans hKK, fun hj => ?_⟩
    rw [hs j]
    have h3 := hv.2 ((hMm j).trans hj)
    refine ((hstep (s j) L ((hMpos j).trans ((hMm j).trans hj))).avg hL0 n W z hn hn₁ hz v q h3 t g ht0 (ht.trans (le_of_eq (by norm_num))) hg hgs).mono hKK
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.1
    have hKK : 4 * q ≤ (K (s j) + 2 * M j ^ 2) * q := by gcongr; nlinarith [hK (s j), sq_nonneg (M j)]
    refine ⟨((norm_sub_le _ _).trans (by linarith [hv.1, hv'.1] : _ ≤ 4 * q)).trans hKK, fun hj => ?_⟩
    rw [hs j]
    have hj' := (hMm j).trans hj
    exact ((hstep (s j) L ((hMpos j).trans hj')).sub n W z v v' q (hv.2 hj') (hv'.2 hj')).mono hKK
  · have hq' : 0 ≤ q' := (norm_nonneg v).trans h1
    have hKK : q' ≤ (K (s j) + 2 * M j ^ 2) * q' := le_mul_of_one_le_left hq' (by nlinarith [hK (s j), sq_nonneg (M j)])
    refine ⟨h1.trans hKK, fun hj => ?_⟩
    rw [hs j]
    have hj' := (hMm j).trans hj
    exact ((hstep (s j) L ((hMpos j).trans hj')).small n W z v q q' (hv.2 hj') h1 h2).mono hKK
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.1
    set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL0 W with hΓ
    set Z := ‖ξ‖ * L ^ (0 : ℝ) + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ) with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have hKs := hK (s j)
    by_cases hj : M j ≤ L
    · have h3 := (hstep (s j) L ((hMpos j).trans hj)).move hL0 n W z hn hn₁ hz v q (hv.2 hj) ξ hξ
      refine h3.trans ?_
      have e : ‖ξ‖ + ‖ξ‖ ^ (1 / 2 : ℝ) * L ^ (-(1 / 10) : ℝ) + L ^ (-2 : ℝ) = Z := by rw [hZ, Real.rpow_zero, mul_one]
      rw [e]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · push Not at hj
      have h4 : ‖Γ.R (L⁻¹ • ξ) v - v‖ ≤ 2 * q := by
        refine (norm_sub_le _ _).trans ?_
        rw [Γ.norm_R]; linarith [hv.1]
      refine h4.trans ?_
      have e2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hLp.le]; norm_num
      have h5 : 1 ≤ M j ^ 2 * L ^ (-2 : ℝ) := by
        rw [e2, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hLp.le hj.le 2
      have h6 : L ^ (-2 : ℝ) ≤ Z := le_add_of_nonneg_left (by positivity)
      calc 2 * q ≤ 2 * (M j ^ 2 * L ^ (-2 : ℝ)) * q := by gcongr; linarith
        _ ≤ 2 * (M j ^ 2 * Z) * q := by gcongr
        _ ≤ (K (s j) + 2 * M j ^ 2) * Z * q := by
          have : 0 ≤ K (s j) * Z * q := by positivity
          nlinarith

end st

end IsingCompleteness.Bst
