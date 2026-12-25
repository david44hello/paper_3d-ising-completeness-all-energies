-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneRead

/-!
# Translations in space-time and product maps: the estimate for one name

The three steps are two evolutions in time, forward and backward, and one translation in space. Every evolution in time costs the power `1 / 20` of the error.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section geo
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

theorem pReg_nb (p : Names 𝒯 (ι := ι) 𝒩 n) {r s : ℝ} : nbhd s (pReg p r Set.univ) ⊆ pReg p (r - s) Set.univ := by
  rintro x ⟨y, hy, hxy⟩
  refine ⟨fun u hu => hy.1 u ?_, trivial⟩
  have h1 := dist_triangle y x.2 u
  rw [dist_comm y x.2] at h1
  simp only
  linarith

theorem pReg_anti (p : Names 𝒯 (ι := ι) 𝒩 n) {r r' : ℝ} (h : r' ≤ r) : pReg p r Set.univ ⊆ pReg p r' Set.univ := fun _ hx => ⟨fun u hu => hx.1 u (hu.trans h), trivial⟩

end geo

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem evW_occupied {ι : Type} [Fintype ι] {β : ι → ℝ} {τ : ℝ} {y : T.HH ι} (h : T.Occupied y) : T.Occupied (evW T β τ y) := mvH_occupied (b := fun i => (0, 0, -(β i * τ))) h

theorem evW_energies {ι : Type} [Fintype ι] {β : ι → ℝ} {τ : ℝ} {s : Set ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) s y) : EnergiesIn (T.stepH ι) s (evW T β τ y) := mvH_energies (b := fun i => (0, 0, -(β i * τ))) h

theorem ev_room : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 / 40 : ℝ) + 1 ≤ stp L ∧ 0 < stp L ∧ L ^ (1 / 4 : ℝ) = 16 * stp L ∧ 16 * stp L ≤ L ^ (1 / 3 : ℝ) ∧ L ^ (1 / 3 : ℝ) ≤ L := by
  filter_upwards [ev_dom 32 (1 / 4) (1 / 40) (by norm_num) (by norm_num)] with L h
  have hL := h.1
  have hlog := Real.log_nonneg hL
  have h1 : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
  have e : L ^ (1 / 4 : ℝ) = 16 * stp L := by unfold stp; ring
  have h2 := h.2
  rw [e] at h2
  refine ⟨hL, by linarith, by unfold stp; positivity, e, ?_, ?_⟩
  · rw [← e]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L

set_option maxHeartbeats 1600000 in
/-- **Translations by a vector for every factor and readings.** The second statement: the translated vector is localized. -/
theorem read_motion (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε₀ Y c : ℝ) (hY : 0 ≤ Y) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n),
    𝒯.Fits (ε₀ * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → Function.Surjective p.fac → (∀ y, ‖Em.readH p.fac p.cell y‖ ≤ 2 * ‖y‖) ∧
      ∀ (b : ι → Vec3) (r : ℝ) (x : T.HH (Fin n)), L ^ (1 / 4 : ℝ) ≤ r → T.Occupied x → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) x → (∀ i, ‖b i‖ ≤ L ^ (1 / 40 : ℝ)) → tl Em (pReg p r Set.univ) x ≤ sml c L * ‖x‖ →
        ‖mvH T b (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) x)‖ ≤ sml (c / 64000) L * ‖x‖ ∧
          tl Em (pReg p (r - L ^ (1 / 4 : ℝ)) Set.univ) (mvH T (b ∘ p.fac) x) ≤ sml (c / 64000) L * ‖x‖ := by
  have hm := T.m_pos
  obtain ⟨C₂, d₂, hC₂, hd₂, hloc⟩ := evW_local Em hIn hω
  obtain ⟨C₁, d₁, hC₁, hd₁, hmv⟩ := K_move_read (T := T) (ω := ω) hIn.lattice hω
  filter_upwards [exists_cut Em hIn hω N₀ ε₀ (max Y T.m), read_state Em hIn hω N₀ ε₀ Y, num_step 40 (2 * Y) c (by norm_num) (by linarith) hc, num_step 40 (2 * Y) (c / 40) (by norm_num) (by linarith) (by positivity),
    num_step 40 (2 * Y) (c / 40 / 40) (by norm_num) (by linarith) (by positivity), ev_scale (max d₁ d₂), ev_cover N₀ ε₀, ev_read C₁ (T.m / 18) (by positivity), ev_dist C₂ (T.m / 2) (by positivity), ev_room]
    with L hcut hread n₁ n₂ n₃ g₀ g₁ g₂ g₃ g₄
  obtain ⟨hL, hlog, hcut⟩ := hcut
  obtain ⟨-, hρs, hs0, hs16, hsd, hdL⟩ := g₄
  intro 𝒯 ι _ 𝒩 n p hfit hcard hn hsurj
  obtain ⟨F, Λ, b₀, -, -, -, -, hN⟩ := hcut T.m le_rfl (le_max_right _ _)
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set s := stp L with hs
  set ρ := L ^ (1 / 40 : ℝ) with hρ
  set B := ownCells p.cell with hB
  have hd0 : 0 < d := by positivity
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  have hrn : ∀ y, ‖Em.readH p.fac p.cell y‖ ≤ 2 * ‖y‖ := fun y => by
    rw [readH_apply, ← (Em.emb _).norm_map y]; exact (back_norm Em _).trans (N.read.norm _)
  refine ⟨hrn, fun b r x hr hx hE hb hδ => ?_⟩
  have hsub := N.read'.sub B hBB
  have hnor := N.read'.norm
  -- the number of balls
  obtain ⟨P, hP, hPn⟩ := covered_cells p hfit
  have hPe : (P : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ g₁
    have h4L : 1 ≤ 4 * L := by linarith
    have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
    have hE1 : 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
    calc (P : ℝ) ≤ 25 * (1 + max (ε₀ * L) 1) ^ 2 * n := hPn
      _ ≤ 25 * (1 + max (ε₀ * L) 1) ^ 2 * N₀ := mul_le_mul_of_nonneg_left hnN (by positivity)
      _ = N₀ * (25 * (1 + max (ε₀ * L) 1) ^ 2) * 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  have he := err_pos L
  set e := err L with hee
  set M := stN L with hM
  have hρM : ρ ≤ M := Nat.le_ceil _
  obtain ⟨bP, bM, bS⟩ := time_bounds hρM hb
  set E := Real.exp (2 * Y * M) with hEE
  have hE0 : 0 < E := Real.exp_pos _
  -- one evolution in time
  have step : ∀ (y : T.HH (Fin n)) (r' c' : ℝ) (β : ι → ℝ) (τ : ℝ), s ≤ r' → T.Occupied y → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) y → (∀ i, 0 ≤ β i ∧ β i ≤ M) → |τ| = 1 → 40 * (e + sml c' L) ≤ 1 →
      40 * E * (40 * (e + sml c' L)) ^ (1 / 20 : ℝ) + 40 * (e + sml c' L) ≤ sml (c' / 40) L → tl Em (pReg p r' Set.univ) y ≤ sml c' L * ‖y‖ →
        tl Em (pReg p (r' - s) Set.univ) (evW T (β ∘ p.fac) τ y) ≤ sml (c' / 40) L * ‖y‖ ∧
          ‖evW T β τ (Em.readH p.fac p.cell y) - Em.readH p.fac p.cell (evW T (β ∘ p.fac) τ y)‖ ≤ 3 * sml (c' / 40) L * ‖y‖ := by
    intro y r' c' β τ hr' hy hyE hβ hτ k₁ k₂ hyδ
    have hS0 := sml_pos c' L
    set S0 := sml c' L with hS0'
    set S1 := sml (c' / 40) L with hS1'
    set ε := 40 * (e + S0) with hε
    have hε0 : 0 < ε := by positivity
    have hε2 : 0 ≤ ε ^ (1 / 20 : ℝ) := by positivity
    have hy0 := norm_nonneg y
    have hr'0 : 0 ≤ r' := hs0.le.trans hr'
    have hY2 : EnergiesIn (T.stepH (Fin n)) (Set.Iic (2 * Y)) y := energiesIn_mono (Set.Iic_subset_Iic.2 (by linarith)) hyE
    have hR0 : pReg p r' Set.univ ⊆ B := pReg_sub p hr'0 _
    have hR1 : pReg p (r' - s) Set.univ ⊆ B := pReg_sub p (by linarith) _
    have t1 : tl Em (pReg p (r' - s) Set.univ) (evW T (β ∘ p.fac) τ y) ≤ S1 * ‖y‖ := by
      have h1 := hloc (Fin n) P s (pReg p r' Set.univ) y (β ∘ p.fac) M (2 * Y) τ ε S0 ((le_max_right _ _).trans g₀.2) (covered_mono hR0 hP) (by linarith) hY2 (fun i => hβ _) hτ hε0 (by
        have h2 := g₃ P s (Nat.cast_nonneg _) hPe le_rfl
        have h3 : C₂ * P * Real.exp (-(T.m / 2 * s)) ≤ e := h2
        rw [hε]; linarith) k₁ hyδ
      refine (tl_mono Em (pReg_nb p) _).trans (h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ k₂) hy0))
      have h4 : 0 ≤ E * ε ^ (1 / 20 : ℝ) := by positivity
      calc 2 * E * ε ^ (1 / 20 : ℝ) = 2 * (E * ε ^ (1 / 20 : ℝ)) := by ring
        _ ≤ 40 * (E * ε ^ (1 / 20 : ℝ)) + ε := by linarith
        _ = _ := by ring
    refine ⟨t1, ?_⟩
    obtain ⟨z, hzE, hzn, hzd, -⟩ := hread 𝒯 ι 𝒩 n p r' Y (tl Em (pReg p r' Set.univ) y) Set.univ y hfit hcard hn hr' le_rfl hsurj hy hyE le_rfl
    have hzE' : EnergiesIn (T.stepH ι) (Set.Iic (2 * Y)) z := by
      refine energiesIn_mono (Set.Iic_subset_Iic.2 (mul_le_mul_of_nonneg_right ?_ hY)) hzE
      unfold gain
      have : 1 / (16 * Real.log L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h1 := evW_read Em hIn.lattice hω N.read hnor hsub (β := β) (M := M) (Y := 2 * Y) (τ := τ) (ε := ε) (η := 8 * S0 + 2 * e) (θ := S0) (by linarith) hY2 hzE' hzn hβ hτ hε0 (by rw [hε]; linarith) k₁
      (hzd.trans (by nlinarith)) ((tl_mono Em hR0 y).trans hyδ)
    refine h1.trans ?_
    have h2 := (tl_mono Em hR1 _).trans t1
    have h3 : (8 * S0 + 2 * e + 8 * E * ε ^ (1 / 20 : ℝ)) * ‖y‖ ≤ S1 * ‖y‖ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ k₂) hy0
      have h4 : 0 ≤ E * ε ^ (1 / 20 : ℝ) := by positivity
      calc _ = 8 * S0 + 2 * e + 8 * (E * ε ^ (1 / 20 : ℝ)) := by ring
        _ ≤ 40 * (E * ε ^ (1 / 20 : ℝ)) + ε := by rw [hε]; linarith
        _ = _ := by ring
    calc _ = (8 * S0 + 2 * e + 8 * E * ε ^ (1 / 20 : ℝ)) * ‖y‖ + 2 * tl Em B (evW T (β ∘ p.fac) τ y) := by ring
      _ ≤ S1 * ‖y‖ + 2 * (S1 * ‖y‖) := add_le_add h3 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = _ := by ring
  set x₁ := evW T (tM b ∘ p.fac) 1 x with hx₁
  set x₂ := evW T (tP b ∘ p.fac) (-1) x₁ with hx₂
  set x₃ := T.moveH (spc b ∘ p.fac) x₂ with hx₃
  have e₃ : mvH T (b ∘ p.fac) x = x₃ := mvH_split (b ∘ p.fac) x
  have nx₁ : ‖x₁‖ = ‖x‖ := evW_norm T _ _ _
  have nx₂ : ‖x₂‖ = ‖x‖ := (evW_norm T _ _ _).trans nx₁
  have hx0 := norm_nonneg x
  obtain ⟨t₁, r₁⟩ := step x r c (tM b) 1 (by linarith) hx hE bM (by simp) n₁.2.1 n₁.2.2 hδ
  obtain ⟨t₂, r₂⟩ := step x₁ (r - s) (c / 40) (tP b) (-1) (by linarith) (evW_occupied hx) (evW_energies hE) bP (by simp) n₂.2.1 n₂.2.2 (by rw [nx₁]; exact t₁)
  rw [nx₁] at t₂ r₂
  set S1 := sml (c / 40) L with hS1
  set S2 := sml (c / 40 / 40) L with hS2
  have hS1p : 0 < S1 := sml_pos _ _
  have hS2p : 0 < S2 := sml_pos _ _
  have hpow : ∀ c', 0 ≤ 40 * E * (40 * (e + sml c' L)) ^ (1 / 20 : ℝ) := fun c' => by have := sml_pos c' L; positivity
  have hS12 : S1 ≤ S2 := by have h1 := n₂.2.2; have h2 := hpow (c / 40); linarith
  have hS3 : 40 * S2 ≤ sml (c / 64000) L := by
    have h1 := n₃.2.2
    have h2 := hpow (c / 40 / 40)
    rw [show c / 64000 = c / 40 / 40 / 40 by ring]
    linarith
  -- the translation in space
  have hR2 : pReg p (r - s - s) Set.univ ⊆ B := pReg_sub p (by linarith) _
  have t₂B : tl Em B x₂ ≤ S2 * ‖x‖ := (tl_mono Em hR2 _).trans t₂
  have t₃ : tl Em (nbhd (ρ + 1) (pReg p (r - s - s) Set.univ)) x₃ ≤ S2 * ‖x‖ := (tl_move Em hω (spc b ∘ p.fac) ρ (fun i => bS _) _ x₂).trans t₂
  have hR3 : nbhd (ρ + 1) (pReg p (r - s - s) Set.univ) ⊆ pReg p (r - L ^ (1 / 4 : ℝ)) Set.univ := (pReg_nb p).trans (pReg_anti p (by rw [hs16]; linarith))
  have t₃' : tl Em (pReg p (r - L ^ (1 / 4 : ℝ)) Set.univ) x₃ ≤ S2 * ‖x‖ := (tl_mono Em hR3 _).trans t₃
  have t₃B : tl Em B x₃ ≤ S2 * ‖x‖ := (tl_mono Em (pReg_sub p (by linarith) _) _).trans t₃'
  have hcov := hmv (Fin n) ι p.fac P d ρ B (spc b) (by linarith [(le_max_left d₁ d₂).trans g₀.2]) hP (separated_cells p hfit) (g₂ P d (Nat.cast_nonneg _) hPe (by linarith) hdL) bS (by linarith)
  have r₃ := move_read Em hω hnor hsub (spc b) hcov x₂
  rw [e₃]
  refine ⟨?_, t₃'.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)⟩
  rw [mvH_split b]
  have e₄ : T.moveH (spc b) (evW T (tP b) (-1) (evW T (tM b) 1 (Em.readH p.fac p.cell x))) - Em.readH p.fac p.cell x₃ =
      T.moveH (spc b) (evW T (tP b) (-1) (evW T (tM b) 1 (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell x₁)) + T.moveH (spc b) (evW T (tP b) (-1) (Em.readH p.fac p.cell x₁) - Em.readH p.fac p.cell x₂) +
        (T.moveH (spc b) (Em.readH p.fac p.cell x₂) - Em.readH p.fac p.cell x₃) := by simp only [map_sub]; abel
  rw [e₄]
  refine norm_add₃_le.trans ?_
  rw [moveH_norm, moveH_norm, evW_norm]
  calc _ ≤ 3 * S1 * ‖x‖ + 3 * S2 * ‖x‖ + (2 * (S2 * ‖x‖) + 2 * (S2 * ‖x‖)) := add_le_add (add_le_add r₁ r₂) (r₃.trans (add_le_add (mul_le_mul_of_nonneg_left t₂B (by norm_num)) (mul_le_mul_of_nonneg_left t₃B (by norm_num))))
    _ = (3 * S1 + 7 * S2) * ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx0

/-- The same for vectors that are close to a localized vector of bounded energy. -/
theorem read_motion_gen (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε₀ Y c : ℝ) (hY : 0 ≤ Y) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n),
    𝒯.Fits (ε₀ * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → Function.Surjective p.fac → (∀ y, ‖Em.readH p.fac p.cell y‖ ≤ 2 * ‖y‖) ∧
      ∀ (b : ι → Vec3) (r : ℝ) (y u : T.HH (Fin n)), L ^ (1 / 4 : ℝ) ≤ r → T.Occupied u → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) u → (∀ i, ‖b i‖ ≤ L ^ (1 / 40 : ℝ)) →
        ‖mvH T b (Em.readH p.fac p.cell y) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) y)‖ ≤ sml (c / 64000) L * ‖u‖ + 4 * (sml c L)⁻¹ * tl Em (pReg p r Set.univ) u + 4 * ‖y - u‖ := by
  filter_upwards [read_motion Em hIn hω N₀ ε₀ Y c hY hc] with L h 𝒯 ι _ 𝒩 n p hfit hcard hn hsurj
  obtain ⟨h1, h2⟩ := h 𝒯 ι 𝒩 n p hfit hcard hn hsurj
  refine ⟨h1, fun b r y u hr hu hE hb => ?_⟩
  have triv : ∀ w : T.HH (Fin n), ‖mvH T b (Em.readH p.fac p.cell w) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) w)‖ ≤ 4 * ‖w‖ := fun w => by
    refine (norm_sub_le _ _).trans ?_
    have h3 := h1 (mvH T (b ∘ p.fac) w)
    rw [mvH_norm] at h3 ⊢
    linarith [h1 w]
  have hs := sml_pos c L
  have ht := tl_nonneg Em (pReg p r Set.univ) u
  have e1 : mvH T b (Em.readH p.fac p.cell y) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) y) = (mvH T b (Em.readH p.fac p.cell u) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) u)) +
      (mvH T b (Em.readH p.fac p.cell (y - u)) - Em.readH p.fac p.cell (mvH T (b ∘ p.fac) (y - u))) := by simp only [map_sub]; abel
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (triv _))
  by_cases hδ : tl Em (pReg p r Set.univ) u ≤ sml c L * ‖u‖
  · refine (h2 b r u hr hu hE hb hδ).1.trans (le_add_of_nonneg_right (by positivity))
  · push Not at hδ
    have h3 : ‖u‖ ≤ (sml c L)⁻¹ * tl Em (pReg p r Set.univ) u := by rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
    have h4 : 0 ≤ sml (c / 64000) L * ‖u‖ := mul_nonneg (sml_pos _ _).le (norm_nonneg _)
    refine (triv u).trans ?_
    calc 4 * ‖u‖ ≤ 4 * ((sml c L)⁻¹ * tl Em (pReg p r Set.univ) u) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (sml c L)⁻¹ * tl Em (pReg p r Set.univ) u := by ring
      _ ≤ _ := le_add_of_nonneg_left h4

end one

end StepsOne
end IsingCompleteness
