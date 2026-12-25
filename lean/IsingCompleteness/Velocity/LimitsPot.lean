-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsCook

/-!
# The increasing function of a controlled vector, and the change of matrix elements in one step
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-! ### Arithmetic -/

theorem pot_arith {m1 m0 d e x F h r r1 q k B C1 Cn Cx Cs Ce : ℝ} (hh : 0 ≤ h) (hC1 : 0 ≤ C1) (hCx : 0 ≤ Cx) (hB : 0 ≤ B) (hF : F = d + (-h * e + C1 * h ^ 2 * x)) (h1 : -(Cn * h * q ^ 2 * r) ≤ F) (h2 : |x| ≤ Cx * q ^ 2)
    (h3 : |m1 - m0 - d| ≤ Cs * q ^ 2 * (h * r)) (h4 : -(Ce * q ^ 2 * r) ≤ e) (h5 : h ^ 2 ≤ h * r) (h6 : k * h * r ≤ r - r1) (h7 : Cn + C1 * Cx + Cs + 2 * Ce + 1 ≤ B * k) (hr : 0 ≤ r) (hCe : 0 ≤ Ce) :
    h * (|e| + q ^ 2 * r) ≤ (m1 - B * q ^ 2 * r1) - (m0 - B * q ^ 2 * r) := by
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  have g1 : |e| ≤ e + 2 * (Ce * q ^ 2 * r) := by
    have : 0 ≤ Ce * q ^ 2 * r := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have g2 : C1 * h ^ 2 * x ≤ C1 * (h * r) * (Cx * q ^ 2) := by
    calc C1 * h ^ 2 * x ≤ C1 * h ^ 2 * (Cx * q ^ 2) := mul_le_mul_of_nonneg_left ((le_abs_self x).trans h2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC1) (by positivity)
  have g3 : B * q ^ 2 * (k * h * r) ≤ B * q ^ 2 * (r - r1) := mul_le_mul_of_nonneg_left h6 (by positivity)
  have g4 : (Cn + C1 * Cx + Cs + 2 * Ce + 1) * (q ^ 2 * (h * r)) ≤ B * k * (q ^ 2 * (h * r)) := mul_le_mul_of_nonneg_right h7 (by positivity)
  have g5 := (abs_le.1 h3).1
  have g6 : h * |e| ≤ h * (e + 2 * (Ce * q ^ 2 * r)) := mul_le_mul_of_nonneg_left g1 hh
  nlinarith

theorem small_h {t h₀ : ℝ} (hh₀ : 0 < h₀) (ht : 1 / h₀ + 1 ≤ t) : 1 / t ≤ h₀ := by
  have h1 : 0 < 1 / h₀ := by positivity
  have h2 : 1 / h₀ * h₀ = 1 := by field_simp
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem sq_four {a q : ℝ} (h0 : 0 ≤ a) (h : a ≤ 2 * q) : a * a ≤ 4 * q ^ 2 := by nlinarith

theorem sq_le_self' {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : h ^ 2 ≤ h := by nlinarith

theorem coeff_le {C B h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hC : 0 ≤ C) (hB : C ≤ B) : |C * h ^ 2| ≤ B * h := by
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul hB (sq_le_self' h0 h1) (sq_nonneg h) (hC.trans hB)

theorem pot_bd {m X B Cb Cs s q r : ℝ} (h1 : |m| ≤ Cb * 1 * s) (h2 : s ≤ 4 * q ^ 2) (hCb : 0 ≤ Cb) (hCs : 0 ≤ Cs) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hX : X = m - B * q ^ 2 * r) : |X| ≤ (4 * Cb + 2 * Cs + B) * q ^ 2 := by
  have a1 : Cb * 1 * s ≤ Cb * (4 * q ^ 2) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hCb
  have a2 : B * q ^ 2 * r ≤ B * q ^ 2 := mul_le_of_le_one_right (by positivity) hr1
  have a3 : 0 ≤ B * q ^ 2 * r := by positivity
  have a5 : 0 ≤ Cs * q ^ 2 := by positivity
  have a6 := abs_le.1 (h1.trans a1)
  rw [hX, abs_le]
  constructor <;> linarith

theorem cook_arith {X1 X0 d pu pw eu ew xu xw h r q q' N C0 C1 Cc Cs Cx D : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (hN : 0 ≤ N) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCx : 0 ≤ Cx) (h1 : |d| ≤ N * (pu + pw) + Cc * h * (q ^ 2 + q' ^ 2) * r)
    (h2 : pu = 0 + (C0 * h * eu + C1 * h ^ 2 * xu)) (h3 : pw = 0 + (C0 * h * ew + C1 * h ^ 2 * xw)) (h4 : |xu| ≤ Cx * q ^ 2) (h5 : |xw| ≤ Cx * q' ^ 2) (h6 : |X1 - X0 - d| ≤ Cs * (q ^ 2 + q' ^ 2) * (h * r)) (h7 : h ^ 2 ≤ h * r)
    (hD1 : N * C0 ≤ D) (hD2 : N * C1 * Cx + Cc + Cs ≤ D) : |X1 - X0| ≤ D * h * ((|eu| + q ^ 2 * r) + (|ew| + q' ^ 2 * r)) := by
  have aux : ∀ e x s : ℝ, |x| ≤ Cx * s → 0 ≤ s → 0 + (C0 * h * e + C1 * h ^ 2 * x) ≤ C0 * h * |e| + C1 * Cx * (h * r) * s := fun e x s hx hs => by
    have g1 : C0 * h * e ≤ C0 * h * |e| := mul_le_mul_of_nonneg_left (le_abs_self e) (by positivity)
    have g2 : C1 * h ^ 2 * x ≤ C1 * (h * r) * (Cx * s) := by
      calc C1 * h ^ 2 * x ≤ C1 * h ^ 2 * (Cx * s) := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hC1) (by positivity)
    linarith
  have a1 := aux eu xu _ h4 (sq_nonneg q)
  have a2 := aux ew xw _ h5 (sq_nonneg q')
  rw [← h2] at a1
  rw [← h3] at a2
  have a3 : N * (pu + pw) ≤ N * ((C0 * h * |eu| + C1 * Cx * (h * r) * q ^ 2) + (C0 * h * |ew| + C1 * Cx * (h * r) * q' ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hN
  have a4 : |X1 - X0| ≤ |X1 - X0 - d| + |d| := by
    have := abs_add_le (X1 - X0 - d) d
    rwa [sub_add_cancel] at this
  have a5 : N * C0 * (h * (|eu| + |ew|)) ≤ D * (h * (|eu| + |ew|)) := mul_le_mul_of_nonneg_right hD1 (by positivity)
  have a6 : (N * C1 * Cx + Cc + Cs) * (h * r * (q ^ 2 + q' ^ 2)) ≤ D * (h * r * (q ^ 2 + q' ^ 2)) := mul_le_mul_of_nonneg_right hD2 (by positivity)
  nlinarith

section
variable {P : CalcParam}

theorem FV.sbK {f : ∀ n, (Fin n → Pt) → ℝ} (h : FV P f) : ∃ (K : ℕ → ℝ) (E : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι], SB P K E P.ε₀ P.ε₂ 1 (dg ι f) := by
  obtain ⟨K, E, r, h1, h2⟩ := h
  exact ⟨K, E, fun ι _ _ => (h2.sb P.ε₂).mono (fun _ => le_rfl) le_rfl h1.le le_rfl le_rfl⟩

theorem dg_zero (ι : Type) [Fintype ι] [DecidableEq ι] : dg ι (fun _ _ => 0) = fun _ _ _ _ _ _ => 0 := by
  classical
  funext w z n o t l
  rw [dg_apply w z n o t l]
  split_ifs <;> simp

/-- The change of `f` in one step is almost at least its derivative. -/
theorem taylor_low {f χ : ∀ n, (Fin n → Pt) → ℝ} (hf : FV P f) (hcut : CutOK P) : ∃ (C₁ : ℝ) (χ : ∀ n, (Fin n → Pt) → ℝ), 0 ≤ C₁ ∧ FV P χ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ∀ n, ∀ l ∈ RS P n,
    0 ≤ (f n (adv h l) - f n l) + (-h * der (f n) l + C₁ * h ^ 2 * χ n l) := by
  obtain ⟨C₁, hC₁, h1⟩ := hf.taylor
  obtain ⟨K, E, r, hr, hfb⟩ := hf
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := hcut (2 * (|E| + 2))
  refine ⟨C₁, χ, hC₁, hχ, fun h h0 hh n l hl => ?_⟩
  have h2 := h1 n l hl h h0 hh
  by_cases hs : ∀ c, ‖(l c).2.2‖ ≤ 2 * (|E| + 2)
  · have h3 := hχ1 n l hl hs
    have h4 : C₁ * h ^ 2 * 1 ≤ C₁ * h ^ 2 * χ n l := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 := (abs_le.1 h2).1
    linarith
  · push Not at hs
    obtain ⟨a1, a2, a3⟩ := moved_supp (hfb.supp n) hl hs h0 hh
    rw [a1, a2, a3]
    have : 0 ≤ C₁ * h ^ 2 * χ n l := mul_nonneg (by positivity) (hχ0 n l hl)
    linarith

/-- The change of a symbol in one step, if its derivative is bounded by `C₀ der f`. -/
theorem taylor_sym {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Γ : Sym (Idx.single ι) (Idx.single κ)} (hΓ : VS P Γ) (hcut : CutOK P) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ n o t, ∀ l ∈ RS P n, ‖derS Γ () () n o t l‖ ≤ C₀ * der (f n) l) : ∃ (C₁ : ℝ) (χ : ∀ n, (Fin n → Pt) → ℝ), 0 ≤ C₁ ∧ FV P χ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 → ∀ n, ∀ l ∈ RS P n,
      0 ≤ 0 + (C₀ * h * der (f n) l + C₁ * h ^ 2 * χ n l) ∧ ∀ o t, ‖dif h Γ () () n o t l‖ ≤ 0 + (C₀ * h * der (f n) l + C₁ * h ^ 2 * χ n l) := by
  obtain ⟨C₁, hC₁, h1⟩ := hΓ.taylor
  obtain ⟨K, E, r, s, hr, hrs, hs, hsb⟩ := hΓ
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := hcut (2 * (|E| + 2))
  refine ⟨C₁, χ, hC₁, hχ, fun h h0 hh n l hl => ?_⟩
  have hp : 0 ≤ C₀ * h * der (f n) l := mul_nonneg (by positivity) (hf.mono n l hl)
  have hx : 0 ≤ C₁ * h ^ 2 * χ n l := mul_nonneg (by positivity) (hχ0 n l hl)
  refine ⟨by linarith, fun o t => ?_⟩
  by_cases hs : ∀ c, ‖(l c).2.2‖ ≤ 2 * (|E| + 2)
  · have h2 := h1 () () n o t l hl h h0 hh
    have h3 := hχ1 n l hl hs
    have h4 : C₁ * h ^ 2 * 1 ≤ C₁ * h ^ 2 * χ n l := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : ‖h • derS Γ () () n o t l‖ ≤ C₀ * h * der (f n) l := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      calc h * _ ≤ h * (C₀ * der (f n) l) := mul_le_mul_of_nonneg_left (hb n o t l hl) h0
        _ = _ := by ring
    have h6 : dif h Γ () () n o t l = (advS h Γ () () n o t l - Γ () () n o t l - h • derS Γ () () n o t l) + h • derS Γ () () n o t l := by
      simp only [dif]
      ring
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    linarith
  · push Not at hs
    obtain ⟨a1, a2, -⟩ := moved_supp (hsb.supp () () n o t) hl hs h0 hh
    have : dif h Γ () () n o t l = 0 := by
      simp only [dif, advS]
      rw [a1, a2, sub_zero]
    rw [this, norm_zero]
    linarith

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} (𝒞 : Calculus Em P)

/-- The bounded increasing function of a controlled vector. -/
noncomputable def pot (ι : Type) [Fintype ι] [DecidableEq ι] (f : ∀ n, (Fin n → Pt) → ℝ) (B q : ℝ) (u : T.Fam (Idx.single ι)) (t : ℝ) : ℝ := me 𝒞 (dg ι f) t u u - B * q ^ 2 * t ^ (-(P.δ / 2))

set_option maxHeartbeats 1000000 in
/-- **The propagation estimate.** -/
theorem pot_step (ι : Type) [Fintype ι] [DecidableEq ι] {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) (hcut : CutOK P) (c : ℝ) (hc : 0 < c) : ∃ B C t₀ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 1 ≤ t₀ ∧ ∀ (u : T.Fam (Idx.single ι)) (Y' q t₁ : ℝ), Y' ≤ P.Y → Ctrl Em P c Y' q t₁ u →
    ∀ t ≥ t₀, t₁ ≤ t → |pot 𝒞 ι f B q u t| ≤ C * q ^ 2 ∧ 1 / (t + 1) * (|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2))) ≤ pot 𝒞 ι f B q u (t + 1) - pot 𝒞 ι f B q u t ∧
      ∀ τ, 0 ≤ τ → τ ≤ 1 → |pot 𝒞 ι f B q u (t + τ) - pot 𝒞 ι f B q u t| ≤ C * q ^ 2 / t := by
  have hvs : VS P (dg ι f) := hf.fv.vs
  obtain ⟨C₁, χ, hC₁, hχ, hlow⟩ := taylor_low (χ := f) hf.fv hcut
  obtain ⟨K1, E1, h₀, hh₀, hh₁, hK1⟩ := hvs.adv
  obtain ⟨K2, E2, hK2⟩ := hf.fv.der.sbK
  obtain ⟨K3, E3, hK3⟩ := hχ.sbK
  obtain ⟨K4, E4, hK4⟩ := hf.fv.sbK
  let K : ℕ → ℝ := fun N => K1 N + K2 N + K3 N + K4 N
  let E : ℝ := max (max E1 E2) (max E3 E4)
  have p1 : ∀ N, 0 ≤ K1 N := (hK1 0 le_rfl hh₀.le).1.pos
  have p2 : ∀ N, 0 ≤ K2 N := (hK2 ι).pos
  have p3 : ∀ N, 0 ≤ K3 N := (hK3 ι).pos
  have p4 : ∀ N, 0 ≤ K4 N := (hK4 ι).pos
  have s1 : ∀ h, 0 ≤ h → h ≤ h₀ → SB P K E P.ε₀ P.ε₂ h (dif h (dg ι f)) := fun h h0 hh => (hK1 h h0 hh).2.mono (fun N => by dsimp only [K]; linarith [p2 N, p3 N, p4 N]) ((le_max_left _ _).trans (le_max_left _ _)) le_rfl le_rfl le_rfl
  have s2 : SB P K E P.ε₀ P.ε₂ 1 (dg ι fun n => der (f n)) := (hK2 ι).mono (fun N => by dsimp only [K]; linarith [p1 N, p3 N, p4 N]) ((le_max_right _ _).trans (le_max_left _ _)) le_rfl le_rfl le_rfl
  have s3 : SB P K E P.ε₀ P.ε₂ 1 (dg ι χ) := (hK3 ι).mono (fun N => by dsimp only [K]; linarith [p1 N, p2 N, p4 N]) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl le_rfl le_rfl
  have s4 : SB P K E P.ε₀ P.ε₂ 1 (dg ι f) := (hK4 ι).mono (fun N => by dsimp only [K]; linarith [p1 N, p2 N, p3 N]) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl le_rfl le_rfl
  let B₀ := C₁ + 1
  obtain ⟨t1, ht1, g1⟩ := me_lin 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨Cn, t2, hCn, ht2, g2⟩ := ctrl_nonneg 𝒞 ι (fun N => B₀ * (K N + (K N + K N))) c hc
  obtain ⟨Cb, t3, hCb, ht3, g3⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨Cs, t4, hCs, ht4, g4⟩ := ctrl_step 𝒞 hvs c hc
  obtain ⟨Ce, t5, hCe, ht5, g5⟩ := ctrl_nonneg 𝒞 ι K c hc
  have hδ := P.δ_pos
  have hδ1 := delta_le P
  let B : ℝ := (Cn + C₁ * (4 * Cb) + 4 * Cs + 2 * Ce + 1) / (P.δ / 2)
  have hB0 : 0 ≤ B := by positivity
  have hBk : Cn + C₁ * (4 * Cb) + 4 * Cs + 2 * Ce + 1 ≤ B * (P.δ / 2) := le_of_eq (by dsimp only [B]; field_simp)
  refine ⟨B, 4 * Cb + 2 * Cs + B, max t1 (max t2 (max t3 (max t4 (max t5 (1 / h₀ + 1))))), hB0, by positivity, ht1.trans (le_max_left _ _), fun u Y' q t₁ hY hu t ht ht' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨ht1', ht2', ht3', ht4', ht5', ht6'⟩ := ht
  have ht0 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hh₀t : ∀ x, x ≤ 1 / t → x ≤ h₀ := fun x hx => hx.trans (small_h hh₀ (by assumption))
  have hq := hu.q_nonneg
  have hun := hu.norm_le
  have huu : ‖u‖ * ‖u‖ ≤ 4 * q ^ 2 := sq_four (norm_nonneg u) hun
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := small_terms P ht0
  refine ⟨?_, ?_, fun τ hτ0 hτ1 => ?_⟩
  · exact pot_bd ((g3 t ht3' E 1 _ s4).2 u u) huu hCb hCs hB0 r5 r6 rfl
  · set h := 1 / (t + 1) with hh
    obtain ⟨b1, b2, b3⟩ := step_h ht0 zero_le_one (le_refl (1 : ℝ))
    rw [← hh] at b1 b2 b3
    have hhs : h ≤ h₀ := hh₀t h b2
    have hh2 : h ≤ 1 / 2 := hhs.trans hh₁
    have hB1 : (1 : ℝ) ≤ B₀ := by dsimp only [B₀]; linarith
    have c1 : |-h| ≤ B₀ * h := by rw [abs_neg, abs_of_nonneg b1]; exact le_mul_of_one_le_left b1 hB1
    have c2 : |C₁ * h ^ 2| ≤ B₀ * h := coeff_le b1 b3 hC₁ (by dsimp only [B₀]; linarith)
    let F : ∀ n, (Fin n → Pt) → ℝ := fun n l => (f n (adv h l) - f n l) + (-h * der (f n) l + C₁ * h ^ 2 * χ n l)
    have e1 : dg ι F = fun w z n o u l => dif h (dg ι f) w z n o u l + (((-h : ℝ) : ℂ) * dg ι (fun n => der (f n)) w z n o u l + ((C₁ * h ^ 2 : ℝ) : ℂ) * dg ι χ w z n o u l) := by
      rw [dif_dg]
      exact dg_lin _ _ _ _ _
    have e2 : me 𝒞 (dg ι F) t u u = me 𝒞 (dif h (dg ι f)) t u u + (-h * me 𝒞 (dg ι fun n => der (f n)) t u u + C₁ * h ^ 2 * me 𝒞 (dg ι χ) t u u) := by
      rw [e1]
      exact g1 t ht1' E h 1 1 (-h) (C₁ * h ^ 2) _ _ _ (s1 h b1 hhs) s2 s3 u u
    have e3 : SB P (fun N => B₀ * (K N + (K N + K N))) E P.ε₀ P.ε₂ h (dg ι F) := by
      rw [e1]
      exact SB.lin b1 hB1 c1 c2 (s1 h b1 hhs) s2 s3
    have e4 := g2 t ht2' E h F e3 (fun n l hl => hlow h b1 hh2 n l hl) u Y' q t₁ hY hu ht'
    have e5 : |me 𝒞 (dg ι χ) t u u| ≤ 4 * Cb * q ^ 2 := ((g3 t ht3' E 1 _ s3).2 u u).trans (by
      rw [mul_one]
      calc Cb * (‖u‖ * ‖u‖) ≤ Cb * (4 * q ^ 2) := mul_le_mul_of_nonneg_left huu hCb
        _ = _ := by ring)
    have e6 := g4 u u Y' q t₁ hY hu t ht4' ht' 1 zero_le_one le_rfl
    rw [← hh] at e6
    have e7 : Cs * q * ‖u‖ * t ^ (-(3 / 2) : ℝ) ≤ 4 * Cs * q ^ 2 * (h * t ^ (-(P.δ / 2))) := by
      calc Cs * q * ‖u‖ * t ^ (-(3 / 2) : ℝ) ≤ Cs * q * (2 * q) * (2 * h * t ^ (-(P.δ / 2))) := mul_le_mul (mul_le_mul_of_nonneg_left hun (by positivity)) r2 (Real.rpow_nonneg htp.le _) (by positivity)
        _ = _ := by ring
    have e8 := g5 t ht5' E 1 _ s2 hf.mono u Y' q t₁ hY hu ht'
    rw [mul_one] at e8
    have e9 := (pow_step ht0 zero_le_one (by linarith : 0 < P.δ / 2) (by linarith)).1
    rw [← hh] at e9
    exact pot_arith (Cx := 4 * Cb) b1 hC₁ (by positivity) hB0 e2 e4 e5 (e6.trans e7) e8 r1 e9 hBk r5 hCe
  · obtain ⟨b1, b2, b3⟩ := step_h ht0 hτ0 hτ1
    have e6 := g4 u u Y' q t₁ hY hu t ht4' ht' τ hτ0 hτ1
    set h := τ / (t + τ) with hh
    have hhs : h ≤ h₀ := hh₀t h b2
    have e7 := (g3 t ht3' E h _ (s1 h b1 hhs)).2 u u
    have e9 := pow_step ht0 hτ0 (by linarith : 0 < P.δ / 2) (by linarith)
    rw [← hh] at e9
    have a1 : Cb * h * (‖u‖ * ‖u‖) ≤ Cb * (1 / t) * (4 * q ^ 2) := by gcongr
    have a2 : Cs * q * ‖u‖ * t ^ (-(3 / 2) : ℝ) ≤ Cs * q * (2 * q) * (1 / t) := by gcongr
    have a3 : t ^ (-(P.δ / 2)) - (t + τ) ^ (-(P.δ / 2)) ≤ 1 / t := e9.2.trans ((mul_le_of_le_one_right b1 r6).trans b2)
    have a4 : 0 ≤ t ^ (-(P.δ / 2)) - (t + τ) ^ (-(P.δ / 2)) := le_trans (by positivity) e9.1
    have a5 : B * q ^ 2 * (t ^ (-(P.δ / 2)) - (t + τ) ^ (-(P.δ / 2))) ≤ B * q ^ 2 * (1 / t) := mul_le_mul_of_nonneg_left a3 (by positivity)
    have a6 : 0 ≤ B * q ^ 2 * (t ^ (-(P.δ / 2)) - (t + τ) ^ (-(P.δ / 2))) := by positivity
    have a7 := abs_le.1 (e6.trans a2)
    have a8 := abs_le.1 (e7.trans a1)
    have a9 : (4 * Cb + 2 * Cs + B) * q ^ 2 / t = Cb * (1 / t) * (4 * q ^ 2) + Cs * q * (2 * q) * (1 / t) + B * q ^ 2 * (1 / t) := by ring
    rw [pot, pot, a9, abs_le]
    constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- **The method of Cook, one step.** -/
theorem cook_step (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Γ : Sym (Idx.single ι) (Idx.single κ)} (hΓ : VS P Γ) {f : ∀ n, (Fin n → Pt) → ℝ} (hf : Obs P f) (hcut : CutOK P) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ n o t, ∀ l ∈ RS P n, ‖derS Γ () () n o t l‖ ≤ C₀ * der (f n) l) (c : ℝ) (hc : 0 < c) : ∃ D t₀ : ℝ, 0 ≤ D ∧ 1 ≤ t₀ ∧ ∀ (u : T.Fam (Idx.single ι)) (w : T.Fam (Idx.single κ)) (Y' q q' t₁ t₂ : ℝ), Y' ≤ P.Y →
      Ctrl Em P c Y' q t₁ u → Ctrl Em P c Y' q' t₂ w → ∀ t ≥ t₀, t₁ ≤ t → t₂ ≤ t →
        |me 𝒞 Γ (t + 1) w u - me 𝒞 Γ t w u| ≤ D * (1 / (t + 1)) * ((|me 𝒞 (dg ι fun n => der (f n)) t u u| + q ^ 2 * t ^ (-(P.δ / 2))) + (|me 𝒞 (dg κ fun n => der (f n)) t w w| + q' ^ 2 * t ^ (-(P.δ / 2)))) ∧
          ∀ τ, 0 ≤ τ → τ ≤ 1 → |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u| ≤ D * (q * q') / t := by
  obtain ⟨C₁, χ, hC₁, hχ, hlow⟩ := taylor_sym hΓ hcut hf hC₀ hb
  obtain ⟨K1, E1, h₀, hh₀, hh₁, hK1⟩ := hΓ.adv
  obtain ⟨K2, E2, hK2⟩ := hf.fv.der.sbK
  obtain ⟨K3, E3, hK3⟩ := hχ.sbK
  let B₀ := C₀ + C₁ + 1
  have hB1 : (1 : ℝ) ≤ B₀ := by dsimp only [B₀]; linarith
  let K : ℕ → ℝ := fun N => K1 N + K2 N + K3 N
  let E : ℝ := max E1 (max E2 E3)
  have p1 : ∀ N, 0 ≤ K1 N := (hK1 0 le_rfl hh₀.le).1.pos
  have p2 : ∀ N, 0 ≤ K2 N := (hK2 ι).pos
  have p3 : ∀ N, 0 ≤ K3 N := (hK3 ι).pos
  have s1 : ∀ h, 0 ≤ h → h ≤ h₀ → SB P K E P.ε₀ P.ε₂ h (dif h Γ) := fun h h0 hh => (hK1 h h0 hh).2.mono (fun N => by dsimp only [K]; linarith [p2 N, p3 N]) (le_max_left _ _) le_rfl le_rfl le_rfl
  have s2 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], SB P K E P.ε₀ P.ε₂ 1 (dg ι fun n => der (f n)) := fun ι _ _ => (hK2 ι).mono (fun N => by dsimp only [K]; linarith [p1 N, p3 N]) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl le_rfl le_rfl
  have s3 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], SB P K E P.ε₀ P.ε₂ 1 (dg ι χ) := fun ι _ _ => (hK3 ι).mono (fun N => by dsimp only [K]; linarith [p1 N, p2 N]) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl le_rfl le_rfl
  let K' : ℕ → ℝ := fun N => B₀ * (K N + (K N + K N))
  have hKK : ∀ N, K N ≤ K' N := fun N => by
    have : 0 ≤ K N := by dsimp only [K]; linarith [p1 N, p2 N, p3 N]
    dsimp only [K']
    nlinarith
  obtain ⟨t1, ht1, g1⟩ := me_lin 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨t2, ht2, g2⟩ := me_lin 𝒞 (I := Idx.single κ) (J := Idx.single κ) K
  obtain ⟨Cb, t3, hCb, ht3, g3⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single ι) K
  obtain ⟨Cb', t4, hCb', ht4, g4⟩ := me_bound 𝒞 (I := Idx.single κ) (J := Idx.single κ) K
  obtain ⟨Cs, t5, hCs, ht5, g5⟩ := ctrl_step 𝒞 hΓ c hc
  obtain ⟨Cc, t6, hCc, ht6, g6⟩ := ctrl_cs 𝒞 ι κ K' E c hc
  obtain ⟨Cd, t7, hCd, ht7, g7⟩ := me_bound 𝒞 (I := Idx.single ι) (J := Idx.single κ) K
  let N := labels P ι + labels P κ
  have hN : 0 ≤ N := by dsimp only [N]; linarith [labels_one P ι, labels_one P κ]
  let Cx := 4 * (Cb + Cb')
  let D := N * C₀ + (N * C₁ * Cx + Cc + 4 * Cs) + 4 * Cd + 2 * Cs
  have hCx : 0 ≤ Cx := by positivity
  have hD1 : N * C₀ ≤ D := by
    have : 0 ≤ (N * C₁ * Cx + Cc + 4 * Cs) + 4 * Cd + 2 * Cs := by positivity
    dsimp only [D]; linarith
  have hD2 : N * C₁ * Cx + Cc + 4 * Cs ≤ D := by
    have : 0 ≤ N * C₀ + 4 * Cd + 2 * Cs := by positivity
    dsimp only [D]; linarith
  have hD3 : 4 * Cd + 2 * Cs ≤ D := by
    have : 0 ≤ N * C₀ + (N * C₁ * Cx + Cc + 4 * Cs) := by positivity
    dsimp only [D]; linarith
  refine ⟨D, max t1 (max t2 (max t3 (max t4 (max t5 (max t6 (max t7 (1 / h₀ + 1))))))), by positivity, ht1.trans (le_max_left _ _), fun u w Y' q q' t₁ t₂ hY hu hw t ht ht' ht'' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨ht1', ht2', ht3', ht4', ht5', ht6', ht7', ht8'⟩ := ht
  have ht0 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hh₀t : ∀ x, x ≤ 1 / t → x ≤ h₀ := fun x hx => hx.trans (small_h hh₀ (by assumption))
  have hq := hu.q_nonneg
  have hq' := hw.q_nonneg
  have hun := hu.norm_le
  have hwn := hw.norm_le
  have huu : ‖u‖ * ‖u‖ ≤ 4 * q ^ 2 := sq_four (norm_nonneg u) hun
  have hww : ‖w‖ * ‖w‖ ≤ 4 * q' ^ 2 := sq_four (norm_nonneg w) hwn
  have hwu : ‖w‖ * ‖u‖ ≤ 4 * (q * q') := by
    calc ‖w‖ * ‖u‖ ≤ (2 * q') * (2 * q) := mul_le_mul hwn hun (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := small_terms P ht0
  refine ⟨?_, fun τ hτ0 hτ1 => ?_⟩
  · set h := 1 / (t + 1) with hh
    obtain ⟨b1, b2, b3⟩ := step_h ht0 zero_le_one (le_refl (1 : ℝ))
    rw [← hh] at b1 b2 b3
    have hhs : h ≤ h₀ := hh₀t h b2
    have hh2 : h ≤ 1 / 2 := hhs.trans hh₁
    have c1 : |C₀ * h| ≤ B₀ * h := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by dsimp only [B₀]; linarith) b1
    have c2 : |C₁ * h ^ 2| ≤ B₀ * h := coeff_le b1 b3 hC₁ (by dsimp only [B₀]; linarith)
    let p : ∀ n, (Fin n → Pt) → ℝ := fun n l => 0 + (C₀ * h * der (f n) l + C₁ * h ^ 2 * χ n l)
    have e1 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], dg ι p = fun w z n o u l => (0 : ℂ) + (((C₀ * h : ℝ) : ℂ) * dg ι (fun n => der (f n)) w z n o u l + ((C₁ * h ^ 2 : ℝ) : ℂ) * dg ι χ w z n o u l) := fun ι _ _ => by
      have := dg_lin (ι := ι) (fun _ _ => 0) (fun n => der (f n)) χ (C₀ * h) (C₁ * h ^ 2)
      rw [dg_zero] at this
      exact this
    have e3 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], SB P K' E P.ε₀ P.ε₂ h (dg ι p) := fun ι _ _ => by
      rw [e1]
      exact SB.lin b1 hB1 c1 c2 ((s2 ι).zero b1) (s2 ι) (s3 ι)
    have z1 : me 𝒞 (fun _ _ _ _ _ _ => 0 : Sym (Idx.single ι) (Idx.single ι)) t u u = 0 := by
      have := (g3 t ht3' E 0 _ ((s2 ι).zero le_rfl)).2 u u
      rw [mul_zero, zero_mul] at this
      exact abs_nonpos_iff.1 this
    have z2 : me 𝒞 (fun _ _ _ _ _ _ => 0 : Sym (Idx.single κ) (Idx.single κ)) t w w = 0 := by
      have := (g4 t ht4' E 0 _ ((s2 κ).zero le_rfl)).2 w w
      rw [mul_zero, zero_mul] at this
      exact abs_nonpos_iff.1 this
    have e2 : me 𝒞 (dg ι p) t u u = 0 + (C₀ * h * me 𝒞 (dg ι fun n => der (f n)) t u u + C₁ * h ^ 2 * me 𝒞 (dg ι χ) t u u) := by
      rw [e1]
      refine (g1 t ht1' E h 1 1 (C₀ * h) (C₁ * h ^ 2) _ _ _ ((s2 ι).zero b1) (s2 ι) (s3 ι) u u).trans ?_
      rw [z1]
    have e2' : me 𝒞 (dg κ p) t w w = 0 + (C₀ * h * me 𝒞 (dg κ fun n => der (f n)) t w w + C₁ * h ^ 2 * me 𝒞 (dg κ χ) t w w) := by
      rw [e1]
      refine (g2 t ht2' E h 1 1 (C₀ * h) (C₁ * h ^ 2) _ _ _ ((s2 κ).zero b1) (s2 κ) (s3 κ) w w).trans ?_
      rw [z2]
    have e4 := g6 t ht6' h p (dif h Γ) (e3 ι) (e3 κ) ((s1 h b1 hhs).mono hKK le_rfl le_rfl le_rfl le_rfl) (fun n l hl => (hlow h b1 hh2 n l hl).1) (fun n o t l hl => (hlow h b1 hh2 n l hl).2 o t) u w Y' q q' t₁ t₂ hY hu hw ht' ht''
    have e5 : |me 𝒞 (dg ι χ) t u u| ≤ Cx * q ^ 2 := ((g3 t ht3' E 1 _ (s3 ι)).2 u u).trans (by
      rw [mul_one]
      calc Cb * (‖u‖ * ‖u‖) ≤ (Cb + Cb') * (4 * q ^ 2) := mul_le_mul (by linarith) huu (by positivity) (by positivity)
        _ = _ := by dsimp only [Cx]; ring)
    have e5' : |me 𝒞 (dg κ χ) t w w| ≤ Cx * q' ^ 2 := ((g4 t ht4' E 1 _ (s3 κ)).2 w w).trans (by
      rw [mul_one]
      calc Cb' * (‖w‖ * ‖w‖) ≤ (Cb + Cb') * (4 * q' ^ 2) := mul_le_mul (by linarith) hww (by positivity) (by positivity)
        _ = _ := by dsimp only [Cx]; ring)
    have e6 := g5 u w Y' q t₁ hY hu t ht5' ht' 1 zero_le_one le_rfl
    rw [← hh] at e6
    have hqq : q * q' ≤ q ^ 2 + q' ^ 2 := by nlinarith [sq_nonneg (q - q')]
    have e7 : Cs * q * ‖w‖ * t ^ (-(3 / 2) : ℝ) ≤ 4 * Cs * (q ^ 2 + q' ^ 2) * (h * t ^ (-(P.δ / 2))) := by
      calc Cs * q * ‖w‖ * t ^ (-(3 / 2) : ℝ) ≤ Cs * q * (2 * q') * (2 * h * t ^ (-(P.δ / 2))) := mul_le_mul (mul_le_mul_of_nonneg_left hwn (by positivity)) r2 (Real.rpow_nonneg htp.le _) (by positivity)
        _ = 4 * Cs * (q * q') * (h * t ^ (-(P.δ / 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq (by positivity)) (by positivity)
    exact cook_arith b1 r5 hN hC₀ hC₁ hCx e4 e2 e2' e5 e5' (e6.trans e7) r1 hD1 hD2
  · obtain ⟨b1, b2, b3⟩ := step_h ht0 hτ0 hτ1
    have e6 := g5 u w Y' q t₁ hY hu t ht5' ht' τ hτ0 hτ1
    set h := τ / (t + τ) with hh
    have hhs : h ≤ h₀ := hh₀t h b2
    have e7 := (g7 t ht7' E h _ (s1 h b1 hhs)).2 u w
    have a1 : Cd * h * (‖w‖ * ‖u‖) ≤ Cd * (1 / t) * (4 * (q * q')) := by gcongr
    have a2 : Cs * q * ‖w‖ * t ^ (-(3 / 2) : ℝ) ≤ Cs * q * (2 * q') * (1 / t) := by gcongr
    have a3 : |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u| ≤ |me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif h Γ) t w u| + |me 𝒞 (dif h Γ) t w u| := by
      have := abs_add_le (me 𝒞 Γ (t + τ) w u - me 𝒞 Γ t w u - me 𝒞 (dif h Γ) t w u) (me 𝒞 (dif h Γ) t w u)
      rwa [sub_add_cancel] at this
    calc _ ≤ Cs * q * (2 * q') * (1 / t) + Cd * (1 / t) * (4 * (q * q')) := a3.trans (add_le_add (e6.trans a2) (e7.trans a1))
      _ = (4 * Cd + 2 * Cs) * (q * q') / t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD3 (by positivity)) htp.le

end

end IsingCompleteness.Vel
