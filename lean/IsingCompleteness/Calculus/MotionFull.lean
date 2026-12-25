-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionExpo

/-!
# Boosts, a translation and an evolution together

`fullM z bs b τ` is a product of a short list of boosts about the points `z i`, of the translations by `b i` and of the evolutions by the times `τ i`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

theorem err_mul {c u P ε K K₁ a : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) (ha : a ≤ Real.exp (K₁ * u)) : a * err c u P ε K ≤ err c u P ε (K₁ + K) := by
  unfold err
  rw [← mul_assoc, add_mul K₁ K u, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) (by positivity)

theorem le_exp_log {C u : ℝ} (hC : 1 ≤ C) (hu : 1 ≤ u) : C ≤ Real.exp (Real.log C * u) := by
  calc C = Real.exp (Real.log C) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg hC) hu)

theorem sqrt_u {u : ℝ} (hu : 1 ≤ u) : Real.sqrt (u ^ 20) = u ^ 10 := by rw [show u ^ 20 = (u ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-! ### Evolution by times of both signs -/

/-- The evolution of a localized state, on the scale `u`. -/
theorem evol_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ι : Type) [Fintype ι] (P ε q Y' : ℝ) (τ : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), Cov P A → 0 ≤ ε → (∀ i, |τ i| ≤ u ^ 10) → Y' ≤ Y → St Em ε Y' q A v →
      St Em (err c u P ε K) Y' q (nbhd (4 * u ^ 20) A) (evolN T τ v) := by
  obtain ⟨C, c, d₀, hC, hc, hd₀, H⟩ := evol_step (Em := Em) hIn hω Y
  refine ⟨Real.log C + 0 + 0 + 1, c, d₀, by have := Real.log_nonneg hC; positivity, hc, hd₀, fun u hu ι _ P ε q Y' τ A v hA hε hτ hY' hv => ?_⟩
  have hu1 : 1 ≤ u := hd₀.trans hu
  have hP0 : 0 ≤ P := zero_le_one.trans hA.1
  have h := H ι P (u ^ 20) ε q Y' τ A v (hu.trans (le_self_pow₀ hu1 (by norm_num))) hA hε (fun i => by rw [sqrt_u hu1]; exact hτ i) hY' hv
  refine h.mono ?_ le_rfl subset_rfl
  rw [sqrt_u hu1]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by linarith)) (err_step (c := c) (P := P) (ε := ε) (K := 0) (K₁ := Real.log C) (K₂ := 0) (x := C) (y := P) hu1 hP0 hε (Real.log_nonneg hC) le_rfl (le_exp_log hC hu1) hP0 (by simp) (by linarith) le_rfl)
  unfold err
  rw [zero_mul, Real.exp_zero, one_mul]
  linarith [mul_nonneg hP0 (Real.exp_pos (-(c * u ^ 10))).le]

/-- **The evolution and the product map**, for times of both signs. -/
theorem pair_evol_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q e P' D' : ℝ) (τ : κ → ℝ) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), Cov P B → P ≤ Real.exp (u ^ 3) → 0 ≤ ε → (∀ i, |τ i| ≤ u ^ 10) →
      SeparatedBy β (16 * u ^ 20) B → nbhd (7 * u ^ 20) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y q B x → ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (evolN T τ v) - S.Kread ω β G (Em.emb ν (evolN T (fun i => τ (β i)) x))‖ ≤ e + err c u P ε K * q := by
  obtain ⟨C, c, d₀, hC, hc, hd₀, H⟩ := pair_evol_sign (Em := Em) hIn hω hC₀ hread Y
  obtain ⟨Ks, cs, us, hKs, hcs, hus, Hs⟩ := evol_u (Em := Em) hIn hω Y
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * 5 ^ 2) (by positivity) 40
  have hlog := Real.log_nonneg hC
  set c₂ := min c cs with hc₂
  refine ⟨(Real.log C + 0 + 0 + 1) + (Real.log C + Ks + K₁ + 1) + 1, c₂, max (max d₀ us) (K₁ + 1), by positivity, lt_min hc hcs, hd₀.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun u hu ν κ _ _ β P ε q e P' D' τ B G v x hB hPu hε hτ hsep hG hKG hx hv => ?_⟩
  have hu0 : d₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hus' : us ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huK : K₁ + 1 ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hd₀.trans hu0
  have hP0 : 0 ≤ P := zero_le_one.trans hB.1
  have hq := hx.q_nonneg
  have hud : d₀ ≤ u ^ 20 := hu0.trans (le_self_pow₀ hu1 (by norm_num))
  have hu10 : 0 < u ^ 10 := by positivity
  have hd0 : 0 ≤ u ^ 20 := by positivity
  set τ₁ : κ → ℝ := fun i => max (τ i) 0 with hτ₁
  set τ₂ : κ → ℝ := fun i => min (τ i) 0 with hτ₂
  have hτe : τ = fun i => τ₁ i + τ₂ i := funext fun i => by simp only [hτ₁, hτ₂]; rw [max_add_min]; simp
  have hs1 : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τ₁ i = a * u ^ 10 := fun i => by
    refine ⟨τ₁ i / u ^ 10, ⟨div_nonneg (le_max_right _ _) hu10.le, (div_le_one hu10).2 (max_le ((le_abs_self _).trans (hτ i)) hu10.le)⟩, ?_⟩
    field_simp
  have hs2 : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τ₂ i = a * -u ^ 10 := fun i => by
    refine ⟨-τ₂ i / u ^ 10, ⟨div_nonneg (neg_nonneg.2 (min_le_right _ _)) hu10.le, (div_le_one hu10).2 ?_⟩, ?_⟩
    · have h3 := neg_abs_le (τ i)
      have h4 : -u ^ 10 ≤ τ₂ i := le_min (by linarith [hτ i]) (by linarith)
      linarith
    · field_simp
  have hτ2 : ∀ i, |τ₂ i| ≤ u ^ 10 := fun i => by
    obtain ⟨a, ha, h3⟩ := hs2 i
    rw [h3, abs_mul, abs_neg, abs_of_pos hu10, abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left hu10.le ha.2
  have habs : |u ^ 10| ≤ Real.sqrt (u ^ 20) := by rw [sqrt_u hu1, abs_of_pos hu10]
  have habs' : |-u ^ 10| ≤ Real.sqrt (u ^ 20) := by rw [abs_neg]; exact habs
  have hPe : ∀ {Q : ℝ}, Q ≤ Real.exp (K₁ * u) * P → Q ≤ Real.exp (Real.sqrt (u ^ 20)) := fun {Q} hQ => by
    rw [sqrt_u hu1]
    calc Q ≤ Real.exp (K₁ * u) * Real.exp (u ^ 3) := hQ.trans (by gcongr)
      _ = Real.exp (K₁ * u + u ^ 3) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have e1 : u ≤ u ^ 3 := le_self_pow₀ hu1 (by norm_num)
        calc K₁ * u + u ^ 3 ≤ K₁ * u ^ 3 + u ^ 3 := by gcongr
          _ = (K₁ + 1) * u ^ 3 := by ring
          _ ≤ u * u ^ 3 := by gcongr
          _ = u ^ 4 := by ring
          _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  -- the negative times
  have ha := H ν κ β P (u ^ 20) ε q e P' D' (-u ^ 10) τ₂ B G v x hud hB (hPe (le_mul_of_one_le_left hP0 (Real.one_le_exp (by positivity)))) hε habs' hs2 (fun y hy y' hy' h h' => le_trans (by linarith) (hsep y hy y' hy' h h'))
    ((nbhd_mono (by linarith) subset_rfl).trans hG) hKG hx hv
  have hst := Hs u hus' ν P ε q Y (fun i => τ₂ (β i)) B x hB hε (fun i => hτ2 _) le_rfl hx
  -- the positive times
  set P₁ := 49 * (1 + 4 * u ^ 20) ^ 2 * P with hP₁
  have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
    have h2 : 1 + 4 * u ^ 20 ≤ 5 * u ^ 20 := by linarith [one_le_pow₀ hu1 (n := 20)]
    calc 49 * (1 + 4 * u ^ 20) ^ 2 ≤ 49 * (5 * u ^ 20) ^ 2 := by gcongr
      _ = _ := by ring
  have hb := H ν κ β P₁ (u ^ 20) _ q _ P' D' (u ^ 10) τ₁ (nbhd (4 * u ^ 20) B) G _ _ hud (hB.nbhd _ (by positivity)) (hPe hP₁le) (err_nonneg (K := Ks) (c := cs) (u := u) hP0 hε) habs hs1 (sep_nbhd hsep (by linarith))
    ((nbhd_nbhd _ _ B).trans ((nbhd_mono (by linarith) subset_rfl).trans hG)) hKG hst ha
  have e1 : evolN T τ v = evolN T τ₁ (evolN T τ₂ v) := by
    conv_lhs => rw [hτe]
    exact evolN_add _ _ _
  have e2 : evolN T (fun i => τ (β i)) x = evolN T (fun i => τ₁ (β i)) (evolN T (fun i => τ₂ (β i)) x) := by
    have e3 : (fun i => τ (β i)) = fun i => τ₁ (β i) + τ₂ (β i) := funext fun i => congrFun hτe (β i)
    rw [e3]
    exact evolN_add _ _ _
  rw [e1, e2]
  refine hb.trans ?_
  rw [add_assoc, ← add_mul, sqrt_u hu1]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hq)
  have hmin : Real.exp (-(c * u ^ 10)) ≤ Real.exp (-(c₂ * u ^ 10)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu10.le))
  have t1 : C * (ε + P * Real.exp (-(c * u ^ 10))) ≤ err c₂ u P ε (Real.log C + 0 + 0 + 1) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left hmin hP0)) (by linarith)) (err_step (c := c₂) (P := P) (ε := ε) (K := 0) (K₁ := Real.log C) (K₂ := 0) (x := C) (y := P) hu1 hP0 hε hlog le_rfl (le_exp_log hC hu1) hP0 (by simp) (by linarith) le_rfl)
    unfold err
    rw [zero_mul, Real.exp_zero, one_mul]
    linarith [mul_nonneg hP0 (Real.exp_pos (-(c₂ * u ^ 10))).le]
  have t2 : C * (err cs u P ε Ks + P₁ * Real.exp (-(c * u ^ 10))) ≤ err c₂ u P ε (Real.log C + Ks + K₁ + 1) :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add (err_anti hu1 hP0 (min_le_right _ _)) (mul_le_mul_of_nonneg_left hmin (by positivity))) (by linarith))
      (err_step (c := c₂) (P := P) (ε := ε) (x := C) (y := P₁) hu1 hP0 hε hlog hK₁ (le_exp_log hC hu1) (by positivity) hP₁le (by linarith) hKs)
  exact (add_le_add t1 t2).trans (err_add hu1 hP0 hε (by positivity) (by positivity))

/-! ### The full motions -/

/-- Boosts, then translations, then evolutions. -/
noncomputable def fullM (T : ScalingLimit S) {ι : Type} [Fintype ι] (z : ι → Plane) (bs : List (Fin 2 × (ι → ℝ))) (b : ι → Plane) (τ : ι → ℝ) (v : T.HH ι) : T.HH ι := evolN T τ (T.moveH b (boostL T z bs v))

/-- **The full motion of a localized state.** -/
theorem fullM_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n : ℕ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ι : Type) [Fintype ι] (P ε q r l Y' : ℝ) (z : ι → Plane) (bs : List (Fin 2 × (ι → ℝ))) (b : ι → Plane) (τ : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), bs.length ≤ n → Cov P A → 0 ≤ ε → 1 ≤ r →
      nbhd (n * u ^ 22) A ⊆ balls z (fun _ => r) → SmallL u r l bs → (∀ i, ‖b i‖ ≤ u) → (∀ i, |τ i| ≤ u ^ 10) → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y → St Em ε Y' q A v →
        St Em (err c u P ε K) (Real.exp (n * l) * Y') q (nbhd (u ^ 23) A) (fullM T z bs b τ v) := by
  obtain ⟨Kb, cb, ub, hKb, hcb, hub, Hb⟩ := boostL_u (Em := Em) hIn hω Y n
  obtain ⟨Ke, ce, ue, hKe, hce, hue, He⟩ := evol_u (Em := Em) hIn hω Y
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (3 + n) ^ 2) (by positivity) 44
  set c₂ := min cb ce with hc₂
  refine ⟨Ke + Kb + K₁ + 1, c₂, max (max ub ue) (n + 6), by positivity, lt_min hcb hce, hub.trans ((le_max_left _ _).trans (le_max_left _ _)), fun u hu ι _ P ε q r l Y' z bs b τ A v hbs hA hε hr hball hsm hb hτ hl hY0 hY' hv => ?_⟩
  have hub' : ub ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hue' : ue ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hun : (n : ℝ) + 6 ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hub.trans hub'
  have hP0 : 0 ≤ P := zero_le_one.trans hA.1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h22 : 1 ≤ u ^ 22 := one_le_pow₀ hu1
  have hu22 : u ≤ u ^ 22 := le_self_pow₀ hu1 (by norm_num)
  have h20 : u ^ 20 ≤ u ^ 22 := pow_le_pow_right₀ hu1 (by norm_num)
  have s1 := (Hb n le_rfl u hub' ι P ε q r l Y' z bs A v hbs hA hε hr hball hsm hl hY0 hY' hv).move hIn.lattice hω b (u + 1) (fun i => by linarith [hb i])
  have s2 : St Em (err cb u P ε Kb) (Real.exp (n * l) * Y') q (nbhd ((n + 2) * u ^ 22) A) (T.moveH b (boostL T z bs v)) :=
    s1.mono le_rfl le_rfl ((nbhd_nbhd _ _ A).trans (nbhd_mono (by nlinarith) subset_rfl))
  set P₁ := 49 * (1 + (n + 2) * u ^ 22) ^ 2 * P with hP₁
  have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
    calc 49 * (1 + (n + 2) * u ^ 22) ^ 2 ≤ 49 * ((3 + n) * u ^ 22) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have s3 := He u hue' ι P₁ _ q _ τ _ _ (hA.nbhd _ (by positivity)) (err_nonneg (K := Kb) (c := cb) (u := u) hP0 hε) hτ hY' s2
  refine s3.mono ?_ le_rfl ((nbhd_nbhd _ _ A).trans (nbhd_mono ?_ subset_rfl))
  · refine le_trans (err_anti (c' := c₂) hu1 (by positivity) (min_le_right _ _)) (le_trans ?_ (err_nest (c := c₂) hu1 hP0 (by positivity) hε hKb hKe hK₁ hP₁le))
    have h3 : err cb u P ε Kb ≤ err c₂ u P ε Kb := err_anti hu1 hP0 (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (Real.exp_pos _).le
  · calc 4 * u ^ 20 + (n + 2) * u ^ 22 ≤ 4 * u ^ 22 + (n + 2) * u ^ 22 := by gcongr
      _ = (n + 6) * u ^ 22 := by ring
      _ ≤ u * u ^ 22 := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 800000 in
-- three steps with many constants
/-- **The full motion and the product map.** -/
theorem pair_fullM_u (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) (n : ℕ) : ∃ K c u₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 1 ≤ u₀ ∧
    ∀ u ≥ u₀, ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P ε q r l Y' e P' D' : ℝ) (z : κ → Plane) (bs : List (Fin 2 × (κ → ℝ))) (b : κ → Plane) (τ : κ → ℝ) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), bs.length ≤ n → Cov P B →
      P ≤ Real.exp (u ^ 2) → 0 ≤ ε → 1 ≤ r → nbhd (n * u ^ 22) B ⊆ liftReg β (balls z fun _ => r) → SmallL u r l bs → (∀ i, ‖b i‖ ≤ u) → (∀ i, |τ i| ≤ u ^ 10) → 0 ≤ l → 0 ≤ Y' → Real.exp (n * l) * Y' ≤ Y →
      SeparatedBy β (u ^ 24) B → nbhd (u ^ 23) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y' q B x → ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (fullM T z bs b τ v) - S.Kread ω β G (Em.emb ν (fullM T (fun i => z (β i)) (bs.map fun b => (b.1, fun i => b.2 (β i))) (fun i => b (β i)) (fun i => τ (β i)) x))‖ ≤ e + err c u P ε K * q := by
  obtain ⟨Kb, cb, ub, hKb, hcb, hub, Hb⟩ := boostL_u (Em := Em) hIn hω Y n
  obtain ⟨Kp, cp, up, hKp, hcp, hup, Hp⟩ := pair_boostL_u (Em := Em) hIn hω hC₀ hread Y n
  obtain ⟨Ke, ce, ue, hKe, hce, hue, He⟩ := pair_evol_u (Em := Em) hIn hω hC₀ hread Y
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (49 * (3 + n) ^ 2) (by positivity) 44
  set c₂ := min cb (min cp ce) with hc₂
  refine ⟨Kp + (2 + Kb) + 1 + (Ke + Kb + K₁ + 1) + 1, c₂, max (max (max ub up) ue) (max (2 * n + 20) (K₁ + 1)), by positivity, lt_min hcb (lt_min hcp hce), hub.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun u hu ν κ _ _ β P ε q r l Y' e P' D' z bs b τ B G v x hbs hB hPu hε hr hball hsm hb hτ hl hY0 hY' hsep hG hKG hx hv => ?_⟩
  have hub' : ub ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have hup' : up ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have hue' : ue ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hun : 2 * (n : ℝ) + 20 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huK : K₁ + 1 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := hub.trans hub'
  have hP0 : 0 ≤ P := zero_le_one.trans hB.1
  have hq := hx.q_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h22 : 1 ≤ u ^ 22 := one_le_pow₀ hu1
  have hu22 : u ≤ u ^ 22 := le_self_pow₀ hu1 (by norm_num)
  have h20 : u ^ 20 ≤ u ^ 22 := pow_le_pow_right₀ hu1 (by norm_num)
  have h23 : (2 * n + 20) * u ^ 22 ≤ u ^ 23 := by
    calc (2 * n + 20) * u ^ 22 ≤ u * u ^ 22 := by gcongr
      _ = _ := by ring
  set bs' : List (Fin 2 × (ν → ℝ)) := bs.map fun b => (b.1, fun i => b.2 (β i)) with hbs'
  have hsm' : SmallL u r l bs' := by
    intro b' hb'
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb'
    exact ⟨fun i => (hsm b₀ hb₀).1 (β i), fun i => (hsm b₀ hb₀).2 (β i)⟩
  -- the boosts
  have p1 := Hp u hup' ν κ β P ε q r l Y' e P' D' z bs B G v x hbs hB hPu hε hr hball hsm hl hY0 hY' hsep ((nbhd_mono (by nlinarith) subset_rfl).trans hG) hKG hx hv
  have s1 := Hb n le_rfl u hub' ν P ε q r l Y' (fun i => z (β i)) bs' B x (by rw [hbs', List.length_map]; exact hbs) hB hε hr hball hsm' hl hY0 hY' hx
  set ε₁ := err cb u P ε Kb with hε₁
  have hε₁0 : 0 ≤ ε₁ := err_nonneg hP0 hε
  -- the translation
  have p2 := pair_move hIn hω b (s := u + 1) (fun i => by linarith [hb i]) (by linarith) ((nbhd_nbhd _ _ B).trans ((nbhd_mono (by nlinarith) subset_rfl).trans hG)) hKG s1 p1
  have s2 : St Em ε₁ (Real.exp (n * l) * Y') q (nbhd ((n + 2) * u ^ 22) B) (T.moveH (fun i => b (β i)) (boostL T (fun i => z (β i)) bs' x)) :=
    (s1.move hIn.lattice hω (fun i => b (β i)) (u + 1) (fun i => by linarith [hb (β i)])).mono le_rfl le_rfl ((nbhd_nbhd _ _ B).trans (nbhd_mono (by nlinarith) subset_rfl))
  -- the evolution
  set P₁ := 49 * (1 + (n + 2) * u ^ 22) ^ 2 * P with hP₁
  have hP₁le : P₁ ≤ Real.exp (K₁ * u) * P := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (h1 u hu1)) hP0
    calc 49 * (1 + (n + 2) * u ^ 22) ^ 2 ≤ 49 * ((3 + n) * u ^ 22) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hP₁3 : P₁ ≤ Real.exp (u ^ 3) := by
    calc P₁ ≤ Real.exp (K₁ * u) * Real.exp (u ^ 2) := hP₁le.trans (by gcongr)
      _ = Real.exp (K₁ * u + u ^ 2) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have e1 : u ≤ u ^ 2 := le_self_pow₀ hu1 (by norm_num)
        calc K₁ * u + u ^ 2 ≤ K₁ * u ^ 2 + u ^ 2 := by gcongr
          _ = (K₁ + 1) * u ^ 2 := by ring
          _ ≤ u * u ^ 2 := by gcongr
          _ = _ := by ring
  have h24 : 16 * u ^ 20 + 2 * ((n + 2) * u ^ 22) ≤ u ^ 24 := by
    calc 16 * u ^ 20 + 2 * ((n + 2) * u ^ 22) ≤ 16 * u ^ 22 + 2 * ((n + 2) * u ^ 22) := by gcongr
      _ = (2 * n + 20) * u ^ 22 := by ring
      _ ≤ u ^ 23 := h23
      _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
  have h7 : 7 * u ^ 20 + (n + 2) * u ^ 22 ≤ u ^ 23 := by nlinarith
  have p3 := He u hue' ν κ β P₁ ε₁ q _ P' D' τ _ G _ _ (hB.nbhd _ (by positivity)) hP₁3 hε₁0 hτ (sep_nbhd hsep h24) ((nbhd_nbhd _ _ B).trans ((nbhd_mono h7 subset_rfl).trans hG)) hKG (s2.mono le_rfl hY' subset_rfl) p2
  refine p3.trans ?_
  have e1 : e + err cp u P ε Kp * q + 4 * (ε₁ * q) + err ce u P₁ ε₁ Ke * q = e + (err cp u P ε Kp + 4 * ε₁ + err ce u P₁ ε₁ Ke) * q := by ring
  rw [e1]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hq)
  have hc1 : c₂ ≤ cb := min_le_left _ _
  have hc2 : c₂ ≤ cp := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₂ ≤ ce := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ε₁ ≤ err c₂ u P ε Kb := err_anti hu1 hP0 hc1
  have h4 : (4 : ℝ) ≤ Real.exp (2 * u) := by
    have h5 := Real.add_one_le_exp u
    rw [show 2 * u = u + u by ring, Real.exp_add]
    nlinarith
  have t1 : err cp u P ε Kp + 4 * ε₁ ≤ err c₂ u P ε (Kp + (2 + Kb) + 1) :=
    (add_le_add (err_anti hu1 hP0 hc2) ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (err_mul hP0 hε h4))).trans (err_add hu1 hP0 hε hKp (by positivity))
  have t2 : err ce u P₁ ε₁ Ke ≤ err c₂ u P ε (Ke + Kb + K₁ + 1) := by
    refine le_trans (err_anti hu1 (by positivity) hc3) (le_trans ?_ (err_nest (c := c₂) hu1 hP0 (by positivity) hε hKb hKe hK₁ hP₁le))
    exact mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (Real.exp_pos _).le
  exact (add_le_add t1 t2).trans (err_add hu1 hP0 hε (by positivity) (by positivity))

/-! ### The exponentials are full motions -/

/-- Constants of `expo_factor`: the exponential motions of the copies are one full motion with six boosts. -/
theorem expo_full : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (S : ScalingSequence) (T : ScalingLimit S) (L : ℝ), 0 < L → ∀ (κ : Type) [Fintype κ] (z : κ → Plane) (a : κ → Vec3 × (ℝ × ℝ)), (∀ i, ‖a i‖ ≤ c * L) →
    ∃ (bs : List (Fin 2 × (κ → ℝ))) (b : κ → Plane) (τ : κ → ℝ), bs.length = 6 ∧ (∀ b' ∈ bs, ∀ i, |b'.2 i| ≤ C * ‖a i‖ / L) ∧ (∀ i, ‖b i‖ ≤ C * ‖a i‖) ∧ (∀ i, |τ i| ≤ C * ‖a i‖) ∧
      ∀ (ν : Type) [Fintype ν] (β : ν → κ) (v : T.HH ν), (HT.map fun i => T.expo (z (β i)) L (a (β i))) v = fullM T (fun i => z (β i)) (bs.map fun b => (b.1, fun i => b.2 (β i))) (fun i => b (β i)) (fun i => τ (β i)) v := by
  obtain ⟨C, c, j, hC, hc, H⟩ := ScalingLimit.expo_factor
  refine ⟨max 1 C, c, le_max_left _ _, hc, fun S T L hL κ _ z a ha => ?_⟩
  have h1 : ∀ i, ‖(a i).1‖ ≤ ‖a i‖ := fun i => norm_fst_le _
  have h2 : ∀ i, ‖(a i).2‖ ≤ ‖a i‖ := fun i => norm_snd_le _
  choose a' η ha' hη he using fun i => H S T (z i) L (a i) hL ((h2 i).trans (ha i))
  have h3 : ∀ i, ‖a' i‖ ≤ max 1 C * ‖a i‖ := fun i => (ha' i).trans (mul_le_mul (le_max_right _ _) (h1 i) (norm_nonneg _) (by positivity))
  refine ⟨List.ofFn fun k => (j k, fun i => η i k), fun i => ((a' i).1, (a' i).2.1), fun i => -(a' i).2.2, by simp, ?_, fun i => ?_, fun i => ?_, fun ν _ β v => ?_⟩
  · intro b' hb' i
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb'
    refine (hη i k).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact h2 i
  · exact (norm_prod_le_iff.2 ⟨(norm_fst_le (a' i)).trans (h3 i), (norm_fst_le (a' i).2).trans ((norm_snd_le (a' i)).trans (h3 i))⟩)
  · rw [abs_neg]
    exact (norm_snd_le (a' i).2).trans ((norm_snd_le _).trans (h3 i))
  · unfold fullM
    rw [boostL_eq]
    have e := (congrArg (fun A : T.HH ν →L[ℂ] T.HH ν => (evolN T fun i => -(a' (β i)).2.2).comp A) (HT.map_comp (fun i => T.U ((a' (β i)).1, (a' (β i)).2.1, 0)) (fun i => (T.U ((z (β i)).1, (z (β i)).2, 0)).comp
      (((((List.ofFn fun k => (j k, fun i => η i k)).map fun b : Fin 2 × (κ → ℝ) => (b.1, fun i => b.2 (β i))).map fun b => T.boost b.1 (b.2 i)).prod).comp (T.U (-(z (β i)).1, -(z (β i)).2, 0)))))).trans (HT.map_comp _ _)
    refine Eq.trans ?_ (congrArg (fun A : T.HH ν →L[ℂ] T.HH ν => A v) e).symm
    refine congrArg (fun A : T.HH ν →L[ℂ] T.HH ν => A v) (congrArg HT.map (funext fun i => ?_))
    rw [he (β i)]
    ext x
    simp only [ContinuousLinearMap.comp_apply, List.map_map, List.map_ofFn]
    have e1 : (-atZero (z (β i)) : Vec3) = (-(z (β i)).1, -(z (β i)).2, 0) := by ext <;> simp [atZero]
    rw [e1, ← T.U_add, ← T.U_add, ← T.U_add]
    congr 1
    congr 1
    ext <;> simp [atZero, add_comm]

end

end IsingCompleteness.Mot
