-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionRead

/-!
# Small motions commute with the product maps

One step: `v` is close to the product map of `x`. Then the moved `v` is close to the product map of the moved `x`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

theorem sep_nbhd {ι κ : Type} {β : ι → κ} {D D' s : ℝ} {B : Set (ι × Plane)} (h : SeparatedBy β D B) (hs : D' + 2 * s ≤ D) : SeparatedBy β D' (nbhd s B) := by
  rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hne hβ
  have h1 := h _ ha _ hb hne hβ
  simp only at h1
  have h2 : dist a b ≤ dist x.2 a + dist x.2 y.2 + dist y.2 b := by
    calc dist a b ≤ dist a x.2 + dist x.2 b := dist_triangle _ _ _
      _ ≤ dist a x.2 + (dist x.2 y.2 + dist y.2 b) := by gcongr; exact dist_triangle _ _ _
      _ = _ := by rw [dist_comm a x.2]; ring
  linarith

/-- The errors of the product maps at the distance `6 d` are small if the number of balls is at most `e^{√d}`. -/
theorem small_sqrt (a C : ℝ) (ha : 0 < a) (hC : 0 < C) : ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ P : ℝ, 0 ≤ P → P ≤ Real.exp (Real.sqrt d) → C * (49 * (1 + d) ^ 2 * P) * Real.exp (-(a * d)) ≤ 1 / 2 := by
  obtain ⟨K, hK, h1⟩ := poly_le_exp (2 * C * 49 * 16) (by positivity) 4
  refine ⟨max 1 (((K + 1) / a) ^ 2), le_max_left _ _, fun d hd P hP0 hP => ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hd1
  have hsd : s ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs2 : (K + 1) / a ≤ s := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hd)
  have hs3 : K + 1 ≤ s * a := (div_le_iff₀ ha).1 hs2
  have h2 := h1 s hs1
  have h3 : (1 + d) ^ 2 ≤ 16 * s ^ 4 := by
    have : 1 + d ≤ 4 * s ^ 2 := by nlinarith
    calc (1 + d) ^ 2 ≤ (4 * s ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      _ = _ := by ring
  have h4 : 2 * (C * (49 * (1 + d) ^ 2 * P) * Real.exp (-(a * d))) ≤ 1 := by
    calc 2 * (C * (49 * (1 + d) ^ 2 * P) * Real.exp (-(a * d))) ≤ 2 * (C * (49 * (16 * s ^ 4) * Real.exp s) * Real.exp (-(a * d))) := by gcongr
      _ = (2 * C * 49 * 16 * s ^ 4) * Real.exp s * Real.exp (-(a * d)) := by ring
      _ ≤ Real.exp (K * s) * Real.exp s * Real.exp (-(a * d)) := by gcongr
      _ = Real.exp ((K + 1) * s - a * d) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by rw [← hsd]; nlinarith)
  linarith

/-- Neighborhoods add up. -/
theorem nbhd_add_sub {ι : Type} (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (A : Set (ι × Plane)) : nbhd (a + b) A ⊆ nbhd a (nbhd b A) := by
  rintro ⟨i, x⟩ ⟨y, hy, hxy⟩
  simp only at hy hxy
  have hab : 0 < a + b := by linarith
  refine ⟨AffineMap.lineMap y x (b / (a + b)), ⟨y, hy, ?_⟩, ?_⟩
  · simp only
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (div_pos hb hab), dist_comm]
    calc b / (a + b) * dist x y ≤ b / (a + b) * (a + b) := by gcongr
      _ = b := div_mul_cancel₀ _ hab.ne'
  · simp only
    rw [dist_right_lineMap, Real.norm_eq_abs, dist_comm]
    have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [h1, abs_of_pos (div_pos ha hab)]
    calc a / (a + b) * dist x y ≤ a / (a + b) * (a + b) := by gcongr
      _ = a := div_mul_cancel₀ _ hab.ne'

section
variable {S : ScalingSequence} {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The reading of a smaller region. -/
theorem read_restrict {β : ι → κ} {B B' : Set (ι × Plane)} {J' : S.L2 ι k →L[ℂ] S.L2 κ k} (h' : S.IsReading k β B' J') (hB : B ⊆ B') : S.IsReading k β B (J'.comp (S.EB k B)) := by
  constructor
  · rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k B B subset_rfl).1]
  · intro g hg hC f hf
    have h1 : S.EB k B f = f := (EB_eq_self_iff S k B f).2 ⟨g, hg, hf⟩
    rw [ContinuousLinearMap.comp_apply, h1]
    exact h'.2 g (hg.mono (RowsAux.copyAlg_mono (Clus.onRow_mono hB)) le_rfl) hC f hf

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem KRead.restrict (hω : (ω : Filter ℕ) ≤ atTop) {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → κ} {P D : ℝ} {B B' : Set (ι × Plane)} (h' : KRead T ω C β P D B') (hB : B ⊆ B') (f : S.KK ω ι) :
    S.Kread ω β B f = S.Kread ω β B' (S.KE ω B f) := by
  obtain ⟨k₀, hk⟩ := h'.read
  have hev : ∀ k ≥ k₀, S.readN k β B = (S.readN k β B').comp (S.EB k B) := fun k hk' => Clus.readN_eq (read_restrict (hk k hk').1 hB)
  have hop : Ultra.OpBdd fun k => S.readN k β B := by
    obtain ⟨M, hM⟩ := h'.opBdd.comp (opBdd_EB (S := S) B)
    exact opBdd_of_ge M k₀ fun k hk' => by rw [hev k hk']; exact hM k
  have e : S.Kread ω β B = (S.Kread ω β B').comp (S.KE ω B) := by
    refine Eq.trans ?_ (Ultra.map_comp _ _ h'.opBdd (opBdd_EB B)).symm
    exact map_congr_ev hop (h'.opBdd.comp (opBdd_EB B)) ((ev_ge hω k₀).mono hev)
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω κ => L f) e

/-- `K` holds for all product maps with small errors. -/
def Reads (T : ScalingLimit S) (ω : Ultrafilter ℕ) (C d₀ : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B

variable {Em}

set_option maxHeartbeats 3200000 in
-- one long estimate with many constants
/-- **One small boost and the product map.** -/
theorem pair_boost (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) : ∃ C c d₀ c₁ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧ 0 < c₁ ∧
    ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P d ε q r e P' D' : ℝ) (j : Fin 2) (z : κ → Plane) (η : κ → ℝ) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), d₀ ≤ d → Cov P B → P ≤ Real.exp (Real.sqrt d) → 0 ≤ ε → 1 ≤ r →
      nbhd d B ⊆ liftReg β (balls z fun _ => r) → (∀ i, |η i| ≤ c₁ / r) → SeparatedBy β (8 * d) B → nbhd (3 * d) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y q B x → ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (T.boostH j z η v) - S.Kread ω β G (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖ ≤ e + C * (ε + P * Real.exp (-(c * Real.sqrt d))) * q := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, H1⟩ := smooth_back (Em := Em) hIn.lattice hω 1 Y
  obtain ⟨c₅, c₆, C₅, d₅, hc₅, hc₆, hC₅, H5⟩ := lim_additive Em hIn hω (T.m / 2) (by positivity) (by linarith)
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := two_const_error (T.m / 2) (min c₆ 1) (C₀ + C₅) (by positivity) (lt_min hc₆ one_pos) (by positivity)
  obtain ⟨d₃, hd₃, H3⟩ := small_sqrt (T.m / 2) (C₀ + C₅) (by positivity) (by positivity)
  obtain ⟨C₇, c₇, d₇, c₈, hC₇, hc₇, hd₇, hc₈, H7⟩ := boost_step (Em := Em) hIn hω Y
  refine ⟨6 * C₁ + 2 + 2 * C₁ * C₂ + 2 * C₇, min (min c₁ c₂) c₇, max (max d₁ d₃) (max d₇ (max d₅ e₀)), min c₅ c₈, by nlinarith [mul_nonneg (show 0 ≤ C₁ by linarith) hC₂.le], lt_min (lt_min hc₁ hc₂) hc₇,
    hd₁.trans ((le_max_left _ _).trans (le_max_left _ _)), lt_min hc₅ hc₈, fun ν κ _ _ β P d ε q r e P' D' j z η B G v x hd hB hPd hε hr hball hη hsep hG hKG hx hv => ?_⟩
  have hdd₁ : d₁ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hdd₃ : d₃ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hdd₇ : d₇ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdd₅ : d₅ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hde : e₀ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hd1 : 1 ≤ d := hd₁.trans hdd₁
  have hq := hx.q_nonneg
  have hP : 1 ≤ P := hB.1
  have hP0 : 0 ≤ P := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨w, f, hw, hf, hfn, hwf⟩ := H1 ν P d ε q B x hdd₁ hB hε hx
  rw [pow_one] at hw
  set B₁ := nbhd d B with hB₁
  have hcovB := hB.nbhd d (by linarith)
  obtain ⟨_, p, hpP, hp⟩ := id hcovB
  have hsepB : SeparatedBy β (6 * d) B₁ := sep_nbhd hsep (by linarith)
  -- the errors
  set X := (C₀ + C₅) * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * d)) with hX
  have hX0 : 0 < X := by positivity
  have hX2 : X ≤ 1 / 2 := H3 d hdd₃ P hP0 hPd
  have hX1 : min 1 X = X := min_eq_right (by linarith)
  have hXm : X ^ (min c₆ 1) ≤ C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) := by
    have := H2 d P 0 hd1 hP (by rw [abs_zero]; exact Real.sqrt_nonneg _)
    rwa [abs_zero, add_zero, div_one, hX1] at this
  have hXe : X ^ c₆ ≤ C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) := (Real.rpow_le_rpow_of_exponent_ge hX0 (by linarith) (min_le_left _ _)).trans hXm
  have hXs : X ≤ C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) := by
    have := Real.rpow_le_rpow_of_exponent_ge hX0 (by linarith) (min_le_right c₆ 1)
    rw [Real.rpow_one] at this
    exact this.trans hXm
  have hrdX : rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) ≤ X := by
    unfold rd
    rw [hX, show T.m / 6 * (6 * d) = T.m * d by ring]
    have h1 : Real.exp (-(T.m * d)) ≤ Real.exp (-(T.m / 2 * d)) := Real.exp_le_exp.2 (by nlinarith)
    gcongr
    linarith
  have hKB : KRead T ω C₀ β (49 * (1 + d) ^ 2 * P) (6 * d) B₁ := hread ν κ β _ _ _ (by linarith) hcovB hsepB (hrdX.trans hX2)
  -- the smoothed vectors
  obtain ⟨Q, _, hQ, _⟩ := lim_compact Em hIn hω 1 one_pos B₁ (Covered.bounded hp)
  have hu : Em.emb ν (Q f) = S.Kheat ω (fun _ => 1) f := by rw [hQ, hf]
  obtain ⟨Q', _, hQ', _⟩ := lim_compact Em hIn hω 1 one_pos (Clus.imgReg β B₁) (Covered.bounded (Clus.Covered.img hp β))
  set g := S.Kread ω β B₁ f with hg
  have hu' : Em.emb κ (Q' g) = S.Kheat ω (fun _ => 1) g := by rw [hQ', hKB.img _ subset_rfl]
  have hN : nbhd (6 * d / 3) B₁ ⊆ nbhd (3 * d) B := (nbhd_nbhd _ _ B).trans (nbhd_mono (by linarith) subset_rfl)
  have hKN : KRead T ω C₀ β P' D' G := hKG
  set τ := C₁ * (ε + P * Real.exp (-(c₁ * Real.sqrt d))) * q with hτ
  have hxu : ‖x - Q f‖ ≤ τ := by
    rw [← (Em.emb ν).norm_map, map_sub, ← hw, emb_step, hu, ← map_sub]
    exact (norm_Kheat_le _ _).trans hwf
  set N := nbhd (6 * d / 3) B₁ with hNdef
  have hNG : N ⊆ G := hN.trans hG
  have hBN : B ⊆ N := (subset_nbhd (by linarith) B).trans (subset_nbhd (by linarith) B₁)
  have hres : ∀ h : S.KK ω ν, S.Kread ω β N h = S.Kread ω β G (S.KE ω N h) := fun h => hKG.restrict hω hNG h
  have hrd0 : 0 ≤ rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) := by unfold rd; positivity
  -- `v` is close to the smoothed product
  have hvu : ‖v - Q' g‖ ≤ e + 4 * τ + 2 * (ε * q) + X * (C₁ * q) := by
    have s1 : ‖S.Kread ω β G (Em.emb ν x) - S.Kread ω β G (Em.emb ν (Q f))‖ ≤ 2 * τ := by
      rw [← map_sub, ← map_sub]
      exact (hKG.norm _).trans (mul_le_mul_of_nonneg_left (by rw [LinearIsometry.norm_map]; exact hxu) zero_le_two)
    have s2 : ‖S.Kread ω β G (Em.emb ν (Q f)) - S.Kread ω β N (Em.emb ν (Q f))‖ ≤ 2 * (τ + ε * q) := by
      rw [hres, ← map_sub]
      refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine (KE_tail_le N _ (Em.emb ν x)).trans (add_le_add ?_ ((KE_tail_mono hBN _).trans hx.tail))
      rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]
      exact hxu
    have s3 : ‖S.Kread ω β N (Em.emb ν (Q f)) - Em.emb κ (Q' g)‖ ≤ X * (C₁ * q) := by
      have h1 := hKB.heat (fun _ => 1) f
      rw [hf] at h1
      have h2 : S.Kheat ω ((fun _ : κ => (1 : ℝ)) ∘ β) f = Em.emb ν (Q f) := hu.symm
      rw [h2, ← hg, ← hu', norm_sub_rev] at h1
      exact h1.trans (mul_le_mul hrdX hfn (norm_nonneg _) hX0.le)
    rw [← (Em.emb κ).norm_map, map_sub]
    calc _ = ‖(Em.emb κ v - S.Kread ω β G (Em.emb ν x)) + (S.Kread ω β G (Em.emb ν x) - S.Kread ω β G (Em.emb ν (Q f))) + (S.Kread ω β G (Em.emb ν (Q f)) - S.Kread ω β N (Em.emb ν (Q f))) +
          (S.Kread ω β N (Em.emb ν (Q f)) - Em.emb κ (Q' g))‖ := by congr 1; abel
      _ ≤ e + 2 * τ + 2 * (τ + ε * q) + X * (C₁ * q) := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv s1)) s2)) s3)
      _ = _ := by ring
  -- the boosts of the smoothed vectors
  have hη5 : ∀ i, |η i| ≤ c₅ * 1 / r := fun i => by rw [mul_one]; exact (hη i).trans (div_le_div_of_nonneg_right (min_le_left _ _) hr0.le)
  have hη8 : ∀ i, |η (β i)| ≤ c₈ / r := fun i => (hη _).trans (div_le_div_of_nonneg_right (min_le_right _ _) hr0.le)
  have hXp : C₅ * p * Real.exp (-(T.m / 2 * (6 * d) / 4)) ≤ X := by
    rw [hX]
    have h1 : Real.exp (-(T.m / 2 * (6 * d) / 4)) ≤ Real.exp (-(T.m / 2 * d)) := Real.exp_le_exp.2 (by nlinarith)
    gcongr
    linarith
  have hadd := H5 ν κ β z η r (6 * d) 1 p j B₁ f (Q f) (Q' g) one_pos le_rfl hr (by linarith) hη5 hp hsepB hball (hXp.trans hX2) hf hu hu'
  have hadd2 : ‖Em.emb κ (T.boostH j z η (Q' g)) - S.Kread ω β N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) (Q f)))‖ ≤ C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (C₁ * q) :=
    hadd.trans (mul_le_mul ((Real.rpow_le_rpow (by positivity) hXp hc₆.le).trans hXe) hfn (norm_nonneg _) (by positivity))
  -- the boosted `x`
  have htail := H7 ν P d ε q r j (fun i => z (β i)) (fun i => η (β i)) B x hdd₇ hB hε hr (fun y hy => hball hy) hη8 hx
  have htail2 : ‖Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x) - S.KE ω N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖ ≤ C₇ * (ε + P * Real.exp (-(c₇ * Real.sqrt d))) * q := by
    refine (KE_tail_mono ?_ _).trans htail
    have h1 := nbhd_add_sub (6 * d / 3) d (by positivity) (by linarith) B
    rwa [show 6 * d / 3 + d = 3 * d by ring] at h1
  have s4 : ‖S.Kread ω β N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) (Q f))) - S.Kread ω β G (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖ ≤
      2 * (τ + C₇ * (ε + P * Real.exp (-(c₇ * Real.sqrt d))) * q) := by
    rw [hres, ← map_sub]
    refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    calc _ ≤ ‖S.KE ω N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) (Q f))) - S.KE ω N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖ +
          ‖S.KE ω N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x)) - Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        refine add_le_add ?_ (by rw [norm_sub_rev]; exact htail2)
        rw [← map_sub, ← map_sub, ← map_sub]
        refine (norm_KE_le _ _).trans ?_
        rw [LinearIsometry.norm_map, norm_boostH, norm_sub_rev]
        exact hxu
  have s5 : ‖Em.emb κ (T.boostH j z η v) - Em.emb κ (T.boostH j z η (Q' g))‖ ≤ e + 4 * τ + 2 * (ε * q) + X * (C₁ * q) := by
    rw [← map_sub, LinearIsometry.norm_map, ← map_sub, norm_boostH]
    exact hvu
  -- all errors
  set c := min (min c₁ c₂) c₇ with hc
  have hc1 : Real.exp (-(c₁ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Real.sqrt_nonneg _)))
  have hc2 : Real.exp (-(c₂ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg _)))
  have hc7 : Real.exp (-(c₇ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
  set W := P * Real.exp (-(c * Real.sqrt d)) with hW
  have hW0 : 0 ≤ W := by positivity
  have t1 : τ ≤ C₁ * (ε + W) * q := by rw [hτ, hW]; gcongr
  have t2 : X * (C₁ * q) ≤ C₂ * W * (C₁ * q) := by
    refine mul_le_mul_of_nonneg_right (hXs.trans ?_) (by positivity)
    rw [hW, mul_assoc]; gcongr
  have t3 : C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (C₁ * q) ≤ C₂ * W * (C₁ * q) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hW, mul_assoc]; gcongr
  have t4 : C₇ * (ε + P * Real.exp (-(c₇ * Real.sqrt d))) * q ≤ C₇ * (ε + W) * q := by rw [hW]; gcongr
  have hεq : 0 ≤ ε * q := mul_nonneg hε hq
  have hWq : 0 ≤ W * q := mul_nonneg hW0 hq
  have hC12 : 0 ≤ C₁ * C₂ := by positivity
  calc _ ≤ ‖Em.emb κ (T.boostH j z η v) - Em.emb κ (T.boostH j z η (Q' g))‖ + (‖Em.emb κ (T.boostH j z η (Q' g)) - S.Kread ω β N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) (Q f)))‖ +
        ‖S.Kread ω β N (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) (Q f))) - S.Kread ω β G (Em.emb ν (T.boostH j (fun i => z (β i)) (fun i => η (β i)) x))‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ (e + 4 * τ + 2 * (ε * q) + X * (C₁ * q)) + (C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (C₁ * q) + 2 * (τ + C₇ * (ε + P * Real.exp (-(c₇ * Real.sqrt d))) * q)) := add_le_add s5 (add_le_add hadd2 s4)
    _ ≤ e + 6 * (C₁ * (ε + W) * q) + 2 * (ε * q) + 2 * (C₂ * W * (C₁ * q)) + 2 * (C₇ * (ε + W) * q) := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg hC12 hεq]

/-- **Translations and the product map.** -/
theorem pair_move (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ : ℝ} {ν κ : Type} [Fintype ν] [Fintype κ] {β : ν → κ} {ε q e P' D' Y s : ℝ} {B G : Set (ν × Plane)} {v : T.HH κ} {x : T.HH ν} (b : κ → Plane)
    (hb : ∀ i, ‖b i‖ + 1 ≤ s) (hs : 0 ≤ s) (hG : nbhd s B ⊆ G) (hKG : KRead T ω C₀ β P' D' G) (hx : St Em ε Y q B x) (hv : ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e) :
    ‖Em.emb κ (T.moveH b v) - S.Kread ω β G (Em.emb ν (T.moveH (fun i => b (β i)) x))‖ ≤ e + 4 * (ε * q) := by
  have hBG : B ⊆ G := (subset_nbhd hs B).trans hG
  obtain ⟨k₀, hk⟩ := hKG.read
  obtain ⟨k₂, hk₂⟩ := row_facts T hIn.lattice
  -- the translation of the product map of `E_B x`
  let bk : ℕ → κ → ℤ × ℤ := fun k i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋)
  have hmove : ∀ f : S.KK ω ν, S.Kmove ω b (S.Kread ω β G (S.KE ω B f)) = S.Kread ω β G (S.Kmove ω (fun i => b (β i)) (S.KE ω B f)) := by
    intro f
    have e1 : (S.Kmove ω b).comp ((S.Kread ω β G).comp (S.KE ω B)) = (S.Kread ω β G).comp ((S.Kmove ω fun i => b (β i)).comp (S.KE ω B)) := by
      have h1 : (S.Kread ω β G).comp (S.KE ω B) = Ultra.map ω fun k => (S.readN k β G).comp (S.EB k B) := Ultra.map_comp _ _ hKG.opBdd (opBdd_EB B)
      have h2 : (S.Kmove ω fun i => b (β i)).comp (S.KE ω B) = Ultra.map ω fun k => (S.moveN k (bk k ∘ β)).comp (S.EB k B) := Ultra.map_comp _ _ (opBdd_moveN fun k => bk k ∘ β) (opBdd_EB B)
      rw [h1, h2]
      refine (Ultra.map_comp _ _ (opBdd_moveN bk) (hKG.opBdd.comp (opBdd_EB B))).trans (Eq.trans ?_ (Ultra.map_comp _ _ hKG.opBdd ((opBdd_moveN fun k => bk k ∘ β).comp (opBdd_EB B))).symm)
      refine map_congr_ev ((opBdd_moveN bk).comp (hKG.opBdd.comp (opBdd_EB B))) (hKG.opBdd.comp ((opBdd_moveN fun k => bk k ∘ β).comp (opBdd_EB B))) ?_
      filter_upwards [ev_ge hω k₀, ev_ge hω k₂] with k h3 h4
      have hR0 := (hk₂ k h4 ν).R_pos
      have hR : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR0
      have h5 := read_move (read_restrict (hk k h3).1 hBG) (hk k h3).1 hR0 (bk k) (Set.Subset.trans (fun y hy => ?_) hG)
      · rw [h5]
      · refine ⟨_, hy, ?_⟩
        rw [dist_eq_norm, sub_sub_cancel, Prod.norm_def, max_le_iff]
        have h4 := hb (β y.1)
        have h5 : |(b (β y.1)).1| ≤ ‖b (β y.1)‖ := norm_fst_le (b (β y.1))
        have h6 : |(b (β y.1)).2| ≤ ‖b (β y.1)‖ := norm_snd_le (b (β y.1))
        exact ⟨(floor_near _ _ hR).trans (by linarith), (floor_near _ _ hR).trans (by linarith)⟩
    exact congrArg (fun L : S.KK ω ν →L[ℂ] S.KK ω κ => L f) e1
  have s1 : ‖S.Kmove ω b (S.Kread ω β G (Em.emb ν x)) - S.Kmove ω b (S.Kread ω β G (S.KE ω B (Em.emb ν x)))‖ ≤ 2 * (ε * q) := by
    rw [← map_sub, ← map_sub]
    exact (norm_Kmove_le b _).trans ((hKG.norm _).trans (mul_le_mul_of_nonneg_left hx.tail zero_le_two))
  have s2 : ‖S.Kread ω β G (S.Kmove ω (fun i => b (β i)) (S.KE ω B (Em.emb ν x))) - S.Kread ω β G (S.Kmove ω (fun i => b (β i)) (Em.emb ν x))‖ ≤ 2 * (ε * q) := by
    rw [← map_sub, ← map_sub]
    exact (hKG.norm _).trans (mul_le_mul_of_nonneg_left ((norm_Kmove_le _ _).trans (by rw [norm_sub_rev]; exact hx.tail)) zero_le_two)
  have s0 : ‖S.Kmove ω b (Em.emb κ v) - S.Kmove ω b (S.Kread ω β G (Em.emb ν x))‖ ≤ e := by
    rw [← map_sub]
    exact (norm_Kmove_le b _).trans hv
  rw [Em.emb_move, Em.emb_move]
  calc _ ≤ ‖S.Kmove ω b (Em.emb κ v) - S.Kmove ω b (S.Kread ω β G (Em.emb ν x))‖ + (‖S.Kmove ω b (S.Kread ω β G (Em.emb ν x)) - S.Kmove ω b (S.Kread ω β G (S.KE ω B (Em.emb ν x)))‖ +
        ‖S.Kmove ω b (S.Kread ω β G (S.KE ω B (Em.emb ν x))) - S.Kread ω β G (S.Kmove ω (fun i => b (β i)) (Em.emb ν x))‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ e + (2 * (ε * q) + 2 * (ε * q)) := by
      refine add_le_add s0 (add_le_add s1 ?_)
      rw [hmove]
      exact s2
    _ = _ := by ring

/-- The evolved vector as a value of the analytic function. -/
theorem evolN_step {ι : Type} [Fintype ι] (a : ι → ℝ) (t : ℝ) (y : T.HH ι) : evolN T (fun i => a i * t) (T.stepH ι y) = heatAB T a (fun i => 1 - a i) (1 + t * Complex.I) y := by
  have e : (evolN T fun i => a i * t).comp (T.stepH ι) = heatAB T a (fun i => 1 - a i) (1 + t * Complex.I) := by
    refine (HT.map_comp _ _).trans (congrArg HT.map (funext fun i => ?_))
    have h1 : heatC T ((a i : ℂ) * (1 + t * Complex.I) + ((1 - a i : ℝ) : ℂ)) = heatC T (((a i * t : ℝ) : ℂ) * Complex.I + 1) := by
      congr 1
      push_cast
      ring
    have h2 := heatC_add (T := T) (ζ := ((a i * t : ℝ) : ℂ) * Complex.I) (ζ' := ((1 : ℝ) : ℂ)) (by simp) (by simp)
    rw [heatC_im, heatC_real 1 zero_le_one] at h2
    rw [h2, h1, Complex.ofReal_one]
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L y) e

theorem norm_heatAB_le {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {ζ : ℂ} (hζ : 0 < ζ.re) (y : T.HH ι) : ‖heatAB T a (fun i => 1 - a i) ζ y‖ ≤ ‖y‖ := by
  refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_map_le_one fun i => norm_heatC_le ?_) y).trans_eq (one_mul _)
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  exact add_nonneg (mul_nonneg (ha i).1 hζ.le) (sub_nonneg.2 (ha i).2)

theorem emb_heatAB (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) {y : T.HH ι} {f : S.KK ω ι}
    (hy : Em.emb ι y = S.Kheat ω (fun _ => 1) f) : Em.emb ι (heatAB T a (fun i => 1 - a i) (t : ℂ) y) = S.Kheat ω (fun i => a i * t + (1 - a i) + 1) f := by
  have h7 : ∀ i, 0 ≤ a i * t + (1 - a i) := fun i => add_nonneg (mul_nonneg (ha i).1 ht.le) (sub_nonneg.2 (ha i).2)
  have h8 : heatAB T a (fun i => 1 - a i) (t : ℂ) y = T.heatH (fun i => a i * t + (1 - a i)) y := by
    refine congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L y) (congrArg HT.map (funext fun i => ?_))
    rw [← heatC_real _ (h7 i)]
    push_cast
    rfl
  rw [h8, Em.emb_heat ι _ _ h7, hy]
  have := Kheat_add (T := T) hIn hω (fun i => a i * t + (1 - a i)) h7 1 f
  rw [Nat.cast_one] at this
  exact this

set_option maxHeartbeats 3200000 in
-- one long estimate with many constants
/-- **The evolution in time and the product map**, for times of one sign. -/
theorem pair_evol_sign (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {C₀ e₀ : ℝ} (hC₀ : 0 < C₀) (hread : Reads T ω C₀ e₀) (Y : ℝ) : ∃ C c d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P d ε q e P' D' t : ℝ) (τ : κ → ℝ) (B G : Set (ν × Plane)) (v : T.HH κ) (x : T.HH ν), d₀ ≤ d → Cov P B → P ≤ Real.exp (Real.sqrt d) → 0 ≤ ε → |t| ≤ Real.sqrt d →
      (∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τ i = a * t) → SeparatedBy β (8 * d) B → nbhd (3 * d) B ⊆ G → KRead T ω C₀ β P' D' G → St Em ε Y q B x → ‖Em.emb κ v - S.Kread ω β G (Em.emb ν x)‖ ≤ e →
        ‖Em.emb κ (evolN T τ v) - S.Kread ω β G (Em.emb ν (evolN T (fun i => τ (β i)) x))‖ ≤ e + C * (ε + P * Real.exp (-(c * Real.sqrt d))) * q := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, H1⟩ := smooth_back (Em := Em) hIn.lattice hω 2 Y
  obtain ⟨c₀, hc₀, H3⟩ := two_seg_scaled
  obtain ⟨C₅, d₅, hC₅, hd₅, H5⟩ := Kql (S := S) (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := two_const_error (T.m / 2) c₀ (C₀ + 2 * C₅) (by positivity) hc₀ (by positivity)
  obtain ⟨C₆, c₆, hC₆, hc₆, H6⟩ := two_const_error (T.m / 2) 1 (C₀ + 2 * C₅) (by positivity) one_pos (by positivity)
  obtain ⟨d₃, hd₃, H4⟩ := small_sqrt (T.m / 2) (C₀ + 2 * C₅) (by positivity) (by positivity)
  refine ⟨6 * C₁ + 2 + C₁ * C₆ + 4 * C₁ * C₂, min (min c₁ c₂) c₆, max (max d₁ d₃) (max 2 (max d₅ e₀)), by nlinarith [mul_nonneg (show 0 ≤ C₁ by linarith) hC₂.le, mul_nonneg (show 0 ≤ C₁ by linarith) hC₆.le],
    lt_min (lt_min hc₁ hc₂) hc₆, hd₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun ν κ _ _ β P d ε q e P' D' t τ B G v x hd hB hPd hε ht hτ hsep hG hKG hx hv => ?_⟩
  have hdd₁ : d₁ ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hdd₃ : d₃ ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd2 : 2 ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdd₅ : d₅ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hde : e₀ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hd1 : 1 ≤ d := by linarith
  have hsd : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hq := hx.q_nonneg
  have hP : 1 ≤ P := hB.1
  have hP0 : 0 ≤ P := by linarith
  choose a ha hτa using hτ
  obtain rfl : τ = fun i => a i * t := funext hτa
  obtain ⟨w, f, hw, hf, hfn, hwf⟩ := H1 ν P d ε q B x hdd₁ hB hε hx
  have hw2 : x = T.stepH ν (T.stepH ν w) := by rw [← hw, pow_two]; rfl
  set B₁ := nbhd d B with hB₁
  have hcovB := hB.nbhd d (by linarith)
  obtain ⟨_, p, hpP, hp⟩ := id hcovB
  have hsepB : SeparatedBy β (6 * d) B₁ := sep_nbhd hsep (by linarith)
  -- the errors
  set X := (C₀ + 2 * C₅) * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * d)) with hX
  have hX0 : 0 < X := by positivity
  have hX2 : X ≤ 1 / 2 := H4 d hdd₃ P hP0 hPd
  have hX1 : min 1 X = X := min_eq_right (by linarith)
  have hXs : X ≤ C₆ * P * Real.exp (-(c₆ * Real.sqrt d)) := by
    have := H6 d P 0 hd1 hP (by rw [abs_zero]; exact Real.sqrt_nonneg _)
    rwa [abs_zero, add_zero, div_one, hX1, Real.rpow_one] at this
  have he1 : Real.exp (-(T.m * d)) ≤ Real.exp (-(T.m / 2 * d)) := Real.exp_le_exp.2 (by nlinarith)
  have hrdX : rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) + 2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * (2 * d)))) ≤ X := by
    unfold rd
    rw [hX, show T.m / 6 * (6 * d) = T.m * d by ring, show T.m / 2 * (2 * d) = T.m * d by ring]
    calc C₀ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m * d)) + 2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m * d))) = (C₀ + 2 * C₅) * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m * d)) := by ring
      _ ≤ _ := by gcongr
  have hk0 : 0 ≤ 2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * (2 * d)))) := by positivity
  have hrd1 : rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) ≤ X := by linarith
  have hKB : KRead T ω C₀ β (49 * (1 + d) ^ 2 * P) (6 * d) B₁ := hread ν κ β _ _ _ (by linarith) hcovB hsepB (hrd1.trans hX2)
  -- the smoothed vectors
  obtain ⟨Q, _, hQ, _⟩ := lim_compact Em hIn hω 1 one_pos B₁ (Covered.bounded hp)
  have hu : Em.emb ν (Q f) = S.Kheat ω (fun _ => 1) f := by rw [hQ, hf]
  obtain ⟨Q', _, hQ', _⟩ := lim_compact Em hIn hω 1 one_pos (Clus.imgReg β B₁) (Covered.bounded (Clus.Covered.img hp β))
  set g := S.Kread ω β B₁ f with hg
  have hu' : Em.emb κ (Q' g) = S.Kheat ω (fun _ => 1) g := by rw [hQ', hKB.img _ subset_rfl]
  have hN : nbhd (6 * d / 3) B₁ ⊆ nbhd (3 * d) B := (nbhd_nbhd _ _ B).trans (nbhd_mono (by linarith) subset_rfl)
  set τ₀ := C₁ * (ε + P * Real.exp (-(c₁ * Real.sqrt d))) * q with hτ₀
  have hxu : ‖x - T.stepH ν (Q f)‖ ≤ τ₀ := by
    rw [hw2, ← map_sub]
    refine ((ContinuousLinearMap.le_of_opNorm_le _ norm_stepH_le _).trans_eq (one_mul _)).trans ?_
    rw [← (Em.emb ν).norm_map, map_sub, emb_step, hu, ← map_sub]
    exact (norm_Kheat_le _ _).trans hwf
  set N := nbhd (6 * d / 3) B₁ with hNdef
  have hNG : N ⊆ G := hN.trans hG
  have hBN : B ⊆ N := (subset_nbhd (by linarith) B).trans (subset_nbhd (by linarith) B₁)
  have hres : ∀ h : S.KK ω ν, S.Kread ω β N h = S.Kread ω β G (S.KE ω N h) := fun h => hKG.restrict hω hNG h
  -- `v` is close to the smoothed product
  have hvu : ‖v - T.stepH κ (Q' g)‖ ≤ e + 4 * τ₀ + 2 * (ε * q) + X * (C₁ * q) := by
    have s1 : ‖S.Kread ω β G (Em.emb ν x) - S.Kread ω β G (Em.emb ν (T.stepH ν (Q f)))‖ ≤ 2 * τ₀ := by
      rw [← map_sub, ← map_sub]
      exact (hKG.norm _).trans (mul_le_mul_of_nonneg_left (by rw [LinearIsometry.norm_map]; exact hxu) zero_le_two)
    have s2 : ‖S.Kread ω β G (Em.emb ν (T.stepH ν (Q f))) - S.Kread ω β N (Em.emb ν (T.stepH ν (Q f)))‖ ≤ 2 * (τ₀ + ε * q) := by
      rw [hres, ← map_sub]
      refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine (KE_tail_le N _ (Em.emb ν x)).trans (add_le_add ?_ ((KE_tail_mono hBN _).trans hx.tail))
      rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]
      exact hxu
    have s3 : ‖S.Kread ω β N (Em.emb ν (T.stepH ν (Q f))) - Em.emb κ (T.stepH κ (Q' g))‖ ≤ X * (C₁ * q) := by
      have h1 := hKB.heat (fun _ => 1 + 1) f
      rw [hf] at h1
      have h2 : S.Kheat ω ((fun _ : κ => (1 + 1 : ℝ)) ∘ β) f = Em.emb ν (T.stepH ν (Q f)) := by
        have := Kheat_add (T := T) hIn.lattice hω (fun _ : ν => (1 : ℝ)) (fun _ => zero_le_one) 1 f
        rw [Nat.cast_one] at this
        rw [emb_step, hu, this]
        rfl
      have h3 : S.Kheat ω (fun _ : κ => (1 + 1 : ℝ)) g = Em.emb κ (T.stepH κ (Q' g)) := by
        have := Kheat_add (T := T) hIn.lattice hω (fun _ : κ => (1 : ℝ)) (fun _ => zero_le_one) 1 g
        rw [Nat.cast_one] at this
        rw [emb_step, hu', this]
      rw [h2, ← hg, h3, norm_sub_rev] at h1
      exact h1.trans (mul_le_mul hrd1 hfn (norm_nonneg _) hX0.le)
    rw [← (Em.emb κ).norm_map, map_sub]
    calc _ = ‖(Em.emb κ v - S.Kread ω β G (Em.emb ν x)) + (S.Kread ω β G (Em.emb ν x) - S.Kread ω β G (Em.emb ν (T.stepH ν (Q f)))) + (S.Kread ω β G (Em.emb ν (T.stepH ν (Q f))) - S.Kread ω β N (Em.emb ν (T.stepH ν (Q f)))) +
          (S.Kread ω β N (Em.emb ν (T.stepH ν (Q f))) - Em.emb κ (T.stepH κ (Q' g)))‖ := by congr 1; abel
      _ ≤ e + 2 * τ₀ + 2 * (τ₀ + ε * q) + X * (C₁ * q) := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv s1)) s2)) s3)
      _ = _ := by ring
  -- the two constants theorem
  let F : ℂ → S.KK ω κ := fun ζ => Em.emb κ (heatAB T a (fun i => 1 - a i) ζ (Q' g)) - S.Kread ω β G (Em.emb ν (heatAB T (fun i => a (β i)) (fun i => 1 - a (β i)) ζ (Q f)))
  have hFd : DifferentiableOn ℂ F {z | 0 < z.re} := by
    refine DifferentiableOn.sub ?_ ?_
    · exact (Em.emb κ).toContinuousLinearMap.differentiable.comp_differentiableOn (differentiableOn_heatAB (fun i => (ha i).1) (fun i => sub_nonneg.2 (ha i).2) (fun i => add_sub_cancel _ _) (Q' g))
    · exact ((S.Kread ω β G).comp (Em.emb ν).toContinuousLinearMap).differentiable.comp_differentiableOn
        (differentiableOn_heatAB (a := fun i => a (β i)) (b := fun i => 1 - a (β i)) (fun i => (ha _).1) (fun i => sub_nonneg.2 (ha _).2) (fun i => add_sub_cancel _ _) (Q f))
  have hQn : ‖Q f‖ ≤ ‖f‖ := by rw [← (Em.emb ν).norm_map, hu]; exact norm_Kheat_le _ _
  have hQn' : ‖Q' g‖ ≤ 2 * ‖f‖ := by rw [← (Em.emb κ).norm_map, hu']; exact (norm_Kheat_le _ _).trans (hKB.norm f)
  have hFb : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ 4 * (C₁ * q) := fun z hz => by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Em.emb κ (heatAB T a (fun i => 1 - a i) z (Q' g))‖ ≤ 2 * (C₁ * q) := by
      rw [LinearIsometry.norm_map]
      exact (norm_heatAB_le ha hz _).trans (hQn'.trans (mul_le_mul_of_nonneg_left hfn zero_le_two))
    have h2 : ‖S.Kread ω β G (Em.emb ν (heatAB T (fun i => a (β i)) (fun i => 1 - a (β i)) z (Q f)))‖ ≤ 2 * (C₁ * q) := by
      refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [LinearIsometry.norm_map]
      exact (norm_heatAB_le (fun i => ha _) hz _).trans (hQn.trans hfn)
    linarith
  have hFr : ∀ t : ℝ, 0 < t → ‖F t‖ ≤ X * (4 * (C₁ * q)) := fun t ht => by
    have h1 := emb_heatAB (Em := Em) hIn.lattice hω ha ht hu'
    have h2 := emb_heatAB (Em := Em) hIn.lattice hω (a := fun i => a (β i)) (fun i => ha _) ht hu
    have h3 := hKB.heat (fun i => a i * t + (1 - a i) + 1) f
    rw [hf, ← hg, ← h1] at h3
    have h4 : S.Kheat ω ((fun i => a i * t + (1 - a i) + 1) ∘ β) f = Em.emb ν (heatAB T (fun i => a (β i)) (fun i => 1 - a (β i)) t (Q f)) := h2.symm
    have h5 := (H5 ν (49 * (1 + d) ^ 2 * P) (2 * d) B₁ (by linarith) hcovB f).1 ((fun i => a i * t + (1 - a i) + 1) ∘ β)
    rw [hf, h4, show 2 * d = 6 * d / 3 by ring] at h5
    rw [h4, hres] at h3
    have h6 : ‖S.Kread ω β G (S.KE ω N (Em.emb ν (heatAB T (fun i => a (β i)) (fun i => 1 - a (β i)) t (Q f)))) - S.Kread ω β G (Em.emb ν (heatAB T (fun i => a (β i)) (fun i => 1 - a (β i)) t (Q f)))‖ ≤
        2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * (2 * d))) * ‖f‖) := by
      rw [← map_sub]
      refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [norm_sub_rev, show 2 * d = 6 * d / 3 by ring]
      exact h5
    calc ‖F t‖ ≤ rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) * ‖f‖ + 2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * (2 * d))) * ‖f‖) := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h6)
      _ = (rd T C₀ (49 * (1 + d) ^ 2 * P) (6 * d) + 2 * (C₅ * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * (2 * d))))) * ‖f‖ := by ring
      _ ≤ X * (4 * (C₁ * q)) := mul_le_mul hrdX (hfn.trans (by nlinarith [mul_nonneg (show 0 ≤ C₁ by linarith) hq])) (norm_nonneg _) hX0.le
  have hC₁q : 0 ≤ C₁ * q := mul_nonneg (by linarith) hq
  have hmain := H3 (S.KK ω κ) F (4 * (C₁ * q)) X d (by linarith) hX0 hd2 hFd hFb hFr t (ht.trans hsd)
  have hmain2 : ‖F (1 + t * Complex.I)‖ ≤ C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (4 * (C₁ * q)) := hmain.trans (mul_le_mul_of_nonneg_right (H2 d P t hd1 hP ht) (by linarith))
  have hF1 : F (1 + t * Complex.I) = Em.emb κ (evolN T (fun i => a i * t) (T.stepH κ (Q' g))) - S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) (T.stepH ν (Q f)))) := by
    simp only [F]
    rw [evolN_step, evolN_step (fun i => a (β i))]
  rw [hF1] at hmain2
  have s5 : ‖Em.emb κ (evolN T (fun i => a i * t) v) - Em.emb κ (evolN T (fun i => a i * t) (T.stepH κ (Q' g)))‖ ≤ e + 4 * τ₀ + 2 * (ε * q) + X * (C₁ * q) := by
    rw [← map_sub, LinearIsometry.norm_map, ← map_sub, norm_evolN]
    exact hvu
  have s6 : ‖S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) (T.stepH ν (Q f)))) - S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) x))‖ ≤ 2 * τ₀ := by
    rw [← map_sub, ← map_sub, ← map_sub]
    refine (hKG.norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [LinearIsometry.norm_map, norm_evolN, norm_sub_rev]
    exact hxu
  -- all errors
  set c := min (min c₁ c₂) c₆ with hc
  have hc1 : Real.exp (-(c₁ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Real.sqrt_nonneg _)))
  have hc2 : Real.exp (-(c₂ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg _)))
  have hc6 : Real.exp (-(c₆ * Real.sqrt d)) ≤ Real.exp (-(c * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
  set W := P * Real.exp (-(c * Real.sqrt d)) with hW
  have hW0 : 0 ≤ W := by positivity
  have t1 : τ₀ ≤ C₁ * (ε + W) * q := by rw [hτ₀, hW]; gcongr
  have t2 : X * (C₁ * q) ≤ C₆ * W * (C₁ * q) := by
    refine mul_le_mul_of_nonneg_right (hXs.trans ?_) (by positivity)
    rw [hW, mul_assoc]; gcongr
  have t3 : C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (4 * (C₁ * q)) ≤ C₂ * W * (4 * (C₁ * q)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hW, mul_assoc]; gcongr
  have hεq : 0 ≤ ε * q := mul_nonneg hε hq
  have hWq : 0 ≤ W * q := mul_nonneg hW0 hq
  have hC12 : 0 ≤ C₁ * C₂ := by positivity
  have hC16 : 0 ≤ C₁ * C₆ := by positivity
  calc _ ≤ ‖Em.emb κ (evolN T (fun i => a i * t) v) - Em.emb κ (evolN T (fun i => a i * t) (T.stepH κ (Q' g)))‖ +
        (‖Em.emb κ (evolN T (fun i => a i * t) (T.stepH κ (Q' g))) - S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) (T.stepH ν (Q f))))‖ +
          ‖S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) (T.stepH ν (Q f)))) - S.Kread ω β G (Em.emb ν (evolN T (fun i => a (β i) * t) x))‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ (e + 4 * τ₀ + 2 * (ε * q) + X * (C₁ * q)) + (C₂ * P * Real.exp (-(c₂ * Real.sqrt d)) * (4 * (C₁ * q)) + 2 * τ₀) := add_le_add s5 (add_le_add hmain2 s6)
    _ ≤ e + 6 * (C₁ * (ε + W) * q) + 2 * (ε * q) + C₆ * W * (C₁ * q) + C₂ * W * (4 * (C₁ * q)) := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg hC12 hεq, mul_nonneg hC16 hεq]

end

end IsingCompleteness.Mot
