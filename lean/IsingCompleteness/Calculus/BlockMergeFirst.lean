-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsState
public import IsingCompleteness.Calculus.BlockMergeGevrey

/-!
# First differences of small boosts on localized vectors

A localized vector `u` with bounded energies is `e^{-H} E_B f` up to its part outside of the region, with `‖f‖ ≤ C ‖u‖`. So it is in the domain of the imaginary boosts of Proposition 4.2, and a boost of rapidity `η` about a point at distance at most `r` changes `u` by at most `C η r ‖u‖`.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A vector in the domains of the exponentials of both signs is smooth for the group. -/
theorem expAt_diff (V : UGroup X) {u v v' : X} {M : ℝ} (hM : 0 < M) (h : V.ExpAt 1 u v) (h' : V.ExpAt (-1) u v') (hv : ‖v‖ ≤ M) (hv' : ‖v'‖ ≤ M) (hu : ‖u‖ ≤ M) (t : ℝ) :
    ‖V.op t u - u‖ ≤ 2 * M * |t| := by
  obtain ⟨F, -, hd, hb, hF, -⟩ := V.expAt_strip 1 M one_pos u v v' h h' hv hv' hu
  have h0 : F 0 = u := by have := hF 0; rw [V.op_zero] at this; simpa using this
  by_cases ht : |t| < 1
  · have hsub : Metric.ball (0 : ℂ) 1 ⊆ {z | |z.re| < 1} := fun z hz => (Complex.abs_re_le_norm z).trans_lt (by simpa using hz)
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := F) (c := 0) (R₁ := 1) (R₂ := 2 * M) (z := t * Complex.I) (hd.mono hsub) (fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have h2 := hb z (le_of_lt (hsub hz))
      have h3 := hb 0 (by simp)
      linarith) (by simpa using ht)
    rw [hF, h0, dist_eq_norm] at h1
    simpa using h1
  · push Not at ht
    refine (norm_sub_le _ _).trans ?_
    rw [V.norm]
    nlinarith

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem norm_funOf_le {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {F : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hF : ∀ E, |F E| ≤ Λ) (A : X →L[ℂ] X) (x : X) : ‖funOf F A x‖ ≤ Λ * ‖x‖ := by
  have h1 : ‖funOf F A‖ ≤ Λ := by
    refine norm_cfc_le hΛ fun y _ => ?_
    unfold ofEnergy
    split_ifs
    · simpa using hΛ
    · exact hF _
  exact (funOf F A).le_of_opNorm_le h1 x

/-- `e^{-H} F(H) = φ(H)` for `F(E) = φ(E) e^E`. -/
theorem heat_funOf {ι : Type} [Fintype ι] {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hF : (fun E => φ E * Real.exp E) ∈ Gevrey Λ a b) (x : T.HH ι) :
    T.stepH ι (funOf (fun E => φ E * Real.exp E) (T.stepH ι) x) = funOf φ (T.stepH ι) x := by
  have hsa := stepH_isSelfAdjoint T ι
  have h1 : T.stepH ι * funOf (fun E => φ E * Real.exp E) (T.stepH ι) = funOf φ (T.stepH ι) := by
    have h2 : T.stepH ι = cfc (fun y : ℝ => y) (T.stepH ι) := (cfc_id' ℝ (T.stepH ι) hsa).symm
    have h3 : cfc (fun y : ℝ => y) (T.stepH ι) * cfc (ofEnergy fun E => φ E * Real.exp E) (T.stepH ι) = cfc (ofEnergy φ) (T.stepH ι) := by
      rw [← cfc_mul (fun y : ℝ => y) _ (T.stepH ι) continuous_id.continuousOn (Clus.continuous_ofEnergy ha hF).continuousOn]
      congr 1
      funext y
      unfold ofEnergy
      split_ifs with hy
      · rw [mul_zero]
      · push Not at hy
        simp only
        rw [Real.exp_neg, Real.exp_log hy]
        field_simp
    unfold funOf
    rw [← h3, ← h2]
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h1

/-- **A localized vector is `e^{-H} E_B f`**, up to its part outside of the region. -/
theorem past_loc (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ℕ) (d δ : ℝ) (A B : Set (ι × Plane)) (u : T.HH ι), d₀ ≤ d → Covered p A →
    nbhd d A ⊆ B → Bornology.IsBounded (Prod.snd '' B) → T.Occupied u → EnergiesIn (T.stepH ι) (Set.Iic Y) u → OnReg Em A δ u →
      ∃ (x : T.HH ι) (f : S.KK ω ι), Em.emb ι x = S.Kheat ω (fun _ => 1) (S.KE ω B f) ∧ ‖f‖ ≤ C * ‖u‖ ∧ ‖u - x‖ ≤ C * (δ + p * Real.exp (-(c * Real.sqrt d)) * ‖u‖) := by
  have hm := T.m_pos
  set Y₁ := max Y (T.m / 2) with hY₁
  obtain ⟨Λ, φ, hΛ, hφ, hF, h1⟩ := exists_exp_cutoff (T.m / 2) Y₁ (by positivity) (le_max_right _ _)
  set F : ℝ → ℝ := fun E => φ E * Real.exp E with hFd
  have ha : 0 < T.m / 2 / 2 := by positivity
  obtain ⟨C, c, d₀, hC, hc, hloc⟩ := K_fun_local (ω := ω) hIn.lattice hω (T.m / 2 / 2) (Y₁ + 1) ha (by linarith [le_max_right Y (T.m / 2)])
  have hΛ0 : 0 < Λ := by linarith
  have hFb : ∀ E, |F E| ≤ Λ := gevrey_abs_le hF
  refine ⟨Λ + C * Λ ^ 3, c / Real.sqrt Λ, max 1 d₀, by nlinarith [pow_pos hΛ0 3], by positivity, le_max_left _ _, fun ι _ _ p d δ A B u hd hA hAB hB ho hE hu => ?_⟩
  set f := funOf F (KH1 S ω ι) (S.KE ω A (Em.emb ι u)) with hf
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω 1 zero_lt_one B hB
  have hfn : ‖f‖ ≤ Λ * ‖u‖ := (norm_funOf_le hΛ0.le hFb _ _).trans (mul_le_mul_of_nonneg_left ((norm_KE_apply_le S _ _).trans (le_of_eq ((Em.emb ι).norm_map u))) hΛ0.le)
  refine ⟨Q f, f, hQ f, hfn.trans (mul_le_mul_of_nonneg_right (by linarith [mul_pos hC (pow_pos hΛ0 3)]) (norm_nonneg _)), ?_⟩
  have e1 : u = T.stepH ι (funOf F (T.stepH ι) u) := by
    rw [heat_funOf ha hF, funOf_id ha hφ (fun E h2 h3 => h1 E ⟨h2, h3.trans (le_max_left _ _)⟩) ho hE]
  have e2 : Em.emb ι u = S.Kheat ω (fun _ => 1) (funOf F (KH1 S ω ι) (Em.emb ι u)) := by
    conv_lhs => rw [e1]
    rw [← emb_funOf Em ha hF u]
    exact Em.emb_heat ι (fun _ => 1) _ fun _ => zero_le_one
  have hd1 : d₀ ≤ d := (le_max_right _ _).trans hd
  have hd0 : 0 ≤ d := by linarith [(le_max_left 1 d₀).trans hd]
  have h2 : ‖f - S.KE ω B f‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * ‖u‖ := by
    have h3 := hloc ι p d Λ F A hd1 hΛ hF hA (Em.emb ι u)
    rw [(Em.emb ι).norm_map] at h3
    have h4 : c * Real.sqrt (d / Λ) = c / Real.sqrt Λ * Real.sqrt d := by rw [Real.sqrt_div hd0]; ring
    rw [h4] at h3
    exact (norm_sub_KE_mono S hAB f).trans h3
  have h5 : ‖u - Q f‖ ≤ Λ * δ + C * p * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) * ‖u‖ := by
    rw [← (Em.emb ι).norm_map, map_sub, hQ, e2, ← map_sub]
    refine (norm_Kheat_apply_le S _ _).trans ?_
    have e3 : funOf F (KH1 S ω ι) (Em.emb ι u) - S.KE ω B f = funOf F (KH1 S ω ι) (Em.emb ι u - S.KE ω A (Em.emb ι u)) + (f - S.KE ω B f) := by rw [map_sub, ← hf]; abel
    rw [e3]
    exact (norm_add_le _ _).trans (add_le_add ((norm_funOf_le hΛ0.le hFb _ _).trans (mul_le_mul_of_nonneg_left hu hΛ0.le)) h2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hu
  refine h5.trans ?_
  set e := Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h6 : 0 ≤ (p : ℝ) * e * ‖u‖ := by positivity
  have h7 : 0 ≤ C * Λ ^ 3 := by positivity
  nlinarith [mul_nonneg h7 hδ, mul_nonneg hΛ0.le h6]

/-- **First differences of boosts.** `u` lives on the balls of radius `r` about the points `y`, up to a part of the norm `δ`. -/
theorem boost_first (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₁ : ℕ) : ∃ C c r₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ r₀ ∧ ∀ (ι : Type) [Fintype ι] (y : ι → Plane) (r δ h : ℝ) (j : Fin 2) (η : ι → ℝ) (u : T.HH ι),
    Fintype.card ι ≤ n₁ → r₀ ≤ r → 0 < h → (∀ i, |η i| ≤ h) → T.Occupied u → EnergiesIn (T.stepH ι) (Set.Iic Y) u → OnReg Em (balls y fun _ => r) δ u →
      ‖T.boostH j y η u - u‖ ≤ C * (h * r) * ‖u‖ + C * (δ + r ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₀, hC₁, hc₁, hd₀, hpast⟩ := past_loc Em hIn hω Y
  obtain ⟨c₀, C₀, hc₀, hC₀, hcen⟩ := lim_centre Em hIn hω (T.m / 2) (by linarith) (by linarith)
  refine ⟨4 / c₀ * C₁ + 2 * C₁ * (1 + 100 * n₁), c₁, d₀, by nlinarith [show 0 ≤ 4 / c₀ * C₁ by positivity, show (0 : ℝ) ≤ C₁ * n₁ by positivity], hc₁, hd₀, fun ι _ y r δ h j η u hcard hr hh hη ho hE hu => ?_⟩
  have hr1 : 1 ≤ r := hd₀.trans hr
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hu
  have hnorm : ∀ x : T.HH ι, ‖T.boostH j y η x‖ = ‖x‖ := fun x => by
    refine HT.norm_map_of_isometry (fun i => (T.U ((y i).1, (y i).2, 0)).comp ((T.boost j (η i)).comp (T.U (-(y i).1, -(y i).2, 0)))) (fun i z => ?_) x
    change ‖T.U _ (T.boost j (η i) (T.U _ z))‖ = _
    rw [T.U_norm, T.boost_norm, T.U_norm]
  set R := C₁ * (δ + 25 * (1 + r) ^ 2 * Fintype.card ι * Real.exp (-(c₁ * Real.sqrt r)) * ‖u‖) with hR
  have hR0 : 0 ≤ R := by positivity
  have key : ‖T.boostH j y η u - u‖ ≤ 4 / c₀ * C₁ * (h * r) * ‖u‖ + 2 * R := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : T.boostH j y η u = u := by
        have e : T.boostH j y η = T.boostH j y (fun i => (0 : ℝ) * (0 : ι → ℝ) i) := by unfold ScalingLimit.boostH; congr 1; funext i; exact hι.elim i
        obtain ⟨V, hV⟩ := exists_boostGroup (T := T) j y (0 : ι → ℝ)
        rw [e, ← hV 0, V.op_zero]
      rw [this, sub_self, norm_zero]; positivity
    by_cases hu0 : u = 0
    · rw [hu0, map_zero, sub_self, norm_zero]; positivity
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    obtain ⟨p, hp, hpn⟩ := covered_balls y r hr1
    have hbd : Bornology.IsBounded (Prod.snd '' (balls y fun _ => 2 * r)) := by
      have h1 : Prod.snd '' (balls y fun _ => 2 * r) ⊆ ⋃ i, Metric.closedBall (y i) (2 * r) := by
        rintro _ ⟨x, hx, rfl⟩
        exact Set.mem_iUnion.2 ⟨x.1, hx⟩
      exact (Bornology.isBounded_iUnion.2 fun i => Metric.isBounded_closedBall).subset h1
    have hnb : nbhd r (balls y fun _ => r) ⊆ balls y fun _ => 2 * r := by
      rintro x ⟨x', hx', hd⟩
      have h1 : dist x' (y x.1) ≤ r := hx'
      change dist x.2 (y x.1) ≤ 2 * r
      linarith [dist_triangle x.2 x' (y x.1)]
    obtain ⟨x, f, hx, hf, hux⟩ := hpast ι p r δ _ _ u hr hp hnb hbd ho hE hu
    have hux' : ‖u - x‖ ≤ R := hux.trans (by rw [hR]; gcongr)
    set M := C₁ * ‖u‖ with hM
    have hM0 : 0 < M := by positivity
    have hxn : ‖x‖ ≤ M := by
      rw [← (Em.emb ι).norm_map, hx]
      exact ((norm_Kheat_apply_le S _ _).trans (norm_KE_apply_le S _ _)).trans hf
    set α : ι → ℝ := fun i => η i * (c₀ / (2 * r * h)) with hα
    have hαb : ∀ i, |α i| ≤ c₀ * 1 / (2 * r) := fun i => by
      rw [hα]
      simp only
      rw [abs_mul, abs_of_pos (show 0 < c₀ / (2 * r * h) by positivity)]
      calc |η i| * (c₀ / (2 * r * h)) ≤ h * (c₀ / (2 * r * h)) := by gcongr; exact hη i
        _ = c₀ * 1 / (2 * r) := by field_simp
    obtain ⟨V, hV⟩ := exists_boostGroup (T := T) j y α
    obtain ⟨V', hV'⟩ := exists_boostGroup (T := T) j y fun i => -α i
    obtain ⟨v, h1, h2, -⟩ := hcen ι y (fun _ => 2 * r) α 1 j V f x one_pos (fun i => ⟨by linarith, by linarith, hαb i⟩) hV hx
    obtain ⟨v', h1', h2', -⟩ := hcen ι y (fun _ => 2 * r) (fun i => -α i) 1 j V' f x one_pos (fun i => ⟨by linarith, by linarith, by rw [abs_neg]; exact hαb i⟩) hV' hx
    have h3 : V.ExpAt (-1) x v' := expAt_neg (fun τ => by rw [hV', hV]; congr 1; funext i; ring) h1'
    have h4 := expAt_diff V hM0 h1 h3 (h2.trans hf) (h2'.trans hf) hxn (2 * r * h / c₀)
    have h5 : V.op (2 * r * h / c₀) = T.boostH j y η := by
      rw [hV]
      congr 1; funext i
      simp only [hα]
      field_simp
    rw [h5, abs_of_nonneg (by positivity)] at h4
    have e : T.boostH j y η u - u = T.boostH j y η (u - x) + (T.boostH j y η x - x) - (u - x) := by rw [map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h6 := norm_add_le (T.boostH j y η (u - x)) (T.boostH j y η x - x)
    rw [hnorm] at h6
    have h7 : 2 * M * (2 * r * h / c₀) = 4 / c₀ * C₁ * (h * r) * ‖u‖ := by rw [hM]; ring
    linarith
  refine key.trans ?_
  have hcr : (Fintype.card ι : ℝ) ≤ n₁ := by exact_mod_cast hcard
  set e := Real.exp (-(c₁ * Real.sqrt r)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h8 : R ≤ C₁ * (1 + 100 * n₁) * (δ + r ^ 2 * e * ‖u‖) := by
    have h9 : 25 * (1 + r) ^ 2 * Fintype.card ι ≤ (1 + 100 * n₁) * r ^ 2 := by
      have : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      calc 25 * (1 + r) ^ 2 * (Fintype.card ι : ℝ) ≤ 25 * (4 * r ^ 2) * n₁ := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg r]
    have h10 : δ ≤ (1 + 100 * n₁) * δ := le_mul_of_one_le_left hδ (by linarith [show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg _])
    calc R ≤ C₁ * ((1 + 100 * n₁) * δ + (1 + 100 * n₁) * r ^ 2 * e * ‖u‖) := by rw [hR]; gcongr
      _ = _ := by ring
  have h11 : 0 ≤ 2 * C₁ * (1 + 100 * n₁) * (h * r) * ‖u‖ := by positivity
  have h12 : 0 ≤ 4 / c₀ * C₁ * (δ + r ^ 2 * e * ‖u‖) := by positivity
  nlinarith

end

end IsingCompleteness.Merge
