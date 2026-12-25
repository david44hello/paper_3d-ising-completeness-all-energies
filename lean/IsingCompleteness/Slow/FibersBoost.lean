-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersSpec

/-!
# The derivative of the boosts on the vectors `e^{-H} g`, for `g` in a ball

The vector exists, its norm is at most a constant times the radius of the ball, and it stays localized near the ball. This is the first part of the proof of Lemma 6.1.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- A change of the unit of the parameter of a group. -/
lemma expAt_rescale {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {V W : UGroup Y} {x : ℝ} (hx : x ≠ 0) (h : ∀ τ, V.op τ = W.op (τ * x)) {u v : Y}
    (hv : V.ExpAt 1 u v) : W.ExpAt x u v := by
  obtain ⟨F, h1, h2, ⟨C, h3⟩, h4, h5⟩ := hv
  have hre : ∀ z : ℂ, (z / (x : ℂ)).re = z.re / x := fun z => Complex.div_ofReal_re z x
  have hc : Continuous fun z : ℂ => z / (x : ℂ) := by fun_prop
  have hI : ∀ z : ℂ, z.re ∈ Set.uIcc 0 x → (z / (x : ℂ)).re ∈ Set.uIcc (0 : ℝ) 1 := fun z hz => by
    rw [hre, Set.uIcc_of_le zero_le_one]
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [Set.uIcc_of_ge hx'.le] at hz
      exact ⟨div_nonneg_of_nonpos hz.2 hx'.le, by rw [div_le_one_of_neg hx']; exact hz.1⟩
    · rw [Set.uIcc_of_le hx'.le] at hz
      exact ⟨div_nonneg hz.1 hx'.le, by rw [div_le_one hx']; exact hz.2⟩
  refine ⟨fun z => F (z / (x : ℂ)), h1.comp hc.continuousOn hI, ?_, ⟨C, fun z hz => h3 _ (hI z hz)⟩, fun t => ?_, ?_⟩
  · refine h2.comp (Differentiable.differentiableOn (by fun_prop)) fun z hz => ?_
    change (z / (x : ℂ)).re ∈ Set.Ioo (min 0 1) (max 0 1)
    rw [hre, min_eq_left zero_le_one, max_eq_right zero_le_one]
    have hz : z.re ∈ Set.Ioo (min 0 x) (max 0 x) := hz
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [min_eq_right hx'.le, max_eq_left hx'.le] at hz
      exact ⟨div_pos_of_neg_of_neg hz.2 hx', by rw [div_lt_one_of_neg hx']; exact hz.1⟩
    · rw [min_eq_left hx'.le, max_eq_right hx'.le] at hz
      exact ⟨div_pos hz.1 hx', by rw [div_lt_one hx']; exact hz.2⟩
  · have e : (t : ℂ) * Complex.I / (x : ℂ) = ((t / x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    change F ((t : ℂ) * Complex.I / (x : ℂ)) = _
    rw [e, h4, h, div_mul_cancel₀ _ hx]
  · have e : ((x : ℝ) : ℂ) / (x : ℂ) = ((1 : ℝ) : ℂ) := by rw [div_self (by exact_mod_cast hx)]; simp
    change F ((x : ℂ) / (x : ℂ)) = v
    rw [e, h5]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- The boosts about the origin on one factor. -/
lemma un_boost (j : Fin 2) (η : ℝ) (w : T.HH Unit) : un T (T.boostH j (fun _ => 0) (fun _ => η) w) = T.boost j η (un T w) := by
  unfold ScalingLimit.boostH
  have h : (fun _ : Unit => (T.U ((0 : Plane).1, (0 : Plane).2, 0)).comp ((T.boost j η).comp (T.U (-(0 : Plane).1, -(0 : Plane).2, 0)))) = fun _ => T.boost j η := by
    funext _
    have h0 : ((0 : Plane).1, (0 : Plane).2, (0 : ℝ)) = (0 : Vec3) := rfl
    have h1 : (-(0 : Plane).1, -(0 : Plane).2, (0 : ℝ)) = (0 : Vec3) := by simp
    rw [h0, h1, T.U_zero]
    ext v; rfl
  exact (congrArg (fun A => un T (HT.map A w)) h).trans (un_map _ _)

variable (Em : T.Embedding ω)

set_option maxHeartbeats 1000000 in
/-- **The derivative of the boosts on `e^{-H} g`**, `g` in the ball of radius `n`. -/
lemma shell_boost (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (j : Fin 2) (g : S.KK ω Unit) (u : T.H),
    S.KE ω (dsk n) g = g → inj Em u = KH S ω g → ∃ v, HasDerivAt (fun η => T.boost j η u) v 0 ∧ ‖v‖ ≤ C * n * ‖g‖ ∧
      ∀ s : ℝ, 0 ≤ s → ‖inj Em v - S.KE ω (dsk (n + s)) (inj Em v)‖ ≤ C * n ^ 3 * Real.exp (-(c * s)) * ‖g‖ := by
  have hm := T.m_pos
  obtain ⟨c₀, C₀, hc₀, hC₀, hcen⟩ := lim_centre Em hIn hω (T.m / 2) (by linarith) (by linarith)
  obtain ⟨c₁, hc₁, hc₁1, htwo⟩ := two_constants_strip (X := S.KK ω Unit) 1 one_pos
  set ν := T.m / 2 with hν
  have hν0 : 0 < ν := by positivity
  refine ⟨2 / c₀ * ((1 + C₀) * 36 * Real.exp (ν * c₁)), ν * c₁ / 2, by positivity, by positivity, fun n hn j g u hg hu => ?_⟩
  set C := 2 / c₀ * ((1 + C₀) * 36 * Real.exp (ν * c₁)) with hC
  have hE : 1 ≤ Real.exp (ν * c₁) := Real.one_le_exp (by positivity)
  have hCge : 2 / c₀ ≤ C := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_cases hg0 : g = 0
  · -- the vector zero
    have hu0 : u = 0 := by rw [hg0, map_zero] at hu; exact (inj Em).injective (by rw [hu, map_zero])
    refine ⟨0, ?_, by rw [hg0]; simp, fun s _ => by rw [hg0]; simp⟩
    have : (fun η => T.boost j η u) = fun _ => (0 : T.H) := by funext η; rw [hu0, map_zero]
    rw [this]; exact hasDerivAt_const _ _
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  set a := c₀ / n with ha
  have ha0 : 0 < a := by positivity
  let u' : T.HH Unit := (un T).symm u
  have hu' : Em.emb Unit u' = KH S ω g := hu
  have huu : un T u' = u := (un T).apply_symm_apply u
  -- the groups with the speeds `x a`
  choose V hV using fun x : ℝ => exists_boostGroup (T := T) (ι := Unit) j (fun _ => 0) fun _ => x * a
  set W := V 1 with hW
  have hWop : ∀ τ, W.op τ = T.boostH j (fun _ => 0) fun _ => τ * a := fun τ => by rw [hW, hV 1 τ]; simp
  have hVW : ∀ x τ, (V x).op τ = W.op (τ * x) := fun x τ => by rw [hV x τ, hWop]; congr 1; funext _; ring
  -- imaginary rapidities
  have hexp : ∀ x : ℝ, |x| ≤ 1 → ∃ v, W.ExpAt x u' v ∧ ‖v‖ ≤ ‖g‖ ∧ ∀ s : ℝ, 2 ≤ s →
      ‖Em.emb Unit v - S.KE ω (dsk (n + s)) (Em.emb Unit v)‖ ≤ C₀ * cnt n * Real.exp (-(ν * s / 2)) * ‖g‖ := by
    intro x hx
    obtain ⟨v, h1, h2, h3⟩ := hcen Unit (fun _ => 0) (fun _ => (n : ℝ)) (fun _ => x * a) 1 j (V x) g u' one_pos
      (fun _ => ⟨hn1, hn1, by
        rw [abs_mul, abs_of_pos ha0, mul_one, ha]
        exact mul_le_of_le_one_left ha0.le hx⟩) (hV x) (by
        change _ = S.Kheat ω (fun _ => 1) (S.KE ω (dsk n) g)
        rw [hg]; exact hu')
    have h4 : ∀ s : ℝ, 2 ≤ s → ‖Em.emb Unit v - S.KE ω (dsk (n + s)) (Em.emb Unit v)‖ ≤ C₀ * cnt n * Real.exp (-(ν * s / 2)) * ‖g‖ := fun s hs =>
      (KE_compl_mono (nbhd_dsk s n) _).trans (h3 (cnt n) (dsk n) s (covered_dsk n) (subset_refl _) le_rfl hs hg)
    by_cases hx0 : x = 0
    · subst hx0
      have h5 : (V 0).ExpAt 1 u' u' := ⟨fun _ => u', continuousOn_const, differentiableOn_const _, ⟨‖u'‖, fun _ _ => le_rfl⟩, fun t => by rw [hVW, mul_zero, W.zero]; rfl, rfl⟩
      have h6 := (V 0).expAt_unique 1 u' v u' h1 h5
      refine ⟨v, ?_, h2, h4⟩
      rw [h6]
      refine ⟨fun z => W.op z.im u', ((W.cont u').comp Complex.continuous_im).continuousOn, ?_, ⟨‖u'‖, fun z _ => (W.norm _ _).le⟩, fun t => ?_, ?_⟩
      · have : {z : ℂ | z.re ∈ Set.Ioo (min (0 : ℝ) 0) (max 0 0)} = ∅ := by ext z; simp
        rw [this]; exact differentiableOn_empty
      · simp
      · simp [W.zero]
    · exact ⟨v, expAt_rescale hx0 (hVW x) h1, h2, h4⟩
  obtain ⟨v₁, e1, b1, -⟩ := hexp 1 (by simp)
  obtain ⟨v₂, e2, b2, -⟩ := hexp (-1) (by simp)
  have hu'n : ‖u'‖ ≤ ‖g‖ := by
    obtain ⟨v₀, e0, b0, -⟩ := hexp 0 (by simp)
    obtain ⟨F, -, -, -, f1, f2⟩ := e0
    have h1 := f1 0
    rw [W.zero] at h1
    have h2 : F 0 = u' := by simpa using h1
    have h3 : F 0 = v₀ := by simpa using f2
    rw [← h2, h3]; exact b0
  obtain ⟨F, hFc, hFd, hFb, hFt, -, -, hFx⟩ := W.expAt_strip 1 ‖g‖ one_pos u' v₁ v₂ e1 e2 b1 b2 hu'n
  have hopen : IsOpen {z : ℂ | |z.re| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h0mem : (0 : ℂ) ∈ {z : ℂ | |z.re| < 1} := by simp
  have hD : HasDerivAt F (deriv F 0) 0 := ((hFd 0 h0mem).differentiableAt (hopen.mem_nhds h0mem)).hasDerivAt
  set D := deriv F 0 with hDdef
  -- the disc of radius `1 / 2`
  have hdisc : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) (1 / 2) → |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 * 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨(Complex.abs_re_le_norm z).trans hz, (Complex.abs_im_le_norm z).trans (by linarith)⟩
  have hFdc : DiffContOnCl ℂ F (Metric.ball 0 (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl (hFd.mono ?_)
    rw [closure_ball _ (by norm_num)]
    intro z hz
    have := (hdisc z hz).1
    change |z.re| < 1
    linarith
  -- the derivative of the boosts
  have hder : HasDerivAt (fun η : ℝ => T.boost j η u) (un T ((a⁻¹ : ℝ) • (Complex.I • D))) 0 := by
    have h1 : HasDerivAt (fun η : ℝ => (((a⁻¹ * η : ℝ) : ℂ) * Complex.I)) (((a⁻¹ : ℝ) : ℂ) * Complex.I) 0 := by
      have h2 : HasDerivAt (fun η : ℝ => a⁻¹ * η) a⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a⁻¹
      exact h2.ofReal_comp.mul_const _
    have h2 : HasDerivAt F D (((a⁻¹ * (0 : ℝ) : ℝ) : ℂ) * Complex.I) := by simpa using hD
    have h3 := h2.scomp (0 : ℝ) h1
    have h4 := ((un T).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have e1 : (fun η : ℝ => T.boost j η u) = fun η : ℝ => un T (F (((a⁻¹ * η : ℝ) : ℂ) * Complex.I)) := by
      funext η
      rw [hFt, hWop, un_boost, huu]
      congr 1; field_simp
    have e2 : (((a⁻¹ : ℝ) : ℂ) * Complex.I) • D = (a⁻¹ : ℝ) • (Complex.I • D) := by rw [mul_smul, Complex.coe_smul]
    rw [e1, ← e2]
    exact h4
  have hDn : ‖D‖ ≤ ‖g‖ / (1 / 2) := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hFdc fun z hz =>
    hFb z ((hdisc z (Metric.sphere_subset_closedBall hz)).1.trans (by norm_num))
  have hainv : a⁻¹ = n / c₀ := by rw [ha, inv_div]
  have hvn : ‖un T ((a⁻¹ : ℝ) • (Complex.I • D))‖ ≤ 2 / c₀ * n * ‖g‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le), hainv]
    calc (n : ℝ) / c₀ * ‖D‖ ≤ n / c₀ * (‖g‖ / (1 / 2)) := mul_le_mul_of_nonneg_left hDn (by positivity)
      _ = _ := by ring
  refine ⟨_, hder, hvn.trans (by gcongr), fun s hs => ?_⟩
  rw [inj_un]
  by_cases hs2 : s < 2
  · -- small distances
    have h1 : 1 ≤ Real.exp (ν * c₁) * Real.exp (-(ν * c₁ / 2 * s)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [mul_pos hν0 hc₁])
    have h2 : ‖Em.emb Unit ((a⁻¹ : ℝ) • (Complex.I • D))‖ ≤ 2 / c₀ * n * ‖g‖ := by
      rw [LinearIsometry.norm_map, ← (un T).norm_map]; exact hvn
    have h3 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ hn1 (by norm_num)
    calc _ ≤ 2 / c₀ * n * ‖g‖ := (KE_compl_norm _ _).trans h2
      _ ≤ 2 / c₀ * n ^ 3 * ‖g‖ * (Real.exp (ν * c₁) * Real.exp (-(ν * c₁ / 2 * s))) := by
        refine le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) h1)
      _ ≤ 2 / c₀ * n ^ 3 * ‖g‖ * (((1 + C₀) * 36 * Real.exp (ν * c₁)) * Real.exp (-(ν * c₁ / 2 * s))) := by
        gcongr
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
      _ = _ := by rw [hC]; ring
  · have hs2 : 2 ≤ s := not_lt.1 hs2
    -- the part outside of the ball
    let L : T.HH Unit →L[ℂ] S.KK ω Unit := (ContinuousLinearMap.id ℂ _ - S.KE ω (dsk (n + s))).comp (Em.emb Unit).toContinuousLinearMap
    have hL : ∀ v, L v = Em.emb Unit v - S.KE ω (dsk (n + s)) (Em.emb Unit v) := fun v => rfl
    have hLn : ∀ v, ‖L v‖ ≤ ‖v‖ := fun v => (KE_compl_norm _ _).trans (LinearIsometry.norm_map _ _).le
    set ε := min 1 (C₀ * cnt n * Real.exp (-(ν * s / 2))) with hε
    have hcnt := one_le_cnt n
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hLF : DifferentiableOn ℂ (fun z => ((‖g‖⁻¹ : ℝ) : ℂ) • L (F z)) {z | |z.re| < 1} :=
      (L.differentiable.comp_differentiableOn hFd).const_smul ((‖g‖⁻¹ : ℝ) : ℂ)
    have hnorm : ∀ z, ‖((‖g‖⁻¹ : ℝ) : ℂ) • L (F z)‖ = ‖g‖⁻¹ * ‖L (F z)‖ := fun z => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := htwo (fun z => ((‖g‖⁻¹ : ℝ) : ℂ) • L (F z)) ε 1 hε0 (min_le_left _ _) one_pos hLF (fun z hz => by
      rw [hnorm, inv_mul_le_iff₀ hgn, mul_one]; exact (hLn _).trans (hFb z hz.le)) (fun x hx => by
      obtain ⟨v, h2, h3, h4⟩ := hexp x hx.le
      have h5 : F x = v := W.expAt_unique x u' _ _ (hFx x hx.le) h2
      rw [hnorm, inv_mul_le_iff₀ hgn, h5]
      have h6 : ‖L v‖ ≤ ‖g‖ * 1 := by rw [mul_one]; exact (hLn v).trans h3
      have h7 : ‖L v‖ ≤ ‖g‖ * (C₀ * cnt n * Real.exp (-(ν * s / 2))) := by rw [mul_comm]; exact h4 s hs2
      rw [hε, mul_min_of_nonneg _ _ hgn.le]; exact le_min h6 h7)
    have h2 : ‖L D‖ ≤ ε ^ c₁ * ‖g‖ / (1 / 2) := by
      have h3 : HasDerivAt (fun z => L (F z)) (L D) 0 := L.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hD
      rw [← h3.deriv]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) (L.differentiable.comp_diffContOnCl hFdc) fun z hz => ?_
      obtain ⟨h4, h5⟩ := hdisc z (Metric.sphere_subset_closedBall hz)
      have h6 := h1 z h4 h5
      rw [hnorm, inv_mul_le_iff₀ hgn] at h6
      rw [mul_comm]; exact h6
    have h3 : ε ^ c₁ ≤ (1 + C₀) * 36 * n ^ 2 * Real.exp (-(ν * c₁ / 2 * s)) := by
      have h4 : ε ≤ ((1 + C₀) * cnt n) * Real.exp (-(ν * s / 2)) := (min_le_right _ _).trans (by gcongr; linarith)
      have h5 : 1 ≤ (1 + C₀) * cnt n := one_le_mul_of_one_le_of_one_le (by linarith) hcnt
      calc ε ^ c₁ ≤ (((1 + C₀) * cnt n) * Real.exp (-(ν * s / 2))) ^ c₁ := Real.rpow_le_rpow hε0.le h4 hc₁.le
        _ = ((1 + C₀) * cnt n) ^ c₁ * Real.exp (-(ν * c₁ / 2 * s)) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
        _ ≤ ((1 + C₀) * cnt n) * Real.exp (-(ν * c₁ / 2 * s)) := by
          gcongr
          calc ((1 + C₀) * cnt n) ^ c₁ ≤ ((1 + C₀) * cnt n) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 hc₁1
            _ = _ := Real.rpow_one _
        _ ≤ ((1 + C₀) * (36 * n ^ 2)) * Real.exp (-(ν * c₁ / 2 * s)) := by
          gcongr
          exact (cnt_le hn0.le).trans (by nlinarith)
        _ = _ := by ring
    have h4 : Em.emb Unit ((a⁻¹ : ℝ) • (Complex.I • D)) - S.KE ω (dsk (n + s)) (Em.emb Unit ((a⁻¹ : ℝ) • (Complex.I • D))) = ((a⁻¹ : ℝ) : ℂ) • (Complex.I • L D) := by
      rw [← hL, ← Complex.coe_smul, map_smul, map_smul]
    rw [h4, norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha0.le), hainv]
    calc (n : ℝ) / c₀ * ‖L D‖ ≤ n / c₀ * (((1 + C₀) * 36 * n ^ 2 * Real.exp (-(ν * c₁ / 2 * s))) * ‖g‖ / (1 / 2)) := by gcongr; exact h2.trans (by gcongr)
      _ = 2 / c₀ * ((1 + C₀) * 36 * 1) * n ^ 3 * Real.exp (-(ν * c₁ / 2 * s)) * ‖g‖ := by ring
      _ ≤ _ := by rw [hC]; gcongr

end

end IsingCompleteness.Fib
