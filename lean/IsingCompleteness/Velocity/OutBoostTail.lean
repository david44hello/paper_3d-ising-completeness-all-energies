-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutEnergy
public import IsingCompleteness.Slow.FibersSpec

/-!
# Boosted vectors stay localized (Lemma 5.11)

1. `boost_tail`: for `u = e^{-s₁ H} E_B f` and all rapidities `|η| ≤ b` the part of `e^{i η K} u` outside of the ball of radius `r + s` is at most `C e^{-c s}`. The function `ζ ↦ e^{ζ K} u` is analytic on a strip and
  small on a real segment, and the two constants theorem for the strip gives the bound at `i η`, for every `b`.
2. `prop_tail`: the part outside of a large ball after a time `τ`, for vectors of bounded energy.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The norm of the part of a vector outside of the ball of radius `r`. -/
noncomputable def tl (r : ℝ) (x : T.H) : ℝ := ‖Fib.inj Em x - S.KE ω (disc r) (Fib.inj Em x)‖

lemma inj_eq (x : T.H) : Fib.inj Em x = Em.emb Unit (up T x) := rfl

lemma tl_nonneg (r : ℝ) (x : T.H) : 0 ≤ tl Em r x := norm_nonneg _

lemma tl_le (r : ℝ) (x : T.H) : tl Em r x ≤ ‖x‖ := by
  rw [← (Fib.inj Em).norm_map x]
  exact LimB.norm_sub_KE_le S _ _

lemma tl_smul (r : ℝ) (a : ℂ) (x : T.H) : tl Em r (a • x) = ‖a‖ * tl Em r x := by
  unfold tl
  rw [map_smul, map_smul, ← smul_sub, norm_smul]

lemma boostH_zero (j : Fin 2) (a : ℝ) (x : T.H) : T.boostH j (fun _ : Unit => (0 : Plane)) (fun _ => a) (up T x) = up T (T.boost j a x) := by
  have h0 : ((0, 0, 0) : Vec3) = 0 := rfl
  unfold ScalingLimit.boostH
  rw [map_up]
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, h0, T.U_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- **Boosts of a localized vector are localized**, for all rapidities up to `b`. -/
theorem boost_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {r b s₁ : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ (f : S.KK ω Unit) (u : T.H), Fib.inj Em u = S.Kheat ω (fun _ => s₁) (S.KE ω (disc r) f) → ∀ (j : Fin 2) (η : ℝ), |η| ≤ b → ∀ s : ℝ, 0 ≤ s →
      tl Em (r + s) (T.boost j η u) ≤ C * Real.exp (-(c * s)) * ‖f‖ := by
  have hm := T.m_pos
  set ν := T.m / 2 with hν
  have hν0 : 0 < ν := by positivity
  have hνm : ν < T.m := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, hcen⟩ := lim_centre Em hIn hω ν hν0 hνm
  obtain ⟨C₂, d₀, hC₂, hd₀, hql⟩ := LimB.K_ql T hIn hω ν hν0 hνm
  set a := min c₁ (1 / 32) * s₁ / r with ha
  have hmin : 0 < min c₁ (1 / 32) := lt_min hc₁ (by norm_num)
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ c₁ * s₁ / r := by rw [ha]; gcongr; exact min_le_left _ _
  have ha2 : a ≤ s₁ / (32 * r) := by
    have h1 : a ≤ 1 / 32 * s₁ / r := by rw [ha]; gcongr; exact min_le_right _ _
    refine h1.trans (le_of_eq ?_)
    field_simp
  obtain ⟨c₂, hc₂, -, hstrip⟩ := LimB.strip_uniform (b / a) (by positivity)
  obtain ⟨p, hp⟩ := disc_covered r
  set C₃ := C₁ * p + C₂ * p + 1 with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set s₀ := max 2 d₀ with hs₀
  set c := ν / 2 * c₂ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C₃ ^ c₂ + Real.exp (c * s₀), c, by positivity, hc0, fun f u hu j η hη s hs => ?_⟩
  have hfu : ‖u‖ ≤ ‖f‖ := by
    rw [← (Fib.inj Em).norm_map, hu]
    exact (LimB.norm_Kheat_apply_le S _ _).trans (LimB.norm_KE_apply_le S _ _)
  by_cases hss : s < s₀
  · refine (tl_le Em _ _).trans ?_
    rw [T.boost_norm]
    refine hfu.trans (le_mul_of_one_le_left (norm_nonneg f) ?_)
    have h1 : 1 ≤ Real.exp (c * s₀) * Real.exp (-(c * s)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h2 : 0 ≤ C₃ ^ c₂ * Real.exp (-(c * s)) := by positivity
    linarith [add_mul (C₃ ^ c₂) (Real.exp (c * s₀)) (Real.exp (-(c * s)))]
  push Not at hss
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hss
  have hsd : d₀ ≤ s := (le_max_right _ _).trans hss
  by_cases hf : ‖f‖ = 0
  · have hu0 : u = 0 := norm_le_zero_iff.1 (hfu.trans hf.le)
    rw [hu0, map_zero, hf, mul_zero]
    exact (tl_le Em _ _).trans (by rw [norm_zero])
  have hf0 : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
  -- the vector as a function of the ball
  set f' := S.KE ω (disc r) f with hf'
  have hff : S.KE ω (disc r) f' = f' := LimB.KE_apply' S subset_rfl f
  have hf'n : ‖f'‖ ≤ ‖f‖ := LimB.norm_KE_apply_le S _ _
  set u₀ := up T u with hu₀
  have hu' : Em.emb Unit u₀ = S.Kheat ω (fun _ => s₁) (S.KE ω (disc r) f') := by rw [hff]; exact hu
  obtain ⟨V, hV⟩ := exists_boostGroup (T := T) j (fun _ : Unit => (0 : Plane)) (fun _ => a)
  obtain ⟨F, -, hF2, hF3, hF4, hF5⟩ := LimB.strip_fun Em hIn hω (fun _ : Unit => (0 : Plane)) r (fun _ => a) s₁ j V f' u₀ hs₁ hr (hs₁1.trans hr) (fun _ => by rw [abs_of_pos ha0]; exact ha2) hV (disc r)
    subset_rfl hu'
  set e := Real.exp (-(ν * s / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  let L : T.HH Unit →L[ℂ] S.KK ω Unit := (ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (disc (r + s))).comp (Em.emb Unit).toContinuousLinearMap
  have hL : ∀ v, L v = Em.emb Unit v - S.KE ω (disc (r + s)) (Em.emb Unit v) := fun v => rfl
  have hLn : ∀ v, ‖L v‖ ≤ ‖v‖ := fun v => by
    rw [hL, ← (Em.emb Unit).norm_map v]; exact LimB.norm_sub_KE_le S _ _
  -- the bound on the real segment
  have hreal : ∀ x : ℝ, |x| < 1 → ‖L (F x)‖ ≤ C₃ * e * ‖f‖ := by
    intro x hx
    rw [hL]
    refine (LimB.norm_sub_KE_mono S (nbhd_disc r s) _).trans ?_
    by_cases hx0 : x = 0
    · have h1 : F x = u₀ := V.expAt_unique x u₀ _ _ (hF5 x hx.le) (by rw [hx0]; exact LimB.expAt_zero u₀)
      rw [h1, hu']
      refine (hql Unit p s (disc r) hsd hp (fun _ => s₁) f').trans ?_
      have h2 : Real.exp (-(ν * s)) ≤ e := Real.exp_le_exp.2 (by nlinarith)
      have h3 : C₂ * p ≤ C₃ := by rw [hC₃]; linarith [show 0 ≤ C₁ * p by positivity]
      gcongr
    · obtain ⟨V', hV'⟩ := exists_boostGroup (T := T) j (fun _ : Unit => (0 : Plane)) (fun _ => x * a)
      have hxa : |x * a| ≤ c₁ * s₁ / r := by
        rw [abs_mul, abs_of_pos ha0]
        exact (mul_le_of_le_one_left ha0.le hx.le).trans ha1
      obtain ⟨v, hv1, -, hv3⟩ := hcen Unit (fun _ => (0 : Plane)) (fun _ => r) (fun _ => x * a) s₁ j V' f' u₀ hs₁ (fun _ => ⟨hr, hs₁1.trans hr, hxa⟩) hV' hu'
      have h1 : V.ExpAt x u₀ v := LimB.expAt_scale hx0 (fun τ => by rw [hV', hV]; congr 1; funext i; ring) hv1
      have h2 : F x = v := V.expAt_unique x u₀ _ _ (hF5 x hx.le) h1
      rw [h2]
      refine (hv3 p (disc r) s hp subset_rfl hs₁1 hs2 hff).trans ?_
      have h3 : C₁ * p ≤ C₃ := by rw [hC₃]; linarith [show 0 ≤ C₂ * p by positivity]
      gcongr
  -- the two constants theorem
  let G : ℂ → S.KK ω Unit := fun w => ((‖f‖⁻¹ : ℝ) : ℂ) • L (F w)
  have hG : ∀ w, ‖G w‖ = ‖f‖⁻¹ * ‖L (F w)‖ := fun w => by
    change ‖((‖f‖⁻¹ : ℝ) : ℂ) • L (F w)‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set ε := min 1 (C₃ * e) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hGd : DifferentiableOn ℂ G {w | |w.re| < 1} := (L.differentiable.comp_differentiableOn hF2).const_smul (((‖f‖⁻¹ : ℝ) : ℂ))
  have hG1 : ∀ w : ℂ, |w.re| < 1 → ‖G w‖ ≤ 1 := fun w hw => by
    rw [hG, inv_mul_le_iff₀ hf0, mul_one]
    exact (hLn _).trans ((hF3 w hw.le).trans hf'n)
  have hGr : ∀ x : ℝ, |x| < 1 → ‖G x‖ ≤ ε := fun x hx => by
    refine le_min (hG1 x (by rwa [Complex.ofReal_re])) ?_
    rw [hG, inv_mul_le_iff₀ hf0, mul_comm ‖f‖]
    exact hreal x hx
  have h1 := hstrip (S.KK ω Unit) G ε 1 hε0 (min_le_left _ _) one_pos hGd hG1 hGr (((η / a : ℝ) : ℂ) * Complex.I) (by
      rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero]; norm_num) (by
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_one, abs_div, abs_of_pos ha0]
      gcongr)
  have h2 : V.op (η / a) u₀ = up T (T.boost j η u) := by
    rw [hV, ← boostH_zero]
    have h3 : (fun _ : Unit => η / a * a) = fun _ => η := by funext _; field_simp
    rw [h3]
  rw [hG, hF4, h2, inv_mul_le_iff₀ hf0] at h1
  have h3 : tl Em (r + s) (T.boost j η u) = ‖L (up T (T.boost j η u))‖ := rfl
  rw [h3]
  refine h1.trans ?_
  have h4 : ε ^ c₂ ≤ C₃ ^ c₂ * Real.exp (-(c * s)) := by
    refine (Real.rpow_le_rpow hε0.le (min_le_right _ _) hc₂.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC₃0.le he0.le, he, ← Real.exp_mul]
    congr 2
    rw [hc]; ring
  have h5 : 0 ≤ Real.exp (c * s₀) * Real.exp (-(c * s)) := by positivity
  calc ‖f‖ * ε ^ c₂ ≤ ‖f‖ * (C₃ ^ c₂ * Real.exp (-(c * s))) := by gcongr
    _ ≤ ‖f‖ * ((C₃ ^ c₂ + Real.exp (c * s₀)) * Real.exp (-(c * s))) := by
        refine mul_le_mul_of_nonneg_left ?_ hf0.le
        rw [add_mul]; linarith
    _ = _ := by ring

/-! ### Translations and the energy -/

lemma heat_U (a : Vec3) (x : T.H) : T.heat 1 (T.U a x) = T.U a (T.heat 1 x) := by
  have h := HR.clm_eq_of_form T (A := T.U (-a) ∘L T.heat 1 ∘L T.U a) (B := T.heat 1) (fun φ => by
    change ⟪φ, T.U (-a) (T.heat 1 (T.U a φ))⟫_ℂ = _
    rw [← HR.U_adjoint, T.spec_heat _ 1 zero_le_one, T.spec_heat _ 1 zero_le_one, HR.spec_U_eq]) x
  rw [← h]
  exact (HR.U_cancel_neg T a _).symm

/-- Functions of the energy commute with the translations. -/
lemma funOf_U (F : ℝ → ℝ) (a : Vec3) (x : T.H) : funOf F (T.heat 1) (T.U a x) = T.U a (funOf F (T.heat 1) x) := by
  have h1 : Commute (T.heat 1) (T.U a) := ContinuousLinearMap.ext fun v => heat_U a v
  exact congrArg (fun L : T.H →L[ℂ] T.H => L x) (h1.cfc_real (ofEnergy F))

/-- On vectors of bounded energy `e^{-H}` is inverted by a cutoff. -/
lemma funOf_heat {y : ℝ} {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) (h : ∀ x ∈ Set.Icc T.m y, F x = Real.exp x) {v : T.H} (hv : Fib.Cut T y v) :
    funOf F (T.heat 1) (T.heat 1 v) = v := by
  have h1 : Commute (T.heat 1) (T.heat 1) := Commute.refl _
  have h2 : funOf F (T.heat 1) (T.heat 1 v) = T.heat 1 (funOf F (T.heat 1) v) := congrArg (fun L : T.H →L[ℂ] T.H => L v) (h1.cfc_real (ofEnergy F))
  rw [h2]
  exact Fib.heat_inv hF h hv

lemma tl_move (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a : Plane) {ρ d : ℝ} (hd : ‖a‖ + 1 ≤ d) (x : T.H) : tl Em (ρ + d) (T.U (a.1, a.2, 0) x) ≤ tl Em ρ x := by
  have h1 : Fib.inj Em (T.U (a.1, a.2, 0) x) = S.Kmove ω (fun _ => a) (Fib.inj Em x) := by
    rw [inj_eq, inj_eq, ← Em.emb_move]
    exact congrArg _ (map_up _ _).symm
  have h2 : discAt a (ρ + 1) ⊆ disc (ρ + d) := fun z hz => by
    have hz' : dist z.2 a ≤ ρ + 1 := hz
    change dist z.2 0 ≤ ρ + d
    have h3 := dist_triangle z.2 a 0
    rw [dist_zero_right a] at h3
    linarith
  unfold tl
  rw [h1]
  exact (LimB.norm_sub_KE_mono S h2 _).trans (move_tail hIn hω a ρ _)

/-- The vector `e^{-H} E_B f` of the limit theory. -/
lemma exists_ball_vec (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (s r : ℝ) (hs : 0 < s) (f : S.KK ω Unit) : ∃ w : T.H, Fib.inj Em w = S.Kheat ω (fun _ => s) (S.KE ω (disc r) f) := by
  have hbdd : Bornology.IsBounded (Prod.snd '' disc r) := (Metric.isBounded_closedBall (x := (0 : Plane)) (r := r)).subset (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω s hs (disc r) hbdd
  exact ⟨(up T).symm (Q f), by rw [inj_eq, LinearIsometryEquiv.apply_symm_apply, hQ]⟩

/-- **The part outside of a ball after the time `τ`**, for the part of bounded energy of any vector. -/
theorem prop_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    ∃ C c D : ℝ, 0 < C ∧ 0 < c ∧ 0 < D ∧ ∀ (z : T.H) (ς r s τ : ℝ), 1 ≤ ς → ς + D * Real.log ((1 + ς) * 2) + D ≤ r → D ≤ s →
      tl Em (r + s) (funOf F (T.heat 1) (T.heat 1 (T.U (0, 0, τ) z))) ≤
        C * tl Em ς z + C * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖z‖ + C * Real.exp (-(c * (r - ς) / (1 + |τ|))) * ‖z‖ := by
  obtain ⟨D₀, c₀, hD₀, hc₀, hloc⟩ := lim_loc Em hIn hω
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hfun⟩ := Fib.funOf_local (ω := ω) hIn.lattice hω ha hab hΛ hF
  set B := ‖funOf F (Fib.KH S ω)‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  set c := min c₀ c₁ with hc
  have hc0 : 0 < c := lt_min hc₀ hc₁
  set D := max D₀ (max d₁ 0) with hD
  have hD0 : 0 < D := hD₀.trans_le (le_max_left _ _)
  refine ⟨9 * C₁ + B + 1, c, D, by positivity, hc0, hD0, fun z ς r s τ hς hr hs => ?_⟩
  have hlog : 0 ≤ Real.log ((1 + ς) * 2) := Real.log_nonneg (by linarith)
  have hςr : ς ≤ r := by nlinarith [mul_nonneg hD0.le hlog]
  have hr0 : 0 ≤ r := by linarith
  have hr' : ς + D₀ * Real.log ((1 + ς) * (Fintype.card Unit + 1)) + D₀ ≤ r := by
    have h1 : ((Fintype.card Unit : ℕ) : ℝ) + 1 = 2 := by rw [Fintype.card_unit]; norm_num
    rw [h1]
    have h2 : D₀ ≤ D := le_max_left _ _
    nlinarith
  set g := Fib.inj Em z with hg
  have hgn : ‖g‖ = ‖z‖ := (Fib.inj Em).norm_map z
  obtain ⟨w, hw⟩ := exists_ball_vec Em hIn hω 1 ς one_pos g
  set v := T.U (0, 0, τ) w with hv
  have hwn : ‖w‖ ≤ ‖z‖ := by
    rw [← (Fib.inj Em).norm_map, hw, ← hgn]
    exact (LimB.norm_Kheat_apply_le S _ _).trans (LimB.norm_KE_apply_le S _ _)
  have hvn : ‖v‖ ≤ ‖z‖ := by rw [hv, T.U_norm]; exact hwn
  -- the localized part at the time `τ`
  have h1 : tl Em r v ≤ Real.exp (-(c * (r - ς) / (1 + |τ|))) * ‖z‖ := by
    have h2 := hloc Unit (fun _ => (0 : Plane)) 1 ς r (-τ) g (up T w) one_pos hς hr' hw
    rw [evol_up, neg_neg, abs_neg, mul_one, hgn] at h2
    refine LE.le.trans h2 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _))
    have h3 : 0 ≤ r - ς := by linarith
    gcongr
    exact min_le_left _ _
  -- the rest
  set e := T.heat 1 z - w with he
  have hen : ‖e‖ ≤ tl Em ς z := by
    rw [← (Fib.inj Em).norm_map, he, map_sub, Fib.inj_heat, hw]
    change ‖S.Kheat ω (fun _ => 1) g - S.Kheat ω (fun _ => 1) (S.KE ω (disc ς) g)‖ ≤ _
    rw [← map_sub]
    exact LimB.norm_Kheat_apply_le S _ _
  have h2 : T.heat 1 (T.U (0, 0, τ) z) = v + T.U (0, 0, τ) e := by
    rw [heat_U, hv, ← map_add, he, add_sub_cancel]
  have h3 : ∀ x : T.H, ‖funOf F (Fib.KH S ω) (Fib.inj Em x)‖ ≤ B * ‖x‖ := fun x => by
    rw [← (Fib.inj Em).norm_map x]; exact ContinuousLinearMap.le_opNorm _ _
  set P := S.KE ω (disc (r + s)) with hP
  have hdec : Fib.inj Em (funOf F (T.heat 1) (T.heat 1 (T.U (0, 0, τ) z))) =
      funOf F (Fib.KH S ω) (S.KE ω (disc r) (Fib.inj Em v)) + (funOf F (Fib.KH S ω) (Fib.inj Em v - S.KE ω (disc r) (Fib.inj Em v)) + funOf F (Fib.KH S ω) (Fib.inj Em (T.U (0, 0, τ) e))) := by
    have e1 : Fib.inj Em (v + T.U (0, 0, τ) e) = S.KE ω (disc r) (Fib.inj Em v) + ((Fib.inj Em v - S.KE ω (disc r) (Fib.inj Em v)) + Fib.inj Em (T.U (0, 0, τ) e)) := by
      rw [map_add]; abel
    rw [Fib.inj_funOf Em ha hF, h2, e1, map_add, map_add]
  have h4 : tl Em (r + s) (funOf F (T.heat 1) (T.heat 1 (T.U (0, 0, τ) z))) ≤ C₁ * Fib.cnt r * Real.exp (-(c₁ * Real.sqrt s)) * ‖Fib.inj Em v‖ + (B * tl Em r v + B * ‖e‖) := by
    unfold tl
    rw [hdec, map_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add (hfun r s ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) _) ?_)
    refine (LimB.norm_sub_KE_le S _ _).trans ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_))
    refine (h3 _).trans (le_of_eq ?_)
    rw [T.U_norm]
  have h5 : C₁ * Fib.cnt r * Real.exp (-(c₁ * Real.sqrt s)) * ‖Fib.inj Em v‖ ≤ 9 * C₁ * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖z‖ := by
    rw [(Fib.inj Em).norm_map]
    have h6 := Fib.cnt_le hr0
    have h7 : Real.exp (-(c₁ * Real.sqrt s)) ≤ Real.exp (-(c * Real.sqrt s)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
    calc C₁ * Fib.cnt r * Real.exp (-(c₁ * Real.sqrt s)) * ‖v‖ ≤ C₁ * (9 * (1 + r) ^ 2) * Real.exp (-(c * Real.sqrt s)) * ‖z‖ := by gcongr
      _ = _ := by ring
  refine h4.trans ?_
  set X := (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖z‖ with hX
  set Y := Real.exp (-(c * (r - ς) / (1 + |τ|))) * ‖z‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have ht0 := tl_nonneg Em ς z
  have h8 : 9 * C₁ * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖z‖ = 9 * C₁ * X := by rw [hX]; ring
  have h9 : (9 * C₁ + B + 1) * tl Em ς z + (9 * C₁ + B + 1) * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt s)) * ‖z‖ + (9 * C₁ + B + 1) * Real.exp (-(c * (r - ς) / (1 + |τ|))) * ‖z‖ =
      (9 * C₁ + B + 1) * tl Em ς z + (9 * C₁ + B + 1) * X + (9 * C₁ + B + 1) * Y := by rw [hX, hY]; ring
  rw [h9]
  rw [h8] at h5
  have h10 := mul_le_mul_of_nonneg_left h1 hB0
  have h11 := mul_le_mul_of_nonneg_left hen hB0
  nlinarith [mul_nonneg hC₁.le hX0, mul_nonneg hC₁.le hY0, mul_nonneg hC₁.le ht0, mul_nonneg hB0 hX0, mul_nonneg hB0 hY0, mul_nonneg hB0 ht0]

end

end IsingCompleteness.VelMain.OutBoost
