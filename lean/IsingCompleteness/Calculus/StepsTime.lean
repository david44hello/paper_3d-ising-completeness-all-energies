-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsEnds
public import IsingCompleteness.Calculus.StepsFam

/-!
# Small times

A vector with bounded energies extends to an analytic function `ζ ↦ e^{-ζH} v` for `Re ζ > -1`. So an estimate for the positive real axis gives an estimate at the imaginary times `i τ`, `|τ| ≤ 1`, on arbitrary regions.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section tool
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The map of the right half plane to the half plane `Re ζ > -1`. -/
noncomputable def bend (z : ℂ) : ℂ := 7 * (z / (1 + z)) ^ 2

theorem one_add_ne {z : ℂ} (hz : 0 < z.re) : 1 + z ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this; linarith

theorem bend_re {z : ℂ} (hz : 0 < z.re) : -1 < (bend z).re := by
  have h1 := one_add_ne hz
  set w := z / (1 + z) with hw
  have h2 : w * (1 + z) = z := div_mul_cancel₀ _ h1
  -- `|w|² < Re w`
  have h3 : w.re ^ 2 + w.im ^ 2 < w.re := by
    have hN : 0 < Complex.normSq (1 + z) := Complex.normSq_pos.2 h1
    have e1 : w.re = (z.re * (1 + z.re) + z.im * z.im) / Complex.normSq (1 + z) := by
      rw [hw, Complex.div_re]; simp; ring
    have e2 : w.re ^ 2 + w.im ^ 2 = (z.re ^ 2 + z.im ^ 2) / Complex.normSq (1 + z) := by
      have : Complex.normSq w = Complex.normSq z / Complex.normSq (1 + z) := by rw [hw, Complex.normSq_div]
      rw [Complex.normSq_apply, Complex.normSq_apply z] at this
      rw [pow_two, pow_two, this]; ring
    rw [e2, e1]
    refine (div_lt_div_iff_of_pos_right hN).2 ?_
    nlinarith
  have e : (bend z).re = 7 * (w.re ^ 2 - w.im ^ 2) := by
    unfold bend
    rw [← hw, pow_two]
    simp [Complex.mul_re]
    ring
  rw [e]
  nlinarith [sq_nonneg (w.re - 1 / 4), sq_nonneg w.im]

/-- **From real to imaginary times.** -/
theorem small_times (h : ℂ → X) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : DifferentiableOn ℂ h {z | -1 < z.re}) (hb : ∀ z, -1 < z.re → ‖h z‖ ≤ 1) (hr : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ ε)
    (τ : ℝ) (hτ : |τ| ≤ 1) (hτ0 : τ ≠ 0) : ‖h (τ * Complex.I)‖ ≤ ε ^ (1 / 20 : ℝ) := by
  -- the sign and the size
  obtain ⟨σ, hσ, hσ2, hστ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ ^ 2 = 1 ∧ τ = σ * |τ| := by
    rcases lt_or_gt_of_ne hτ0 with h0 | h0
    · exact ⟨-1, by simp, by norm_num, by rw [abs_of_neg h0]; ring⟩
    · exact ⟨1, by simp, by norm_num, by rw [abs_of_pos h0]; ring⟩
  set ρ := Real.sqrt (|τ| / 14) with hρ
  have hτp : 0 < |τ| := abs_pos.2 hτ0
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = |τ| / 14 := Real.sq_sqrt (by positivity)
  have hρ3 : ρ ≤ 3 / 8 := by nlinarith
  set d := 1 - 2 * ρ + 2 * ρ ^ 2 with hd'
  have hd0 : 0 < d := by nlinarith
  set s := (ρ - 2 * ρ ^ 2) / d with hs
  set t := σ * ρ / d with ht
  have hs0 : 0 < s := div_pos (by nlinarith) hd0
  have hsd : s * d = ρ - 2 * ρ ^ 2 := div_mul_cancel₀ _ hd0.ne'
  have htd : t * d = σ * ρ := div_mul_cancel₀ _ hd0.ne'
  -- the point
  have hz : 0 < ((s : ℂ) + t * Complex.I).re := by simpa using hs0
  have hw : ((s : ℂ) + t * Complex.I) / (1 + ((s : ℂ) + t * Complex.I)) = ρ * (1 + σ * Complex.I) := by
    rw [div_eq_iff (one_add_ne hz)]
    refine Complex.ext ?_ ?_
    · have h1 : s = ρ * (1 + s) - ρ * σ * t := by
        have : (s - (ρ * (1 + s) - ρ * σ * t)) * d = 0 := by
          have : (s - (ρ * (1 + s) - ρ * σ * t)) * d = s * d * (1 - ρ) - ρ * d + ρ * σ * (t * d) := by ring
          rw [this, hsd, htd, hd']
          linear_combination ρ ^ 2 * hσ2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd0.ne')
      simp
      linarith
    · have h1 : t = ρ * t + ρ * σ * (1 + s) := by
        have : (t - (ρ * t + ρ * σ * (1 + s))) * d = 0 := by
          have : (t - (ρ * t + ρ * σ * (1 + s))) * d = t * d * (1 - ρ) - ρ * σ * d - ρ * σ * (s * d) := by ring
          rw [this, hsd, htd, hd']; ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd0.ne')
      simp
      linarith
  have hval : bend ((s : ℂ) + t * Complex.I) = τ * Complex.I := by
    have h1 : (ρ : ℂ) ^ 2 = |τ| / 14 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hρ2
    have h2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hσ2
    have h3 : (τ : ℂ) = σ * |τ| := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hστ
    unfold bend
    rw [hw, mul_pow, h1, h3]
    have h4 : (1 + (σ : ℂ) * Complex.I) ^ 2 = 2 * σ * Complex.I := by
      have : (1 + (σ : ℂ) * Complex.I) ^ 2 = 1 + 2 * σ * Complex.I + σ ^ 2 * Complex.I ^ 2 := by ring
      rw [this, h2, Complex.I_sq]; ring
    rw [h4]; ring
  -- two constants
  have hdb : DifferentiableOn ℂ (fun z => h (bend z)) {z | 0 < z.re} := by
    refine hd.comp (fun z hz => ?_) fun z hz => bend_re hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z / (1 + z)) z := differentiableAt_id.div ((differentiableAt_const _).add differentiableAt_id) (one_add_ne hz)
    exact ((h1.pow 2).const_mul 7).differentiableWithinAt
  have hfin := two_constants_half (fun z => h (bend z)) ε hε hε1 hdb (fun z hz => hb _ (bend_re hz)) (fun x hx => by
    have h1 : bend x = ((7 * (x / (1 + x)) ^ 2 : ℝ) : ℂ) := by unfold bend; push_cast; ring
    change ‖h (bend x)‖ ≤ ε
    rw [h1]
    exact hr _ (by positivity)) s t hs0
  simp only [hval] at hfin
  refine hfin.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_)
  have ht1 : |t| = ρ / d := by rw [ht, abs_div, abs_mul, hσ, one_mul, abs_of_pos hρ0, abs_of_pos hd0]
  rw [ht1, hs, ← add_div, mul_div_assoc', div_div_div_cancel_right₀ hd0.ne', div_le_div_iff₀ (by norm_num) (by nlinarith)]
  nlinarith

end tool

/-! ### Localization at small times -/

section loc
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem evol_norm {ι : Type} [Fintype ι] (τ : ℝ) (x : T.HH ι) : ‖T.evol τ x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ ψ => T.U_norm _ ψ) x

/-- A vector with bounded energies, evolved in complex time. -/
theorem exists_past {ι : Type} [Fintype ι] {Y : ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) (Set.Iic Y) y) : ∃ g : T.HH ι, ‖g‖ ≤ Real.exp Y * ‖y‖ ∧ DN T 1 g = y := by
  obtain ⟨g, h1, h2⟩ := Clus.energy_inv (stepH_isPositive T ι) h 1
  refine ⟨g, by simpa using h2, ?_⟩
  rw [pow_one] at h1
  have h3 := DN_ofReal T (ι := ι) 1
  rw [Complex.ofReal_one] at h3
  rw [h3]; exact h1

/-- **Localization at small times.** `δ` is the part of `y` outside of the region `A`; the number `θ` decides which part of the estimate is used. -/
theorem evol_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (hY : 0 ≤ Y) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)) (y : T.HH ι) (τ θ : ℝ),
    d₀ ≤ s → Covered p A → EnergiesIn (T.stepH ι) (Set.Iic Y) y → |τ| ≤ 1 → 0 < θ → θ ≤ 1 →
      ‖Em.emb ι (T.evol τ y) - S.KE ω (nbhd s A) (Em.emb ι (T.evol τ y))‖ ≤
        Real.exp Y * (C * p * Real.exp (-(T.m / 2 * s)) + θ) ^ (1 / 20 : ℝ) * ‖y‖ + θ⁻¹ * ‖Em.emb ι y - S.KE ω A (Em.emb ι y)‖ := by
  have hm := T.m_pos
  obtain ⟨C, d₀, hC, hd₀, hql⟩ := K_ql T hIn hω (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A y τ θ hs hA hy hτ hθ hθ1 => ?_⟩
  set δ := ‖Em.emb ι y - S.KE ω A (Em.emb ι y)‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set η := C * p * Real.exp (-(T.m / 2 * s)) + θ with hη
  have hη0 : 0 < η := by positivity
  have hs0 : 0 ≤ s := by linarith
  have hEY : 1 ≤ Real.exp Y := Real.one_le_exp hY
  have htriv : ∀ B : Set (ι × Plane), ‖Em.emb ι (T.evol τ y) - S.KE ω B (Em.emb ι (T.evol τ y))‖ ≤ ‖y‖ := fun B => by
    refine (norm_sub_KE_le S _ _).trans ?_
    rw [(Em.emb ι).norm_map, evol_norm]
  have hfirst : 0 ≤ Real.exp Y * η ^ (1 / 20 : ℝ) * ‖y‖ := by positivity
  -- a large part outside
  by_cases h1 : θ * ‖y‖ < δ
  · have : ‖y‖ ≤ θ⁻¹ * δ := by rw [inv_mul_eq_div, le_div_iff₀ hθ]; linarith
    linarith [htriv (nbhd s A)]
  push Not at h1
  by_cases h2 : 1 ≤ η
  · have h3 : 1 ≤ η ^ (1 / 20 : ℝ) := Real.one_le_rpow h2 (by norm_num)
    have h4 : ‖y‖ ≤ Real.exp Y * η ^ (1 / 20 : ℝ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hEY h3)
    linarith [htriv (nbhd s A), show 0 ≤ θ⁻¹ * δ by positivity]
  push Not at h2
  by_cases hy0 : ‖y‖ = 0
  · linarith [htriv (nbhd s A), show 0 ≤ θ⁻¹ * δ by positivity]
  have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
  by_cases hτ0 : τ = 0
  · have h3 : T.evol τ y = y := by
      have : (fun _ : ι => T.U (0, 0, -τ)) = fun _ => ContinuousLinearMap.id ℂ T.H := by
        funext _; rw [hτ0, neg_zero]; exact T.U_zero
      unfold ScalingLimit.evol
      rw [this, HT.map_id]; rfl
    rw [h3]
    have h4 : A ⊆ nbhd s A := fun x hx => ⟨x.2, hx, by rw [dist_self]; exact hs0⟩
    have h5 := norm_sub_KE_mono S (ω := ω) h4 (Em.emb ι y)
    have h6 : δ ≤ θ⁻¹ * δ := le_mul_of_one_le_left hδ0 (one_le_inv₀ hθ |>.2 hθ1)
    linarith
  -- the analytic function
  obtain ⟨g, hg, hgy⟩ := exists_past hy
  set M := Real.exp Y * ‖y‖ with hM
  have hM0 : 0 < M := by positivity
  let A' : T.HH ι →L[ℂ] S.KK ω ι := ((M⁻¹ : ℝ) : ℂ) • ((ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s A)).comp (Em.emb ι).toContinuousLinearMap)
  have hA' : ∀ v, A' v = ((M⁻¹ : ℝ) : ℂ) • (Em.emb ι v - S.KE ω (nbhd s A) (Em.emb ι v)) := fun v => rfl
  have hnA : ∀ v, ‖A' v‖ = M⁻¹ * ‖Em.emb ι v - S.KE ω (nbhd s A) (Em.emb ι v)‖ := fun v => by
    rw [hA', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM0.le)]
  let h : ℂ → S.KK ω ι := fun ζ => A' (DN T (ζ + 1) g)
  have hd : DifferentiableOn ℂ h {ζ | -1 < ζ.re} := fun ζ hζ => by
    have h3 : 0 < (ζ + 1).re := by have : -1 < ζ.re := hζ; simp; linarith
    have h4 : DifferentiableAt ℂ (fun ζ : ℂ => DN T (ι := ι) (ζ + 1) g) ζ :=
      ((differentiableAt_DN T h3).comp ζ (differentiableAt_id.add_const 1)).clm_apply (differentiableAt_const g)
    exact (A'.differentiableAt.comp ζ h4).differentiableWithinAt
  have hb : ∀ ζ : ℂ, -1 < ζ.re → ‖h ζ‖ ≤ 1 := fun ζ hζ => by
    have h3 : 0 ≤ (ζ + 1).re := by simp; linarith
    change ‖A' _‖ ≤ 1
    rw [hnA, inv_mul_le_iff₀ hM0, mul_one]
    refine (norm_sub_KE_le S _ _).trans ?_
    rw [(Em.emb ι).norm_map]
    exact ((DN T (ζ + 1)).le_opNorm g).trans ((mul_le_of_le_one_left (norm_nonneg g) (norm_DN_le T h3)).trans hg)
  have hr : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ η := fun x hx => by
    have h3 : DN T ((x : ℂ) + 1) g = T.heatH (fun _ => x) y := by
      rw [← DN_comp T (by simpa using hx.le) (by simp), ContinuousLinearMap.comp_apply, hgy, DN_ofReal]
    change ‖A' _‖ ≤ η
    rw [hnA, inv_mul_le_iff₀ hM0, h3, Em.emb_heat ι _ y fun _ => hx.le]
    set a := S.KE ω A (Em.emb ι y) with ha
    have e : S.Kheat ω (fun _ => x) (Em.emb ι y) - S.KE ω (nbhd s A) (S.Kheat ω (fun _ => x) (Em.emb ι y)) =
        (S.Kheat ω (fun _ => x) a - S.KE ω (nbhd s A) (S.Kheat ω (fun _ => x) a)) +
          (S.Kheat ω (fun _ => x) (Em.emb ι y - a) - S.KE ω (nbhd s A) (S.Kheat ω (fun _ => x) (Em.emb ι y - a))) := by
      simp only [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h4 := hql ι p s A hs hA (fun _ => x) (Em.emb ι y)
    rw [(Em.emb ι).norm_map] at h4
    have h5 := (norm_sub_KE_le S (nbhd s A) (S.Kheat ω (fun _ => x) (Em.emb ι y - a))).trans (norm_Kheat_apply_le S (fun _ => x) (Em.emb ι y - a))
    have h6 : η * ‖y‖ ≤ M * η := by rw [hM]; nlinarith [mul_nonneg hη0.le hyp.le]
    calc _ ≤ C * p * Real.exp (-(T.m / 2 * s)) * ‖y‖ + θ * ‖y‖ := add_le_add h4 (h5.trans h1)
      _ = η * ‖y‖ := by rw [hη]; ring
      _ ≤ M * η := h6
  have hfin := small_times h η hη0 h2.le hd hb hr τ hτ hτ0
  have hval : h (τ * Complex.I) = A' (T.evol τ y) := by
    change A' _ = _
    have h3 : DN T ((τ : ℂ) * Complex.I + 1) = (T.evol τ).comp (T.heatH fun _ : ι => 1) := by
      rw [evol_heatH, Complex.ofReal_one, add_comm]
    have h4 := DN_ofReal T (ι := ι) 1
    rw [Complex.ofReal_one] at h4
    rw [h3, ContinuousLinearMap.comp_apply, ← h4, hgy]
  rw [hval, hnA, inv_mul_le_iff₀ hM0] at hfin
  calc _ ≤ M * η ^ (1 / 20 : ℝ) := hfin
    _ = Real.exp Y * η ^ (1 / 20 : ℝ) * ‖y‖ := by rw [hM]; ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The evolution in time commutes with the energy. -/
theorem heat_U_comm (a : Vec3) : (T.heat 1).comp (T.U a) = (T.U a).comp (T.heat 1) := by
  have hU : Measurable fun k => Complex.exp (Complex.I * (mink k a : ℝ)) := by unfold mink; fun_prop
  have hU1 : ∀ k : Vec3, 0 ≤ k.2.2 → ‖Complex.exp (Complex.I * (mink k a : ℝ))‖ ≤ 1 := fun k _ => by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have hh1 : ∀ k : Vec3, 0 ≤ k.2.2 → ‖eE ((1 : ℝ) : ℂ) k‖ ≤ 1 := norm_eE_le (by simp)
  have h1 := (rep_heat T zero_le_one).comp (rep_U T a) (measurable_eE _) hU 1 hh1 hU1
  have h2 := (rep_U T a).comp (rep_heat T zero_le_one) hU (measurable_eE _) 1 hU1 hh1
  exact Rep.ext (h1.congr fun k _ => mul_comm _ _) h2

theorem commute_evol (ι : Type) [Fintype ι] (τ : ℝ) : Commute (T.stepH ι) (T.evol τ) := by
  change (T.stepH ι).comp (T.evol τ) = (T.evol τ).comp (T.stepH ι)
  rw [ScalingLimit.stepH, ScalingLimit.evol, HT.map_comp, HT.map_comp]
  exact congrArg HT.map (funext fun _ => heat_U_comm _)

theorem evol_energies {ι : Type} [Fintype ι] {s : Set ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) s y) (τ : ℝ) : EnergiesIn (T.stepH ι) s (T.evol τ y) := fun g hg h0 => by
  have h1 : cfc g (T.stepH ι) (T.evol τ y) = T.evol τ (cfc g (T.stepH ι) y) := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) ((commute_evol ι τ).cfc_real g).eq
  rw [h1, h g hg h0, map_zero]

theorem evol_occ {ι : Type} [Fintype ι] (τ : ℝ) (y : T.HH ι) : T.occ (T.evol τ y) = T.evol τ (T.occ y) := by
  have hv : ∀ a, T.U a T.vac = T.vac := fun a => by rw [← T.expo_trans (0, 0) 1 a, T.expo_vac]
  have h : (offVac T).comp (T.U (0, 0, -τ)) = (T.U (0, 0, -τ)).comp (offVac T) := by
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h1 : ⟪T.vac, T.U (0, 0, -τ) ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
      conv_lhs => rw [← hv (0, 0, -τ)]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.U (0, 0, -τ))).1 (T.U_norm (0, 0, -τ)) T.vac ψ
    simp only [ContinuousLinearMap.comp_apply, offVac_apply, map_sub, map_smul, h1, hv]
  have e : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (T.evol τ) = (T.evol τ).comp T.occ := by
    rw [occ_eq, ScalingLimit.evol, HT.map_comp, HT.map_comp]; exact congrArg HT.map (funext fun _ => h)
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) e

theorem energiesIn_mono {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {s s' : Set ℝ} (h : s ⊆ s') {f : X} (hf : EnergiesIn A s f) : EnergiesIn A s' f :=
  fun g hg h0 => hf g hg fun E hE => h0 E (h hE)

theorem occ_energies {ι : Type} [Fintype ι] {s : Set ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) s y) : EnergiesIn (T.stepH ι) s (T.occ y) := fun g hg h0 => by
  have h1 : cfc g (T.stepH ι) (T.occ y) = T.occ (cfc g (T.stepH ι) y) := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) ((commute_occ T ι).cfc_real g).eq
  rw [h1, h g hg h0, map_zero]

/-- An occupied vector with energies below the threshold of its number of factors vanishes. -/
theorem eq_zero_of_energies {ι : Type} [Fintype ι] {Y : ℝ} {y : T.HH ι} (ho : T.Occupied y) (h : EnergiesIn (T.stepH ι) (Set.Iic Y) y) (hc : Y < Fintype.card ι * T.m) : y = 0 := by
  obtain ⟨g, h1, h2⟩ := Clus.energy_inv (stepH_isPositive T ι) h 1
  rw [pow_one] at h1
  have h3 : y = T.stepH ι (T.occ g) := by
    have : T.stepH ι (T.occ g) = T.occ (T.stepH ι g) := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A g) (stepH_occ T ι)
    rw [this, h1]; exact ho.symm
  have h4 := (stepH_gap T ι g).trans (mul_le_mul_of_nonneg_left (occ_norm_le T ι g) (by positivity))
  rw [← h3, ← Real.exp_nat_mul] at h4
  have h5 : ‖y‖ ≤ Real.exp (Y - Fintype.card ι * T.m) * ‖y‖ := by
    calc ‖y‖ ≤ Real.exp (Fintype.card ι * -T.m) * ‖g‖ := h4
      _ ≤ Real.exp (Fintype.card ι * -T.m) * (Real.exp (Y * (1 : ℕ)) * ‖y‖) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have h6 : Real.exp (Y - Fintype.card ι * T.m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  by_contra h0
  have : 0 < ‖y‖ := norm_pos_iff.2 h0
  nlinarith

theorem evolF_apply {I : Idx} (τ : ℝ) (v : T.Fam I) (w : I.W) : T.evolF I τ v w = T.evol τ (v w) :=
  famMap_apply zero_le_one (fun w x => by rw [one_mul, evol_norm]) v w

theorem evolF_norm {I : Idx} (τ : ℝ) (v : T.Fam I) : ‖T.evolF I τ v‖ = ‖v‖ := by
  have h1 := fam_hasSum_sq (T.evolF I τ v)
  have h2 := fam_hasSum_sq v
  simp only [evolF_apply, evol_norm] at h1
  have := h1.unique h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem covered_mono {ι : Type} {p : ℕ} {A B : Set (ι × Plane)} (h : A ⊆ B) (hB : Covered p B) : Covered p A := by
  obtain ⟨z, hz⟩ := hB; exact ⟨z, fun x hx => hz x (h hx)⟩

/-- The numbers for `state_motion`. -/
theorem numbers_motion (Y m C d₀ c : ℝ) (hY : 0 ≤ Y) (hm : 0 < m) (hC : 0 < C) (hc : 0 < c) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, d₀ ≤ L ^ (1 / 4 : ℝ) ∧
    ∀ N p : ℝ, 0 ≤ p → N ≤ Y / m → p ≤ 25 * (1 + Real.exp (3 * L ^ (1 / 100 : ℝ))) ^ 2 * N →
      C * p * Real.exp (-(m / 2 * L ^ (1 / 4 : ℝ))) ≤ Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ∧
        3 * ((Real.exp Y * (2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ (1 / 20 : ℝ)) ^ 2 +
          2 * ((Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))))⁻¹ + 1 + Real.exp Y * (2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ (1 / 20 : ℝ)) ^ 2 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ^ 2) ≤
            Real.exp (-(c / 50 * L ^ (1 / 20 : ℝ))) ^ 2 := by
  set K := 100 * C * (Y / m) with hK
  have hYm : 0 ≤ Y / m := by positivity
  have hK0 : 0 ≤ K := by positivity
  set K₂ := 3 * (4 * Real.exp Y ^ 2 + 2 * (2 + 2 * Real.exp Y) ^ 2) with hK₂
  have hEY : 1 ≤ Real.exp Y := Real.one_le_exp hY
  have hK₂1 : 1 ≤ K₂ := by rw [hK₂]; nlinarith
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop d₀
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop (1 + 2 * (6 + c / 2 + K) / m)
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop (100 / c * Real.log K₂)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨h4, h5, h6⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  set u := L ^ (1 / 100 : ℝ) with hu
  set X := L ^ (1 / 20 : ℝ) with hX
  have hu1 : 1 ≤ u := Real.one_le_rpow hL1 (by norm_num)
  have hX5 : X = u ^ 5 := by rw [hu, hX, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hX25 : L ^ (1 / 4 : ℝ) = u ^ 25 := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hX0 : 0 ≤ X := by positivity
  have hX1 : 1 ≤ X := by rw [hX5]; exact one_le_pow₀ hu1
  refine ⟨h4, fun N p hp hN hpN => ⟨?_, ?_⟩⟩
  · have h7 : (1 + Real.exp (3 * u)) ^ 2 ≤ 4 * Real.exp (6 * u) := by
      have h8 : 1 ≤ Real.exp (3 * u) := Real.one_le_exp (by linarith)
      have h9 : Real.exp (6 * u) = Real.exp (3 * u) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h9]; nlinarith
    have h8 : C * p ≤ Real.exp (K + 6 * u) := by
      calc C * p ≤ C * (25 * (1 + Real.exp (3 * u)) ^ 2 * (Y / m)) := mul_le_mul_of_nonneg_left (hpN.trans (mul_le_mul_of_nonneg_left hN (by positivity))) hC.le
        _ ≤ C * (25 * (4 * Real.exp (6 * u)) * (Y / m)) := by gcongr
        _ = K * Real.exp (6 * u) := by rw [hK]; ring
        _ ≤ Real.exp K * Real.exp (6 * u) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (Real.exp_pos _).le
        _ = _ := (Real.exp_add _ _).symm
    calc C * p * Real.exp (-(m / 2 * L ^ (1 / 4 : ℝ))) ≤ Real.exp (K + 6 * u) * Real.exp (-(m / 2 * u ^ 25)) := by rw [hX25]; exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp (K + 6 * u - m / 2 * u ^ 25) := by rw [← Real.exp_add]; congr 1
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [hX5]
        have hu5 : u ≤ u ^ 5 := by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 5 by norm_num)
        have hu51 : 1 ≤ u ^ 5 := one_le_pow₀ hu1
        have h9 : (1 + 2 * (6 + c / 2 + K) / m) * u ^ 5 ≤ u ^ 25 := by
          have : u ^ 6 ≤ u ^ 25 := pow_le_pow_right₀ hu1 (by norm_num)
          calc _ ≤ u * u ^ 5 := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = u ^ 6 := by ring
            _ ≤ _ := this
        have h10 : m / 2 * ((1 + 2 * (6 + c / 2 + K) / m) * u ^ 5) = m / 2 * u ^ 5 + (6 + c / 2 + K) * u ^ 5 := by field_simp
        have h11 := mul_le_mul_of_nonneg_left h9 (half_pos hm).le
        rw [h10] at h11
        have h12 : 0 ≤ m / 2 * u ^ 5 := by positivity
        have h13 : K ≤ K * u ^ 5 := le_mul_of_one_le_right hK0 hu51
        nlinarith
  · set θ := Real.exp (-(c / 2 * X)) with hθ
    have hθ0 : 0 < θ := Real.exp_pos _
    set a := (2 * θ) ^ (1 / 20 : ℝ) with ha
    have h7 : a ≤ 2 * Real.exp (-(c / 40 * X)) := by
      rw [ha, Real.mul_rpow (by norm_num) hθ0.le, hθ, ← Real.exp_mul]
      refine mul_le_mul ?_ (le_of_eq (by congr 1; ring)) (Real.exp_pos _).le (by norm_num)
      calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have ha0 : 0 ≤ a := by positivity
    have hθi : θ⁻¹ = Real.exp (c / 2 * X) := by rw [hθ, ← Real.exp_neg, neg_neg]
    have hθ1 : 1 ≤ θ⁻¹ := by rw [hθi]; exact Real.one_le_exp (by positivity)
    have he1 : Real.exp (-(c / 40 * X)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h8 : θ⁻¹ + 1 + Real.exp Y * a ≤ (2 + 2 * Real.exp Y) * θ⁻¹ := by nlinarith
    have h9 : (θ⁻¹ + 1 + Real.exp Y * a) * Real.exp (-(c * X)) ≤ (2 + 2 * Real.exp Y) * Real.exp (-(c / 40 * X)) := by
      calc _ ≤ (2 + 2 * Real.exp Y) * θ⁻¹ * Real.exp (-(c * X)) := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
        _ = (2 + 2 * Real.exp Y) * Real.exp (-(c / 2 * X)) := by rw [hθi, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc.le hX0])) (by positivity)
    set f := Real.exp (-(c / 40 * X)) with hf
    have hf0 : 0 < f := Real.exp_pos _
    have h10 : 3 * ((Real.exp Y * a) ^ 2 + 2 * (θ⁻¹ + 1 + Real.exp Y * a) ^ 2 * Real.exp (-(c * X)) ^ 2) ≤ K₂ * f ^ 2 := by
      have h11 : (Real.exp Y * a) ^ 2 ≤ 4 * Real.exp Y ^ 2 * f ^ 2 := by
        calc _ ≤ (Real.exp Y * (2 * f)) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h7 (by positivity)) 2
          _ = _ := by ring
      have h12 := pow_le_pow_left₀ (by positivity) h9 2
      rw [mul_pow, mul_pow] at h12
      calc _ ≤ 3 * (4 * Real.exp Y ^ 2 * f ^ 2 + 2 * ((2 + 2 * Real.exp Y) ^ 2 * f ^ 2)) := by linarith
        _ = _ := by rw [hK₂]; ring
    refine h10.trans ?_
    have h11 : Real.log K₂ ≤ c / 100 * X := by
      calc Real.log K₂ = c / 100 * (100 / c * Real.log K₂) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    calc K₂ * f ^ 2 ≤ Real.exp (c / 100 * X) * f ^ 2 := mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by linarith)).1 h11) (by positivity)
      _ = _ := by rw [hf, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- **Small times keep states localized**, on arbitrary cells. -/
theorem motion_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ),
    (∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ))}) → Y' ≤ Y → |τ| ≤ 1 →
      IsState Em c L Y' q B v → IsState Em c' L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (T.evolF I τ v) := by
  intro c hc
  have hm := T.m_pos
  set Y₀ := max Y 0 with hY₀
  have hY0 : 0 ≤ Y₀ := le_max_right _ _
  obtain ⟨C, d₀, hC, hd₀, hloc⟩ := evol_local Em hIn hω Y₀ hY0
  obtain ⟨L₀, hL₀, hnum⟩ := numbers_motion Y₀ T.m C d₀ c hY0 hm hC hc
  refine ⟨c / 50, by positivity, L₀, fun L hL I B v Y' q τ hB hY' hτ hv => ?_⟩
  obtain ⟨hd, hn⟩ := hnum L hL
  have hL1 : 1 ≤ L := hL₀.trans hL
  set X := L ^ (1 / 20 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨u, hu, hvu⟩ := hv.energy
  set θ := Real.exp (-(c / 2 * X)) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  set a := Real.exp Y₀ * (2 * θ) ^ (1 / 20 : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  set b := θ⁻¹ + 1 + a with hb
  have hb0 : 0 ≤ b := by positivity
  have hθi0 : 0 ≤ θ⁻¹ := by positivity
  have hb1 : 1 ≤ b := by linarith
  -- one component
  have key : ∀ w, ‖Em.emb _ (T.evolF I τ v w) - S.KE ω (Reg.nbhd (L ^ (1 / 4 : ℝ)) B w) (Em.emb _ (T.evolF I τ v w))‖ ≤
      a * ‖v w‖ + b * ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ + b * ‖(v - u) w‖ := fun w => by
    rw [evolF_apply]
    set x := v w with hx
    set y := T.occ (u w) with hy
    have hxy : ‖x - y‖ ≤ ‖(v - u) w‖ := by
      have h1 : x - y = T.occ ((v - u) w) := by
        rw [lp.coeFn_sub, Pi.sub_apply, map_sub]
        rw [show T.occ (v w) = v w from hv.occupied w]
      rw [h1]; exact occ_norm_le T _ _
    set δ := ‖Em.emb _ x - S.KE ω (B w) (Em.emb _ x)‖ with hδ
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hyE : EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') y := occ_energies (hu w)
    set B' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B w with hB'
    have hsplit : ‖Em.emb _ (T.evol τ x) - S.KE ω B' (Em.emb _ (T.evol τ x))‖ ≤ ‖Em.emb _ (T.evol τ y) - S.KE ω B' (Em.emb _ (T.evol τ y))‖ + ‖x - y‖ := by
      have e : Em.emb _ (T.evol τ x) - S.KE ω B' (Em.emb _ (T.evol τ x)) = (Em.emb _ (T.evol τ y) - S.KE ω B' (Em.emb _ (T.evol τ y))) +
          (Em.emb _ (T.evol τ (x - y)) - S.KE ω B' (Em.emb _ (T.evol τ (x - y)))) := by simp only [map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_KE_le S _ _).trans (le_of_eq ?_)) _)
      rw [(Em.emb _).norm_map, evol_norm]
    by_cases hcard : Y₀ < Fintype.card (I.ι w) * T.m
    · have h0 : y = 0 := eq_zero_of_energies (occupied_occ T _ _) (energiesIn_mono (Set.Iic_subset_Iic.2 (hY'.trans (le_max_left _ _))) hyE) hcard
      have h2 : ‖Em.emb _ (T.evol τ y) - S.KE ω B' (Em.emb _ (T.evol τ y))‖ = 0 := by rw [h0]; simp
      rw [h2, zero_add] at hsplit
      have h3 : ‖x - y‖ ≤ b * ‖(v - u) w‖ := hxy.trans (le_mul_of_one_le_left (norm_nonneg _) hb1)
      have h4 : 0 ≤ a * ‖x‖ := by positivity
      have h5 : 0 ≤ b * δ := by positivity
      linarith
    push Not at hcard
    obtain ⟨z, hz⟩ := hB w
    obtain ⟨p, hp, hpc⟩ := covered_balls z (Real.exp (3 * L ^ (1 / 100 : ℝ))) (Real.one_le_exp (by positivity))
    have hpB : Covered p (B w) := covered_mono hz hp
    have h1 := (hn (Fintype.card (I.ι w)) p (Nat.cast_nonneg _) (by rwa [le_div_iff₀ hm]) hpc).1
    have h2 := hloc (I.ι w) p (L ^ (1 / 4 : ℝ)) (B w) y τ θ hd hpB (energiesIn_mono (Set.Iic_subset_Iic.2 (hY'.trans (le_max_left _ _))) hyE) hτ hθ0 hθ1
    have h3 : (C * p * Real.exp (-(T.m / 2 * L ^ (1 / 4 : ℝ))) + θ) ^ (1 / 20 : ℝ) ≤ (2 * θ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h4 : ‖Em.emb _ y - S.KE ω (B w) (Em.emb _ y)‖ ≤ δ + ‖x - y‖ := by
      have e : Em.emb _ y - S.KE ω (B w) (Em.emb _ y) = (Em.emb _ x - S.KE ω (B w) (Em.emb _ x)) - (Em.emb _ (x - y) - S.KE ω (B w) (Em.emb _ (x - y))) := by simp only [map_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_KE_le S _ _).trans (le_of_eq ?_)) _)
      rw [(Em.emb _).norm_map]
    have h5 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by have := norm_sub_le x (x - y); rwa [sub_sub_cancel] at this
    have hθi : 0 ≤ θ⁻¹ := by positivity
    calc _ ≤ _ := hsplit
      _ ≤ (Real.exp Y₀ * (2 * θ) ^ (1 / 20 : ℝ) * ‖y‖ + θ⁻¹ * (δ + ‖x - y‖)) + ‖x - y‖ := by
          refine add_le_add_left (h2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left h4 hθi))) _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (norm_nonneg _)
      _ ≤ (a * (‖x‖ + ‖x - y‖) + θ⁻¹ * (δ + ‖x - y‖)) + ‖x - y‖ := by gcongr
      _ = a * ‖x‖ + θ⁻¹ * δ + b * ‖x - y‖ := by rw [hb]; ring
      _ ≤ a * ‖x‖ + b * δ + b * ‖(v - u) w‖ := by
          refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hδ0) _) (mul_le_mul_of_nonneg_left hxy hb0)
          rw [hb]; linarith
  have hsq : ∀ w, ‖Em.emb _ (T.evolF I τ v w) - S.KE ω (Reg.nbhd (L ^ (1 / 4 : ℝ)) B w) (Em.emb _ (T.evolF I τ v w))‖ ^ 2 ≤
      3 * (a ^ 2 * ‖v w‖ ^ 2 + b ^ 2 * ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 + b ^ 2 * ‖(v - u) w‖ ^ 2) := fun w => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (key w) 2).trans ?_
    set x₁ := a * ‖v w‖
    set x₂ := b * ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖
    set x₃ := b * ‖(v - u) w‖
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₁ - x₃)]
  have hH := (((((fam_hasSum_sq v).mul_left (a ^ 2)).add (hv.summable.hasSum.mul_left (b ^ 2))).add ((fam_hasSum_sq (v - u)).mul_left (b ^ 2))).mul_left 3)
  have hsum : Summable fun w => ‖Em.emb _ (T.evolF I τ v w) - S.KE ω (Reg.nbhd (L ^ (1 / 4 : ℝ)) B w) (Em.emb _ (T.evolF I τ v w))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun w => sq_nonneg _) hsq hH.summable
  have hexp : Real.exp (-(c * X)) ≤ Real.exp (-(c / 50 * X)) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc.le hX0])
  refine ⟨fun w => ?_, ⟨T.evolF I τ u, fun w => ?_, ?_⟩, ?_, hsum, ?_⟩
  · change T.occ (T.evolF I τ v w) = _
    rw [evolF_apply, evol_occ]; congr 1; exact hv.occupied w
  · rw [evolF_apply]; exact evol_energies (hu w) τ
  · rw [← map_sub, evolF_norm]; exact hvu.trans (mul_le_mul_of_nonneg_left hexp hq)
  · rw [evolF_norm]; exact hv.norm
  · refine (hasSum_le hsq hsum.hasSum hH).trans ?_
    have h1 : ‖v‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv.norm 2
    have h2 := hv.tail
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hvu 2
    unfold tailSq at h2
    rw [mul_pow] at h2 h3
    have h4 := (hn 0 0 le_rfl (by positivity) (by simp)).2
    calc _ ≤ 3 * (a ^ 2 * q ^ 2 + b ^ 2 * (q ^ 2 * Real.exp (-(c * X)) ^ 2) + b ^ 2 * (q ^ 2 * Real.exp (-(c * X)) ^ 2)) := by gcongr
      _ = q ^ 2 * (3 * (a ^ 2 + 2 * b ^ 2 * Real.exp (-(c * X)) ^ 2)) := by ring
      _ ≤ q ^ 2 * Real.exp (-(c / 50 * X)) ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg q)
      _ = _ := by rw [mul_pow]

end loc

end Steps
end IsingCompleteness
