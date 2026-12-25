-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import IsingCompleteness.Calculus.QuantKernel

/-!
# Taylor's formula for small motions of averages

For an average `w = ∫ υ(ζ) R(sζ) v dζ` and a smooth map `Φ` into the group that vanishes to second order at the origin, `R(Φ(σx)) w` is a polynomial in `x` up to an error `C |x|^n ‖v‖`. The coefficients are vectors of
norm at most `C ‖v‖`. This replaces the Baker-Campbell-Hausdorff series and the words of generators of the paper.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory
open scoped Nat ContDiff

section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The names of the monomials of degree less than `n`. -/
abbrev Mon (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (n : ℕ) : Type := Σ k : Fin n, Fin k → Fin (Module.finrank ℝ B)

/-- The coordinates of a vector, as continuous linear functionals. -/
noncomputable def crd (i : Fin (Module.finrank ℝ B)) : B →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i : (Fin (Module.finrank ℝ B) → ℝ) →L[ℝ] ℝ).comp ((Module.finBasis ℝ B).equivFunL : B →L[ℝ] (Fin (Module.finrank ℝ B) → ℝ))

/-- The monomials in the coordinates. -/
noncomputable def mon {n : ℕ} (k : Mon B n) (x : B) : ℝ := ∏ j, crd (k.2 j) x

theorem sum_crd (x : B) : ∑ i, crd i x • Module.finBasis ℝ B i = x := (Module.finBasis ℝ B).sum_equivFun x

theorem exists_crd_bound (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] : ∃ C : ℝ, 1 ≤ C ∧ (∀ i (x : B), |crd i x| ≤ C * ‖x‖) ∧ ∀ i, ‖Module.finBasis ℝ B i‖ ≤ C := by
  refine ⟨1 + (∑ i, ‖(crd i : B →L[ℝ] ℝ)‖ + ∑ i, ‖Module.finBasis ℝ B i‖), by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (crd i : B →L[ℝ] ℝ)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (Module.finBasis ℝ B i)
    linarith, fun i x => ?_, fun i => ?_⟩
  · refine ((crd i).le_opNorm x).trans ?_
    gcongr
    have h1 := Finset.single_le_sum (fun i _ => norm_nonneg (crd i : B →L[ℝ] ℝ)) (Finset.mem_univ i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (Module.finBasis ℝ B i)
    linarith
  · have h1 := Finset.single_le_sum (fun i _ => norm_nonneg (Module.finBasis ℝ B i)) (Finset.mem_univ i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (crd i : B →L[ℝ] ℝ)
    linarith

/-- The size of a monomial. -/
theorem abs_mon_le {C : ℝ} (hC : 1 ≤ C) (h : ∀ i (x : B), |crd i x| ≤ C * ‖x‖) {n : ℕ} (k : Mon B n) (x : B) : |mon k x| ≤ C ^ n * ‖x‖ ^ (k.1 : ℕ) := by
  rw [mon, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => h (k.2 j) x).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  gcongr
  exact k.1.2.le

/-- A homogeneous polynomial in coordinates. -/
theorem multilinear_expand {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => B) F) (x : B) :
    M (fun _ => x) = ∑ c : Fin k → Fin (Module.finrank ℝ B), (∏ j, crd (c j) x) • M fun j => Module.finBasis ℝ B (c j) := by
  classical
  conv_lhs => rw [← sum_crd x]
  rw [M.map_sum]
  exact Finset.sum_congr rfl fun c _ => M.map_smul_univ _ _

end

section
variable {B E V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A map that vanishes to second order, in rescaled coordinates. -/
theorem rescale_quadratic {Φ : B → E} {r : ℝ} (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 r)) (h0 : Φ 0 = 0) (h1 : fderiv ℝ Φ 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s σ : ℝ, 0 < s → 0 < σ → σ ≤ c → CB n (C * σ ^ 2 / s) (fun x => s⁻¹ • Φ (σ • x)) (ball 0 1) := by
  have hsub : closedBall (0 : B) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ Φ) (ball 0 r) := hΦ.fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨C₁, hC₁, h2⟩ := exists_CB isOpen_ball hΦ (isCompact_closedBall _ _) hsub n
  obtain ⟨C₂, hC₂, h3⟩ := exists_CB isOpen_ball hd (isCompact_closedBall _ _) hsub 1
  have hΦ1 : ∀ x ∈ ball (0 : B) (r / 2), ‖fderiv ℝ Φ x‖ ≤ C₂ * ‖x‖ := fun x hx =>
    (h3.mono ball_subset_closedBall le_rfl : CB (0 + 1) C₂ (fderiv ℝ Φ) (ball 0 (r / 2))).norm_le_mul h1 hx
  have hΦ0 : ∀ x ∈ ball (0 : B) (r / 2), ‖Φ x‖ ≤ C₂ * ‖x‖ * ‖x‖ := fun x hx => by
    have := (convex_closedBall (0 : B) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ) (C := C₂ * ‖x‖)
      (fun y hy => (hΦ.contDiffAt (isOpen_ball.mem_nhds (by
        rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff] at hx ⊢; linarith))).differentiableAt (by simp)) (fun y hy => by
        rw [mem_closedBall_zero_iff] at hy
        refine (hΦ1 y (by rw [mem_ball_zero_iff] at hx ⊢; linarith)).trans ?_
        gcongr) (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.2 le_rfl)
    simpa [h0] using this
  refine ⟨C₁ + C₂ + 1, by positivity, min 1 (r / 2), by positivity, fun s σ hs hσ hσc => ?_⟩
  have hσ1 : σ ≤ 1 := hσc.trans (min_le_left _ _)
  have hball : ∀ x ∈ ball (0 : B) 1, σ • x ∈ ball (0 : B) (r / 2) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    calc σ * ‖x‖ < σ * 1 := by gcongr
      _ ≤ r / 2 := by rw [mul_one]; exact hσc.trans (min_le_right _ _)
  have hs' : s * ((C₁ + C₂ + 1) * σ ^ 2 / s) = (C₁ + C₂ + 1) * σ ^ 2 := by field_simp
  have hn : ∀ x ∈ ball (0 : B) 1, ‖σ • x‖ ≤ σ := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    exact mul_le_of_le_one_right hσ.le (mem_ball_zero_iff.1 hx).le
  refine (h2.mono ball_subset_closedBall le_rfl).rescale hs hσ hσ1 (by rw [mul_one]; exact hσc.trans (min_le_right _ _)) (fun x hx => ?_) (fun x hx => ?_) ?_
  · rw [hs']
    calc ‖Φ (σ • x)‖ ≤ C₂ * ‖σ • x‖ * ‖σ • x‖ := hΦ0 _ (hball x hx)
      _ ≤ C₂ * σ * σ := by gcongr <;> exact hn x hx
      _ ≤ (C₁ + C₂ + 1) * σ ^ 2 := by nlinarith [sq_nonneg σ]
  · rw [hs', norm_iteratedFDeriv_one]
    calc σ * ‖fderiv ℝ Φ (σ • x)‖ ≤ σ * (C₂ * σ) := by
          gcongr
          exact (hΦ1 _ (hball x hx)).trans (by gcongr; exact hn x hx)
      _ ≤ (C₁ + C₂ + 1) * σ ^ 2 := by nlinarith [sq_nonneg σ]
  · rw [hs']
    nlinarith [sq_nonneg σ]

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ E] in
/-- The derivatives in the first variable are continuous in the second one. -/
theorem partial_deriv {n : ℕ} {C : ℝ} {K : B × E → ℝ} (hK : CB n C K (ball 0 1 ×ˢ ball 0 4)) {k : ℕ} (hk : k ≤ n) :
    (∀ η ∈ ball (0 : E) 4, CB n C (fun x => K (x, η)) (ball 0 1)) ∧ ∀ e : Fin k → B, ContinuousOn (fun η => iteratedFDeriv ℝ k (fun x => K (x, η)) 0 e) (ball 0 4) := by
  have hU : IsOpen (ball (0 : B) 1 ×ˢ ball (0 : E) 4) := isOpen_ball.prod isOpen_ball
  have key : ∀ i ≤ n, ∀ η ∈ ball (0 : E) 4, ∀ x ∈ ball (0 : B) 1, iteratedFDeriv ℝ i (fun x => K (x, η)) x =
      (iteratedFDeriv ℝ i K (x, η)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ B E := fun i hi η hη x hx => by
    let U' : Set (B × E) := (fun z => z + (0, η)) ⁻¹' (ball (0 : B) 1 ×ˢ ball (0 : E) 4)
    have hU' : IsOpen U' := hU.preimage (by fun_prop)
    have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
    have hc : ContDiffOn ℝ i (fun z => K (z + (0, η))) U' := ContDiffOn.comp (t := ball (0 : B) 1 ×ˢ ball (0 : E) 4) (hK.1.of_le hin) (contDiff_id.add contDiff_const).contDiffOn fun z hz => hz
    have hx' : ContinuousLinearMap.inl ℝ B E x ∈ U' := by
      change (x, (0 : E)) + (0, η) ∈ ball (0 : B) 1 ×ˢ ball (0 : E) 4
      simpa using ⟨by simpa using hx, by simpa using hη⟩
    have h1 : (fun x => K (x, η)) = (fun z => K (z + (0, η))) ∘ ContinuousLinearMap.inl ℝ B E := by
      funext y; simp
    have hV : IsOpen (ContinuousLinearMap.inl ℝ B E ⁻¹' U') := hU'.preimage (ContinuousLinearMap.inl ℝ B E).continuous
    rw [h1, ← within_eq hV i hx', (ContinuousLinearMap.inl ℝ B E).iteratedFDerivWithin_comp_right hc hU'.uniqueDiffOn hV.uniqueDiffOn hx' le_rfl,
      within_eq hU' i hx', iteratedFDeriv_comp_add_right]
    simp
  refine ⟨fun η hη => ⟨hK.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx, hη⟩, fun i hi x hx => ?_⟩, fun e => ?_⟩
  · rw [key i hi η hη x hx]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ i K (x, η)‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.inl ℝ B E‖ ≤ ‖iteratedFDeriv ℝ i K (x, η)‖ * 1 := by
          gcongr
          rw [Finset.prod_const]
          exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ B E)
      _ ≤ C := by rw [mul_one]; exact hK.2 i hi _ ⟨hx, hη⟩
  · have hc : ContinuousOn (fun η : E => iteratedFDeriv ℝ k K (0, η)) (ball 0 4) := by
      have h1 : ContinuousOn (iteratedFDeriv ℝ k K) (ball (0 : B) 1 ×ˢ ball (0 : E) 4) :=
        (hK.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn).congr fun x hx => (within_eq hU k hx).symm
      exact h1.comp (by fun_prop) fun η hη => ⟨mem_ball_self one_pos, hη⟩
    have h2 : ContinuousOn (fun η : E => iteratedFDeriv ℝ k K (0, η) fun j => ContinuousLinearMap.inl ℝ B E (e j)) (ball 0 4) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => B × E) ℝ fun j => ContinuousLinearMap.inl ℝ B E (e j)).continuous.comp_continuousOn hc
    refine h2.congr fun η hη => ?_
    change iteratedFDeriv ℝ k (fun x => K (x, η)) 0 e = _
    rw [key k hk η hη 0 (mem_ball_self one_pos)]
    rfl

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Taylor's formula for a small motion of an average.** The constants do not depend on the representation. -/
theorem LocGroup.expand (𝔾 : LocGroup E V) {Φ : B → E} {r : ℝ} (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 r)) (h0 : Φ 0 = 0) (h1 : fderiv ℝ Φ 0 = 0) {υ : E → ℝ}
    (hυ : ContDiff ℝ ∞ υ) (hsupp : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s σ : ℝ, 0 < s → 4 * s ≤ 𝔾.ρ → 0 < σ → σ ≤ c → σ ^ 2 ≤ c * s →
      ∀ (h : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 h X) (v : X), ∃ u : Mon B (n + 1) → X, (∀ k, ‖u k‖ ≤ C * ‖v‖) ∧
        ∀ x ∈ ball (0 : B) 1, ‖Γ.R (Φ (σ • x)) (Γ.avg υ s v) - ∑ k, (mon k x : ℝ) • u k‖ ≤ C * ‖x‖ ^ (n + 1) * ‖v‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C₁, hC₁, c₁, hc₁, hA⟩ := rescale_quadratic hr hΦ h0 h1 (n + 1)
  obtain ⟨C₂, hC₂, hK⟩ := 𝔾.ker_CB hυ (n + 1)
  obtain ⟨C₄, hC₄, hsnd⟩ := exists_CB (E := B × E) (F := E) isOpen_univ contDiff_snd.contDiffOn (isCompact_closedBall 0 4) (subset_univ _) (n + 1)
  obtain ⟨D, hD, -, hDb⟩ := exists_crd_bound B
  set C₃ : ℝ := (n + 1)! * C₂ * (max 1 (max (1 / 2) C₄)) ^ (n + 1) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set m : ℝ := volume.real (ball (0 : E) 4) with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hfin : volume (ball (0 : E) 4) < ⊤ := measure_ball_lt_top
  have hfm : IsFiniteMeasure ((volume : Measure E).restrict (ball (0 : E) 4)) := isFiniteMeasure_restrict.2 hfin.ne
  refine ⟨C₃ * D ^ (n + 1) * m, by positivity, min c₁ (1 / (2 * C₁)), by positivity, fun s σ hs hs4 hσ hσc hσs h X _ _ _ Γ v => ?_⟩
  set Ξ : B → E := fun x => s⁻¹ • Φ (σ • x) with hΞ
  have hhalf : C₁ * σ ^ 2 / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]
    calc C₁ * σ ^ 2 ≤ C₁ * (1 / (2 * C₁) * s) := by
          gcongr
          exact hσs.trans (by gcongr; exact min_le_right _ _)
      _ = 1 / 2 * s := by field_simp
  have hΞ1 : CB (n + 1) (1 / 2) Ξ (ball 0 1) := (hA s σ hs hσ (hσc.trans (min_le_left _ _))).mono Subset.rfl hhalf
  have hU : IsOpen (ball (0 : B) 1 ×ˢ ball (0 : E) 4) := isOpen_ball.prod isOpen_ball
  have hin : CB (n + 1) (max (1 / 2) C₄) (fun p : B × E => (Ξ p.1, p.2)) (ball 0 1 ×ˢ ball 0 4) := by
    refine CB.prodMk ((hΞ1.comp_linear isOpen_ball (ContinuousLinearMap.fst ℝ B E) (ContinuousLinearMap.norm_fst_le ℝ B E)).mono (fun p hp => hp.1) le_rfl)
      (hsnd.mono (fun p hp => ?_) le_rfl) hU
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le ((mem_ball_zero_iff.1 hp.1).le.trans (by norm_num)) (mem_ball_zero_iff.1 hp.2).le
  set K : B × E → ℝ := fun p => 𝔾.ker υ s (Ξ p.1, p.2) with hKd
  have hKC : CB (n + 1) C₃ K (ball 0 1 ×ˢ ball 0 4) := by
    refine (hK s hs hs4).comp hin hU isOpen_ball fun p hp => ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((hΞ1.norm_le hp.1).trans_lt (by norm_num)) (mem_ball_zero_iff.1 hp.2)
  set cf : Mon B (n + 1) → E → ℝ := fun k η => ((k.1 : ℕ)! : ℝ)⁻¹ * iteratedFDeriv ℝ k.1 (fun x => K (x, η)) 0 fun j => Module.finBasis ℝ B (k.2 j) with hcf
  have hRc : Continuous fun η : E => Γ.R (s • η) v := (Γ.cont_R v).comp (continuous_const_smul s)
  have hcfc : ∀ k, ContinuousOn (cf k) (ball 0 4) := fun k => continuousOn_const.mul ((partial_deriv hKC k.1.2.le).2 _)
  have hcfb : ∀ k, ∀ η ∈ ball (0 : E) 4, ‖cf k η‖ ≤ C₃ * D ^ (n + 1) := fun k η hη => by
    have e1 : ‖iteratedFDeriv ℝ k.1 (fun x => K (x, η)) 0 fun j => Module.finBasis ℝ B (k.2 j)‖ ≤ C₃ * D ^ (n + 1) := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul (((partial_deriv hKC k.1.2.le).1 η hη).2 _ k.1.2.le _ (mem_ball_self one_pos)) ?_ (by positivity) hC₃0
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hDb (k.2 j)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ hD k.1.2.le
    rw [hcf, norm_mul, norm_inv, Real.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans e1
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hint : ∀ k, IntegrableOn (fun η => cf k η • Γ.R (s • η) v) (ball 0 4) := fun k => by
    refine Integrable.of_bound (((hcfc k).smul hRc.continuousOn).aestronglyMeasurable measurableSet_ball) (C₃ * D ^ (n + 1) * ‖v‖) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun η hη => ?_)
    rw [norm_smul, Γ.norm_R]
    gcongr
    exact hcfb k η hη
  refine ⟨fun k => ∫ η in ball (0 : E) 4, cf k η • Γ.R (s • η) v, fun k => ?_, fun x hx => ?_⟩
  · refine (norm_setIntegral_le_of_norm_le_const hfin (C := C₃ * D ^ (n + 1) * ‖v‖) fun η hη => ?_).trans (le_of_eq (by ring))
    rw [norm_smul, Γ.norm_R]
    gcongr
    exact hcfb k η hη
  · have hΞx : Ξ x ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 ((hΞ1.norm_le hx).trans_lt (by norm_num))
    have e1 : Γ.R (Φ (σ • x)) (Γ.avg υ s v) = ∫ η in ball (0 : E) 4, K (x, η) • Γ.R (s • η) v := by
      rw [← Γ.R_avg hυ hsupp hs hs4 v hΞx, hΞ, smul_inv_smul₀ hs.ne']
    have hKint : IntegrableOn (fun η => K (x, η) • Γ.R (s • η) v) (ball 0 4) := by
      have hKx : ContinuousOn (fun η => K (x, η)) (ball 0 4) := hKC.1.continuousOn.comp (by fun_prop) fun η hη => ⟨hx, hη⟩
      refine Integrable.of_bound ((hKx.smul hRc.continuousOn).aestronglyMeasurable measurableSet_ball) (C₃ * ‖v‖) ?_
      refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun η hη => ?_)
      rw [norm_smul, Γ.norm_R]
      gcongr
      exact hKC.norm_le ⟨hx, hη⟩
    have e2 : ∑ k, (mon k x : ℝ) • ∫ η in ball (0 : E) 4, cf k η • Γ.R (s • η) v = ∫ η in ball (0 : E) 4, (∑ k, mon k x * cf k η) • Γ.R (s • η) v := by
      simp_rw [← integral_smul]
      rw [← integral_finsetSum (f := fun k η => mon k x • cf k η • Γ.R (s • η) v) _ fun k _ => (hint k).smul (mon k x)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [Finset.sum_smul, mul_smul]
    have hsumint : IntegrableOn (fun η => (∑ k, mon k x * cf k η) • Γ.R (s • η) v) (ball 0 4) := by
      have := integrable_finsetSum Finset.univ fun k _ => (hint k).smul (mon k x)
      refine this.congr (Filter.Eventually.of_forall fun η => ?_)
      simp only [Finset.sum_smul, mul_smul, Pi.smul_apply]
    rw [e1, e2, ← integral_sub hKint hsumint]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := C₃ * ‖x‖ ^ (n + 1) * ‖v‖) fun η hη => ?_).trans ?_
    · rw [← sub_smul, norm_smul, Γ.norm_R]
      gcongr
      have ht := ((partial_deriv hKC le_rfl).1 η hη).taylor isOpen_ball (x := x) fun t ht => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hx)
      refine le_trans (le_of_eq ?_) ht
      congr 2
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun k => (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun x => K (x, η)) 0 fun _ => x) (n + 1)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [multilinear_expand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hcf, mon, smul_eq_mul]
      ring
    · have h1D : (1 : ℝ) ≤ D ^ (n + 1) := one_le_pow₀ hD
      calc C₃ * ‖x‖ ^ (n + 1) * ‖v‖ * m = C₃ * 1 * m * ‖x‖ ^ (n + 1) * ‖v‖ := by ring
        _ ≤ C₃ * D ^ (n + 1) * m * ‖x‖ ^ (n + 1) * ‖v‖ := by gcongr

end

end IsingCompleteness.Quant
