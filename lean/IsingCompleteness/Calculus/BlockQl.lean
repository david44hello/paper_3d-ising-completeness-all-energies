-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Frame

/-!
# Localized states are images of `e^{-nH}`

An occupied vector `x` with energies at most `Y` that lives on balls of radius `ρ` is `e^{-nH} w`, where `w` lives on balls of radius `ρ + n d` up to a small part and has at most the norm `K^n ‖x‖`. This is equation (5.1) of the paper.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- Locality of functions of the energy on the ultraproduct. -/
theorem KE_ql_fun (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)) (f : S.KK ω ι), d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p A →
      ‖funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f) - S.KE ω (nbhd s A) (funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) * ‖f‖ := by
  classical
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := lem_ql_fun T hIn.lattice a b ha hab
  obtain ⟨k₁, hk₁⟩ := row_facts T hIn.lattice
  refine ⟨C, c, d₀, hC, hc, fun ι _ p s Λ F A f hs hΛ hF hA => ?_⟩
  -- the operators for small scales are replaced by zero
  let B : ∀ k, S.L2 ι k →L[ℂ] S.L2 ι k := fun k => if k₁ ≤ k then S.step1 ι k else 0
  have hB1 : ∀ k, ‖B k‖ ≤ 1 := fun k => by
    by_cases hk : k₁ ≤ k
    · simp only [B, hk, ite_true]; exact (hk₁ k hk ι).heat_norm _
    · simp only [B, hk, ite_false, norm_zero]; exact zero_le_one
  have hBs : ∀ k, IsSelfAdjoint (B k) := fun k => by
    by_cases hk : k₁ ≤ k
    · simp only [B, hk, ite_true]; exact ((hk₁ k hk ι).heat_pos _).isSelfAdjoint
    · simp only [B, hk, ite_false]; exact IsSelfAdjoint.zero (S.L2 ι k →L[ℂ] S.L2 ι k)
  have hBb : Ultra.OpBdd B := ⟨1, hB1⟩
  have hK : S.Kheat ω (fun _ : ι => 1) = Ultra.map ω B := by
    refine Ultra.map_congr _ _ (opBdd_heat S _) hBb ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω (eventually_ge_atTop k₁)] with k hk
    have h1 : (fun _ : ι => ⌈(1 : ℝ) * S.R k⌉₊) = fun _ => S.R k := by funext i; rw [one_mul, Nat.ceil_natCast]
    simp only [B, hk, ite_true, h1]
    rw [ScalingSequence.step1, sub_self, norm_zero]
  have hcont := Clus.continuous_ofEnergy ha hF
  have hfun : funOf F (S.Kheat ω fun _ : ι => 1) = Ultra.map ω fun k => funOf F (B k) := by
    rw [funOf, hK]; exact Ultra.map_cfc B hBb hBs 1 hB1 _ hcont
  have hfb : Ultra.OpBdd fun k => funOf F (B k) := by
    obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy F) hcont 1
    exact ⟨D, fun k => hD _ (B k) (hB1 k)⟩
  have h1 : funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f) - S.KE ω (nbhd s A) (funOf F (S.Kheat ω fun _ : ι => 1) (S.KE ω A f)) =
      Ultra.map ω (fun k => (ContinuousLinearMap.id ℂ _ - S.EB k (nbhd s A)).comp ((funOf F (B k)).comp (S.EB k A))) f := by
    rw [hfun, ← Ultra.map_comp _ _ (Ultra.opBdd_id.sub (opBdd_EB S _)) (hfb.comp (opBdd_EB S _)), ← Ultra.map_comp _ _ hfb (opBdd_EB S _),
      Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB S _), Ultra.map_id]
    rfl
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  refine Ultra.norm_map_le _ ((Ultra.opBdd_id.sub (opBdd_EB S _)).comp (hfb.comp (opBdd_EB S _))) _ ?_
  filter_upwards [hω (eventually_ge_atTop k₀), hω (eventually_ge_atTop k₁)] with k hk hk'
  have h2 := h k hk ι p s Λ F A hs hΛ hF hA
  simp only [B, hk', ite_true]
  exact h2

/-! ### Occupied vectors -/

variable (T)

/-- The projection to the complement of the vacuum. -/
noncomputable def prV : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

theorem prV_apply (ψ : T.H) : prV T ψ = ψ - ⟪T.vac, ψ⟫_ℂ • T.vac := rfl

theorem vac_inner : ⟪T.vac, T.vac⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; simp

theorem prV_vac (ψ : T.H) : ⟪T.vac, prV T ψ⟫_ℂ = 0 := by
  rw [prV_apply, inner_sub_right, inner_smul_right, vac_inner, mul_one, sub_self]

theorem prV_norm (ψ : T.H) : ‖prV T ψ‖ ≤ ‖ψ‖ := by
  have h1 : ‖ψ‖ ^ 2 = ‖prV T ψ‖ ^ 2 + ‖⟪T.vac, ψ⟫_ℂ • T.vac‖ ^ 2 := by
    have h2 : ψ = prV T ψ + ⟪T.vac, ψ⟫_ℂ • T.vac := by rw [prV_apply, sub_add_cancel]
    have h3 : ⟪prV T ψ, ⟪T.vac, ψ⟫_ℂ • T.vac⟫_ℂ = 0 := by
      have h5 : ⟪prV T ψ, T.vac⟫_ℂ = 0 := by rw [← inner_conj_symm, prV_vac, map_zero]
      rw [inner_smul_right, h5, mul_zero]
    have h4 := norm_add_sq (𝕜 := ℂ) (prV T ψ) (⟪T.vac, ψ⟫_ℂ • T.vac)
    rw [h3] at h4
    rw [← h2] at h4
    simpa using h4
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖⟪T.vac, ψ⟫_ℂ • T.vac‖]) (norm_nonneg _)

theorem heat_vac {t : ℝ} (ht : 0 ≤ t) : T.heat t T.vac = T.vac := by
  have h1 := T.locVec_one fun i => i.elim0
  rw [← h1, T.heat_locVec t 0 _ _ ht (fun i => i.elim0) ⟨continuous_const, 1, 0, fun x => by simp⟩]
  congr 1
  funext i
  exact i.elim0

theorem heat_prV {t : ℝ} (ht : 0 ≤ t) : (T.heat t).comp (prV T) = (prV T).comp (T.heat t) := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, prV_apply, prV_apply, map_sub, map_smul, heat_vac T ht]
  congr 2
  rw [← heat_adjoint T ht, ContinuousLinearMap.adjoint_inner_right, heat_vac T ht]

theorem prV_adjoint : ContinuousLinearMap.adjoint (prV T) = prV T := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, prV_apply, prV_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- The gap. -/
theorem heat_gap {t : ℝ} (ht : 0 ≤ t) (ψ : T.H) (hψ : ⟪T.vac, ψ⟫_ℂ = 0) : ‖T.heat t ψ‖ ≤ Real.exp (-(T.m * t)) * ‖ψ‖ := by
  have hf := T.spec_finite ψ
  have h1 : ‖T.heat t ψ‖ ^ 2 = ∫ k, Real.exp (-((t + t) * k.2.2)) ∂(T.spec ψ) := by
    have h2 := T.spec_heat ψ (t + t) (by linarith)
    have h3 : T.heat (t + t) ψ = T.heat t (T.heat t ψ) := by
      have h4 := D_comp T (ζ := (t : ℂ)) (ζ' := (t : ℂ)) (by simpa) (by simpa)
      rw [← Complex.ofReal_add, D_ofReal, D_ofReal] at h4
      exact (congrArg (fun A => A ψ) h4).symm
    rw [h3, ← ContinuousLinearMap.adjoint_inner_left, heat_adjoint T ht, inner_self_eq_norm_sq_to_K] at h2
    refine Complex.ofReal_injective (Eq.trans ?_ h2)
    push_cast; rfl
  have h5 : (∫ k, Real.exp (-((t + t) * k.2.2)) ∂(T.spec ψ)) ≤ ∫ _, Real.exp (-((t + t) * T.m)) ∂(T.spec ψ) := by
    have hae : ∀ᵐ k ∂(T.spec ψ), T.m ≤ k.2.2 := by
      have g1 : ∀ᵐ k ∂(T.spec ψ), ¬ mass k < T.m := by
        rw [ae_iff]; simpa using T.gap ψ hψ
      have g2 : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by
        rw [ae_iff]; exact T.spec_cone ψ
      filter_upwards [g1, g2] with k h3 h4
      refine (not_lt.1 h3).trans ?_
      unfold mass
      rw [Real.sqrt_le_left h4.1]
      nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.exp_nonneg _) (integrable_const _) (hae.mono fun k hk => Real.exp_le_exp.2 ?_)
    have : (t + t) * T.m ≤ (t + t) * k.2.2 := mul_le_mul_of_nonneg_left hk (by linarith)
    linarith
  have h6 : ∫ _, Real.exp (-((t + t) * T.m)) ∂(T.spec ψ) = (Real.exp (-(T.m * t)) * ‖ψ‖) ^ 2 := by
    rw [integral_const, spec_univ, smul_eq_mul, mul_pow, ← Real.exp_nat_mul, mul_comm]
    congr 2
    push_cast; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, ← h6]; exact h5

section tens
variable {ι : Type} [Fintype ι]

theorem occ_eq : T.occ (ι := ι) = HT.map fun _ => prV T := rfl

theorem occ_step : (T.stepH ι).comp T.occ = T.occ.comp (T.stepH ι) := by
  rw [occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp, heat_prV T zero_le_one]

theorem stepH_selfAdjoint : IsSelfAdjoint (T.stepH ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ScalingLimit.stepH, HT.adjoint_map]
  exact congrArg HT.map (funext fun _ => heat_adjoint T zero_le_one)

theorem stepH_positive : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => Emb.heat_positive (T := T) 1 zero_le_one

/-- The heat operator on occupied vectors. -/
noncomputable def stepO (ι : Type) [Fintype ι] : T.HH ι →L[ℂ] T.HH ι := (T.stepH ι).comp T.occ

theorem stepO_norm [Nonempty ι] : ‖stepO T ι‖ ≤ Real.exp (-T.m) := by
  have h1 : ‖(T.heat 1).comp (prV T)‖ ≤ Real.exp (-T.m) := ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ψ => by
    have h2 := heat_gap T zero_le_one (prV T ψ) (prV_vac T ψ)
    rw [mul_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (prV_norm T ψ) (Real.exp_nonneg _))
  rw [stepO, occ_eq, ScalingLimit.stepH, HT.map_comp]
  refine (HT.norm_map_le _).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h1).trans ?_)
  rw [Finset.prod_const]
  have hm := T.m_pos
  exact pow_le_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith)) (Finset.card_pos.2 Finset.univ_nonempty).ne'

theorem stepO_selfAdjoint : IsSelfAdjoint (stepO T ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', stepO, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.isSelfAdjoint_iff'.1 (stepH_selfAdjoint T), occ_eq, HT.adjoint_map, prV_adjoint, ← occ_eq, occ_step]

theorem occ_idem (x : T.HH ι) : T.occ (T.occ x) = T.occ x := by
  rw [← ContinuousLinearMap.comp_apply, occ_eq, HT.map_comp]
  congr 2
  funext i
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [ContinuousLinearMap.comp_apply, prV_apply, prV_vac, zero_smul, sub_zero]

theorem occ_norm (x : T.HH ι) : ‖T.occ x‖ ≤ ‖x‖ := by
  have h1 : ‖T.occ (ι := ι)‖ ≤ 1 := by
    rw [occ_eq]
    refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact prV_norm T ψ
  simpa using T.occ.le_of_opNorm_le h1 x

/-- A continuous function of the energy commutes with the projection to occupied vectors. -/
theorem cfc_occ (g : ℝ → ℝ) (hg : Continuous g) (x : T.HH ι) : cfc g (T.stepH ι) (T.occ x) = T.occ (cfc g (T.stepH ι) x) :=
  (Emb.cfc_intertwine T.occ (T.stepH ι) (T.stepH ι) (stepH_selfAdjoint T) (stepH_selfAdjoint T) (fun x => (congrArg (fun A => A x) (occ_step T (ι := ι))).symm) g hg x).symm

/-- Occupied vectors have no low energies. -/
theorem cfc_low [Nonempty ι] {x : T.HH ι} (hx : T.Occupied x) (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t ≤ Real.exp (-T.m), g t = 0) : cfc g (T.stepH ι) x = 0 := by
  have h1 := Emb.cfc_intertwine T.occ (stepO T ι) (T.stepH ι) (stepO_selfAdjoint T) (stepH_selfAdjoint T) (fun y => by
    change T.occ (T.stepH ι (T.occ y)) = _
    rw [← ContinuousLinearMap.comp_apply T.occ, ← occ_step, ContinuousLinearMap.comp_apply, occ_idem]) g hg x
  have h2 : cfc g (stepO T ι) = 0 := by
    rw [← cfc_zero ℝ (stepO T ι)]
    refine cfc_congr fun t ht => ?_
    have h3 := UltraCore.spectrum_mem_Icc (stepO T ι) _ (stepO_norm T) t ht
    exact h0 t h3.2
  have hx' : T.occ x = x := hx
  rw [h2, zero_apply, map_zero, hx'] at h1
  exact h1.symm

end tens

end

end Blk

end IsingCompleteness
