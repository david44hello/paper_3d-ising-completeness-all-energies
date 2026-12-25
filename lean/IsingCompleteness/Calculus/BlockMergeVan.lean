-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeSmooth
public import IsingCompleteness.Calculus.BlockMergeInv

/-!
# Functions that vanish near a localized vector

`datL F S` is the integral of the motions `S a` with the density `hatF F a`, for a linear map `S` of the parameters. Its symbol is `F ∘ Λ`, where `Λ` is dual to `S`; it need not have compact support. If the symbol vanishes near the energies, momenta and positions of a localized vector, the operator is negligible on it.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps

/-! ### The data -/

/-- The parameter of a motion of one cluster. -/
abbrev BPar : Type := Vec3 × (ℝ × ℝ)

/-- The parameters in the coordinates of the abstract calculus. -/
noncomputable def cL (n : ℕ) : (Fin n → BPar) →L[ℝ] Quant.Par n := LinearMap.toContinuousLinearMap (eA (Fin n)).symm.toLinearMap

theorem eA_cL {n : ℕ} (a : Fin n → BPar) : eA (Fin n) (cL n a) = a := (eA (Fin n)).apply_symm_apply a

theorem inner_cL {n : ℕ} (l : Quant.Par n) (a : Fin n → BPar) : ⟪l, cL n a⟫_ℝ = phase (eP (Fin n) l) a := by
  rw [← phase_coord, eA_cL]

section
variable {m n : ℕ} {F : (Fin m → Pt) → ℂ}

/-- The densities decrease fast. -/
theorem hatF_poly (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, (1 + ‖a‖) ^ M * ‖hatF F a‖ ≤ C := by
  have h0 := Blk.pow_mul_hatF_le hF hs 0
  have hM := Blk.pow_mul_hatF_le hF hs M
  have hc := (Blk.cF_pos (ν := Fin m)).le
  have i0 : ∀ N : ℕ, 0 ≤ Blk.cF (Fin m) * ∫ l, ‖iteratedFDeriv ℝ N F l‖ := fun N => mul_nonneg hc (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨2 ^ M * (Blk.cF (Fin m) * (∫ l, ‖iteratedFDeriv ℝ 0 F l‖) + Blk.cF (Fin m) * ∫ l, ‖iteratedFDeriv ℝ M F l‖), mul_nonneg (by positivity) (add_nonneg (i0 0) (i0 M)), fun a => ?_⟩
  have h1 := h0 a
  rw [pow_zero, one_mul] at h1
  calc (1 + ‖a‖) ^ M * ‖hatF F a‖ ≤ (2 ^ M * (1 + ‖a‖ ^ M)) * ‖hatF F a‖ := by gcongr; exact one_add_pow_le (norm_nonneg a) M
    _ = 2 ^ M * (‖hatF F a‖ + ‖a‖ ^ M * ‖hatF F a‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 (hM a)) (by positivity)

theorem hatF_cont (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Continuous (hatF F) := Blk.hatF_continuous (hF.continuous.integrable_of_hasCompactSupport hs)

theorem hatF_mom (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (M : ℕ) : Integrable fun a => (1 + ‖cL n (S a)‖) ^ M * ‖hatF F a‖ := by
  set A := (cL n).comp S with hA
  set d := Module.finrank ℝ (Fin m → BPar) + 1 with hd
  obtain ⟨C, hC, h⟩ := hatF_poly hF hs (M + d)
  have hi : Integrable fun a : Fin m → BPar => (1 + ‖a‖) ^ (-(d : ℝ)) := integrable_one_add_norm (by rw [hd]; push_cast; linarith)
  refine (hi.const_mul ((1 + ‖A‖) ^ M * C)).mono' ?_ (Eventually.of_forall fun a => ?_)
  · have h1 : Continuous fun a => cL n (S a) := A.continuous
    exact (((continuous_const.add h1.norm).pow M).mul (hatF_cont hF hs).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + ‖cL n (S a)‖ ≤ (1 + ‖A‖) * (1 + ‖a‖) := by
      have : ‖cL n (S a)‖ ≤ ‖A‖ * ‖a‖ := A.le_opNorm a
      nlinarith [norm_nonneg A, norm_nonneg a]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + ‖cL n (S a)‖) ^ M * ‖hatF F a‖ * (1 + ‖a‖) ^ d ≤ ((1 + ‖A‖) * (1 + ‖a‖)) ^ M * ‖hatF F a‖ * (1 + ‖a‖) ^ d := by gcongr
      _ = (1 + ‖A‖) ^ M * ((1 + ‖a‖) ^ (M + d) * ‖hatF F a‖) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := by gcongr; exact h a

/-- The integral of the motions `S a` with the density of `F`. -/
noncomputable def datL (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) : Dat (Quant.Par n) (Bd X) where
  P := Fin m → BPar
  μ := volume
  f a := hatF F a • (1 : Bd X)
  j a := cL n (S a)
  j_meas := ((cL n).comp S).continuous.measurable
  mom M := by
    refine ((hatF_mom hF hs S M).mul_const ‖(1 : Bd X)‖).mono' ?_ (Eventually.of_forall fun a => ?_)
    · have h1 : Continuous fun a => cL n (S a) := ((cL n).comp S).continuous
      exact ((Complex.continuous_ofReal.comp ((continuous_const.add h1.norm).pow M)).smul ((hatF_cont hF hs).smul continuous_const)).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_smul, mul_assoc]

/-- The moments of the density. -/
noncomputable def momF (F : (Fin m → Pt) → ℂ) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (M : ℕ) : ℝ := ∫ a, (1 + ‖cL n (S a)‖) ^ M * ‖hatF F a‖

theorem momF_nonneg (F : (Fin m → Pt) → ℂ) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (M : ℕ) : 0 ≤ momF F S M := integral_nonneg fun a => by positivity

theorem norm_one_le (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] : ‖(1 : Bd X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem mom_datL (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (M : ℕ) : (datL X hF hs S).momN M ≤ momF F S M := by
  refine integral_mono ((datL X hF hs S).int_norm M) (hatF_mom hF hs S M) fun a => ?_
  change (1 + ‖cL n (S a)‖) ^ M * ‖hatF F a • (1 : Bd X)‖ ≤ _
  rw [norm_smul]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_one_le X)

theorem sym_datL (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (S : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) {Λ : (Fin n → Pt) → (Fin m → Pt)}
    (hΛ : ∀ l a, phase (Λ l) a = phase l (S a)) (l : Quant.Par n) : (datL X hF hs S).sym l = F (Λ (eP (Fin n) l)) • (1 : Bd X) := by
  have h1 := inversion hF.continuous (hF.continuous.integrable_of_hasCompactSupport hs) (Blk.hatF_integrable hF hs) (Λ (eP (Fin n) l))
  rw [h1]
  refine Eq.trans ?_ (integral_smul_const (fun a => hatF F a * Complex.exp (Complex.I * (phase (Λ (eP (Fin n) l)) a : ℂ))) (1 : Bd X))
  have key : ∀ a : Fin m → BPar, Complex.exp (Complex.I * ((⟪l, cL n (S a)⟫_ℝ : ℝ) : ℂ)) • (hatF F a • (1 : Bd X)) = (hatF F a * Complex.exp (Complex.I * (phase (Λ (eP (Fin n) l)) a : ℂ))) • (1 : Bd X) := fun a => by
    rw [inner_cL, hΛ, smul_smul, mul_comm]
  exact integral_congr_ae (Eventually.of_forall fun a => key a)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The motions of the abstract calculus are the motions of the clusters. -/
theorem G_cL {n : ℕ} (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) (a : Fin n → BPar) : (Gam T y L hL).G (cL n a) = T.expoN y L a := by
  rw [Gam, tRep_expo]
  unfold ScalingLimit.expoN
  congr 1
  funext i
  congr 1
  exact congrFun (eA_cL a) i

theorem op_datL {m n : ℕ} {F : (Fin m → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (U : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) (x : T.HH (Fin n)) :
    (datL (T.HH (Fin n)) hF hs U).op (Gam T y L hL) x = ∫ a, hatF F a • T.expoN y L (U a) x := by
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change hatF F a • (Gam T y L hL).G (cL n (U a)) x = _
  rw [G_cL]

theorem comm_datL {m n : ℕ} {F : (Fin m → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (U : (Fin m → BPar) →L[ℝ] (Fin n → BPar)) (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) :
    (datL (T.HH (Fin n)) hF hs U).Comm (Gam T y L hL) := fun p a x => by
  change (hatF F p • (1 : Bd (T.HH (Fin n)))) ((Gam T y L hL).G a x) = (Gam T y L hL).G a ((hatF F p • (1 : Bd (T.HH (Fin n)))) x)
  rw [_root_.smul_apply, _root_.smul_apply, map_smul]; rfl

/-- The numbers of the average. -/
theorem ev_avg (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 0 < L⁻¹ * sig L ∧ 4 * (L⁻¹ * sig L) ≤ ρ ∧ L⁻¹ / L ^ (-(1 / 4000) : ℝ) ≤ c ∧ (L⁻¹ / L ^ (-(1 / 4000) : ℝ)) ^ 2 ≤ c * (L⁻¹ * sig L) := by
  filter_upwards [ev_rpow (4 / ρ) 1 one_pos, ev_rpow c⁻¹ (1 / 2) (by norm_num), ev_rpow c⁻¹ (1 / 2000) (by norm_num)] with L h1 h2 h3
  obtain ⟨hL, h1⟩ := h1
  have h2 := h2.2
  have h3 := h3.2
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at h1
  have hσ0 : 0 < sig L := Real.rpow_pos_of_pos hL0 _
  have hσ1 : sig L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have e1 : L⁻¹ / L ^ (-(1 / 4000) : ℝ) = L ^ (-1 + 1 / 4000 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hL0]; norm_num
  refine ⟨hL, by positivity, ?_, ?_, ?_⟩
  · calc 4 * (L⁻¹ * sig L) ≤ 4 * (L⁻¹ * 1) := by gcongr
      _ = 4 / L := by ring
      _ ≤ ρ := by rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hρ] at h1; linarith
  · rw [e1]
    calc L ^ (-1 + 1 / 4000 : ℝ) ≤ L ^ (-(1 / 2) : ℝ) := rpow_le_rpow_of hL (by norm_num)
      _ = (L ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hL0.le _
      _ ≤ c := inv_le_of_inv_le₀ hc h2
  · rw [e1]
    have e2 : (L ^ (-1 + 1 / 4000 : ℝ)) ^ 2 = L ^ (-2 + 1 / 2000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have e3 : L⁻¹ * sig L = L ^ (-2 + 1 / 2000 : ℝ) * L ^ (1 / 2000 : ℝ) := by
      rw [sig, ← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
    rw [e2, e3]
    have h4 : 1 ≤ c * L ^ (1 / 2000 : ℝ) := by
      calc 1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : 0 < L ^ (-2 + 1 / 2000 : ℝ) := Real.rpow_pos_of_pos hL0 _
    calc L ^ (-2 + 1 / 2000 : ℝ) = L ^ (-2 + 1 / 2000 : ℝ) * 1 := (mul_one _).symm
      _ ≤ L ^ (-2 + 1 / 2000 : ℝ) * (c * L ^ (1 / 2000 : ℝ)) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Vanishing, for one vector.** `Θ` is a cutoff that does not change the vector `u` up to `e₁`. If near every point the symbol of `σ` vanishes, or the energies and momenta are not in the spectrum, or `Θ` vanishes, then `σ` is negligible on `u`. -/
theorem vanish_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n : ℕ) (Y₀ s₀ c₀ Y : ℝ) (hY₀ : 0 < Y₀) (hs₀ : 0 < s₀) (hc₀ : 0 < c₀) (hY : 0 < Y) (hYY : Y₀ < 11 / 10 * Y) {Θ : (Fin n → Pt) → ℂ}
    (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) (hΘs : HasCompactSupport Θ) (M N₁ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (hL : L ≠ 0) (y : Fin n → Plane) (N e₁ : ℝ) (u : T.HH (Fin n)), Lev Em y Y₀ (s₀ * L) (Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * N) N u →
      ‖(datL (T.HH (Fin n)) hΘ hΘs (ContinuousLinearMap.id ℝ _)).op (Gam T y L hL) u - u‖ ≤ e₁ → ∀ σ : Dat (Quant.Par n) (Bd (T.HH (Fin n))), σ.Comm (Gam T y L hL) →
        (∀ l, σ.VanAt l ∨ piE n l ∉ setE n T.m Y ∨ eP (Fin n) l ∉ tsupport Θ) → ‖σ.op (Gam T y L hL) u‖ ≤ C * σ.momN (M + 1) * ((L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) + L ^ (-(N₁ : ℝ))) * N + e₁) := by
  obtain ⟨υ, hυ⟩ := exists_bump (Fin n → E₁)
  obtain ⟨C₁, hC₁, hsm⟩ := smooth_approx Em hIn hω Y₀ s₀ c₀ hY₀ hs₀ hc₀ n N₁ hυ
  obtain ⟨C₂, hC₂, c, hc, hopn⟩ := (qGroup n).opn_avg hυ.smooth hυ.supp 3 M
  set X := T.HH (Fin n) with hX
  set Q : Dat (Quant.Par n) (Bd X) := Dat.ofLin X (gE n T.m_pos hY) (etaE n) with hQd
  set Th : Dat (Quant.Par n) (Bd X) := datL X hΘ hΘs (ContinuousLinearMap.id ℝ _) with hTh
  set q := Q.momN (M + 1) with hq
  set t := Th.momN (M + 1) with ht
  have hq0 : 0 ≤ q := Q.momN_nonneg _
  have ht0 : 0 ≤ t := Th.momN_nonneg _
  refine ⟨q * t * C₁ + C₂ * (q * t) * C₁ + q, by positivity, ?_⟩
  filter_upwards [hsm, ev_avg (qGroup n).ρ c (qGroup n).ρ_spec.1 hc] with L hsm hnum hL y N e₁ u hu he₁ σ hσ hdis
  obtain ⟨hL1, hs0, k1, k2, k3⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  set Γ := Gam T y L hL with hΓ
  obtain ⟨v', hv1, hv2⟩ := hsm hL y N u hu
  set s := L⁻¹ * sig L with hsd
  set θ := L ^ (-(1 / 4000) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hL0 _
  set A := σ.momN (M + 1) with hA
  have hA0 : 0 ≤ A := σ.momN_nonneg _
  have hσ0 : σ.momN 0 ≤ A := σ.momN_mono (Nat.zero_le _)
  have hQ0 : Q.momN 0 ≤ q := Q.momN_mono (Nat.zero_le _)
  have hT0 : Th.momN 0 ≤ t := Th.momN_mono (Nat.zero_le _)
  set τ : Fin 3 → Dat (Quant.Par n) (Bd X) := ![σ, Q, Th] with hτ
  have hop : ∀ x, Dat.opn Γ τ x = σ.op Γ (Q.op Γ (Th.op Γ x)) := fun x => rfl
  have hprod : ∀ k, ∏ i, (τ i).momN k = σ.momN k * Q.momN k * Th.momN k := fun k => by rw [Fin.prod_univ_three]; rfl
  have hcomm : ∀ i, (τ i).Comm Γ := fun i => by
    fin_cases i
    · exact hσ
    · exact Dat.comm_ofLin _ _ Γ
    · exact comm_datL hΘ hΘs _ y L hL
  have hvan : ∀ l, ∃ i, (τ i).VanAt l := fun l => by
    rcases hdis l with h | h | h
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      have h1 : ∀ᶠ l' in nhds l, piE n l' ∉ setE n T.m Y := ((setE_closed n T.m Y).isOpen_compl.preimage (piE n).continuous).mem_nhds h
      filter_upwards [h1] with l' hl'
      change (Dat.ofLin X (gE n T.m_pos hY) (etaE n)).sym l' = 0
      rw [Dat.sym_ofLin, symE]
      have : chiE n T.m Y (piE n l') = 0 := by by_contra hne; exact hl' (chiE_supp T.m_pos hY hne)
      rw [this, Complex.ofReal_zero, zero_smul]
    · refine ⟨2, ?_⟩
      have hce : Continuous (eP (Fin n)) := (eP (Fin n)).toLinearMap.continuous_of_finiteDimensional
      have h1 : ∀ᶠ l' in nhds l, eP (Fin n) l' ∉ tsupport Θ := ((isClosed_tsupport Θ).isOpen_compl.preimage hce).mem_nhds h
      filter_upwards [h1] with l' hl'
      change (datL X hΘ hΘs (ContinuousLinearMap.id ℝ _)).sym l' = 0
      rw [sym_datL X hΘ hΘs (ContinuousLinearMap.id ℝ _) (Λ := id) (fun l a => rfl), id, image_eq_zero_of_notMem_tsupport hl', zero_smul]
  -- the product of the three operators
  have b1 : ‖Dat.opn Γ τ u‖ ≤ (q * t * C₁ + C₂ * (q * t) * C₁) * A * ((L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) + L ^ (-(N₁ : ℝ))) * N) := by
    have e1 : Dat.opn Γ τ u = Dat.opn Γ τ (u - Γ.avg υ s v') + Dat.opn Γ τ (Γ.avg υ s v') := by rw [Dat.opn_sub]; abel
    have h1 : ‖Dat.opn Γ τ (u - Γ.avg υ s v')‖ ≤ (A * q * t) * (C₁ * L ^ (-(N₁ : ℝ)) * N) := by
      refine (Dat.norm_opn_le Γ τ _).trans ?_
      rw [hprod]
      have := Q.momN_nonneg 0
      have := Th.momN_nonneg 0
      gcongr
    have h2 : ‖Dat.opn Γ τ (Γ.avg υ s v')‖ ≤ C₂ * θ ^ (M + 1) * (A * q * t) * (C₁ * N) := by
      refine (hopn s L⁻¹ θ hs0 (inv_pos.2 hL0) hθ0 k1 k2 k3 X Γ v' τ hcomm hvan).trans ?_
      rw [hprod]
      gcongr
    have e2 : θ ^ (M + 1) = L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    rw [e2] at h2
    set a := L ^ (-(((M + 1 : ℕ) : ℝ) / 4000))
    set b := L ^ (-(N₁ : ℝ))
    have ha : 0 ≤ a := Real.rpow_nonneg hL0.le _
    have hb : 0 ≤ b := Real.rpow_nonneg hL0.le _
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have g1 : 0 ≤ q * t * C₁ * A * (a * N) := by positivity
    have g2 : 0 ≤ C₂ * (q * t) * C₁ * A * (b * N) := by positivity
    nlinarith
  have b2 : ‖σ.op Γ (Q.op Γ (Th.op Γ u) - u)‖ ≤ A * (q * e₁) := by
    refine ((σ.op Γ).le_opNorm _).trans (mul_le_mul ((σ.norm_op_le Γ).trans hσ0) ?_ (norm_nonneg _) hA0)
    have e1 : Q.op Γ (Th.op Γ u) - u = Q.op Γ (Th.op Γ u - u) := by
      rw [map_sub]
      congr 1
      exact (cutE_id y L hL hY hYY hu.occ hu.en).symm
    rw [e1]
    exact ((Q.op Γ).le_opNorm _).trans (mul_le_mul ((Q.norm_op_le Γ).trans hQ0) he₁ (norm_nonneg _) hq0)
  have e3 : σ.op Γ u = Dat.opn Γ τ u - σ.op Γ (Q.op Γ (Th.op Γ u) - u) := by rw [hop, map_sub]; abel
  rw [e3]
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have he0 : 0 ≤ e₁ := (norm_nonneg _).trans he₁
  set B := (L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) + L ^ (-(N₁ : ℝ))) * N with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ L ^ (-(((M + 1 : ℕ) : ℝ) / 4000)) := Real.rpow_nonneg hL0.le _
    have : 0 ≤ L ^ (-(N₁ : ℝ)) := Real.rpow_nonneg hL0.le _
    positivity
  have g1 : 0 ≤ (q * t * C₁ + C₂ * (q * t) * C₁) * A * e₁ := by positivity
  have g2 : 0 ≤ q * A * B := by positivity
  nlinarith

end

end IsingCompleteness.Merge
