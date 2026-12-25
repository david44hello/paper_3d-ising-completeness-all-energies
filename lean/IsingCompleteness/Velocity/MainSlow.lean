-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainState
public import IsingCompleteness.Velocity.MainSpread

/-!
# Particle states are slow

Lemma 5.19: a particle state is slow in the sense of `IsSlow` (Slow/Split.lean), with the constant `c₀ = 1`.

The proof: on one mass shell `e^{-itH}` is a superposition of translations (`exists_wave`), the translates of a strongly localized vector are states on balls of radius `t^{1/2}` (`strong_states`), and on such a ball `η_{ε t}` vanishes, so
the operator is exponentially small by `Calculus.far`. The superposition costs a power of `t` only.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

section op
variable {P : CalcParam} (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ}

/-- `Op_t(η_{ε t})` on `ℋ`. -/
noncomputable def slowOp (Z : Cut) (ε t : ℝ) : T.H →L[ℂ] T.Fam Idx.one :=
  (𝒞.op t (ballReg (4 * t ^ (1 + P.δ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ))).comp T.toFam.toContinuousLinearMap

lemma slowOp_apply (Z : Cut) (ε t : ℝ) (u : T.H) : slowOp 𝒞 Z ε t u = 𝒞.op t (ballReg (4 * t ^ (1 + P.δ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) (T.toFam u) := rfl

lemma eps_le (h : CutFits Z P c C) {ε : ℝ} (hε₂ : P.ε₂ ≤ 1 * c * ε) : P.ε₀ ≤ c * min 1 ε := by
  have h1 := P.ε₀_small
  have h2 := P.ε₀_pos
  have h3 := h.sep
  have h4 := h.c_pos
  rcases le_total 1 ε with h5 | h5
  · rw [min_eq_left h5]; linarith
  · rw [min_eq_right h5]; linarith

/-- The operators are bounded, uniformly in the time. -/
lemma slowOp_bound (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₂ : P.ε₂ ≤ 1 * c * ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℝ in atTop, ∀ u : T.H, ‖slowOp 𝒞 Z ε t u‖ ≤ M * ‖u‖ := by
  obtain ⟨K, t₁, ht₁, hK⟩ := spread_isSym h hε (eps_le h hε₂)
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.norm_le K
  obtain ⟨L₂, h2⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨1 + |C₁|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t₁, eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop 1, eventually_cell P.δ 4] with t a1 a2 a3 a4 a5 u
  have ht0 : 0 < t := one_pos.trans_le a4
  have hcell : IsCell t (ballReg (4 * t ^ (1 + P.δ))) := fun w => ⟨fun _ => 0, fun z hz => le_trans hz a5⟩
  have hsup : Sym.SupLE P (Sym.diag (I := Idx.one) fun _ n _ l => ((Z.spread (ε * t) l : ℝ) : ℂ)) 1 :=
    supLE_diag_one (fun n l => ((Z.spread (ε * t) l : ℝ) : ℂ)) fun n l _ => by
      have h3 := spread_mem (Z := Z) (mul_pos hε ht0) l
      rw [Complex.norm_real, Real.norm_of_nonneg h3.1]; exact h3.2
  have h4 := h1 t a2 Idx.one Idx.one _ 1 1 _ (hK t a1 Idx.one) hcell (h2 t a3 Idx.one _ _ hcell) hsup
  have h5 : t ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos a4 (by linarith [P.δ_pos])
  have h6 : 0 ≤ t ^ (-(P.δ / 4)) := by positivity
  rw [slowOp_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h4 _).trans ?_
  rw [norm_toFam]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith [le_abs_self C₁, abs_nonneg C₁]

/-- The Euclidean norm and the distance in the plane. -/
lemma norm_le_dist (x y : Graf.V2) {s : ℝ} (h : dist (toPlane x) (toPlane y) ≤ s) : ‖x - y‖ ≤ 3 / 2 * s := by
  have hs : 0 ≤ s := dist_nonneg.trans h
  rw [toPlane, toPlane, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg s]

/-- **States on small balls are not spread**: on a ball of radius `t^{1/2}` the operator is smaller than every power, here the fifth. -/
lemma slowOp_state (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₂ : P.ε₂ ≤ 1 * c * ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in atTop, ∀ (z : Plane) (x : T.H) (Y' q : ℝ), dist z 0 ≤ t ^ (1 + P.δ) → Y' ≤ P.Y →
    IsState Em 1 t Y' q (fun _ => discAt z (t ^ (1 / 2 : ℝ)) : Reg Idx.one) (T.toFam x) → ‖slowOp 𝒞 Z ε t x‖ ≤ D * q * t ^ (-(5 : ℝ)) := by
  obtain ⟨K, t₁, ht₁, hK⟩ := spread_isSym h hε (eps_le h hε₂)
  obtain ⟨L₂, h2⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨c', hc', C₁, L₁, h1⟩ := 𝒞.far K 1 one_pos
  obtain ⟨C₃, L₃, h3⟩ := 𝒞.region K 1 one_pos 5
  have hcε : 0 < c * ε := mul_pos h.c_pos hε
  have hexp : ∀ᶠ t : ℝ in atTop, Real.exp (-(c' * t ^ (1 / 20 : ℝ))) ≤ t ^ (-(5 : ℝ)) := by
    have e1 := (isLittleO_exp_neg_mul_rpow_atTop hc' (-100)).comp_tendsto (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num))
    filter_upwards [e1.bound one_pos, eventually_ge_atTop 0] with t ht h0
    simp only [Function.comp] at ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), one_mul, ← Real.rpow_mul h0, neg_mul] at ht
    refine ht.trans (le_of_eq ?_)
    norm_num
  refine ⟨|C₁| + |C₃|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t₁, eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop L₃, eventually_ge_atTop 1, eventually_cell P.δ 4, eventually_cell (-(1 / 2)) 1, hexp,
    (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).eventually_gt_atTop (12 / (c * ε))] with t a1 a2 a3 a4 a5 a6 a7 a8 a9 z x Y' q hz hY' hst
  have ht0 : 0 < t := one_pos.trans_le a5
  have hq : 0 ≤ q := (norm_nonneg _).trans hst.norm
  have hhalf : (1 + -(1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf, one_mul] at a7
  have hcell : IsCell t (ballReg (4 * t ^ (1 + P.δ))) := fun w => ⟨fun _ => 0, fun z hz => le_trans hz a6⟩
  have hcell' : IsCell t (fun _ => discAt z (t ^ (1 / 2 : ℝ)) : Reg Idx.one) := fun w => ⟨fun _ => z, fun x hx => le_trans hx a7⟩
  have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
  have hle : t ^ (1 / 2 : ℝ) ≤ t ^ (1 + P.δ) := Real.rpow_le_rpow_of_exponent_le a5 (by linarith [P.δ_pos])
  have hsub : discAt z (t ^ (1 / 2 : ℝ)) ⊆ disc (4 * t ^ (1 + P.δ)) := fun x hx => by
    have b1 : dist x.2 z ≤ t ^ (1 / 2 : ℝ) := hx
    have b2 : 0 ≤ t ^ (1 + P.δ) := by positivity
    exact (dist_triangle _ z _).trans (by linarith)
  have hst' : IsState Em 1 t Y' q (ballReg (4 * t ^ (1 + P.δ))) (T.toFam x) :=
    { occupied := hst.occupied
      energy := hst.energy
      norm := hst.norm
      summable := by
        have : Finite Idx.one.W := inferInstanceAs (Finite Unit)
        exact Summable.of_finite
      tail := (tailSq_toFam Em (ballReg (4 * t ^ (1 + P.δ))) x).le.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_KE_mono (ω := ω) (S := S) hsub _) 2).trans
        ((tailSq_toFam Em (fun _ => discAt z (t ^ (1 / 2 : ℝ))) x).ge.trans hst.tail)) }
  have hsym := hK t a1 Idx.one
  have e1 := h1 t a2 Idx.one Idx.one _ 1 _ (T.toFam x) Y' q hsym hcell' (h2 t a3 Idx.one _ _ hcell') hY' hst fun w w' n o o' l hl hin => by
    refine (diag_one_apply (fun n l => ((Z.spread (ε * t) l : ℝ) : ℂ)) w w' n o o' l).trans ?_
    split_ifs
    · have b0 : ∀ i, dist (toPlane (l i).2.2) z ≤ 𝒞.r₀ * t + t ^ (1 / 2 : ℝ) := fun i => by
        obtain ⟨y, hy, hy'⟩ := hin i
        have b1 : dist y z ≤ t ^ (1 / 2 : ℝ) := hy
        exact (dist_triangle _ y _).trans (add_le_add hy' b1)
      have b2 : 12 < c * ε * t ^ (1 / 2 : ℝ) := by
        have := (div_lt_iff₀ hcε).1 a9; linarith
      have b3 : 12 * t ^ (1 / 2 : ℝ) < c * ε * t := by
        have b4 : 0 < t ^ (1 / 2 : ℝ) := by positivity
        calc 12 * t ^ (1 / 2 : ℝ) < c * ε * t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right b2 b4
          _ = c * ε * t := by rw [mul_assoc, hsq]
      have b5 : 4 * 𝒞.r₀ ≤ c * ε := by have := 𝒞.r₀_small; have := P.ε₀_small; linarith
      have b6 : 4 * 𝒞.r₀ * t ≤ c * ε * t := mul_le_mul_of_nonneg_right b5 ht0.le
      rw [spread_eq_zero h (mul_pos hε ht0) hl fun i j => ?_, Complex.ofReal_zero]
      refine (norm_le_dist _ _ ((dist_triangle_right _ _ z).trans (add_le_add (b0 i) (b0 j)))).trans_lt ?_
      nlinarith
    · rfl
  have e2 := h3 t a4 Idx.one Idx.one _ 1 _ _ (T.toFam x) Y' q hsym hcell' hcell (h2 t a3 Idx.one _ _ hcell') (h2 t a3 Idx.one _ _ hcell) hY' hst hst'
  rw [slowOp_apply]
  have e3 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e3] at e2
  have ht5 : 0 ≤ t ^ (-(5 : ℝ)) := by positivity
  have e4 : C₁ * 1 * q * Real.exp (-(c' * t ^ (1 / 20 : ℝ))) ≤ |C₁| * q * t ^ (-(5 : ℝ)) := by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) a8 (Real.exp_pos _).le (by positivity)
  have e5 : C₃ * 1 * q * t ^ (-(5 : ℝ)) ≤ |C₃| * q * t ^ (-(5 : ℝ)) := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq) ht5
  have e6 := norm_sub_norm_le (𝒞.op t (ballReg (4 * t ^ (1 + P.δ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) (T.toFam x)) (𝒞.op t (fun _ => discAt z (t ^ (1 / 2 : ℝ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) (T.toFam x))
  rw [norm_sub_rev] at e6
  have e7 : (|C₁| + |C₃|) * q * t ^ (-(5 : ℝ)) = |C₁| * q * t ^ (-(5 : ℝ)) + |C₃| * q * t ^ (-(5 : ℝ)) := by ring
  rw [e7]
  linarith [e1.trans e4, e2.trans e5]

/-- The decay of a wave packet with a weight that can be integrated. -/
lemma wave_weight {G : ℝ → Graf.V2 → ℂ} (hG : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ m * ((1 + ‖b‖) ^ 3 * ‖G t b‖) ≤ D * t ^ (m + 3) := by
  obtain ⟨C₁, h1, h1'⟩ := hG m
  obtain ⟨C₂, h2, h2'⟩ := hG (m + 3)
  refine ⟨4 * (C₁ + C₂), by positivity, fun t ht b => ?_⟩
  have hb := norm_nonneg b
  have hg := norm_nonneg (G t b)
  have e1 : (1 + ‖b‖) ^ 3 ≤ 4 * (1 + ‖b‖ ^ 3) := by nlinarith [mul_nonneg (sq_nonneg (1 - ‖b‖)) (by linarith : 0 ≤ 1 + ‖b‖)]
  have e2 : t ^ m ≤ t ^ (m + 3) := pow_le_pow_right₀ ht (by omega)
  calc ‖b‖ ^ m * ((1 + ‖b‖) ^ 3 * ‖G t b‖) ≤ ‖b‖ ^ m * (4 * (1 + ‖b‖ ^ 3) * ‖G t b‖) := by gcongr
    _ = 4 * (‖b‖ ^ m * ‖G t b‖ + ‖b‖ ^ (m + 3) * ‖G t b‖) := by ring
    _ ≤ 4 * (C₁ * t ^ m + C₂ * t ^ (m + 3)) := by have := h1' t ht b; have := h2' t ht b; linarith
    _ ≤ 4 * (C₁ * t ^ (m + 3) + C₂ * t ^ (m + 3)) := by gcongr
    _ = _ := by ring

/-- **The superposition.** The operator is small on the superposition of the translates of a strongly localized vector. -/
lemma slowOp_wave (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₂ : P.ε₂ ≤ 1 * c * ε) {y : ℝ} (hy : y ≤ P.Y) {x : T.H} (hx : Strong Em y x)
    {G : ℝ → Graf.V2 → ℂ} (hGi : ∀ t, Integrable (G t)) (hG : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) :
    Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (∫ b, G t b • T.U (sp b) x)‖) atTop (nhds 0) := by
  obtain ⟨M, hM0, hM⟩ := slowOp_bound 𝒞 h hε hε₂
  obtain ⟨D, hD0, hD⟩ := slowOp_state 𝒞 h hε hε₂
  obtain ⟨q, hq0, hst⟩ := strong_states Em hIn hω hx
  have hδ := P.δ_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (4 / P.δ)
  have hm' : 4 ≤ P.δ * m := by rw [div_le_iff₀ hδ] at hm; linarith
  obtain ⟨D₀, hD₀, h0⟩ := wave_weight hG 0
  obtain ⟨Dm, hDm, h1⟩ := wave_weight hG m
  have hJ : Integrable (fun b : Graf.V2 => (1 + ‖b‖) ^ (-(3 : ℝ))) := integrable_one_add_norm (by simp; norm_num)
  set Λ : ℝ := D₀ * (D * q) + Dm * (M * ‖x‖) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hlim : Tendsto (fun t : ℝ => Λ * (∫ b : Graf.V2, (1 + ‖b‖) ^ (-(3 : ℝ))) * t ^ (-(1 : ℝ))) atTop (nhds (Λ * (∫ b : Graf.V2, (1 + ‖b‖) ^ (-(3 : ℝ))) * 0)) := (tendsto_rpow_neg_atTop one_pos).const_mul _
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [hM, hD, hst, eventually_ge_atTop 1] with t a1 a2 a3 a4
  have ht0 : 0 < t := one_pos.trans_le a4
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_sup T (hGi t) x)]
  have key : ∀ b, ‖slowOp 𝒞 Z ε t (G t b • T.U (sp b) x)‖ ≤ Λ * t ^ (-(1 : ℝ)) * (1 + ‖b‖) ^ (-(3 : ℝ)) := by
    intro b
    have hb := norm_nonneg b
    have hb1 : 0 < (1 + ‖b‖) ^ 3 := by positivity
    have hg := norm_nonneg (G t b)
    have ht1 : 0 ≤ t ^ (-(1 : ℝ)) := by positivity
    rw [map_smul, norm_smul]
    have e0 : (1 + ‖b‖) ^ (-(3 : ℝ)) = ((1 + ‖b‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [e0, ← div_eq_mul_inv, le_div_iff₀ hb1]
    by_cases hfar : ‖b‖ ≤ t ^ (1 + P.δ)
    · have b1 : dist ((b 0, b 1) : Plane) 0 ≤ t ^ (1 + P.δ) := by
        rw [dist_zero_right, Prod.norm_def]
        exact (max_le (PiLp.norm_apply_le b 0) (PiLp.norm_apply_le b 1)).trans hfar
      have b2 := a2 _ _ y q b1 hy (a3 b)
      have b3 := h0 t a4 b
      rw [pow_zero, one_mul, zero_add] at b3
      have b4 : t ^ 3 * t ^ (-(5 : ℝ)) ≤ t ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_le a4 (by norm_num)
      calc ‖G t b‖ * ‖slowOp 𝒞 Z ε t (T.U (sp b) x)‖ * (1 + ‖b‖) ^ 3 = ((1 + ‖b‖) ^ 3 * ‖G t b‖) * ‖slowOp 𝒞 Z ε t (T.U (sp b) x)‖ := by ring
        _ ≤ (D₀ * t ^ 3) * (D * q * t ^ (-(5 : ℝ))) := mul_le_mul b3 b2 (norm_nonneg _) (by positivity)
        _ = D₀ * (D * q) * (t ^ 3 * t ^ (-(5 : ℝ))) := by ring
        _ ≤ D₀ * (D * q) * t ^ (-(1 : ℝ)) := by gcongr
        _ ≤ Λ * t ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right (by rw [hΛ]; have : 0 ≤ Dm * (M * ‖x‖) := by positivity
                                                                 linarith) ht1
    · have b1 := a1 (T.U (sp b) x)
      rw [T.U_norm] at b1
      have b2 := h1 t a4 b
      have hR : 0 < t ^ (1 + P.δ) := by positivity
      have b3 : (t ^ (1 + P.δ)) ^ m * ((1 + ‖b‖) ^ 3 * ‖G t b‖) ≤ Dm * t ^ (m + 3) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (not_le.1 hfar).le m) (by positivity)).trans b2
      have b4 : t ^ (m + 3) ≤ (t ^ (1 + P.δ)) ^ m * t ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (1 + P.δ)) m, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_natCast t (m + 3)]
        refine Real.rpow_le_rpow_of_exponent_le a4 ?_
        push_cast
        nlinarith
      have b5 : (1 + ‖b‖) ^ 3 * ‖G t b‖ ≤ Dm * t ^ (-(1 : ℝ)) := by
        have b6 : 0 < (t ^ (1 + P.δ)) ^ m := by positivity
        refine le_of_mul_le_mul_left ?_ b6
        calc _ ≤ Dm * t ^ (m + 3) := b3
          _ ≤ Dm * ((t ^ (1 + P.δ)) ^ m * t ^ (-(1 : ℝ))) := by gcongr
          _ = _ := by ring
      calc ‖G t b‖ * ‖slowOp 𝒞 Z ε t (T.U (sp b) x)‖ * (1 + ‖b‖) ^ 3 = ((1 + ‖b‖) ^ 3 * ‖G t b‖) * ‖slowOp 𝒞 Z ε t (T.U (sp b) x)‖ := by ring
        _ ≤ (Dm * t ^ (-(1 : ℝ))) * (M * ‖x‖) := mul_le_mul b5 b1 (norm_nonneg _) (by positivity)
        _ = Dm * (M * ‖x‖) * t ^ (-(1 : ℝ)) := by ring
        _ ≤ Λ * t ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right (by rw [hΛ]; have : 0 ≤ D₀ * (D * q) := by positivity
                                                                 linarith) ht1
  refine (norm_integral_le_of_norm_le (hJ.const_mul _) (Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **Eigenvectors of the mass operator are not spread at late times.** -/
lemma slowOp_shell (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₂ : P.ε₂ ≤ 1 * c * ε) {y μ : ℝ} (hy : 2 * y ≤ P.Y) (hμ : 0 < μ) {u : T.H}
    (hu : T.E {k | mass k ∈ ({μ} : Set ℝ)} u = u) (hE : T.spec u {k | y < k.2.2} = 0) : Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by
  have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
  have hvac : ⟪T.vac, u⟫_ℂ = 0 := by
    have h1 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine HR.E_eq_zero T hmeas ?_
      rw [spec_vac, Measure.dirac_apply' _ hmeas]
      have h2 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h3 => hμ.ne (HR.mass_zero.symm.trans h3)
      exact Set.indicator_of_notMem h2 _
    rw [← hu, ← T.E_symm _ hmeas, h1, inner_zero_left]
  have hEae : ∀ᵐ k ∂(T.spec u), ¬ y < k.2.2 := measure_eq_zero_iff_ae_notMem.1 hE
  by_cases hu0 : u = 0
  · simp [hu0]
  have hym : T.m ≤ y := by
    by_contra hlt
    have h1 : ∀ᵐ k ∂(T.spec u), False := by
      filter_upwards [hEae, ae_gap hvac] with k a1 a2
      exact hlt (a2.trans (not_lt.1 a1))
    have h2 : T.spec u Set.univ = 0 := by
      have := ae_iff.1 h1
      simpa using this
    have h3 := HR.spec_univ T u
    rw [measureReal_def, h2, ENNReal.toReal_zero] at h3
    exact hu0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.symm))
  have hy0 : 0 < y := T.m_pos.trans_le hym
  obtain ⟨G, hGi, -, hGd, hG1, hG2⟩ := exists_wave hμ y
  have hshell : ∀ᵐ k ∂(T.spec u), mass k = μ := by
    have h1 : T.spec u {k | mass k ∈ ({μ} : Set ℝ)}ᶜ = 0 := HR.spec_null_of_fix T hmeas hu disjoint_compl_right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with k hk
    exact not_not.1 hk
  have hevol : ∀ t, ∫ b, G t b • T.U (sp b) u = T.U (0, 0, -t) u := fun t => by
    refine sup_eq T (hGi t) t u ?_
    filter_upwards [hEae, hshell, TraceclassAux.energy_nonneg T u] with k a1 a2 a3
    have b1 : 0 < k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
      by_contra hle
      have : mass k = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hle)
      exact hμ.ne' (a2.symm.trans this)
    have b2 : μ ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by rw [← a2]; exact Real.sq_sqrt b1.le
    have b3 : omega μ (k.1, k.2.1) = k.2.2 := by
      unfold omega
      rw [b2]
      have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) + (k.1, k.2.1).1 ^ 2 + (k.1, k.2.1).2 ^ 2 = k.2.2 ^ 2 := by simp only; ring
      rw [this, Real.sqrt_sq a3]
    rw [hG2 t k, b3]
    have b4 := not_lt.1 a1
    nlinarith
  obtain ⟨M, hM0, hM⟩ := slowOp_bound 𝒞 h hε hε₂
  refine Metric.tendsto_nhds.2 fun e he => ?_
  have hη : 0 < e / (2 * (M + 1)) := by positivity
  obtain ⟨x, hx, hux⟩ := exists_strong Em hIn.lattice hω (fun B hB => by
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := Unit) 1 one_pos B hB
    exact ⟨Q, hQ⟩) hvac hym hE hη
  have hw := slowOp_wave 𝒞 hIn.lattice hω h hε hε₂ hy hx hGi hGd
  filter_upwards [hM, hw.eventually_lt_const (half_pos he)] with t a1 a2
  rw [dist_zero_right, norm_norm, ← hevol t]
  have h1 : ∫ b, G t b • T.U (sp b) u = (∫ b, G t b • T.U (sp b) (u - x)) + ∫ b, G t b • T.U (sp b) x := by
    rw [← integral_add (integrable_sup T (hGi t) _) (integrable_sup T (hGi t) _)]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [map_sub, smul_sub, sub_add_cancel]
  rw [h1, map_add]
  have h2 := (a1 (∫ b, G t b • T.U (sp b) (u - x))).trans (mul_le_mul_of_nonneg_left ((norm_sup_le T (hGi t) (hG1 t) (u - x)).trans hux) hM0)
  have h3 : M * (e / (2 * (M + 1))) ≤ e / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith [norm_add_le (slowOp 𝒞 Z ε t (∫ b, G t b • T.U (sp b) (u - x))) (slowOp 𝒞 Z ε t (∫ b, G t b • T.U (sp b) x))]

/-- The vectors that are not spread at late times form a closed subspace. -/
lemma slow_closed (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₂ : P.ε₂ ≤ 1 * c * ε) : ∃ D : Submodule ℂ T.H, IsClosed (D : Set T.H) ∧
    ∀ u, u ∈ D ↔ Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by
  obtain ⟨M, hM0, hM⟩ := slowOp_bound 𝒞 h hε hε₂
  let D : Submodule ℂ T.H :=
    { carrier := {u | Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖) atTop (nhds 0)}
      add_mem' := fun {u v} hu hv => by
        have h1 : Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖ + ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) v)‖) atTop (nhds 0) := by simpa using Tendsto.add hu hv
        exact squeeze_zero (fun t => norm_nonneg _) (fun t => by rw [map_add, map_add]; exact norm_add_le _ _) h1
      zero_mem' := by simp
      smul_mem' := fun a u hu => by
        have h1 : Tendsto (fun t : ℝ => ‖a‖ * ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by simpa using Tendsto.const_mul ‖a‖ hu
        exact h1.congr fun t => by rw [map_smul, map_smul, norm_smul] }
  refine ⟨D, isClosed_of_closure_subset fun u hu => ?_, fun u => Iff.rfl⟩
  change Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) u)‖) atTop (nhds 0)
  refine Metric.tendsto_nhds.2 fun e he => ?_
  have hη : 0 < e / (2 * (M + 1)) := by positivity
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu _ hη
  have hv' : Tendsto (fun t : ℝ => ‖slowOp 𝒞 Z ε t (T.U (0, 0, -t) v)‖) atTop (nhds 0) := hv
  filter_upwards [hM, hv'.eventually_lt_const (half_pos he)] with t a1 a2
  rw [dist_zero_right, norm_norm]
  have h1 : T.U (0, 0, -t) u = T.U (0, 0, -t) (u - v) + T.U (0, 0, -t) v := by rw [← map_add, sub_add_cancel]
  rw [h1, map_add]
  have h2 := a1 (T.U (0, 0, -t) (u - v))
  rw [T.U_norm] at h2
  rw [dist_eq_norm] at huv
  have h3 : M * ‖u - v‖ ≤ e / 2 := by
    refine (mul_le_mul_of_nonneg_left huv.le hM0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith [norm_add_le (slowOp 𝒞 Z ε t (T.U (0, 0, -t) (u - v))) (slowOp 𝒞 Z ε t (T.U (0, 0, -t) v))]

end op

/-- **Lemma 5.19, first part: particle states are slow**, with the constant `c₀ = 1`. -/
theorem particle_isSlow_aux (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {x : T.H} (hx : x ∈ T.particles)
    (hE : ∃ y : ℝ, T.spec x {k | y < k.2.2} = 0) : IsSlow 𝒦 1 x := by
  obtain ⟨y, hy⟩ := hE
  refine ⟨?_, y, hy, fun ε hε Z P hP c C h hY hε₂ => ?_⟩
  · -- particle states are orthogonal to the vacuum
    have h1 : T.particles ≤ (ℂ ∙ T.vac)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (Submodule.isClosed_orthogonal _)
      have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
      have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hu', ← T.E_symm _ hmeas]
      have h2 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
        refine HR.E_eq_zero T hmeas ?_
        rw [spec_vac, Measure.dirac_apply' _ hmeas]
        have h3 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h4 => (ne_of_lt (show (0 : ℝ) < μ from hμ)) (HR.mass_zero.symm.trans h4)
        exact Set.indicator_of_notMem h3 _
      rw [h2, inner_zero_left]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx)
  · obtain ⟨D, hD, hmem⟩ := slow_closed (𝒦 P hP) h hε hε₂
    have hA : MeasurableSet {k : Vec3 | k.2.2 ≤ y} := measurableSet_le (by fun_prop) measurable_const
    have h1 : T.particles ≤ D.comap (T.E {k : Vec3 | k.2.2 ≤ y}).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (hD.preimage (T.E {k : Vec3 | k.2.2 ≤ y}).continuous)
      have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
      refine (hmem _).2 (slowOp_shell (𝒦 P hP) hIn hω h hε hε₂ (y := y) (μ := μ) ?_ hμ ?_ ?_)
      · have hY0 := P.m_pos.trans_le P.Y_large
        linarith
      · change T.E {k | mass k ∈ ({μ} : Set ℝ)} (T.E {k : Vec3 | k.2.2 ≤ y} u) = T.E {k : Vec3 | k.2.2 ≤ y} u
        rw [HR.E_comm T (HR.measurable_shell μ) hA, hu']
      · change T.spec (T.E {k : Vec3 | k.2.2 ≤ y} u) {k | y < k.2.2} = 0
        rw [HR.spec_E_apply T hA (measurableSet_lt measurable_const (by fun_prop))]
        have h2 : {k : Vec3 | y < k.2.2} ∩ {k : Vec3 | k.2.2 ≤ y} = ∅ := Set.eq_empty_of_forall_notMem fun k hk => lt_irrefl _ (lt_of_lt_of_le (show y < k.2.2 from hk.1) (show k.2.2 ≤ y from hk.2))
        rw [h2, measure_empty]
    have h3 : T.E {k : Vec3 | k.2.2 ≤ y} x = x := HR.E_fix T hA (measure_mono_null (fun k (hk : ¬ k.2.2 ≤ y) => show y < k.2.2 from not_le.1 hk) hy)
    have h4 : T.E {k : Vec3 | k.2.2 ≤ y} x ∈ D := h1 hx
    rw [h3] at h4
    exact (hmem x).1 h4

end IsingCompleteness.VelMain
