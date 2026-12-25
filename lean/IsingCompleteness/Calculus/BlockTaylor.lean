-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import IsingCompleteness.Hilbert.Strip

/-!
# Smooth averages over a one-parameter group

`smo V k = ∫ G_k(u) V(u) du`, where `G_0` is a Schwartz function with `∫ G_0(u) e^{iuk} du = 1` for `|k| ≤ 1` and `G_{k+1} = -G_k'`. A vector that `smo V 0` does not change has a Taylor expansion, `V(r) x = ∑ r^k / k! smo V k x + O(r^M)`.
This replaces the smooth vectors of Lemma 5.6 of the paper. Products of several groups are expanded one after the other.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap FourierTransform
open MeasureTheory Filter

namespace Blk

/-! ### The functions -/

/-- A Schwartz function whose transform is one on `[-1, 1]`. -/
theorem exists_g0 : ∃ g : 𝓢(ℝ, ℂ), ∀ k : ℝ, |k| ≤ 1 → ∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ)) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : HasCompactSupport fun x => ((b x : ℝ) : ℂ) := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun x => ((b x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  let χ : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hc
  refine ⟨𝓕 χ, fun k hk => ?_⟩
  have h1 : 𝓕⁻ (𝓕 χ) = χ := FourierTransform.fourierInv_fourier_eq χ
  have h2 : (𝓕⁻ (𝓕 χ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) (k / (2 * Real.pi)) = 1 := by
    rw [h1]
    change ((b (k / (2 * Real.pi)) : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (a := 2 * Real.pi) (by positivity)]
    change |k| / (2 * Real.pi) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  have h3 : ⟪t, k / (2 * Real.pi)⟫_ℝ = k / (2 * Real.pi) * t := by simp
  rw [h3, mul_comm]
  congr 2
  field_simp

/-- The functions `G_k`. -/
noncomputable def gg : ℕ → 𝓢(ℝ, ℂ)
  | 0 => exists_g0.choose
  | k + 1 => -(SchwartzMap.derivCLM ℝ ℂ (gg k))

theorem gg_one (k : ℝ) (hk : |k| ≤ 1) : ∫ t, gg 0 t * Complex.exp (Complex.I * (t * k : ℝ)) = 1 := exists_g0.choose_spec k hk

theorem gg_deriv (k : ℕ) (x : ℝ) : HasDerivAt (gg k) (-(gg (k + 1) x)) x := by
  have h1 : gg (k + 1) x = -(deriv (gg k) x) := by
    change (-(SchwartzMap.derivCLM ℝ ℂ (gg k))) x = _
    rw [SchwartzMap.neg_apply, SchwartzMap.derivCLM_apply]
  rw [h1, neg_neg]
  exact (gg k).differentiableAt.hasDerivAt

theorem gg_int (k : ℕ) : Integrable (gg k) := (gg k).integrable

/-- The mass of `G_k`. -/
noncomputable def cG (k : ℕ) : ℝ := ∫ u, ‖gg k u‖

theorem cG_nonneg (k : ℕ) : 0 ≤ cG k := integral_nonneg fun _ => norm_nonneg _

theorem gg_decay (k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖gg k u‖ ≤ C * (1 + u ^ 2)⁻¹ ∧ |u| ^ N * ‖gg k u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
  have h : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |u| ^ j * ‖gg k u‖ ≤ C := fun j => by
    obtain ⟨C, hC, h1⟩ := (gg k).decay j 0
    exact ⟨C, hC.le, fun u => by simpa using h1 u⟩
  obtain ⟨C0, hC0, h0⟩ := h 0
  obtain ⟨C2, hC2, h2⟩ := h 2
  obtain ⟨CN, hCN, hN⟩ := h N
  obtain ⟨CM, hCM, hM⟩ := h (N + 2)
  refine ⟨C0 + C2 + CN + CM, by positivity, fun u => ?_⟩
  have hp : 0 < 1 + u ^ 2 := by positivity
  have h3 := h0 u
  have h4 := h2 u
  have h5 := hN u
  have h6 := hM u
  rw [pow_zero, one_mul] at h3
  rw [sq_abs] at h4
  rw [pow_add, sq_abs] at h6
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]; nlinarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]; nlinarith

/-! ### The averages -/

section one
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (V : UGroup X)

theorem smo_int (k : ℕ) (x : X) : Integrable fun u => gg k u • V.op u x :=
  ((gg_int k).norm.mul_const ‖x‖).mono' ((gg k).continuous.smul (V.cont x)).aestronglyMeasurable (Eventually.of_forall fun u => by rw [norm_smul, V.norm])

/-- The average of the group with the function `G_k`. -/
noncomputable def smo (k : ℕ) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ u, gg k u • V.op u x
      map_add' := fun x y => by
        rw [← integral_add (smo_int V k x) (smo_int V k y)]
        exact integral_congr_ae (Eventually.of_forall fun u => by simp only [map_add, smul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun u => by simp only [map_smul]; rw [smul_comm]) } (cG k) fun x => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    unfold cG
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [norm_smul, V.norm])

theorem smo_apply (k : ℕ) (x : X) : smo V k x = ∫ u, gg k u • V.op u x := rfl

theorem smo_norm (k : ℕ) (x : X) : ‖smo V k x‖ ≤ cG k * ‖x‖ := by
  rw [smo_apply]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold cG
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [norm_smul, V.norm])

theorem op_smo (k : ℕ) (x : X) (r : ℝ) : V.op r (smo V k x) = ∫ u, gg k (u - r) • V.op u x := by
  rw [smo_apply, ← ContinuousLinearMap.integral_comp_comm _ (smo_int V k x), ← integral_sub_right_eq_self (fun u => (V.op r) (gg k u • V.op u x)) r]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [map_smul, ← ContinuousLinearMap.comp_apply, ← V.add, add_sub_cancel]

/-- The averages are smooth vectors. -/
theorem smo_deriv (k : ℕ) (x : X) (r : ℝ) : HasDerivAt (fun r => V.op r (smo V k x)) (V.op r (smo V (k + 1) x)) r := by
  have e : (fun r => V.op r (smo V k x)) = fun r => ∫ u, gg k (u - r) • V.op u x := funext fun r => op_smo V k x r
  rw [e, op_smo]
  obtain ⟨C, hC, h⟩ := gg_decay (k + 1) 0
  have hcont : ∀ j r, Continuous fun u => gg j (u - r) • V.op u x := fun j r => ((gg j).continuous.comp (continuous_id.sub continuous_const)).smul (V.cont x)
  have hb : Integrable fun u : ℝ => 3 * C * (1 + (u - r) ^ 2)⁻¹ * ‖x‖ := ((integrable_inv_one_add_sq.comp_sub_right r).const_mul (3 * C)).mul_const _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun r u => gg k (u - r) • V.op u x) (F' := fun r u => gg (k + 1) (u - r) • V.op u x) (x₀ := r)
    (s := Metric.ball r 1) (bound := fun u => 3 * C * (1 + (u - r) ^ 2)⁻¹ * ‖x‖) (Metric.ball_mem_nhds r one_pos) (Eventually.of_forall fun r' => (hcont k r').aestronglyMeasurable) ?_
    (hcont (k + 1) r).aestronglyMeasurable (Eventually.of_forall fun u r' hr' => ?_) hb (Eventually.of_forall fun u r' _ => ?_)).2
  · refine (((gg_int k).comp_sub_right r).norm.mul_const ‖x‖).mono' (hcont k r).aestronglyMeasurable (Eventually.of_forall fun u => by rw [norm_smul, V.norm])
  · rw [norm_smul, V.norm]
    refine mul_le_mul_of_nonneg_right ((h (u - r')).1.trans ?_) (norm_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq] at hr'
    have h1 : 1 + (u - r) ^ 2 ≤ 3 * (1 + (u - r') ^ 2) := by
      have h2 : (r' - r) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hr'.le
      nlinarith [sq_nonneg (u - r' - (r' - r))]
    have h3 : (1 + (u - r') ^ 2)⁻¹ ≤ 3 * (1 + (u - r) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc C * (1 + (u - r') ^ 2)⁻¹ ≤ C * (3 * (1 + (u - r) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 hC
      _ = _ := by ring
  · have h1 := (gg_deriv k (u - r')).scomp r' ((hasDerivAt_id r').const_sub u)
    have h2 := h1.smul_const (V.op u x)
    refine h2.congr_deriv ?_
    simp

/-- Taylor's formula for a chain of derivatives. -/
theorem taylor_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℕ) : ∀ (φ : ℕ → ℝ → E) (C : ℝ), (∀ k r, HasDerivAt (φ k) (φ (k + 1) r) r) → (∀ r, ‖φ M r‖ ≤ C) →
    ∀ r, ‖φ 0 r - ∑ k ∈ Finset.range M, (r ^ k / (k.factorial : ℝ)) • φ k 0‖ ≤ C * |r| ^ M := by
  induction M with
  | zero => intro φ C _ hC r; simpa using hC r
  | succ M ih =>
    intro φ C hφ hC r
    have h1 := ih (fun k => φ (k + 1)) C (fun k r => hφ (k + 1) r) hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    set ψ : ℝ → E := fun r => φ 0 r - ∑ k ∈ Finset.range (M + 1), (r ^ k / (k.factorial : ℝ)) • φ k 0 with hψ
    have h2 : ∀ s, HasDerivAt ψ (φ 1 s - ∑ k ∈ Finset.range M, (s ^ k / (k.factorial : ℝ)) • φ (k + 1) 0) s := fun s => by
      have h3 : ∀ k ∈ Finset.range (M + 1), HasDerivAt (fun r : ℝ => (r ^ k / (k.factorial : ℝ)) • φ k 0) (((k : ℝ) * s ^ (k - 1) / (k.factorial : ℝ)) • φ k 0) s := fun k _ =>
        ((hasDerivAt_pow k s).div_const _).smul_const _
      have h4 := (hφ 0 s).sub (HasDerivAt.fun_sum h3)
      refine h4.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero, zero_add, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have h0 : ψ 0 = 0 := by
      simp only [hψ]
      rw [Finset.sum_range_succ']
      simp
    have h5 := (convex_closedBall (0 : ℝ) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (C := C * |r| ^ M) (fun s _ => (h2 s).hasDerivWithinAt) (fun s hs => by
      refine (h1 s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ M) hC0)
      simpa using hs) (Metric.mem_closedBall_self (abs_nonneg r)) (show r ∈ Metric.closedBall (0 : ℝ) |r| by simp)
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h5
    refine h5.trans (le_of_eq (by ring))

/-- **The Taylor expansion** of a group on a vector that the average does not change much. -/
theorem op_taylor (M : ℕ) (x : X) (r : ℝ) :
    ‖V.op r x - ∑ k ∈ Finset.range M, ((r ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • smo V k x‖ ≤ ‖x - smo V 0 x‖ + cG M * ‖x‖ * |r| ^ M := by
  have h1 := taylor_abs M (fun k r => V.op r (smo V k x)) (cG M * ‖x‖) (fun k r => smo_deriv V k x r) (fun r => by rw [V.norm]; exact smo_norm V M x) r
  have h0 : ∀ y, V.op 0 y = y := fun y => by rw [V.zero]; rfl
  simp only [h0] at h1
  have e : V.op r x - ∑ k ∈ Finset.range M, ((r ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • smo V k x =
      V.op r (x - smo V 0 x) + (V.op r (smo V 0 x) - ∑ k ∈ Finset.range M, (r ^ k / (k.factorial : ℝ)) • smo V k x) := by
    rw [map_sub]
    simp only [Complex.coe_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [V.norm]
  exact add_le_add le_rfl h1

/-- The first difference. -/
theorem op_diff (x : X) (r : ℝ) : ‖V.op r x - x‖ ≤ 2 * ‖x - smo V 0 x‖ + cG 1 * ‖x‖ * |r| := by
  have h := op_taylor V 1 x r
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_smul, pow_one] at h
  have e : V.op r x - x = (V.op r x - smo V 0 x) - (x - smo V 0 x) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- A group with another speed. -/
def spd (c : ℝ) : UGroup X where
  op t := V.op (c * t)
  zero := by rw [mul_zero, V.zero]
  add s t := by rw [mul_add, V.add]
  norm t x := V.norm _ x
  cont x := (V.cont x).comp (continuous_const.mul continuous_id)

end one

end Blk

end IsingCompleteness
