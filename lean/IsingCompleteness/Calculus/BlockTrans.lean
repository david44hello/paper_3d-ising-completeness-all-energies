-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockElem
public import IsingCompleteness.Calculus.BlockSpec
public import IsingCompleteness.Calculus.BlockInv

/-!
# The averages of the translations

Momenta are bounded by energies. So the averages of the translations at the level `4 Y` do not change vectors with energies at most `Y`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

section fac
variable {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν] [DecidableEq ν]

theorem atF_tp (i : ν) (A : T.H →L[ℂ] T.H) (x : ν → T.H) : atF T i A (HT.tp x) = HT.tp (Function.update x i (A (x i))) := by
  rw [atF, HT.map_tp]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The average of a group in one factor. -/
theorem smo_facG (i : ν) (V : UGroup T.H) (k : ℕ) : smo (facG T i V) k = atF T i (smo V k) := by
  refine HT.ext_clm fun x => ?_
  rw [atF_tp, smo_apply, smo_apply]
  let L : T.H →L[ℂ] T.HH ν := (HT.tpL fun _ : ν => T.H).toContinuousLinearMap x i
  have hL : ∀ y, L y = HT.tp (Function.update x i y) := fun y => rfl
  rw [← hL, ← L.integral_comp_comm (smo_int V k (x i))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [map_smul, hL, facG_op, atF_tp]

theorem smo_spd_facG (i : ν) (V : UGroup T.H) (c : ℝ) (k : ℕ) : smo (spd (facG T i V) c) k = atF T i (smo (spd V c) k) := by
  rw [← smo_facG]; rfl

/-- The direction of the translation `κ`. -/
def dirT (κ : Fin 6) : Vec3 := match κ with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (0, 0, 1)

theorem elG_trans (z : Plane) (κ : Fin 6) (hκ : κ.1 < 3) (t : ℝ) : (elG T z κ).op t = T.U (t • dirT κ) := by
  rw [elG_op, ← T.mot_trans]
  refine congrArg T.mot (funext fun x => ?_)
  have h : κ = 0 ∨ κ = 1 ∨ κ = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp only [elz, elm, dirT] <;> ext <;> simp <;> ring

theorem mink_dir (κ : Fin 6) (hκ : κ.1 < 3) (k : Vec3) (h0 : 0 ≤ k.2.2) (h1 : k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2) : |mink k (dirT κ)| ≤ k.2.2 := by
  have h : κ = 0 ∨ κ = 1 ∨ κ = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp only [mink, dirT]
  · refine abs_le_of_sq_le_sq ?_ h0; nlinarith [sq_nonneg k.2.1]
  · refine abs_le_of_sq_le_sq ?_ h0; nlinarith [sq_nonneg k.1]
  · refine abs_le_of_sq_le_sq ?_ h0; nlinarith

theorem mink_smul (k a : Vec3) (c : ℝ) : mink k (c • a) = c * mink k a := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- High energies are small after `e^{-nH}`. -/
theorem spec_high (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (ψ : T.H) : (T.spec (T.heat n ψ)).real {k | R < k.2.2} ≤ 4 * Real.exp (-(n * R)) * ‖ψ‖ ^ 2 := by
  have hA : MeasurableSet {k : Vec3 | R < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := (rep_E (T := T) hA).comp (rep_heat T hn) ((measurable_one).indicator hA) (measurable_eE _) 1 (fun k _ => by
    by_cases hk : k ∈ {k : Vec3 | R < k.2.2}
    · rw [Set.indicator_of_mem hk]; simp
    · rw [Set.indicator_of_notMem hk]; simp) (norm_eE_le (by simpa using hn))
  have h2 := h1.norm_le (Real.exp (-(n * R))) (Real.exp_nonneg _) fun k _ => by
    by_cases hk : k ∈ {k : Vec3 | R < k.2.2}
    · rw [Set.indicator_of_mem hk, Pi.one_apply, one_mul, norm_eE]
      refine Real.exp_le_exp.2 ?_
      have : (n : ℝ) * R ≤ n * k.2.2 := mul_le_mul_of_nonneg_left (le_of_lt hk) hn
      simp only [Complex.ofReal_re]; linarith
    · rw [Set.indicator_of_notMem hk, zero_mul, norm_zero]; exact Real.exp_nonneg _
  have h3 := T.spec_E _ hA (T.heat n ψ)
  have h4 : ((T.spec (T.heat n ψ)).real {k | R < k.2.2} : ℝ) ≤ ‖T.heat n ψ‖ * ‖T.E {k | R < k.2.2} (T.heat n ψ)‖ := by
    have h5 := norm_inner_le_norm (𝕜 := ℂ) (T.heat n ψ) (T.E {k | R < k.2.2} (T.heat n ψ))
    rw [← h3, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h5
    exact h5
  refine h4.trans ?_
  have h6 : ‖T.E {k | R < k.2.2} (T.heat n ψ)‖ ≤ 4 * Real.exp (-(n * R)) * ‖ψ‖ := ContinuousLinearMap.le_of_opNorm_le _ h2 ψ
  calc _ ≤ ‖ψ‖ * (4 * Real.exp (-(n * R)) * ‖ψ‖) := mul_le_mul (norm_heat_le T hn ψ) h6 (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- One cluster: the average of a translation on a vector `e^{-nH} ψ`. -/
theorem trans_one (z : Plane) (κ : Fin 6) (hκ : κ.1 < 3) {R : ℝ} (hR : 0 < R) (n : ℕ) (ψ : T.H) :
    ‖T.heat n ψ - smo (spd (elG T z κ) R⁻¹) 0 (T.heat n ψ)‖ ≤ 2 * (1 + cG 0) * Real.exp (-(n * R / 2)) * ‖ψ‖ := by
  set φ := T.heat n ψ with hφ
  have hf := T.spec_finite φ
  have hcG := cG_nonneg 0
  let g : Vec3 → ℝ := fun k => R⁻¹ * mink k (dirT κ)
  have hg : Measurable g := by unfold g mink; fun_prop
  have hfin : IsFiniteMeasure ((T.spec φ).map g) := Measure.isFiniteMeasure_map _ g
  have hD : Dens (spd (elG T z κ) R⁻¹) ((T.spec φ).map g) (fun _ => 1) φ := fun t => by
    have h1 : (spd (elG T z κ) R⁻¹).op t = T.U ((R⁻¹ * t) • dirT κ) := elG_trans T z κ hκ _
    rw [h1, T.spec_U, integral_map hg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Complex.ofReal_one, one_mul]
    rw [mink_smul]
    congr 3
    simp only [g]; ring
  have h2 := smo_dens hD
  have hgc : Continuous fun s : ℝ => ‖1 - gHat s‖ ^ 2 := (continuous_const.sub gHat_continuous).norm.pow 2
  have h2' : ‖φ - smo (spd (elG T z κ) R⁻¹) 0 φ‖ ^ 2 = ∫ k, ‖1 - gHat (g k)‖ ^ 2 ∂(T.spec φ) :=
    h2.trans (integral_map (φ := g) hg.aemeasurable (f := fun s => ‖1 - gHat s‖ ^ 2) hgc.aestronglyMeasurable)
  have hA : MeasurableSet {k : Vec3 | R < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have h3 : ∫ k, ‖1 - gHat (g k)‖ ^ 2 ∂(T.spec φ) ≤ (1 + cG 0) ^ 2 * (T.spec φ).real {k | R < k.2.2} := by
    have hae : ∀ᵐ k ∂(T.spec φ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by
      rw [ae_iff]; exact T.spec_cone φ
    have hi : Integrable (fun k => Set.indicator {k : Vec3 | R < k.2.2} (fun _ => (1 + cG 0) ^ 2) k) (T.spec φ) := (integrable_const _).indicator hA
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi (hae.mono fun k hk => ?_)).trans (le_of_eq ?_)
    · beta_reduce
      by_cases h4 : k ∈ {k : Vec3 | R < k.2.2}
      · rw [Set.indicator_of_mem h4]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [norm_one]; linarith [gHat_norm (g k)])) 2
      · rw [Set.indicator_of_notMem h4]
        have h5 : |g k| ≤ 1 := by
          simp only [g]
          rw [abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, mul_one]
          exact (mink_dir κ hκ k hk.1 hk.2).trans (not_lt.1 h4)
        have h6 : gHat (g k) = 1 := gg_one _ h5
        rw [h6, sub_self, norm_zero, zero_pow two_ne_zero]
    · rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
  have h7 := spec_high T R n hR.le ψ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h2']
  refine h3.trans ((mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans (le_of_eq ?_))
  have h8 : Real.exp (-(n * R)) = Real.exp (-(n * R / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h8]; ring

/-- **The averages of the translations do nothing** at the level of four times the energy. -/
theorem trans_tail {Y : ℝ} (hY : 0 < Y) (z : ν → Plane) (i : ν) (κ : Fin 6) (hκ : κ.1 < 3) {x : T.HH ν} (hx : EnergiesIn (T.stepH ν) (Set.Iic Y) x) :
    smo (spd (elF T z (i, κ)) (4 * Y)⁻¹) 0 x = x := by
  have hcG := cG_nonneg 0
  have hb : ∀ n : ℕ, 1 ≤ n → ‖x - smo (spd (elF T z (i, κ)) (4 * Y)⁻¹) 0 x‖ ≤ 2 * (1 + cG 0) * ‖x‖ * Real.exp (-(Y * n)) := fun n hn => by
    obtain ⟨y, hy1, hy2⟩ := Clus.energy_inv (stepH_positive T) hx n
    set A := smo (spd (elG T (z i) κ) (4 * Y)⁻¹) 0 with hA
    have h1 : smo (spd (elF T z (i, κ)) (4 * Y)⁻¹) 0 = atF T i A := smo_spd_facG T i _ _ 0
    set Q : T.H →L[ℂ] T.H := (T.heat n) - A.comp (T.heat n) with hQ
    have h2 : x - smo (spd (elF T z (i, κ)) (4 * Y)⁻¹) 0 x = HT.map (Function.update (fun _ => T.heat n) i Q) y := by
      rw [h1, ← hy1, stepH_pow n hn]
      have h3 : HT.map (Function.update (fun _ : ν => T.heat n) i Q) = T.heatH (fun _ => (n : ℝ)) - (atF T i A).comp (T.heatH fun _ => (n : ℝ)) := by
        have e1 : (atF T i A).comp (T.heatH fun _ => (n : ℝ)) = HT.map (Function.update (fun _ : ν => T.heat n) i (A.comp (T.heat n))) := by
          rw [atF, ScalingLimit.heatH, HT.map_comp]
          refine congrArg HT.map (funext fun j => ?_)
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have e2 : T.heatH (fun _ : ν => (n : ℝ)) = HT.map (Function.update (fun _ : ν => T.heat n) i (T.heat n)) := by
          rw [Function.update_eq_self_iff.2 rfl]; rfl
        have e3 := HT.map_update_add (fun _ : ν => T.heat n) i Q (A.comp (T.heat n))
        rw [hQ, sub_add_cancel] at e3
        rw [e1, e2, e3, add_sub_cancel_right]
      rw [h3]; rfl
    have h4 : ‖Q‖ ≤ 2 * (1 + cG 0) * Real.exp (-(n * (4 * Y) / 2)) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => trans_one T (z i) κ hκ (by linarith) n ψ
    have h5 : ‖HT.map (Function.update (fun _ : ν => T.heat n) i Q)‖ ≤ 2 * (1 + cG 0) * Real.exp (-(n * (4 * Y) / 2)) := by
      refine (HT.norm_map_le _).trans ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => ?_)).trans h4
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact norm_heat_le T (Nat.cast_nonneg n) ψ
    rw [h2]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h5 y).trans ((mul_le_mul_of_nonneg_left hy2 (by positivity)).trans (le_of_eq ?_))
    have h6 : Real.exp (-(Y * n)) = Real.exp (-(n * (4 * Y) / 2)) * Real.exp (Y * n) := by rw [← Real.exp_add]; congr 1; ring
    rw [h6]; ring
  have hlim : Tendsto (fun n : ℕ => 2 * (1 + cG 0) * ‖x‖ * Real.exp (-(Y * n))) atTop (nhds (2 * (1 + cG 0) * ‖x‖ * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hY
  rw [mul_zero] at hlim
  have h7 := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn => hb n hn)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h7)).symm

end fac

end Blk

end IsingCompleteness
