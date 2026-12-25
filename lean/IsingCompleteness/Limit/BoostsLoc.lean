-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsTensor
public import IsingCompleteness.Limit.BoostsK

/-!
# Proposition 4.4, localization at all times
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Proposition 4.4, localization at all times.** -/
theorem lim_loc_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (s ρ r t : ℝ) (f : S.KK ω ι) (u : T.HH ι), 0 < s → 1 ≤ ρ →
      ρ + C * Real.log ((1 + ρ) * (Fintype.card ι + 1)) + C ≤ r → Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω (balls z fun _ => ρ) f) →
        ‖Em.emb ι (T.evol t u) - S.KE ω (balls z fun _ => r) (Em.emb ι (T.evol t u))‖ ≤ Real.exp (-(c * s * (r - ρ) / (s + |t|))) * ‖f‖ := by
  have hm := T.m_pos
  set ν := T.m / 2 with hνdef
  have hν : 0 < ν := by positivity
  obtain ⟨C₀, d₀, hC₀, hd₀, hql⟩ := K_ql T hIn hω ν hν (by linarith)
  refine ⟨4 / ν + 50 * C₀ / ν + d₀, ν / 16, by positivity, by positivity, fun ι _ z s ρ r t f u hs hρ hr hu => ?_⟩
  set C := 4 / ν + 50 * C₀ / ν + d₀ with hC
  set L : ℝ := (1 + ρ) * (Fintype.card ι + 1) with hL
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : 1 ≤ L := by nlinarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hCpos : 0 < C := by positivity
  set s₀ := r - ρ with hs₀
  have hs1 : C * Real.log L + C ≤ s₀ := by linarith
  have hsd : d₀ ≤ s₀ := by
    have h1 : d₀ ≤ C := by rw [hC]; linarith [show 0 ≤ 4 / ν + 50 * C₀ / ν by positivity]
    linarith [mul_nonneg hCpos.le hlog]
  have hs₀0 : 0 ≤ s₀ := by linarith
  obtain ⟨p, hp, hpc⟩ := covered_balls z ρ hρ
  -- the bound on the positive real axis
  have hexp : C₀ * p * Real.exp (-(ν * s₀)) ≤ Real.exp (-(ν * s₀ / 2)) := by
    have h1 : C₀ * p ≤ Real.exp (ν * s₀ / 2) := by
      have h2 : (p : ℝ) ≤ 25 * L ^ 2 := by
        refine hpc.trans ?_
        rw [hL, mul_pow, mul_assoc]
        have : (Fintype.card ι : ℝ) ≤ (Fintype.card ι + 1) ^ 2 := by nlinarith
        gcongr
      have h3 : 2 * Real.log L + 25 * C₀ ≤ ν * s₀ / 2 := by
        have h4 : ν * (C * Real.log L + C) ≤ ν * s₀ := mul_le_mul_of_nonneg_left hs1 hν.le
        have h5 : ν * C = 4 + 50 * C₀ + ν * d₀ := by rw [hC]; field_simp
        have h6 : ν * (C * Real.log L + C) = (4 + 50 * C₀ + ν * d₀) * Real.log L + (4 + 50 * C₀ + ν * d₀) := by rw [← h5]; ring
        have h7 : 0 ≤ (50 * C₀ + ν * d₀) * Real.log L := by positivity
        have h8 : 0 ≤ ν * d₀ := by positivity
        linarith
      have h9 : L ^ 2 * Real.exp (25 * C₀) ≤ Real.exp (ν * s₀ / 2) := by
        refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h3)
        rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by linarith)]; ring
      have h10 : 25 * C₀ ≤ Real.exp (25 * C₀) := by linarith [Real.add_one_le_exp (25 * C₀)]
      calc C₀ * p ≤ C₀ * (25 * L ^ 2) := by gcongr
        _ = L ^ 2 * (25 * C₀) := by ring
        _ ≤ L ^ 2 * Real.exp (25 * C₀) := by gcongr
        _ ≤ _ := h9
    calc C₀ * p * Real.exp (-(ν * s₀)) ≤ Real.exp (ν * s₀ / 2) * Real.exp (-(ν * s₀)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨Q, _, hQ, _⟩ := lim_compact_proof Em hIn hω (s / 2) (half_pos hs) (balls z fun _ => ρ) (bounded_balls z _)
  set w := Q f with hw
  have hwK : Em.emb ι w = S.Kheat ω (fun _ => s / 2) (S.KE ω (balls z fun _ => ρ) f) := hQ f
  have hwn : ‖w‖ ≤ ‖f‖ := by
    rw [← (Em.emb ι).norm_map w, hwK]
    exact (norm_Kheat_apply_le S _ _).trans (norm_KE_apply_le S _ _)
  have huw : u = T.heatH (fun _ => s / 2) w := by
    apply (Em.emb ι).injective
    rw [Em.emb_heat ι _ w (fun _ => (half_pos hs).le), hwK, Kheat_apply T hIn hω (half_pos hs) (half_pos hs), add_halves, hu]
  by_cases hf : ‖f‖ = 0
  · have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (hwn.trans_eq hf) (norm_nonneg _))
    rw [huw, hw0, map_zero, map_zero, map_zero, map_zero, sub_zero, norm_zero]
    positivity
  have hf0 : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
  let A : T.HH ι →L[ℂ] S.KK ω ι := ((‖f‖⁻¹ : ℝ) : ℂ) • ((ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (balls z fun _ => r)).comp (Em.emb ι).toContinuousLinearMap)
  have hA : ∀ v, A v = ((‖f‖⁻¹ : ℝ) : ℂ) • (Em.emb ι v - S.KE ω (balls z fun _ => r) (Em.emb ι v)) := fun v => rfl
  have hnA : ∀ v, ‖A v‖ = ‖f‖⁻¹ * ‖Em.emb ι v - S.KE ω (balls z fun _ => r) (Em.emb ι v)‖ := fun v => by
    rw [hA, norm_smul, Complex.norm_real, norm_inv, norm_norm]
  let h : ℂ → S.KK ω ι := fun ζ => A (DN T ζ w)
  have hd : DifferentiableOn ℂ h {ζ | 0 < ζ.re} := fun ζ hζ => by
    have h1 : DifferentiableAt ℂ (fun ζ => DN T (ι := ι) ζ w) ζ := (differentiableAt_DN T hζ).clm_apply (differentiableAt_const w)
    exact (A.differentiableAt.comp ζ h1).differentiableWithinAt
  have hb : ∀ ζ, 0 < ζ.re → ‖h ζ‖ ≤ 1 := fun ζ hζ => by
    change ‖A _‖ ≤ 1
    rw [hnA, inv_mul_le_iff₀ hf0, mul_one]
    refine (norm_sub_KE_le S _ _).trans ?_
    rw [(Em.emb ι).norm_map]
    exact ((DN T ζ).le_opNorm w).trans ((mul_le_of_le_one_left (norm_nonneg w) (norm_DN_le T (le_of_lt hζ))).trans hwn)
  have hreal : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ Real.exp (-(ν * s₀ / 2)) := fun x hx => by
    change ‖A _‖ ≤ _
    rw [hnA, inv_mul_le_iff₀ hf0, DN_ofReal, Em.emb_heat ι _ w (fun _ => hx.le), hwK, Kheat_apply T hIn hω hx (half_pos hs)]
    have hsub : nbhd s₀ (balls z fun _ => ρ) ⊆ balls z fun _ => r := by
      have := nbhd_balls z ρ s₀
      rwa [show ρ + s₀ = r by rw [hs₀]; ring] at this
    refine (norm_sub_KE_mono S hsub _).trans ((hql ι p s₀ _ hsd hp _ f).trans ?_)
    rw [mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_right hexp hf0.le
  have hfin := two_constants_half h (Real.exp (-(ν * s₀ / 2))) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ ν * s₀ / 2 := by positivity
    linarith)) hd hb hreal (s / 2) t (half_pos hs)
  have hval : h ((s / 2 : ℝ) + t * Complex.I) = A (T.evol t u) := by
    change A _ = _
    rw [← evol_heatH, huw]
    rfl
  rw [hval, hnA, inv_mul_le_iff₀ hf0, mul_comm ‖f‖] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hf0.le)
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  have ht := abs_nonneg t
  rw [neg_mul, neg_le_neg_iff, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ ν * s * s₀ := by positivity
  have h2 : 0 ≤ ν * s * s₀ * s := by positivity
  nlinarith [mul_nonneg h1 ht]

end

end IsingCompleteness
