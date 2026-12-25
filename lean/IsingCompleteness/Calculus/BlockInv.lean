-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockQl

/-!
# Localized preimages

See the title of `Calculus/BlockQl.lean`: an occupied localized vector of bounded energy is `e^{-nH} w` with a localized vector `w`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

theorem gevrey_exp {A a b : ℝ} (hA : 0 ≤ A) {F : ℝ → ℝ} (hF : F ∈ Gevrey A a b) : (fun x => F x * Real.exp x) ∈ Gevrey ((1 + A) * Real.exp |b|) a b := by
  obtain ⟨h1, h2, h3⟩ := hF
  have hb1 : 1 ≤ Real.exp |b| := Real.one_le_exp (abs_nonneg b)
  refine ⟨h1.mul Real.contDiff_exp, (closure_mono fun x hx => ?_).trans h2, fun k x => ?_⟩
  · exact fun h0 => hx (by simp [h0])
  have h4 : iteratedDeriv k (fun x => F x * Real.exp x) x = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i F x * Real.exp x := by
    have h5 := iteratedDeriv_mul (n := k) (f := F) (g := Real.exp) (x := x) ((h1.of_le (by exact_mod_cast le_top)).contDiffAt) Real.contDiff_exp.contDiffAt
    have h6 : (F * Real.exp) = fun x => F x * Real.exp x := rfl
    rw [h6] at h5
    rw [h5]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [h4]
  by_cases hx : x ∈ tsupport F
  · have hxb : Real.exp x ≤ Real.exp |b| := Real.exp_le_exp.2 ((h2 hx).2.trans (le_abs_self b))
    calc |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i F x * Real.exp x| ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A ^ (i + 1) * (k.factorial : ℝ) ^ 2) * Real.exp |b| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos x)]
          have h7 : (i.factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) ^ 2 := by
            have := Nat.factorial_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2
          have h8 : |iteratedDeriv i F x| ≤ A ^ (i + 1) * (k.factorial : ℝ) ^ 2 := (h3 i x).trans (mul_le_mul_of_nonneg_left h7 (by positivity))
          gcongr
      _ = A * (1 + A) ^ k * (k.factorial : ℝ) ^ 2 * Real.exp |b| := by
          have h9 : (1 + A) ^ k = ∑ i ∈ Finset.range (k + 1), A ^ i * (k.choose i : ℝ) := by
            rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]
          rw [h9, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ((1 + A) * Real.exp |b|) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
          have h10 : Real.exp |b| ≤ Real.exp |b| ^ (k + 1) := le_self_pow₀ hb1 (by omega)
          have h11 : A * (1 + A) ^ k ≤ (1 + A) ^ (k + 1) := by rw [pow_succ, mul_comm]; gcongr; linarith
          calc A * (1 + A) ^ k * (k.factorial : ℝ) ^ 2 * Real.exp |b| = (A * (1 + A) ^ k) * Real.exp |b| * (k.factorial : ℝ) ^ 2 := by ring
            _ ≤ (1 + A) ^ (k + 1) * Real.exp |b| ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by gcongr
            _ = _ := by rw [mul_pow]
  · have h5 : ∀ i, iteratedDeriv i F x = 0 := fun i => by
      rw [iteratedDeriv_eq_iteratedFDeriv, image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_iteratedFDeriv_subset i h))]; rfl
    rw [Finset.sum_eq_zero fun i _ => by rw [h5 i, mul_zero, zero_mul], abs_zero]
    positivity

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem balls_mono {ι : Type} (z : ι → Plane) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : balls z (fun _ => ρ) ⊆ balls z fun _ => ρ' := fun _ hx => le_trans hx h

theorem OnReg.mono {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} {ε ε' : ℝ} {v : T.HH ι} (h : OnReg Em A ε v) (hAB : A ⊆ B) (hε : ε ≤ ε') : OnReg Em B ε' v :=
  (norm_sub_KE_mono S hAB _).trans (h.trans hε)

theorem stepH_pow {ι : Type} [Fintype ι] (n : ℕ) (hn : 1 ≤ n) : T.stepH ι ^ n = T.heatH fun _ => (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, Nat.cast_one]; rfl
  | succ n hn ih =>
    rw [pow_succ, ih, show T.stepH ι = T.heatH fun _ => 1 from rfl]
    change (T.heatH _).comp (T.heatH _) = _
    rw [heatH_add T (Nat.cast_nonneg n) zero_le_one]
    push_cast; rfl

/-- **A localized vector is `e^{-nH}` of a localized vector.** -/
theorem loc_power (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (hY : T.m ≤ Y) : ∃ K C c d₀ : ℝ, 1 ≤ K ∧ 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (z : ι → Plane) (ρ d ε : ℝ) (x : T.HH ι) (n : ℕ), 1 ≤ ρ → d₀ ≤ d → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ι) (Set.Iic Y) x →
      OnReg Em (balls z fun _ => ρ) ε x → ∃ w : T.HH ι, (T.stepH ι ^ n) w = x ∧ ‖w‖ ≤ K ^ n * ‖x‖ ∧
        OnReg Em (balls z fun _ => ρ + n * d) (K ^ n * (ε + n * (C * (1 + ρ + n * d) ^ 2 * Fintype.card ι * Real.exp (-(c * Real.sqrt d)) * ‖x‖))) w := by
  have hm := T.m_pos
  obtain ⟨A, φ, hA, hφ, hφ01, hφ1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) Y (2 * Y) (by linarith) (by linarith) (by linarith)
  set ψ : ℝ → ℝ := fun E => φ E * Real.exp E with hψdef
  set Λ := (1 + A) * Real.exp |2 * Y| with hΛ
  have hψ : ψ ∈ Gevrey Λ (T.m / 4) (2 * Y) := gevrey_exp (by linarith) hφ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (abs_nonneg _))
  have hf := Clus.continuous_ofEnergy (by linarith : 0 < T.m / 4) hψ
  have hψc : Continuous ψ := hψ.1.continuous
  have hψs : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hψ.2.1
  have hψ0 : tsupport ψ ⊆ Set.Ioi 0 := hψ.2.1.trans fun E hE => lt_of_lt_of_le (by linarith) hE.1
  set K := Real.exp (2 * Y) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by linarith)
  have hfK : ∀ t, ‖ofEnergy ψ t‖ ≤ K := fun t => by
    unfold ofEnergy
    split_ifs with ht
    · rw [norm_zero]; linarith
    · set E := -Real.log t
      by_cases hE : ψ E = 0
      · rw [hE, norm_zero]; linarith
      · have h1 : E ∈ Set.Icc (T.m / 4) (2 * Y) := hψ.2.1 (subset_tsupport _ hE)
        rw [Real.norm_of_nonneg (mul_nonneg (hφ01 E).1 (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hφ01 E).2).trans (Real.exp_le_exp.2 h1.2)
  obtain ⟨C, c, d₀, hC, hc, hql⟩ := KE_ql_fun hIn hω (T.m / 4) (2 * Y) (by linarith) (by linarith)
  refine ⟨K, 25 * C * Λ ^ 3, c / Real.sqrt Λ, max d₀ 1, hK1, by positivity, by positivity, le_max_right _ _, fun ι _ _ z ρ d ε x n hρ hd hε hx hE hreg => ?_⟩
  set A₀ := T.stepH ι with hA₀
  have hsa := stepH_selfAdjoint T (ι := ι)
  set B := funOf ψ A₀ with hB
  -- one step
  have hinv : ∀ y : T.HH ι, T.Occupied y → EnergiesIn A₀ (Set.Iic Y) y → A₀ (B y) = y := fun y hy hyE => by
    set h : ℝ → ℝ := fun t => 1 - t * ofEnergy ψ t with hh
    have hhc : Continuous h := continuous_const.sub (continuous_id.mul hf)
    have hh0 : ∀ E, T.m / 2 ≤ E → E ≤ Y → h (Real.exp (-E)) = 0 := fun E h1 h2 => by
      have h3 : ofEnergy ψ (Real.exp (-E)) = Real.exp E := by
        rw [ofEnergy, ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, hψdef]
        simp only
        rw [hφ1 E ⟨h1, h2⟩, one_mul]
      simp only [hh]
      rw [h3, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]
    set t₀ := Real.exp (-(T.m / 2)) with ht₀
    set h₁ : ℝ → ℝ := fun t => h (min t t₀) with hh₁
    have hh₁c : Continuous h₁ := hhc.comp (continuous_id.min continuous_const)
    have e1 : cfc h₁ A₀ y = 0 := hyE h₁ hh₁c fun E hE => by
      simp only [hh₁]
      by_cases h4 : T.m / 2 ≤ E
      · rw [min_eq_left (Real.exp_le_exp.2 (neg_le_neg h4))]; exact hh0 E h4 hE
      · rw [min_eq_right (Real.exp_le_exp.2 (by linarith))]; exact hh0 _ le_rfl (by linarith)
    have e2 : cfc (fun t => h t - h₁ t) A₀ y = 0 := cfc_low T hy _ (hhc.sub hh₁c) fun t ht => by
      simp only [hh₁]
      rw [min_eq_left (ht.trans (Real.exp_le_exp.2 (by linarith))), sub_self]
    have e3 : cfc h A₀ y = 0 := by
      rw [cfc_sub h h₁ A₀ hhc.continuousOn hh₁c.continuousOn, sub_apply, e1, sub_zero] at e2
      exact e2
    have e4 : cfc h A₀ = 1 - A₀ * B := by
      rw [hh, cfc_sub (fun _ => 1) (fun t => t * ofEnergy ψ t) A₀ continuous_const.continuousOn (continuous_id.mul hf).continuousOn, cfc_const_one ℝ A₀ hsa,
        cfc_mul (fun t => t) (ofEnergy ψ) A₀ continuous_id.continuousOn hf.continuousOn, cfc_id' ℝ A₀ hsa]
      rfl
    rw [e4] at e3
    have e5 : y - A₀ (B y) = 0 := e3
    exact (sub_eq_zero.1 e5).symm
  have hocc : ∀ y : T.HH ι, T.Occupied y → T.Occupied (B y) := fun y hy => by
    have h1 := cfc_occ T (ofEnergy ψ) hf y
    have hy' : T.occ y = y := hy
    rw [hy'] at h1
    exact h1.symm
  have hen : ∀ y : T.HH ι, EnergiesIn A₀ (Set.Iic Y) y → EnergiesIn A₀ (Set.Iic Y) (B y) := fun y hy g hg h0 => by
    have h1 : cfc g A₀ * B = B * cfc g A₀ := by
      rw [hB, funOf, ← cfc_mul g (ofEnergy ψ) A₀ hg.continuousOn hf.continuousOn, ← cfc_mul (ofEnergy ψ) g A₀ hf.continuousOn hg.continuousOn]
      simp only [mul_comm]
    have h2 := congrArg (fun Q => Q y) h1
    have h3 : cfc g A₀ (B y) = B (cfc g A₀ y) := h2
    rw [h3, hy g hg h0, map_zero]
  have hBn : ∀ y : T.HH ι, ‖B y‖ ≤ K * ‖y‖ := fun y => ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le (by positivity) fun t _ => hfK t) y
  have hKn : ∀ f : S.KK ω ι, ‖funOf ψ (S.Kheat ω fun _ : ι => 1) f‖ ≤ K * ‖f‖ := fun f => ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le (by positivity) fun t _ => hfK t) f
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  set E₀ := 25 * C * Λ ^ 3 * (1 + ρ + n * d) ^ 2 * Fintype.card ι * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  -- the localization of one step
  have hloc : ∀ (y : T.HH ι) (j : ℕ) (ε' : ℝ), j < n → OnReg Em (balls z fun _ => ρ + j * d) ε' y → OnReg Em (balls z fun _ => ρ + (j + 1 : ℕ) * d) (K * ε' + E₀ * ‖y‖) (B y) := fun y j ε' hj hy => by
    have hρj : 1 ≤ ρ + j * d := le_add_of_le_of_nonneg hρ (by positivity)
    obtain ⟨p, hp, hpc⟩ := covered_balls z (ρ + j * d) hρj
    set f := Em.emb ι y with hfdef
    have h1 : Em.emb ι (B y) = funOf ψ (S.Kheat ω fun _ : ι => 1) f := Em.emb_fun ι ψ y hψc hψs hψ0
    unfold OnReg
    rw [h1]
    set KF := funOf ψ (S.Kheat ω fun _ : ι => 1) with hKF
    set A₁ := balls z fun _ => ρ + j * d with hA₁
    set A₂ := balls z fun _ => ρ + (j + 1 : ℕ) * d with hA₂
    have hsub : nbhd d A₁ ⊆ A₂ := (nbhd_balls z (ρ + j * d) d).trans (balls_mono z (by push_cast; linarith))
    have h2 : KF f - S.KE ω A₂ (KF f) = (KF (S.KE ω A₁ f) - S.KE ω A₂ (KF (S.KE ω A₁ f))) + (KF (f - S.KE ω A₁ f) - S.KE ω A₂ (KF (f - S.KE ω A₁ f))) := by
      simp only [map_sub]; abel
    rw [h2, add_comm (K * ε')]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_KE_mono S hsub _).trans ((hql ι p d Λ ψ A₁ f ((le_max_left _ _).trans hd) hΛ1 hψ hp).trans ?_)
      rw [hfdef, (Em.emb ι).norm_map]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : (p : ℝ) ≤ 25 * (1 + ρ + n * d) ^ 2 * Fintype.card ι := by
        refine hpc.trans ?_
        have h4 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
        have h5 : 1 + (ρ + j * d) ≤ 1 + ρ + n * d := by nlinarith
        gcongr
      have h6 : c * Real.sqrt (d / Λ) = c / Real.sqrt Λ * Real.sqrt d := by rw [Real.sqrt_div (by linarith)]; ring
      rw [h6, hE₀]
      calc C * p * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) ≤ C * (25 * (1 + ρ + n * d) ^ 2 * Fintype.card ι) * Λ ^ 3 * Real.exp (-(c / Real.sqrt Λ * Real.sqrt d)) := by gcongr
        _ = _ := by ring
    · exact (norm_sub_KE_le S _ _).trans ((hKn _).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
  -- the iteration
  have key : ∀ j ≤ n, T.Occupied ((B ^ j) x) ∧ EnergiesIn A₀ (Set.Iic Y) ((B ^ j) x) ∧ (A₀ ^ j) ((B ^ j) x) = x ∧ ‖(B ^ j) x‖ ≤ K ^ j * ‖x‖ ∧
      OnReg Em (balls z fun _ => ρ + j * d) (K ^ j * (ε + j * (E₀ * ‖x‖))) ((B ^ j) x) := fun j => by
    induction j with
    | zero =>
      intro _
      refine ⟨by simpa using hx, by simpa using hE, by simp, by simp, ?_⟩
      simpa using hreg
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
      set y := (B ^ j) x with hy
      have hsuc : (B ^ (j + 1)) x = B y := by rw [pow_succ']; rfl
      rw [hsuc]
      refine ⟨hocc y i1, hen y i2, ?_, ?_, ?_⟩
      · rw [pow_succ]
        change (A₀ ^ j) (A₀ (B y)) = x
        rw [hinv y i1 i2, i3]
      · refine (hBn y).trans ((mul_le_mul_of_nonneg_left i4 (by positivity)).trans (le_of_eq (by ring)))
      · refine OnReg.mono Em (hloc y j _ (by omega) i5) le_rfl ?_
        have h1 : E₀ * ‖y‖ ≤ K ^ (j + 1) * (E₀ * ‖x‖) := by
          have h2 : K ^ j ≤ K ^ (j + 1) := pow_le_pow_right₀ hK1 (by omega)
          calc E₀ * ‖y‖ ≤ E₀ * (K ^ j * ‖x‖) := mul_le_mul_of_nonneg_left i4 hE₀0
            _ ≤ E₀ * (K ^ (j + 1) * ‖x‖) := by gcongr
            _ = _ := by ring
        calc K * (K ^ j * (ε + j * (E₀ * ‖x‖))) + E₀ * ‖y‖ ≤ K * (K ^ j * (ε + j * (E₀ * ‖x‖))) + K ^ (j + 1) * (E₀ * ‖x‖) := by linarith
          _ = _ := by push_cast; ring
  obtain ⟨-, -, i3, i4, i5⟩ := key n le_rfl
  exact ⟨(B ^ n) x, i3, i4, i5⟩

end

end Blk

end IsingCompleteness
