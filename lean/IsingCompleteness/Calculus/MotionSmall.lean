-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionStep
public import IsingCompleteness.Calculus.Defs

/-!
# Small motions of localized states

The scale is `L = u ^ 100`, so all distances are natural powers of `u`: `L^{1/4} = u^25`, `L^{1/5} = u^20`, `L^{1/20} = u^5`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Elementary bounds -/

theorem poly_le_exp (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ u : ℝ, 1 ≤ u → K * u ^ n ≤ Real.exp (K' * u) := by
  refine ⟨K * n.factorial + 1, by positivity, fun u hu => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp u (by linarith) n
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : K * n.factorial ≤ Real.exp (K * n.factorial * u) := by
    have h3 := Real.add_one_le_exp (K * n.factorial * u)
    have h4 : K * n.factorial ≤ K * n.factorial * u := le_mul_of_one_le_right (by positivity) hu
    linarith
  calc K * u ^ n ≤ K * (Real.exp u * n.factorial) := by gcongr
    _ = K * n.factorial * Real.exp u := by ring
    _ ≤ Real.exp (K * n.factorial * u) * Real.exp u := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem const_le_exp (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu : 1 ≤ u) : K ≤ Real.exp (K * u) := by
  have h3 := Real.add_one_le_exp (K * u)
  have h4 : K ≤ K * u := le_mul_of_one_le_right hK hu
  linarith

/-- The error after several steps: `e^{K u} (ε + P e^{-c u^10})`. -/
noncomputable def err (c u P ε K : ℝ) : ℝ := Real.exp (K * u) * (ε + P * Real.exp (-(c * u ^ 10)))

theorem err_nonneg {c u P ε K : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) : 0 ≤ err c u P ε K := by unfold err; positivity

theorem err_mono {c u P ε K K' : ℝ} (hu : 0 ≤ u) (hP : 0 ≤ P) (hε : 0 ≤ ε) (h : K ≤ K') : err c u P ε K ≤ err c u P ε K' := by
  unfold err; gcongr

/-- One more step. -/
theorem err_step {c u P ε K K₁ K₂ x y : ℝ} (hu : 1 ≤ u) (hP : 0 ≤ P) (hε : 0 ≤ ε) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hx : x ≤ Real.exp (K₁ * u))
    (hy0 : 0 ≤ y) (hy : y ≤ Real.exp (K₂ * u) * P) (hx0 : 0 ≤ x) (hK : 0 ≤ K) :
    x * (err c u P ε K + y * Real.exp (-(c * u ^ 10))) ≤ err c u P ε (K₁ + K + K₂ + 1) := by
  have h1 : y * Real.exp (-(c * u ^ 10)) ≤ err c u P ε (K + K₂) := by
    unfold err
    calc y * Real.exp (-(c * u ^ 10)) ≤ Real.exp (K₂ * u) * P * Real.exp (-(c * u ^ 10)) := by gcongr
      _ = Real.exp (K₂ * u) * (0 + P * Real.exp (-(c * u ^ 10))) := by ring
      _ ≤ _ := by gcongr; linarith
  have h2 : err c u P ε K ≤ err c u P ε (K + K₂) := err_mono (by linarith) hP hε (by linarith)
  have h3 : (2 : ℝ) ≤ Real.exp (1 * u) := by have := Real.add_one_le_exp (1 * u); linarith
  calc x * (err c u P ε K + y * Real.exp (-(c * u ^ 10))) ≤ Real.exp (K₁ * u) * (err c u P ε (K + K₂) + err c u P ε (K + K₂)) :=
        mul_le_mul hx (add_le_add h2 h1) (add_nonneg (err_nonneg hP hε) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (K₁ * u) * 2 * err c u P ε (K + K₂) := by ring
    _ ≤ Real.exp (K₁ * u) * Real.exp (1 * u) * err c u P ε (K + K₂) := by gcongr; exact err_nonneg hP hε
    _ = _ := by unfold err; rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-! ### Many small boosts -/

theorem boostH_add {ι : Type} [Fintype ι] (j : Fin 2) (z : ι → Plane) (η η' : ι → ℝ) (v : T.HH ι) : T.boostH j z (fun i => η i + η' i) v = T.boostH j z η (T.boostH j z η' v) := by
  have e : T.boostH j z (fun i => η i + η' i) = (T.boostH j z η).comp (T.boostH j z η') := by
    refine Eq.trans (congrArg HT.map (funext fun i => ?_)) (HT.map_comp _ _).symm
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    rw [← T.U_add (-(z i).1, -(z i).2, 0) ((z i).1, (z i).2, 0), show ((-(z i).1, -(z i).2, 0) + ((z i).1, (z i).2, 0) : Vec3) = 0 by ext <;> simp, T.U_zero, T.boost_add]
    rfl
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

theorem boostH_zero {ι : Type} [Fintype ι] (j : Fin 2) (z : ι → Plane) (v : T.HH ι) : T.boostH j z (fun _ => 0) v = v := by
  have e : T.boostH j z (fun _ => 0) = ContinuousLinearMap.id ℂ _ := by
    refine Eq.trans (congrArg HT.map (funext fun i => ?_)) HT.map_id
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    rw [T.boost_zero, ContinuousLinearMap.id_apply, ← T.U_add, show (((z i).1, (z i).2, 0) + (-(z i).1, -(z i).2, 0) : Vec3) = 0 by ext <;> simp, T.U_zero]
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

/-- `N` small boosts after each other. -/
theorem boost_many (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ c₁ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧ 0 < c₁ ∧
    ∀ (ι : Type) [Fintype ι] (N : ℕ) (P d ε q r l Y' : ℝ) (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), 1 ≤ N → d₀ ≤ d → Cov P A → 0 ≤ ε → 1 ≤ r →
      nbhd (3 * N * d) A ⊆ balls z (fun _ => r) → (∀ i, |η i| ≤ N * (c₁ / r)) → (∀ i, |η i| ≤ l) → 0 ≤ l → 0 ≤ Y' → Real.exp l * Y' ≤ Y → St Em ε Y' q A v →
        St Em ((2 * C) ^ N * (ε + 49 * (1 + 3 * N * d) ^ 2 * P * Real.exp (-(c * Real.sqrt d)))) (Real.exp l * Y') q (nbhd (3 * N * d) A) (T.boostH j z η v) := by
  obtain ⟨C, c, d₀, c₁, hC, hc, hd₀, hc₁, H⟩ := boost_step (Em := Em) hIn hω Y
  refine ⟨C, c, d₀, c₁, hC, hc, hd₀, hc₁, fun ι _ N P d ε q r l Y' j z η A v hN hd hA hε hr hball hη hηl hl hY0 hY' hv => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hd0 : 0 ≤ d := by linarith
  have hP : 1 ≤ P := hA.1
  set E := 49 * (1 + 3 * N * d) ^ 2 * P * Real.exp (-(c * Real.sqrt d)) with hE
  have hE0 : 0 ≤ E := by positivity
  have key : ∀ k : ℕ, k ≤ N → St Em ((2 * C) ^ k * (ε + E)) (Real.exp (k * (l / N)) * Y') q (nbhd (3 * k * d) A) (T.boostH j z (fun i => k * (η i / N)) v) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : (fun i : ι => ((0 : ℕ) : ℝ) * (η i / N)) = fun _ => 0 := funext fun i => by simp
      rw [e, boostH_zero]
      exact hv.mono (by simpa using hE0) (by simp) (subset_nbhd (by simp) A)
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e : (fun i : ι => ((k + 1 : ℕ) : ℝ) * (η i / N)) = fun i => η i / N + k * (η i / N) := funext fun i => by push_cast; ring
      have hle : Real.exp (k * (l / N)) * Y' ≤ Y := by
        refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hY0) hY'
        rw [mul_div_assoc', div_le_iff₀ hN0]
        nlinarith
      have hcov : Cov (49 * (1 + 3 * N * d) ^ 2 * P) (nbhd (3 * k * d) A) := by
        refine (hA.nbhd (3 * k * d) (by positivity)).mono ?_ subset_rfl
        gcongr
        exact Nat.le_of_succ_le hk
      have hsub : nbhd d (nbhd (3 * k * d) A) ⊆ balls z fun _ => r := by
        refine ((nbhd_nbhd _ _ A).trans (nbhd_mono ?_ subset_rfl)).trans hball
        nlinarith
      have hstep := H ι (49 * (1 + 3 * N * d) ^ 2 * P) d ((2 * C) ^ k * (ε + E)) q r j z (fun i => η i / N) (nbhd (3 * k * d) A) _ hd hcov (by positivity) hr hsub (fun i => ?_)
        (ih'.mono le_rfl hle subset_rfl)
      · rw [e, boostH_add]
        refine ⟨(boostH_vac _ _ _ _).trans ih'.vac, ?_, (norm_boostH _ _ _ _).trans_le ih'.norm, ?_⟩
        · have h1 := boostH_energy (T := T) j z (fun i => η i / N) (l / N) (fun i => ?_) (mul_nonneg (Real.exp_pos _).le hY0) ih'.energy
          · refine EnergiesIn.mono h1 (Set.Iic_subset_Iic.2 (le_of_eq ?_))
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
          · rw [abs_div, abs_of_pos hN0]
            exact div_le_div_of_nonneg_right (hηl i) hN0.le
        · refine (KE_tail_mono ?_ _).trans (hstep.trans ?_)
          · refine (nbhd_nbhd _ _ A).trans (nbhd_mono (le_of_eq ?_) subset_rfl)
            push_cast
            ring
          · refine mul_le_mul_of_nonneg_right ?_ hv.q_nonneg
            have h2 : E ≤ (2 * C) ^ k * (ε + E) := by
              have h3 : 1 ≤ (2 * C) ^ k := one_le_pow₀ (by linarith)
              nlinarith
            calc C * ((2 * C) ^ k * (ε + E) + 49 * (1 + 3 * N * d) ^ 2 * P * Real.exp (-(c * Real.sqrt d))) ≤ C * ((2 * C) ^ k * (ε + E) + (2 * C) ^ k * (ε + E)) := by gcongr
              _ = _ := by rw [pow_succ]; ring
      · rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        linarith [hη i]
  have h := key N le_rfl
  have e1 : (fun i : ι => (N : ℝ) * (η i / N)) = η := funext fun i => mul_div_cancel₀ _ hN0.ne'
  rw [e1, mul_div_cancel₀ _ hN0.ne'] at h
  exact h

/-! ### The evolution for times of both signs -/

theorem evolN_add {ι : Type} [Fintype ι] (τ τ' : ι → ℝ) (v : T.HH ι) : evolN T (fun i => τ i + τ' i) v = evolN T τ (evolN T τ' v) := by
  have e : evolN T (fun i => τ i + τ' i) = (evolN T τ).comp (evolN T τ') := by
    refine Eq.trans (congrArg HT.map (funext fun i => ?_)) (HT.map_comp _ _).symm
    ext x
    rw [ContinuousLinearMap.comp_apply, ← T.U_add]
    congr 2
    ext <;> simp
    ring
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

theorem evol_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧
    ∀ (ι : Type) [Fintype ι] (P d ε q Y' : ℝ) (τ : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), d₀ ≤ d → Cov P A → 0 ≤ ε → (∀ i, |τ i| ≤ Real.sqrt d) → Y' ≤ Y → St Em ε Y' q A v →
      St Em (C * (ε + P * Real.exp (-(c * Real.sqrt d)))) Y' q (nbhd (4 * d) A) (evolN T τ v) := by
  obtain ⟨C, c, d₀, hC, hc, hd₀, H⟩ := evol_tail_sign (Em := Em) hIn hω Y
  obtain ⟨C₄, hC₄, h4⟩ := poly_exp c hc
  refine ⟨C * (C + C + 196 * C₄), c / 2, d₀, by nlinarith, by positivity, hd₀, fun ι _ P d ε q Y' τ A v hd hA hε hτ hY' hv => ?_⟩
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hP : 1 ≤ P := hA.1
  have hq := hv.q_nonneg
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hd1
  have hs0 : 0 < s := by linarith
  have hsd : s ^ 2 = d := Real.sq_sqrt (by linarith)
  let τp : ι → ℝ := fun i => max (τ i) 0
  let τm : ι → ℝ := fun i => min (τ i) 0
  have e : evolN T τ v = evolN T τp (evolN T τm v) := by
    rw [← evolN_add]
    exact congrArg (fun t => evolN T t v) (funext fun i => by simp only [τp, τm]; rw [max_add_min, add_zero])
  have hm : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τm i = a * (-s) := fun i => by
    have h1 := abs_le.1 (hτ i)
    refine ⟨-(τm i) / s, ⟨div_nonneg (neg_nonneg.2 (min_le_right _ _)) hs0.le, (div_le_one hs0).2 ?_⟩, by field_simp⟩
    have : -s ≤ τm i := le_min h1.1 (by linarith)
    linarith
  have hp : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, τp i = a * s := fun i => by
    have h1 := abs_le.1 (hτ i)
    exact ⟨τp i / s, ⟨div_nonneg (le_max_right _ _) hs0.le, (div_le_one hs0).2 (max_le h1.2 hs0.le)⟩, by field_simp⟩
  have hv' := hv.mono le_rfl hY' subset_rfl
  have h1 := H ι P d ε q (-s) τm A v hd hA hε (by rw [abs_neg, abs_of_pos hs0]) hm hv'
  set ε₁ := C * (ε + P * Real.exp (-(c * s))) with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hv1 : St Em ε₁ Y q (nbhd (2 * d) A) (evolN T τm v) := ⟨(evolN_vac _ _).trans hv.vac, EnergiesIn.map hv'.energy (evolN_comm _), (norm_evolN _ _).trans_le hv.norm, h1⟩
  have h2 := H ι (49 * (1 + 2 * d) ^ 2 * P) d ε₁ q s τp (nbhd (2 * d) A) _ hd (hA.nbhd _ (by linarith)) hε₁0 (by rw [abs_of_pos hs0]) hp hv1
  rw [← e] at h2
  refine ⟨(evolN_vac _ _).trans hv.vac, EnergiesIn.map hv.energy (evolN_comm _), (norm_evolN _ _).trans_le hv.norm, ?_⟩
  refine (KE_tail_mono ((nbhd_nbhd _ _ A).trans (nbhd_mono (by linarith) subset_rfl)) _).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ hq))
  have h5 : (1 + 2 * d) ^ 2 ≤ 4 * (1 + s) ^ 4 := by
    have h6 : 1 + 2 * d ≤ 2 * (1 + s) ^ 2 := by nlinarith
    calc (1 + 2 * d) ^ 2 ≤ (2 * (1 + s) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
      _ = _ := by ring
  have h7 : 49 * (1 + 2 * d) ^ 2 * P * Real.exp (-(c * s)) ≤ 196 * C₄ * (P * Real.exp (-(c / 2 * s))) := by
    calc 49 * (1 + 2 * d) ^ 2 * P * Real.exp (-(c * s)) ≤ 49 * (4 * (1 + s) ^ 4) * P * Real.exp (-(c * s)) := by gcongr
      _ = 196 * P * ((1 + s) ^ 4 * Real.exp (-(c * s))) := by ring
      _ ≤ 196 * P * (C₄ * Real.exp (-(c / 2 * s))) := mul_le_mul_of_nonneg_left (h4 s hs0.le) (by positivity)
      _ = _ := by ring
  have h8 : Real.exp (-(c * s)) ≤ Real.exp (-(c / 2 * s)) := Real.exp_le_exp.2 (by nlinarith)
  have h9 : P * Real.exp (-(c * s)) ≤ P * Real.exp (-(c / 2 * s)) := by gcongr
  have h10 : 0 ≤ P * Real.exp (-(c / 2 * s)) := by positivity
  refine (mul_le_mul_of_nonneg_left ?_ (by linarith)).trans_eq (mul_assoc _ _ _).symm
  calc ε₁ + 49 * (1 + 2 * d) ^ 2 * P * Real.exp (-(c * s)) ≤ C * (ε + P * Real.exp (-(c / 2 * s))) + 196 * C₄ * (P * Real.exp (-(c / 2 * s))) := by
        refine add_le_add ?_ h7
        rw [hε₁]; gcongr
    _ ≤ (C + C + 196 * C₄) * (ε + P * Real.exp (-(c / 2 * s))) := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) hε, mul_nonneg (show 0 ≤ C by linarith) h10, mul_nonneg (show 0 ≤ C₄ by linarith) hε]

end

end IsingCompleteness.Mot
