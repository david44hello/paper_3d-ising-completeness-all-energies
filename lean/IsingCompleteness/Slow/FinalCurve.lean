-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalDiscrete

/-!
# The output for one vector and one time

`output_at` is the part of the assembly that belongs to one vector and one time `τ`: two curves `W`, `W'` (above two thresholds) with bounds at every time in `[0, τ]` give the conclusion of `TowerOutput` on the slightly shorter interval `[0, τ - N₁]`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

/-! ### Means -/

/-- The mean of a square root is at most the square root of the mean. -/
theorem mean_sqrt_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s) : (mean t fun s => Real.sqrt (f s)) ≤ Real.sqrt (mean t f) := by
  have hA := mean_nonneg ht hf h0
  -- for every number `b > 0` the root is at most `f / (2 b) + b / 2`
  have key : ∀ b > 0, (mean t fun s => Real.sqrt (f s)) ≤ (2 * b)⁻¹ * mean t f + b / 2 := fun b hb => by
    have e := mean_add (t := t) (f := fun s => (2 * b)⁻¹ * f s) (g := fun _ => b / 2) (continuous_const.mul hf) continuous_const
    rw [mean_const_mul, mean_const ht] at e
    rw [← e]
    refine mean_mono ht hf.sqrt ((continuous_const.mul hf).add continuous_const) fun s hs => ?_
    have h1 := Real.sq_sqrt (h0 s hs)
    have h2 := sq_nonneg (Real.sqrt (f s) - b)
    rw [inv_mul_eq_div, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith
  rcases hA.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ε hε
    rw [← h] at this; linarith
  · have hb := Real.sqrt_pos.2 h
    refine (key _ hb).trans (le_of_eq ?_)
    have h1 := Real.sq_sqrt hA
    field_simp
    nlinarith

/-- The mean over a slightly shorter time. -/
theorem mean_short {t₀ t M : ℝ} (h0 : 0 < t₀) (h1 : t₀ ≤ t) {f : ℝ → ℝ} (hf : Continuous f) (hM : ∀ s ∈ Set.Icc 0 t, |f s| ≤ M) : |mean t₀ f - mean t f| ≤ 2 * M * (t - t₀) / t := by
  have ht : 0 < t := h0.trans_le h1
  have a1 : ‖∫ s in (0 : ℝ)..t₀, f s‖ ≤ M * |t₀ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le h0.le] at hs; exact hM s ⟨hs.1.le, hs.2.trans h1⟩
  have a2 : ‖∫ s in t₀..t, f s‖ ≤ M * |t - t₀| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
    rw [Set.uIoc_of_le h1] at hs; exact hM s ⟨h0.le.trans hs.1.le, hs.2⟩
  rw [sub_zero, abs_of_pos h0, Real.norm_eq_abs] at a1
  rw [abs_of_nonneg (by linarith), Real.norm_eq_abs] at a2
  have e1 : mean t₀ f - mean t f = (t - t₀) / (t₀ * t) * (∫ s in (0 : ℝ)..t₀, f s) - t⁻¹ * ∫ s in t₀..t, f s := by
    unfold mean
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 t₀) (hf.intervalIntegrable t₀ t)]
    field_simp; ring
  rw [e1]
  calc _ ≤ (t - t₀) / (t₀ * t) * (M * t₀) + t⁻¹ * (M * (t - t₀)) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]; gcongr
        · rw [abs_mul, abs_of_pos (by positivity : 0 < t⁻¹)]; gcongr
    _ = _ := by field_simp; ring

theorem mean_sub {t : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : (mean t fun s => f s - g s) = mean t f - mean t g := by
  unfold mean; rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_sub]

/-- The mean of `C r + C s + e`. -/
theorem mean_roots {t : ℝ} (ht : 0 < t) (C e : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : (mean t fun s => C * f s + C * g s + e) = C * mean t f + C * mean t g + e := by
  have d1 := mean_add (t := t) (f := fun s => C * f s + C * g s) (g := fun _ => e) ((continuous_const.mul hf).add (continuous_const.mul hg)) continuous_const
  have d2 := mean_add (t := t) (f := fun s => C * f s) (g := fun s => C * g s) (continuous_const.mul hf) (continuous_const.mul hg)
  rw [d1, d2, mean_const ht, mean_const_mul, mean_const_mul]

/-- The limit of a function with values in an interval along an ultrafilter. -/
theorem exists_ultra_lim {A : Type*} (𝒱 : Ultrafilter A) {f : A → ℝ} {M : ℝ} (h : ∀ᶠ a in (𝒱 : Filter A), f a ∈ Set.Icc 0 M) : ∃ x ∈ Set.Icc 0 M, Tendsto f 𝒱 (nhds x) := by
  obtain ⟨x, hx, h1⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒱.map f) (le_principal_iff.2 (Ultrafilter.mem_map.2 h))
  exact ⟨x, hx, h1⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The number of the factors. -/
noncomputable def numF {J : Idx} (k₀ : ℕ) (w : T.Fam J) : ℝ := qf ((factorRep T J k₀).Φ (ContinuousLinearMap.id ℂ T.H)) w

theorem numF_mem {J : Idx} (k₀ : ℕ) {v : T.Fam J} (hv : ‖v‖ ≤ 2) : numF k₀ v ∈ Set.Icc (0 : ℝ) (4 * k₀) := by
  refine ⟨qf_nonneg ((factorRep T J k₀).pos _ ContinuousLinearMap.isPositive_one) v, (factorRep_id_le J k₀ v).trans ?_⟩
  calc (k₀ : ℝ) * ‖v‖ ^ 2 ≤ k₀ * 2 ^ 2 := by gcongr
    _ = _ := by ring

theorem numF_continuous {J : Idx} (k₀ : ℕ) {W : ℝ → T.Fam J} (hW : Continuous W) : Continuous fun s => numF k₀ (W s) := (qf_continuous _).comp hW

/-! ### The evolution over several steps -/

theorem evolF_zero {J : Idx} (v : T.Fam J) : T.evolF J ((0 : ℕ) : ℝ) v = v := by
  refine lp.ext (funext fun j => ?_)
  rw [evolF_apply, evol_eq]
  have : (fun _ : J.ι j => ev T ((0 : ℕ) : ℝ)) = fun _ => ContinuousLinearMap.id ℂ T.H := by
    funext _; unfold ev tm; simp only [Nat.cast_zero, neg_zero]; exact T.U_zero
  rw [this, HT.map_id]; rfl

theorem evolF_succ {J : Idx} (j : ℕ) (v : T.Fam J) : T.evolF J ((j + 1 : ℕ) : ℝ) v = T.evolF J 1 (T.evolF J (j : ℝ) v) := by
  refine lp.ext (funext fun i => ?_)
  rw [evolF_apply, evolF_apply, evolF_apply, evol_eq, evol_eq, evol_eq, ← ContinuousLinearMap.comp_apply, HT.map_comp]
  congr 2; funext _; ext x
  rw [ContinuousLinearMap.comp_apply]; unfold ev
  rw [← T.U_add, tm_add]; congr 2; push_cast; ring_nf

theorem evol_steps {J : Idx} {W : ℝ → T.Fam J} {τ η : ℝ} (h : ∀ s ∈ Set.Icc 0 τ, ‖T.evolF J 1 (W s) - W (s + 1)‖ ≤ η) :
    ∀ (j : ℕ) (s : ℝ), 0 ≤ s → s + j ≤ τ → ‖T.evolF J j (W s) - W (s + j)‖ ≤ j * η
  | 0, s, _, _ => by rw [evolF_zero]; simp
  | j + 1, s, hs, hj => by
    have hj' : s + j + 1 ≤ τ := by push_cast at hj; linarith
    have h6 := evol_steps h j s hs (by linarith)
    have h7 := h (s + j) ⟨add_nonneg hs (Nat.cast_nonneg j), by linarith⟩
    have h9 : ‖T.evolF J 1 (T.evolF J (j : ℝ) (W s)) - T.evolF J 1 (W (s + j))‖ ≤ j * η := by rw [← map_sub, evolF_norm]; exact h6
    rw [evolF_succ]
    have e1 : s + ((j + 1 : ℕ) : ℝ) = s + j + 1 := by push_cast; ring
    rw [e1]
    calc _ ≤ ‖T.evolF J 1 (T.evolF J (j : ℝ) (W s)) - T.evolF J 1 (W (s + j))‖ + ‖T.evolF J 1 (W (s + j)) - W (s + j + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ j * η + η := add_le_add h9 h7
      _ = _ := by push_cast; ring

/-! ### One vector and one time -/

/-- **The output at one time.** `b s` stands for the form of the compact operator in the vector at the time `s`, `I` for the mean of the function of the mass. -/
theorem output_at (X : Wigner T) {J J' : Idx} {W : ℝ → T.Fam J} {W' : ℝ → T.Fam J'} (hWc : Continuous W) (hWc' : Continuous W') (hW2 : ∀ s, ‖W s‖ ≤ 2) (hW2' : ∀ s, ‖W' s‖ ≤ 2)
    {Y : ℝ} {k₀ N₁ : ℕ} {τ η e ε C₁ B I I' : ℝ} {hG hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)} {P₁ : Prop} {b : ℝ → ℝ} {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (hp : ∀ p, (t p).IsPositive)
    (hη : 0 < η) (he : 0 < e) (hε : 0 < ε) (hC₁ : 0 ≤ C₁) (he1 : e ≤ ε / 16) (he2 : 8 * e ≤ (ε / (16 * (C₁ + 1))) ^ 2)
    (hB1 : 4 * (k₀ : ℝ) ≤ B) (hB2 : hBound k₀ hK * 4 ≤ B) (t9 : N₁ < τ) (t10 : 2 * N₁ / τ ≤ η) (t11 : 2 * B * N₁ / τ ≤ min (η / 4) e) (t12 : 2 * (N₁ : ℝ) ≤ τ)
    (h1 : ∀ s ∈ Set.Icc 0 τ, (∃ w', ‖W s - w'‖ ≤ η / (N₁ + 1) ∧ RegFam Y k₀ w') ∧ ‖T.evolF J 1 (W s) - W (s + 1)‖ ≤ η / (N₁ + 1))
    (h2 : ∀ s ∈ Set.Icc 0 τ, |qf (famOp T J k₀ hG) (W s) - I'| ≤ η / 4) (hI : |I' - I| ≤ η / 4) (h3 : (mean τ fun s => qf (famOp T J k₀ hK) (W s)) ≤ η / 2)
    (h4 : ∀ s ∈ Set.Icc 0 τ, numF k₀ (W s) ≤ numF k₀ (W' s) + e ∧
      (∀ D : Finset ℝ, qf ((factorRep T J k₀).Φ (offMass T D)) (W s) ≤ C₁ * Real.sqrt (qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (W s)) + C₁ * Real.sqrt (numF k₀ (W' s) - numF k₀ (W s) + e) + e) ∧
      qf (cardProj T J 1) (W s) ≤ C₁ * Real.sqrt (b s) + C₁ * Real.sqrt (numF k₀ (W' s) - numF k₀ (W s) + e) + e)
    (hone : P₁ → ∀ s, b s ≤ 2 * e) (hν : (mean τ fun s => numF k₀ (W' s)) - (mean τ fun s => numF k₀ (W s)) ≤ 4 * e) :
    ∃ (w : ℝ → T.Fam J) (t₀ : ℝ), TowerCurve Y k₀ N₁ η t₀ w ∧ (mean t₀ fun s => qf (famOp T J k₀ hK) (w s)) ≤ η ∧ |(mean t₀ fun s => qf (famOp T J k₀ hG) (w s)) - I| ≤ η ∧
      (P₁ → (mean t₀ fun s => qf (cardProj T J 1) (w s)) ≤ ε) ∧
      ∀ D : Finset ℝ, (mean t₀ fun s => qf ((factorRep T J k₀).Φ (offMass T D)) (w s)) ≤ 3 * (C₁ + 1) * Real.sqrt (mean t₀ fun s => qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (w s)) + ε := by
  have hN0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hτ0 : 0 < τ := lt_of_le_of_lt hN0 t9
  have hroot : C₁ * (ε / (16 * (C₁ + 1))) ≤ ε / 16 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = τ - N₁ := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by linarith
  have ht₀τ : t₀ ≤ τ := by linarith
  have hqc : ∀ Q : T.Fam J →L[ℂ] T.Fam J, Continuous fun s => qf Q (W s) := fun Q => (qf_continuous Q).comp hWc
  have hcn := numF_continuous k₀ hWc
  have hcn' := numF_continuous k₀ hWc'
  have hshort : ∀ {f : ℝ → ℝ}, Continuous f → (∀ s, |f s| ≤ B) → |mean t₀ f - mean τ f| ≤ min (η / 4) e := fun {f} hf hfB => by
    refine (mean_short ht₀0 ht₀τ hf fun s _ => hfB s).trans (le_trans (le_of_eq ?_) t11)
    rw [ht₀, sub_sub_cancel]
  have hrange : ∀ s ∈ Set.Icc 0 t₀, s ∈ Set.Icc 0 τ := fun s hs => ⟨hs.1, hs.2.trans ht₀τ⟩
  -- the numbers of the factors in the mean over `[0, t₀]`
  have hdc : Continuous fun s => numF k₀ (W' s) - numF k₀ (W s) + e := (hcn'.sub hcn).add continuous_const
  have hdiff : (mean t₀ fun s => numF k₀ (W' s) - numF k₀ (W s) + e) ≤ 8 * e := by
    have b1 := hshort hcn' fun s => by rw [abs_of_nonneg (numF_mem k₀ (hW2' s)).1]; exact (numF_mem k₀ (hW2' s)).2.trans hB1
    have b2 := hshort hcn fun s => by rw [abs_of_nonneg (numF_mem k₀ (hW2 s)).1]; exact (numF_mem k₀ (hW2 s)).2.trans hB1
    have b3 := (abs_le.1 (b1.trans (min_le_right _ _))).2
    have b4 := (abs_le.1 (b2.trans (min_le_right _ _))).1
    have e1 := mean_add (t := t₀) (f := fun s => numF k₀ (W' s) - numF k₀ (W s)) (g := fun _ => e) (hcn'.sub hcn) continuous_const
    rw [e1, mean_const ht₀0, mean_sub hcn' hcn]; linarith
  have hdiff0 : ∀ s ∈ Set.Icc 0 t₀, 0 ≤ numF k₀ (W' s) - numF k₀ (W s) + e := fun s hs => by linarith [(h4 s (hrange s hs)).1]
  have hdroot : C₁ * (mean t₀ fun s => Real.sqrt (numF k₀ (W' s) - numF k₀ (W s) + e)) ≤ ε / 16 :=
    (mul_le_mul_of_nonneg_left ((mean_sqrt_le ht₀0 hdc hdiff0).trans (Real.sqrt_le_iff.2 ⟨by positivity, hdiff.trans he2⟩)) hC₁).trans hroot
  have hsteps := evol_steps fun s hs => (h1 s hs).2
  have hNη : (N₁ : ℝ) * (η / (N₁ + 1)) ≤ η := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hη0 : 0 ≤ η / (N₁ + 1) := by positivity
  refine ⟨W, t₀, ⟨ht₀0, hWc, ?_, fun s _ => hW2 s, fun j hj s hs => ?_, fun s hs => ?_⟩, ?_, ?_, fun hF => ?_, fun D => ?_⟩
  · -- the time is long
    rw [div_le_iff₀ hτ0] at t10
    rw [div_le_iff₀ ht₀0]; nlinarith
  · have hjN : (j : ℝ) ≤ N₁ := by exact_mod_cast hj
    exact (hsteps j s hs.1 (by linarith [hs.2])).trans ((mul_le_mul_of_nonneg_right hjN hη0).trans hNη)
  · obtain ⟨w', hw', hreg⟩ := (h1 s (hrange s hs)).1
    exact ⟨w', hw'.trans (div_le_self hη.le (by linarith)), hreg⟩
  · -- the kinetic energy
    have hKb : ∀ s, |qf (famOp T J k₀ hK) (W s)| ≤ B := fun s => by
      refine (qf_le _ _).trans (le_trans ?_ hB2)
      calc _ ≤ hBound k₀ hK * 2 ^ 2 := by gcongr; exacts [hBound_nonneg _ _, norm_famOp_le _ _ _, hW2 s]
        _ = _ := by norm_num
    have b2 := (abs_le.1 ((hshort (hqc (famOp T J k₀ hK)) hKb).trans (min_le_left _ _))).2
    linarith
  · -- the total mass
    have b5 : |(mean t₀ fun s => qf (famOp T J k₀ hG) (W s)) - I'| ≤ η / 4 := by
      rw [abs_le]
      constructor
      · have := mean_mono ht₀0 (continuous_const (y := I' - η / 4)) (hqc (famOp T J k₀ hG)) fun s hs => by linarith [(abs_le.1 (h2 s (hrange s hs))).1]
        rw [mean_const ht₀0] at this; linarith
      · have := mean_mono ht₀0 (hqc (famOp T J k₀ hG)) (continuous_const (y := I' + η / 4)) fun s hs => by linarith [(abs_le.1 (h2 s (hrange s hs))).2]
        rw [mean_const ht₀0] at this; linarith
    have b6 := abs_sub_le (mean t₀ fun s => qf (famOp T J k₀ hG) (W s)) I' I
    linarith
  · -- one factor
    have b1 : ∀ s ∈ Set.Icc 0 t₀, qf (cardProj T J 1) (W s) ≤ C₁ * (ε / (16 * (C₁ + 1))) + C₁ * Real.sqrt (numF k₀ (W' s) - numF k₀ (W s) + e) + e := fun s hs => by
      refine ((h4 s (hrange s hs)).2.2).trans ?_
      have d1 : Real.sqrt (b s) ≤ ε / (16 * (C₁ + 1)) := Real.sqrt_le_iff.2 ⟨by positivity, (hone hF s).trans (by linarith)⟩
      linarith [mul_le_mul_of_nonneg_left d1 hC₁]
    have b2 := mean_mono ht₀0 (hqc (cardProj T J 1)) (((continuous_const (y := C₁ * (ε / (16 * (C₁ + 1))))).add (continuous_const.mul hdc.sqrt)).add continuous_const) b1
    have b3 := mean_roots ht₀0 C₁ e (f := fun _ => ε / (16 * (C₁ + 1))) (g := fun s => Real.sqrt (numF k₀ (W' s) - numF k₀ (W s) + e)) continuous_const hdc.sqrt
    rw [mean_const ht₀0] at b3
    have b4 := b2.trans_eq b3
    linarith
  · -- clusters of a fixed size
    have hcutc := hqc ((factorRep T J k₀).Φ (cutOp X ht hb D))
    have hcut0 : ∀ s, 0 ≤ qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (W s) := fun s => qf_nonneg ((factorRep T J k₀).pos _ (cutOp_pos X ht hb hp D)) _
    have b1 := mean_mono ht₀0 (hqc ((factorRep T J k₀).Φ (offMass T D))) (((continuous_const.mul hcutc.sqrt).add (continuous_const.mul hdc.sqrt)).add continuous_const) fun s hs => (h4 s (hrange s hs)).2.1 D
    have b1' := b1.trans_eq (mean_roots ht₀0 C₁ e hcutc.sqrt hdc.sqrt)
    have b2 := mul_le_mul_of_nonneg_left (mean_sqrt_le ht₀0 hcutc fun s _ => hcut0 s) hC₁
    have b3 : C₁ * Real.sqrt (mean t₀ fun s => qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (W s)) ≤ 3 * (C₁ + 1) * Real.sqrt (mean t₀ fun s => qf ((factorRep T J k₀).Φ (cutOp X ht hb D)) (W s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith

end

end IsingCompleteness.Fin6
