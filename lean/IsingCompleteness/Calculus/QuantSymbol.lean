-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import IsingCompleteness.Calculus.QuantTensor
public import IsingCompleteness.Calculus.QuantCalc

/-!
# Smooth symbols of compact support, and matrices of symbols

`SymC K L δ A F` is the class of the paper: `F` is smooth, it vanishes outside of a ball of radius `K 0`, and its derivatives of order `N` are at most `K N A L ^ (δ N)`. The values are operators. The class of matrices has bounds
for the sums over the rows and over the columns, and the constants do not depend on the size of the matrix.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap FourierTransform BigOperators

section
variable {V M : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]

theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ n ≤ 2 ^ n := by gcongr; linarith
      _ ≤ 2 ^ n * (1 + x ^ n) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx n])
  · calc (1 + x) ^ n ≤ (2 * x) ^ n := by gcongr; linarith
      _ = 2 ^ n * x ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith

/-- The data of a Schwartz function. -/
noncomputable def Dat.ofS (f : 𝓢(V, M)) : Dat V M where
  P := V
  μ := volume
  f := ⇑(𝓕 f : 𝓢(V, M))
  j a := (2 * Real.pi) • a
  j_meas := measurable_id.const_smul _
  mom n := by
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    have h1 := ((𝓕 f : 𝓢(V, M)).integrable (μ := volume)).norm
    have h2 := (𝓕 f : 𝓢(V, M)).integrable_pow_mul volume n
    refine ((h1.add (h2.const_mul ((2 * Real.pi) ^ n))).const_mul (2 ^ n)).mono' ?_ (Eventually.of_forall fun a => ?_)
    · refine Continuous.aestronglyMeasurable ((Complex.continuous_ofReal.comp ?_).smul (𝓕 f : 𝓢(V, M)).continuous)
      fun_prop
    · have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg hp]
      have h3 := one_add_pow_le (x := 2 * Real.pi * ‖a‖) (by positivity) n
      calc (1 + 2 * Real.pi * ‖a‖) ^ n * ‖(𝓕 f : 𝓢(V, M)) a‖ ≤ (2 ^ n * (1 + (2 * Real.pi * ‖a‖) ^ n)) * ‖(𝓕 f : 𝓢(V, M)) a‖ := by gcongr
        _ = 2 ^ n * (‖(𝓕 f : 𝓢(V, M)) a‖ + (2 * Real.pi) ^ n * (‖a‖ ^ n * ‖(𝓕 f : 𝓢(V, M)) a‖)) := by rw [mul_pow]; ring

/-- The symbol of the data of a Schwartz function is the function. -/
theorem Dat.sym_ofS (f : 𝓢(V, M)) (l : V) : (Dat.ofS f).sym l = f l := by
  have h1 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  conv_rhs => rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun (a : V) => ?_)
  change Complex.exp (Complex.I * ((innerSL ℝ l ((2 * Real.pi) • a) : ℝ) : ℂ)) • (𝓕 f : 𝓢(V, M)) a = _
  congr 2
  rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- The class of the symbols of the paper: smooth functions with support in a ball of radius `K 0` and derivatives of order `N` of size at most `K N A L ^ (δ N)`. -/
structure SymC (K : ℕ → ℝ) (L δ A : ℝ) (F : V → M) : Prop where
  smooth : ContDiff ℝ ∞ F
  supp : ∀ l, K 0 < ‖l‖ → F l = 0
  bound : ∀ (N : ℕ) l, ‖iteratedFDeriv ℝ N F l‖ ≤ K N * A * L ^ (δ * N)

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace M] in
theorem SymC.compact {K : ℕ → ℝ} {L δ A : ℝ} {F : V → M} (h : SymC K L δ A F) : HasCompactSupport F := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (K 0)) fun l hl => h.supp l ?_
  rwa [mem_closedBall_zero_iff, not_le] at hl

/-- The data of a symbol. -/
noncomputable def SymC.dat {K : ℕ → ℝ} {L δ A : ℝ} {F : V → M} (h : SymC K L δ A F) : Dat V M := Dat.ofS (h.compact.toSchwartzMap h.smooth)

theorem SymC.sym_dat {K : ℕ → ℝ} {L δ A : ℝ} {F : V → M} (h : SymC K L δ A F) (l : V) : h.dat.sym l = F l := Dat.sym_ofS _ l

omit [CompleteSpace M] in
/-- The bounds of the class give the bounds for the moments of the density, with constants that depend on the dimension and on `K` only. -/
theorem mom_const (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ℕ → ℝ) :
    ∃ H : ℕ → ℝ, (∀ n, 1 ≤ H n) ∧ ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] (L δ A : ℝ) (F : V → M), 1 ≤ L → 0 ≤ δ → 0 ≤ A → ∀ h : SymC K L δ A F,
      MomLE H (Module.finrank ℝ V + 1) δ L A h.dat := by
  have hprop : ProperSpace V := FiniteDimensional.proper ℝ V
  set d : ℕ := Module.finrank ℝ V with hd
  set v₀ : ℝ := volume.real (closedBall (0 : V) (K 0)) with hv₀
  set J : ℝ := ∫ a : V, (1 + ‖a‖) ^ (-((d : ℝ) + 1)) with hJ
  have hJi : Integrable fun a : V => (1 + ‖a‖) ^ (-((d : ℝ) + 1)) := integrable_one_add_norm (by rw [← hd]; linarith)
  have hJ0 : 0 ≤ J := integral_nonneg fun a => by positivity
  have hv0 : 0 ≤ v₀ := measureReal_nonneg
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1), |K j| * v₀ with hS
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) hv0
  refine ⟨fun n => 1 + (2 * Real.pi) ^ n * (2 ^ (n + (d + 1)) * (2 ^ (n + (d + 1)) * S (n + (d + 1)) + S 0)) * J, fun n => ?_, fun M _ _ _ L δ A F hL hδ hA h n => ?_⟩
  · have := hS0 (n + (d + 1)); have := hS0 0
    exact le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := by linarith
  have hint : ∀ j : ℕ, Integrable (fun l => iteratedFDeriv ℝ j F l) := fun j =>
    (h.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport (h.compact.iteratedFDeriv j)
  have hInt : ∀ j : ℕ, ∫ l, ‖iteratedFDeriv ℝ j F l‖ ≤ |K j| * v₀ * A * L ^ (δ * j) := fun j => by
    have h0 : ∀ l ∉ closedBall (0 : V) (K 0), ‖iteratedFDeriv ℝ j F l‖ = 0 := fun l hl => by
      have h1 : F =ᶠ[𝓝 l] fun _ => (0 : M) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hl] with l' hl'
        refine h.supp l' ?_
        rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hl'
      have := (h1.iteratedFDeriv ℝ j).eq_of_nhds
      rw [this]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have h2 : ‖∫ l in closedBall (0 : V) (K 0), ‖iteratedFDeriv ℝ j F l‖‖ ≤ (|K j| * A * L ^ (δ * j)) * v₀ := by
      refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun l _ => ?_
      rw [norm_norm]
      refine (h.bound j l).trans ?_
      gcongr
      exact le_abs_self _
    exact (le_abs_self _).trans (h2.trans (le_of_eq (by ring)))
  have hdec : ∀ (m : ℕ) (a : V), ‖a‖ ^ m * ‖𝓕 F a‖ ≤ 2 ^ m * S m * A * L ^ (δ * m) := fun m a => by
    have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) (f := F) (h.smooth) (fun k n hk _ => by
      have : k = 0 := by simpa using hk
      subst this
      simpa using (hint n).norm) (k := 0) (n := m) le_rfl le_top a
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ?_
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_product, Finset.sum_singleton]
    have h2 : ∑ j ∈ Finset.range (m + 1), ∫ l, ‖iteratedFDeriv ℝ j F l‖ ≤ S m * A * L ^ (δ * m) := by
      rw [hS, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => (hInt j).trans ?_
      have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      gcongr
    calc (2 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), ∫ l, ‖iteratedFDeriv ℝ j F l‖ ≤ 2 ^ m * (S m * A * L ^ (δ * m)) := by gcongr
      _ = _ := by ring
  set m : ℕ := n + (d + 1) with hm
  set Q : ℝ := 2 ^ m * (2 ^ m * S m + S 0) * A * L ^ (δ * m) with hQ
  have hpt : ∀ a : V, (1 + ‖(2 * Real.pi) • a‖) ^ n * ‖𝓕 F a‖ ≤ (2 * Real.pi) ^ n * Q * (1 + ‖a‖) ^ (-((d : ℝ) + 1)) := fun a => by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h2 : 0 < 1 + ‖a‖ := by positivity
    have h3 : (1 + ‖a‖) ^ m * ‖𝓕 F a‖ ≤ Q := by
      have h4 := hdec m a
      have h5 := hdec 0 a
      simp only [pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, Real.rpow_zero, mul_one] at h5
      have h6 : S 0 * A ≤ S 0 * A * L ^ (δ * m) := le_mul_of_one_le_right (mul_nonneg (hS0 0) hA) (Real.one_le_rpow hL (by positivity))
      calc (1 + ‖a‖) ^ m * ‖𝓕 F a‖ ≤ (2 ^ m * (1 + ‖a‖ ^ m)) * ‖𝓕 F a‖ := by gcongr; exact one_add_pow_le (norm_nonneg a) m
        _ = 2 ^ m * (‖𝓕 F a‖ + ‖a‖ ^ m * ‖𝓕 F a‖) := by ring
        _ ≤ 2 ^ m * (S 0 * A * L ^ (δ * m) + 2 ^ m * S m * A * L ^ (δ * m)) := by gcongr; exact h5.trans h6
        _ = Q := by rw [hQ]; ring
    have h7 : (1 + ‖a‖) ^ (-((d : ℝ) + 1)) = ((1 + ‖a‖) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg h2.le]
      congr 1
      exact_mod_cast Real.rpow_natCast (1 + ‖a‖) (d + 1)
    rw [h7, norm_smul, Real.norm_of_nonneg (by positivity), le_mul_inv_iff₀ (by positivity)]
    calc (1 + 2 * Real.pi * ‖a‖) ^ n * ‖𝓕 F a‖ * (1 + ‖a‖) ^ (d + 1) ≤ ((2 * Real.pi) * (1 + ‖a‖)) ^ n * ‖𝓕 F a‖ * (1 + ‖a‖) ^ (d + 1) := by
          gcongr
          nlinarith [norm_nonneg a]
      _ = (2 * Real.pi) ^ n * ((1 + ‖a‖) ^ m * ‖𝓕 F a‖) := by rw [mul_pow, hm, pow_add]; ring
      _ ≤ _ := by gcongr
  have hQ0 : 0 ≤ Q := by have := hS0 m; have := hS0 0; positivity
  have e1 : h.dat.momN n = ∫ a : V, (1 + ‖(2 * Real.pi) • a‖) ^ n * ‖𝓕 F a‖ := rfl
  rw [e1]
  have e2 : δ * (n + ((d : ℝ) + 1)) = δ * m := by rw [hm]; push_cast; ring
  rw [e2]
  calc ∫ a : V, (1 + ‖(2 * Real.pi) • a‖) ^ n * ‖𝓕 F a‖ ≤ ∫ a : V, (2 * Real.pi) ^ n * Q * (1 + ‖a‖) ^ (-((d : ℝ) + 1)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun a => by positivity) (hJi.const_mul _) (Eventually.of_forall hpt)
    _ = (2 * Real.pi) ^ n * (2 ^ m * (2 ^ m * S m + S 0)) * J * A * L ^ (δ * m) := by rw [integral_const_mul, ← hJ, hQ]; ring
    _ ≤ _ := by
        gcongr
        linarith

end

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {W : Type} [Fintype W]

/-- Matrices of symbols, with the source as the first index: the sums of the derivatives over the rows and over the columns are bounded. -/
structure SymM (K : ℕ → ℝ) (L δ A : ℝ) (F : W → W → V → ℂ) : Prop where
  smooth : ∀ w z, ContDiff ℝ ∞ (F w z)
  supp : ∀ w z l, K 0 < ‖l‖ → F w z l = 0
  row : ∀ (N : ℕ) w l, ∑ z, ‖iteratedFDeriv ℝ N (F w z) l‖ ≤ K N * A * L ^ (δ * N)
  col : ∀ (N : ℕ) z l, ∑ w, ‖iteratedFDeriv ℝ N (F w z) l‖ ≤ K N * A * L ^ (δ * N)

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The matrix at a point, as an operator on families of vectors. -/
noncomputable def mtF (F : W → W → V → ℂ) (l : V) : Bd (Fml W X) := mtL fun w z => F w z l

variable {X}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Schur's test for symbols.** A matrix of symbols is a symbol with values in the operators on families, with the same constants. -/
theorem SymM.symC {K : ℕ → ℝ} {L δ A : ℝ} {F : W → W → V → ℂ} (h : SymM K L δ A F) (hK : ∀ n, 0 ≤ K n) (hL : 0 ≤ L) (hA : 0 ≤ A) : SymC K L δ A (mtF X F) := by
  have hs : ContDiff ℝ ∞ fun l => fun w z => F w z l := contDiff_pi.2 fun w => contDiff_pi.2 fun z => h.smooth w z
  have e : mtF X F = mtLL (W := W) (X := X) ∘ fun l => fun w z => F w z l := rfl
  refine ⟨by rw [e]; exact (mtLL (W := W) (X := X)).contDiff.comp hs, fun l hl => ?_, fun N l => ?_⟩
  · rw [mtF]
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun z => ?_
    rw [mtL_apply]
    simp [h.supp _ _ l hl]
  · have hb : 0 ≤ K N * A * L ^ (δ * N) := by have := hK N; positivity
    refine ContinuousMultilinearMap.opNorm_le_bound hb fun m => ?_
    have h1 : iteratedFDeriv ℝ N (mtF X F) l m = mtL fun w z => iteratedFDeriv ℝ N (F w z) l m := by
      rw [e, (mtLL (W := W) (X := X)).iteratedFDeriv_comp_left (hs.contDiffAt) (by exact_mod_cast le_top)]
      change mtLL (W := W) (X := X) (iteratedFDeriv ℝ N (fun l => fun w z => F w z l) l m) = _
      rw [mtLL_apply]
      congr 1
      funext w z
      let P : (W → W → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj z).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W => W → ℂ) w)
      have h2 := P.iteratedFDeriv_comp_left (x := l) (hs.contDiffAt) (i := N) (by exact_mod_cast le_top)
      have h3 := DFunLike.congr_fun h2 m
      exact h3.symm
    rw [h1]
    have hm0 : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    refine norm_mtL_le (by positivity) (fun w => ?_) fun z => ?_
    · calc ∑ z, ‖iteratedFDeriv ℝ N (F w z) l m‖ ≤ ∑ z, ‖iteratedFDeriv ℝ N (F w z) l‖ * ∏ i, ‖m i‖ := Finset.sum_le_sum fun z _ => ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact h.row N w l
    · calc ∑ w, ‖iteratedFDeriv ℝ N (F w z) l m‖ ≤ ∑ w, ‖iteratedFDeriv ℝ N (F w z) l‖ * ∏ i, ‖m i‖ := Finset.sum_le_sum fun w _ => ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact h.col N z l

/-- If the values of a symbol commute with the motions, so do the values of its density. -/
theorem SymC.comm {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {K : ℕ → ℝ} {L δ A : ℝ} {F : V → Bd X} (h : SymC K L δ A F) {𝔾 : LocGroup E V} {h' : ℝ}
    (Γ : LocRep 𝔾 h' X) (hF : ∀ l a x, F l (Γ.G a x) = Γ.G a (F l x)) : h.dat.Comm Γ := by
  have hi : Integrable F := h.smooth.continuous.integrable_of_hasCompactSupport h.compact
  have hi' : ∀ p : V, Integrable (fun v => Real.fourierChar (-inner ℝ v p) • F v) := fun p => (Real.fourierIntegral_convergent_iff p).2 hi
  suffices hval : ∀ (p a : V) (x : X), (𝓕 F p) (Γ.G a x) = Γ.G a (𝓕 F p x) from fun p a x => hval p a x
  intro p a x
  rw [Real.fourier_eq, ContinuousLinearMap.integral_apply (hi' p), ContinuousLinearMap.integral_apply (hi' p), ← ContinuousLinearMap.integral_comp_comm _ ((hi' p).apply_continuousLinearMap x)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (Real.fourierChar (-inner ℝ v p) • F v) (Γ.G a x) = Γ.G a ((Real.fourierChar (-inner ℝ v p) • F v) x)
  rw [Circle.smul_def, _root_.smul_apply, _root_.smul_apply, map_smul, hF]

end

end IsingCompleteness.Quant
