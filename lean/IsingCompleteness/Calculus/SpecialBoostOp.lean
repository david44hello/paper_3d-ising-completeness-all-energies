-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostInv
public import IsingCompleteness.Calculus.SpecialBoostRow
public import IsingCompleteness.Calculus.SpecialBoostStep

/-!
# Quantized functions as operators of the abstract calculus

`T.quant 0 L F` is the integral of the motions against the density `hatF F`. In the Euclidean coordinates of the configurations this is the operator `Quant.Op` of the abstract calculus, for finite families and matrices of functions. So the theorems on a chain apply:
`fin_flat` and `fin_disj` are the two estimates of the commutator with a motion of bounded parameter.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Quant Blk
open scoped BigOperators InnerProductSpace FourierTransform Topology
open MeasureTheory Filter

section bridge
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {W : Type} [Fintype W]

/-- A matrix of functions of the configurations in the Euclidean coordinates. -/
noncomputable def crdF (F : W → W → (Fin n → Pt) → ℂ) : W → W → Quant.Par n → ℂ := fun w y l => F w y (eP (Fin n) l)

/-- The coordinates as a continuous linear map. -/
noncomputable def ePc (n : ℕ) : Quant.Par n →L[ℝ] (Fin n → Pt) := LinearMap.toContinuousLinearMap (eP (Fin n)).toLinearMap

theorem crdF_smooth {F : W → W → (Fin n → Pt) → ℂ} (hs : ∀ w y, ContDiff ℝ (⊤ : ℕ∞) (F w y)) (w y : W) : ContDiff ℝ (⊤ : ℕ∞) (crdF F w y) := (hs w y).comp (ePc n).contDiff

theorem crdF_compact {F : W → W → (Fin n → Pt) → ℂ} (hc : ∀ w y, HasCompactSupport (F w y)) (w y : W) : HasCompactSupport (crdF F w y) :=
  (hc w y).comp_homeomorph (eP (Fin n)).toContinuousLinearEquiv.toHomeomorph

theorem mtF_smooth (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] {F : W → W → Quant.Par n → ℂ} (hs : ∀ w y, ContDiff ℝ (⊤ : ℕ∞) (F w y)) : ContDiff ℝ (⊤ : ℕ∞) (mtF X F) := by
  have hm : (mtF X F) = mtLL (W := W) (X := X) ∘ fun l => fun w y => F w y l := rfl
  rw [hm]; exact (mtLL (W := W) (X := X)).contDiff.comp (contDiff_pi.2 fun w => contDiff_pi.2 fun y => hs w y)

theorem mtF_compact (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] {F : W → W → Quant.Par n → ℂ} (hc : ∀ w y, HasCompactSupport (F w y)) : HasCompactSupport (mtF X F) := by
  have hK : IsCompact (⋃ p : W × W, tsupport (F p.1 p.2)) := isCompact_iUnion fun p => hc p.1 p.2
  refine HasCompactSupport.intro hK fun l hl => ?_
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
  rw [mtF, mtL_apply]
  have : ∀ w, F w y l = 0 := fun w => image_eq_zero_of_notMem_tsupport fun hl' => hl (Set.mem_iUnion.2 ⟨(w, y), hl'⟩)
  simp [this]

/-- The Fourier transform of a matrix of functions, by components. -/
theorem fourier_mtF (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {F : W → W → Quant.Par n → ℂ} (hs : ∀ w y, ContDiff ℝ (⊤ : ℕ∞) (F w y)) (hc : ∀ w y, HasCompactSupport (F w y)) (p : Quant.Par n) (x : Fml W X) (y : W) :
    (𝓕 (mtF X F) p x) y = ∑ w, 𝓕 (F w y) p • x w := by
  have hi : Integrable (mtF X F) := (mtF_smooth X hs).continuous.integrable_of_hasCompactSupport (mtF_compact X hc)
  have hi' : Integrable (fun v => Real.fourierChar (-inner ℝ v p) • mtF X F v) := (Real.fourierIntegral_convergent_iff p).2 hi
  have hj : ∀ w, Integrable (fun v => Real.fourierChar (-inner ℝ v p) • F w y v) := fun w => (Real.fourierIntegral_convergent_iff p).2 ((hs w y).continuous.integrable_of_hasCompactSupport (hc w y))
  let A : Bd (Fml W X) →L[ℂ] X := (PiLp.proj 2 (fun _ : W => X) y : Fml W X →L[ℂ] X).comp (ContinuousLinearMap.apply ℂ (Fml W X) x)
  have h1 : A (𝓕 (mtF X F) p) = ∫ v, A (Real.fourierChar (-inner ℝ v p) • mtF X F v) := by
    rw [Real.fourier_eq]; exact (A.integral_comp_comm hi').symm
  change A (𝓕 (mtF X F) p) = _
  rw [h1]
  have h2 : ∀ w, 𝓕 (F w y) p • x w = ∫ v, (Real.fourierChar (-inner ℝ v p) • F w y v) • x w := fun w => by rw [Real.fourier_eq, integral_smul_const]
  simp only [h2]
  rw [← integral_finsetSum _ fun w _ => (hj w).smul_const (x w)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change ((Real.fourierChar (-inner ℝ v p) • mtF X F v) x) y = _
  have h3 : ((Real.fourierChar (-inner ℝ v p) • mtF X F v) x) y = Real.fourierChar (-inner ℝ v p) • ((mtF X F v x) y) := rfl
  rw [h3, mtF, mtL_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => (smul_assoc _ _ _).symm

theorem G_eq_expoN (L : ℝ) (hL : L ≠ 0) (a : Quant.Par n) (x : Fml W (T.HH (Fin n))) (w : W) :
    (qRep T (Equiv.refl (Fin n)) 0 L hL W).G a x w = T.expoN 0 L (eA (Fin n) a) (x w) := by
  have h := tRep_expo (T := T) (Equiv.refl (Fin n)) 0 L hL a
  change (tRep T (Equiv.refl (Fin n)) 0 L hL).G a (x w) = _
  rw [h]; rfl

/-- **The operator of the abstract calculus is the matrix of the quantized functions.** -/
theorem op_quant (L : ℝ) (hL : L ≠ 0) {F : W → W → (Fin n → Pt) → ℂ} (hs : ∀ w y, ContDiff ℝ (⊤ : ℕ∞) (F w y)) (hc : ∀ w y, HasCompactSupport (F w y)) (v : Fml W (T.HH (Fin n))) (y : W) :
    (Op T (Equiv.refl (Fin n)) 0 L hL (crdF F) v) y = ∑ w, T.quant 0 L (F w y) (v w) := by
  have hs' := crdF_smooth hs
  have hc' := crdF_compact hc
  set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL W with hΓ
  have h1 : Op T (Equiv.refl (Fin n)) 0 L hL (crdF F) = (Dat.ofS ((mtF_compact (T.HH (Fin n)) hc').toSchwartzMap (mtF_smooth (T.HH (Fin n)) hs'))).op Γ := quant_eq Γ _ _
  set σ := Dat.ofS ((mtF_compact (T.HH (Fin n)) hc').toSchwartzMap (mtF_smooth (T.HH (Fin n)) hs')) with hσ
  have hf : ∀ p : Quant.Par n, σ.f p = 𝓕 (mtF (T.HH (Fin n)) (crdF F)) p := fun p => rfl
  have hint := σ.int_app (Γ.cont_G v) (C := ‖v‖) (n := 0) fun a => by simp [Γ.norm_G]
  let pr : Fml W (T.HH (Fin n)) →L[ℂ] T.HH (Fin n) := PiLp.proj 2 (fun _ : W => T.HH (Fin n)) y
  have h2 : (σ.op Γ v) y = ∫ p : Quant.Par n, ∑ w, 𝓕 (crdF F w y) p • T.expoN 0 L (eA (Fin n) ((2 * Real.pi) • p)) (v w) := by
    refine (pr.integral_comp_comm hint).symm.trans (integral_congr_ae (Eventually.of_forall fun (p : Quant.Par n) => ?_))
    change (σ.f p (Γ.G ((2 * Real.pi) • p) v)) y = _
    rw [hf, fourier_mtF _ hs' hc']
    exact Finset.sum_congr rfl fun w _ => by rw [G_eq_expoN]
  rw [h1, h2]
  have hD : ∀ w, Integrable (hatF (F w y)) := fun w => hatF_integrable (hs w y) (hc w y)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcF : (cF (Fin n) : ℂ) ≠ 0 := by exact_mod_cast cF_pos.ne'
  -- one member
  have h3 : ∀ w, T.quant 0 L (F w y) (v w) = ∫ p : Quant.Par n, 𝓕 (crdF F w y) p • T.expoN 0 L (eA (Fin n) ((2 * Real.pi) • p)) (v w) := fun w => by
    rw [quant_spec T (hD w), ← integral_eA]
    let Φ : Quant.Par n → T.HH (Fin n) := fun q => 𝓕 (crdF F w y) q • T.expoN 0 L (eA (Fin n) ((2 * Real.pi) • q)) (v w)
    have h4 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (V5 (Fin n)))) Φ (R := 2 * Real.pi) (by positivity)
    rw [finrank_V5] at h4
    have h5 : ∫ p, Φ p = cF (Fin n) • ∫ q : V5 (Fin n), Φ ((2 * Real.pi)⁻¹ • q) := by
      rw [h4, smul_smul]
      unfold cF
      rw [inv_mul_cancel₀ (by positivity), one_smul]
    change _ = ∫ p, Φ p
    rw [h5, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Φ]
    rw [hatF_coord, smul_inv_smul₀ hpi, ← Complex.coe_smul, smul_smul]
    rfl
  have h6 : ∀ w, Integrable fun p : Quant.Par n => 𝓕 (crdF F w y) p • T.expoN 0 L (eA (Fin n) ((2 * Real.pi) • p)) (v w) := fun w => by
    have h7 : Integrable (𝓕 (crdF F w y)) := by
      have h8 : Integrable fun q : V5 (Fin n) => hatF (F w y) (eA (Fin n) q) := (eA_mp.integrable_comp_emb eA_emb).2 (hD w)
      have h9 : Integrable fun q : V5 (Fin n) => 𝓕 (crdF F w y) ((2 * Real.pi)⁻¹ • q) := by
        refine (h8.const_mul ((cF (Fin n) : ℂ)⁻¹)).congr (Eventually.of_forall fun q => ?_)
        simp only
        rw [hatF_coord, ← mul_assoc, inv_mul_cancel₀ hcF, one_mul]
        rfl
      exact (integrable_comp_smul_iff volume _ (inv_ne_zero hpi)).1 h9
    refine (h7.norm.mul_const ‖v w‖).mono' (h7.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun p => ?_)
    · have hcA : Continuous (eA (Fin n)) := (eA (Fin n)).toLinearMap.continuous_of_finiteDimensional
      exact (expoN_continuous T 0 L (v w)).comp (hcA.comp (continuous_const_smul _))
    · rw [norm_smul, expoN_norm]
  rw [integral_finsetSum _ fun w _ => h6 w]
  exact Finset.sum_congr rfl fun w _ => (h3 w).symm

end bridge

/-! ### Rows -/

section rows
variable {W X : Type} [Fintype W] [DecidableEq W] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The projection to the member `i` of a family. -/
noncomputable def prW (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (i : W) : Bd (Fml W X) := mtL fun w y => if w = i ∧ y = i then 1 else 0

omit [CompleteSpace X] in
theorem prW_apply (i : W) (x : Fml W X) (y : W) : prW X i x y = if y = i then x i else 0 := by
  unfold prW
  rw [mtL_apply]
  by_cases hy : y = i
  · subst hy; simp
  · simp [hy]

omit [CompleteSpace X] in
theorem prW_sum : ∑ i, prW (W := W) X i = 1 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
  change ((∑ i, prW X i) x) y = x y
  rw [ContinuousLinearMap.sum_apply]
  have : (∑ i, prW X i x) y = ∑ i, (prW X i x) y := by
    change (PiLp.proj 2 (fun _ : W => X) y : Fml W X →L[ℂ] X) _ = _
    rw [map_sum]; rfl
  rw [this]
  simp [prW_apply]

omit [CompleteSpace X] in
theorem prW_idem (i : W) : prW (W := W) X i * prW X i = prW X i := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
  change (prW X i (prW X i x)) y = _
  rw [prW_apply, prW_apply, prW_apply]
  simp

omit [CompleteSpace X] in
theorem mtL_prW (m : W → W → ℂ) (i : W) : (mtL m : Bd (Fml W X)) * prW X i = mtL fun w y => if w = i then m i y else 0 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
  change (mtL m (prW X i x)) y = _
  rw [mtL_apply, mtL_apply]
  simp [prW_apply]

omit [CompleteSpace X] in
theorem prW_mtL_diag {m : W → W → ℂ} (hm : ∀ w y, w ≠ y → m w y = 0) (i : W) : prW X i * (mtL m : Bd (Fml W X)) = mtL m * prW X i := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
  change (prW X i (mtL m x)) y = (mtL m (prW X i x)) y
  rw [prW_apply, mtL_apply, mtL_apply]
  have h1 : ∀ y, ∑ w, m w y • x w = m y y • x y := fun y => Finset.sum_eq_single y (fun w _ hw => by rw [hm w y hw, zero_smul]) fun h => absurd (Finset.mem_univ y) h
  have h2 : ∑ w, m w y • (prW X i x) w = m y y • (prW X i x) y := Finset.sum_eq_single y (fun w _ hw => by rw [hm w y hw, zero_smul]) fun h => absurd (Finset.mem_univ y) h
  rw [h1, h2, prW_apply]
  by_cases hy : y = i
  · subst hy; simp
  · simp [hy]

/-- An operator that commutes with the values of a symbol commutes with the values of its density. -/
theorem dat_comm {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] {K : ℕ → ℝ} {L δ A : ℝ} {F : V → Bd Z}
    (h : SymC K L δ A F) (B : Bd Z) (hB : ∀ l, B * F l = F l * B) (p : V) : B * h.dat.f p = h.dat.f p * B := by
  have hi : Integrable F := h.smooth.continuous.integrable_of_hasCompactSupport h.compact
  have hi' : Integrable (fun v => Real.fourierChar (-inner ℝ v p) • F v) := (Real.fourierIntegral_convergent_iff p).2 hi
  change B * 𝓕 F p = 𝓕 F p * B
  rw [Real.fourier_eq]
  have h1 := (((ContinuousLinearMap.mul ℂ (Bd Z)) B).integral_comp_comm hi').symm
  have h2 := (((ContinuousLinearMap.mul ℂ (Bd Z)).flip B).integral_comp_comm hi').symm
  refine h1.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun v => ?_)) h2.symm)
  change B * (Real.fourierChar (-inner ℝ v p) • F v) = (Real.fourierChar (-inner ℝ v p) • F v) * B
  rw [Circle.smul_def, mul_smul_comm, smul_mul_assoc, hB]

end rows

/-! ### The two estimates for finite families -/

section fin
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Finite families.** The commutator with a motion of bounded parameter is at most `C / L`, and it is negligible after an operator of a diagonal matrix that vanishes, for every row, where the gradient of the first matrix does not vanish. -/
theorem fin_comm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (R₀ : ℝ) (hR : 0 ≤ R₀) (n₁ : ℕ) (p : Prm) (Ks : ℕ → ℝ) (hKs : ∀ N, 0 ≤ Ks N) (κ : ℝ) (hκ : 0 ≤ κ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (hL0 : L ≠ 0) (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (z : W → Fin n → Plane), 0 < n → n ≤ n₁ → (∀ w i, ‖z w i‖ ≤ R₀ * L) →
      ∀ (v : Fml W (T.HH (Fin n))) (q : ℝ), St Em L p.m p.Y p.c z v q → ∀ F : W → W → Quant.Par n → ℂ, SymM Ks L 0 1 F → ∀ c : Quant.Par n, ‖c‖ ≤ κ →
        ‖Op T (Equiv.refl (Fin n)) 0 L hL0 F ((qRep T (Equiv.refl (Fin n)) 0 L hL0 W).G c v) - (qRep T (Equiv.refl (Fin n)) 0 L hL0 W).G c (Op T (Equiv.refl (Fin n)) 0 L hL0 F v)‖ ≤ C * L⁻¹ * q ∧
        ∀ h : W → W → Quant.Par n → ℂ, SymM Ks L 0 1 h → (∀ w y, w ≠ y → ∀ l, h w y l = 0) → (∀ w l, (∀ y, ∀ᶠ l' in 𝓝 l, F w y l' = F w y l) ∨ ∀ᶠ l' in 𝓝 l, h w w l' = 0) →
          ‖Op T (Equiv.refl (Fin n)) 0 L hL0 F ((qRep T (Equiv.refl (Fin n)) 0 L hL0 W).G c (Op T (Equiv.refl (Fin n)) 0 L hL0 h v)) -
            (qRep T (Equiv.refl (Fin n)) 0 L hL0 W).G c (Op T (Equiv.refl (Fin n)) 0 L hL0 F (Op T (Equiv.refl (Fin n)) 0 L hL0 h v))‖ ≤ C * L ^ (-(N : ℝ)) * q := by
  obtain ⟨K, hK, Λ₀, hΛ₀, hch⟩ := chain_exists Em hIn hω R₀ hR n₁ p
  have hδ : (0 : ℝ) < 1 / 10000 := by norm_num
  have hδ1 : (1 / 10000 : ℝ) ≤ 1 / 100 := by norm_num
  choose H hH hmom using fun n => exists_mom n Ks
  choose C₁ hC₁ L₁ hL₁ h1 using fun n => Chain.comm_flat (qGroup n) K hK hδ hδ1 κ hκ 0
  choose C₂ hC₂ L₂ hL₂ h2 using fun n => comm_row (qGroup n) K hK hδ hδ1 κ hκ (H n) (hH n) N 0
  let s := Finset.range (n₁ + 1)
  refine ⟨∑ n ∈ s, (C₁ n * H n 4 + C₂ n), Finset.sum_nonneg fun n _ => add_nonneg (mul_nonneg (hC₁ n) (by linarith [hH n 4])) (hC₂ n), max Λ₀ (∑ n ∈ s, (|L₁ n| + |L₂ n|)), hΛ₀.trans (le_max_left _ _),
    fun L hL hL0 n W _ _ z hn hn₁ hz v q hv F hF c hc => ?_⟩
  have hns : n ∈ s := Finset.mem_range.2 (Nat.lt_succ_of_le hn₁)
  have hCn : C₁ n * H n 4 + C₂ n ≤ ∑ n ∈ s, (C₁ n * H n 4 + C₂ n) := Finset.single_le_sum (f := fun n => C₁ n * H n 4 + C₂ n) (fun n _ => add_nonneg (mul_nonneg (hC₁ n) (by linarith [hH n 4])) (hC₂ n)) hns
  have hLn : |L₁ n| + |L₂ n| ≤ L := (Finset.single_le_sum (f := fun n => |L₁ n| + |L₂ n|) (fun n _ => by positivity) hns).trans ((le_max_right _ _).trans hL)
  have hLL₁ : L₁ n ≤ L := by linarith [le_abs_self (L₁ n), abs_nonneg (L₂ n)]
  have hLL₂ : L₂ n ≤ L := by linarith [le_abs_self (L₂ n), abs_nonneg (L₁ n)]
  have hLΛ : Λ₀ ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := hΛ₀.trans hLΛ
  have hq := hv.nonneg
  obtain ⟨𝒲, hW, hmem⟩ := hch L hLΛ hL0 n W z hn hn₁ hz
  have hv0 := hmem v q hv
  set Γ := qRep T (Equiv.refl (Fin n)) 0 L hL0 W with hΓ
  have sF := SymM.use (T := T) (ι := Fin n) hF hKs hL1 zero_le_one
  have mF : ∀ m, sF.dat.momN m ≤ H n m := fun m => by simpa using hmom n _ L 0 1 _ hL1 le_rfl zero_le_one sF m
  have cF' := sF.comm Γ (mtF_comm (Equiv.refl (Fin n)) 0 L hL0 F)
  have hC1n := hC₁ n
  have hC2n := hC₂ n
  have hHn := hH n 4
  refine ⟨?_, fun h hh hdiag hdis => ?_⟩
  · rw [Op_eq (Equiv.refl (Fin n)) 0 L hL0 sF]
    refine (h1 n L hLL₁ _ Γ 𝒲 hW q v hv0 sF.dat cF' c hc).trans ?_
    have hLi : 0 ≤ L⁻¹ := by positivity
    calc C₁ n * L⁻¹ * sF.dat.momN 4 * q ≤ C₁ n * L⁻¹ * H n 4 * q := by gcongr; exact mF 4
      _ = (C₁ n * H n 4) * L⁻¹ * q := by ring
      _ ≤ _ := by gcongr; linarith
  · have sh := SymM.use (T := T) (ι := Fin n) hh hKs hL1 zero_le_one
    have mh : ∀ m, sh.dat.momN m ≤ H n m := fun m => by simpa using hmom n _ L 0 1 _ hL1 le_rfl zero_le_one sh m
    rw [Op_eq (Equiv.refl (Fin n)) 0 L hL0 sF, Op_eq (Equiv.refl (Fin n)) 0 L hL0 sh]
    refine (h2 n L 0 hLL₂ hδ.le _ Γ 𝒲 hW q v hv0 sF.dat sh.dat cF' (sh.comm Γ (mtF_comm (Equiv.refl (Fin n)) 0 L hL0 h)) mF mh W (prW (T.HH (Fin n))) prW_sum prW_idem
      (fun i => dat_comm sh (prW (T.HH (Fin n)) i) fun l => prW_mtL_diag (fun w y hwy => hdiag w y hwy l) i) (fun i l => ?_) c hc).trans ?_
    · rcases hdis i l with h3 | h3
      · refine Or.inl ⟨mtL fun w y => if w = i then F i y l else 0, ?_⟩
        filter_upwards [eventually_all.2 h3] with l' hl'
        rw [sym_rmD, sF.sym_dat, mtF, mtL_prW]
        congr 1; funext w y
        by_cases hw : w = i
        · simp [hw, hl' y]
        · simp [hw]
      · refine Or.inr ?_
        filter_upwards [h3] with l' hl'
        rw [sym_rmD, sh.sym_dat, mtF, mtL_prW]
        refine ContinuousLinearMap.ext fun x => PiLp.ext fun y => ?_
        rw [mtL_apply]
        have : ∀ w, (if w = i then h i y l' else 0) = 0 := fun w => by
          by_cases hy : i = y
          · subst hy; simp [hl']
          · simp [hdiag i y hy l']
        simp [this]
    · have : 0 ≤ C₁ n * H n 4 := by positivity
      gcongr
      linarith

end fin

end IsingCompleteness.Bst
