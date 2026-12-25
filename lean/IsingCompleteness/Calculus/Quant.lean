-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Real.Pi.Bounds
public import IsingCompleteness.Calculus.Defs
public import IsingCompleteness.Calculus.QuantCommThm
public import IsingCompleteness.Calculus.QuantSymbol
public import IsingCompleteness.Calculus.QuantMotion

/-!
# Quantized functions of the generators of several clusters

`Op T e z L hL F` quantizes a matrix `F` of smooth functions of compact support of the variables `(E_i, p_i, k_i)`, `i < n`, on families of vectors of `T.HH ι`: `(Op F v) y = ∑ w, ∫ F̂_{w y}(a) G(2 π a) v_w da`, where `G` are the
motions `exp i ∑ (a⁰ H + a¹ P₁ + a² P₂ + a³ (K₁ - z₁ H) / L + a⁴ (K₂ - z₂ H) / L)` in every factor. The vectors belong to a `Chain`, the abstract list of the properties of localized states. All constants depend on the number `n` of
the factors, on the constants of the chain and on the bounds of the symbols only, and not on the theory, the scale, the base points and the size of the matrix.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology SchwartzMap FourierTransform BigOperators InnerProductSpace

/-! ### The operator of a symbol -/

section
variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] {𝔾 : LocGroup E V} {h : ℝ}

open Classical in
/-- The operator of a smooth function of compact support with values in the operators. -/
noncomputable def quant (Γ : LocRep 𝔾 h X) (F : V → Bd X) : Bd X :=
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  if H : HasCompactSupport F ∧ ContDiff ℝ ∞ F then (Dat.ofS (H.1.toSchwartzMap H.2)).op Γ else 0

theorem quant_eq (Γ : LocRep 𝔾 h X) {F : V → Bd X} (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F) : quant Γ F = (Dat.ofS (hc.toSchwartzMap hs)).op Γ := by
  rw [quant, dif_pos ⟨hc, hs⟩]

/-- The data of a function of some linear forms: `g` is the density on the space `Y`, and `η` maps it to the parameters. For `Y = ℝ` this is a function of one linear form. -/
noncomputable def Dat.ofLin {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (g : 𝓢(Y, ℂ))
    (η : Y →L[ℝ] V) : Dat V (Bd X) where
  P := Y
  μ := volume
  f y := g y • (1 : Bd X)
  j := η
  j_meas := η.continuous.measurable
  mom n := by
    have h1 := (g.integrable (μ := volume)).norm
    have h2 := g.integrable_pow_mul volume n
    refine ((h1.add (h2.const_mul (‖η‖ ^ n))).const_mul (2 ^ n * ‖(1 : Bd X)‖)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ((Complex.continuous_ofReal.comp ?_).smul (g.continuous.smul continuous_const))
      fun_prop
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_smul]
      have h3 := one_add_pow_le (norm_nonneg (η y)) n
      have h4 : ‖η y‖ ^ n ≤ ‖η‖ ^ n * ‖y‖ ^ n := by rw [← mul_pow]; gcongr; exact η.le_opNorm y
      calc (1 + ‖η y‖) ^ n * (‖g y‖ * ‖(1 : Bd X)‖) ≤ (2 ^ n * (1 + ‖η‖ ^ n * ‖y‖ ^ n)) * (‖g y‖ * ‖(1 : Bd X)‖) := by
            gcongr
            exact h3.trans (by gcongr)
        _ = 2 ^ n * ‖(1 : Bd X)‖ * (‖g y‖ + ‖η‖ ^ n * (‖y‖ ^ n * ‖g y‖)) := by ring

omit [CompleteSpace X] in
theorem Dat.comm_ofLin {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (g : 𝓢(Y, ℂ)) (η : Y →L[ℝ] V) (Γ : LocRep 𝔾 h X) :
    (Dat.ofLin X g η).Comm Γ := fun p a x => by
  change (g p • (1 : Bd X)) (Γ.G a x) = Γ.G a ((g p • (1 : Bd X)) x)
  rw [_root_.smul_apply, _root_.smul_apply, map_smul]; rfl

theorem Dat.op_ofLin {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (g : 𝓢(Y, ℂ)) (η : Y →L[ℝ] V) (Γ : LocRep 𝔾 h X) (x : X) :
    (Dat.ofLin X g η).op Γ x = ∫ y, g y • Γ.G (η y) x := rfl

/-- The symbol of a function of some linear forms. -/
theorem Dat.sym_ofLin {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (g : 𝓢(Y, ℂ)) (η : Y →L[ℝ] V) (l : V) :
    (Dat.ofLin X g η).sym l = (∫ y, g y * Complex.exp (Complex.I * (⟪l, η y⟫_ℝ : ℝ))) • (1 : Bd X) := by
  refine Eq.trans ?_ (integral_smul_const (fun y => g y * Complex.exp (Complex.I * (⟪l, η y⟫_ℝ : ℝ))) (1 : Bd X))
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change Complex.exp (Complex.I * ((⟪l, η y⟫_ℝ : ℝ) : ℂ)) • (g y • (1 : Bd X)) = (g y * Complex.exp (Complex.I * ((⟪l, η y⟫_ℝ : ℝ) : ℂ))) • (1 : Bd X)
  rw [smul_smul, mul_comm]

end

/-! ### The quantization on the limit theory -/

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- **The operator of a matrix of symbols** on families of vectors with the factors `ι`, with the base points `z` and at the scale `L`. -/
noncomputable def Op {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) {W : Type} [Fintype W] (F : W → W → Par n → ℂ) : Bd (Fml W (T.HH ι)) :=
  quant (qRep T e z L hL W) (mtF (T.HH ι) F)

/-- The dimension of the space of the variables. -/
theorem finrank_par (n : ℕ) : Module.finrank ℝ (Par n) = 5 * n := by
  rw [finrank_euclideanSpace]; simp [mul_comm]

/-- The vectors of a chain: families of localized states with the factors `ι`. -/
abbrev States {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) (W : Type) [Fintype W] (δ δ' : ℝ) (K : ℕ → ℝ) (𝒲 : ℕ → ℝ → Set (Fml W (T.HH ι))) : Prop :=
  Chain L δ δ' (qRep T e z L hL W) K 𝒲

variable {T}

theorem mtF_comm {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) {W : Type} [Fintype W] (F : W → W → Par n → ℂ) (l a : Par n) (x : Fml W (T.HH ι)) :
    mtF (T.HH ι) F l ((qRep T e z L hL W).G a x) = (qRep T e z L hL W).G a (mtF (T.HH ι) F l x) := mtL_dgL _ _ x

theorem Op_eq {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) {W : Type} [Fintype W] {F : W → W → Par n → ℂ} {K : ℕ → ℝ} {L' δ A : ℝ} (h : SymC K L' δ A (mtF (T.HH ι) F)) :
    Op T e z L hL F = h.dat.op (qRep T e z L hL W) := quant_eq _ h.compact h.smooth

/-- The hypotheses for a matrix of symbols, in the form in which the general theorems use them. -/
theorem SymM.use {n : ℕ} {ι : Type} [Fintype ι] {W : Type} [Fintype W] {F : W → W → Par n → ℂ} {K : ℕ → ℝ} {L δ A : ℝ} (h : SymM K L δ A F) (hK : ∀ N, 0 ≤ K N) (hL1 : 1 ≤ L) (hA : 0 ≤ A) :
    SymC K L δ A (mtF (T.HH ι) F) := h.symC hK (by linarith) hA

end

/-! ### The theorems -/

section
instance haar₂ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

instance haar₃ : (volume : Measure Vec3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

instance haar₆ : (volume : Measure E₁).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure (ℝ × ℝ × ℝ))

instance borel₆ : BorelSpace E₁ := Prod.borelSpace (α := Vec3) (β := ℝ × ℝ × ℝ)

instance measAdd₆ : MeasurableAdd E₁ where
  measurable_const_add c := (continuous_const.add continuous_id : Continuous fun x : E₁ => c + x).measurable
  measurable_add_const c := (continuous_id.add continuous_const : Continuous fun x : E₁ => x + c).measurable

instance haarN (n : ℕ) : (volume : Measure (Fin n → E₁)).IsAddHaarMeasure := by
  rw [volume_pi]
  exact Measure.pi.isAddHaarMeasure _

/-- The constants of the moments. -/
theorem exists_mom (n : ℕ) (K : ℕ → ℝ) : ∃ H : ℕ → ℝ, (∀ N, 1 ≤ H N) ∧ ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] (L δ A : ℝ) (F : Par n → M), 1 ≤ L → 0 ≤ δ → 0 ≤ A →
    ∀ h : SymC K L δ A F, MomLE H (5 * n + 1) δ L A h.dat := by
  obtain ⟨H, h1, h2⟩ := mom_const (Par n) K
  refine ⟨H, h1, fun M _ _ _ L δ A F hL hδ hA h => ?_⟩
  have := h2 M L δ A F hL hδ hA h
  rw [finrank_par] at this
  push_cast at this
  exact this

end

end IsingCompleteness.Quant
