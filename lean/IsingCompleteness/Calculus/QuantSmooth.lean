-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth functions with bounds for the derivatives

`CB n C f U`: the function `f` is `n` times continuously differentiable on the open set `U`, and its derivatives up to the order `n` are at most `C`. The class is stable under composition, products and a change of the
scale, and Taylor's formula holds with a remainder that is bounded by `C`.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric
open scoped Nat ContDiff

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` has `n` continuous derivatives on `U`, all of them at most `C`. -/
def CB (n : ℕ) (C : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ n f U ∧ ∀ i ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem CB.mono {n : ℕ} {C C' : ℝ} {f : E → F} {U V : Set E} (h : CB n C f U) (hV : V ⊆ U) (hC : C ≤ C') : CB n C' f V :=
  ⟨h.1.mono hV, fun i hi x hx => (h.2 i hi x (hV hx)).trans hC⟩

theorem CB.norm_le {n : ℕ} {C : ℝ} {f : E → F} {U : Set E} (h : CB n C f U) {x : E} (hx : x ∈ U) : ‖f x‖ ≤ C := by
  simpa using h.2 0 (Nat.zero_le _) x hx

theorem within_eq {f : E → F} {U : Set E} (hU : IsOpen U) (i : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDerivWithin ℝ i f U x = iteratedFDeriv ℝ i f x := iteratedFDerivWithin_of_isOpen i hU hx

theorem CB.comp {n : ℕ} {C D : ℝ} {g : F → G} {f : E → F} {U : Set E} {V : Set F} (hg : CB n C g V) (hf : CB n D f U) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : MapsTo f U V) : CB n (n ! * C * (max 1 D) ^ n) (g ∘ f) U := by
  refine ⟨hg.1.comp hf.1 hUV, fun i hi x hx => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg.norm_le (hUV hx))
  have h1 : (1 : ℝ) ≤ max 1 D := le_max_left _ _
  rw [← within_eq hU i hx]
  have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
  refine (norm_iteratedFDerivWithin_comp_le hg.1 hf.1 hin hV.uniqueDiffOn hU.uniqueDiffOn hUV hx (C := C) (D := max 1 D) (fun j hj => ?_) fun j hj1 hj => ?_).trans ?_
  · rw [within_eq hV j (hUV hx)]
    exact hg.2 j (hj.trans hi) _ (hUV hx)
  · rw [within_eq hU j hx]
    exact ((hf.2 j (hj.trans hi) x hx).trans (le_max_right _ _)).trans (le_self_pow₀ h1 (by omega))
  · gcongr

theorem CB.smul {n : ℕ} {C D : ℝ} {f : E → ℝ} {g : E → F} {U : Set E} (hf : CB n C f U) (hg : CB n D g U) (hU : IsOpen U) :
    CB n (2 ^ n * (C * D)) (fun x => f x • g x) U := by
  refine ⟨hf.1.smul hg.1, fun i hi x hx => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf.norm_le hx)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hg.norm_le hx)
  have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
  rw [← within_eq hU i hx]
  refine (norm_iteratedFDerivWithin_smul_le hf.1 hg.1 hU.uniqueDiffOn hx hin).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f U x‖ * ‖iteratedFDerivWithin ℝ (i - k) g U x‖
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (C * D) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [mul_assoc, within_eq hU k hx, within_eq hU (i - k) hx]
        gcongr
        · exact hf.2 k (hk'.trans hi) x hx
        · exact hg.2 (i - k) ((Nat.sub_le _ _).trans hi) x hx
    _ = 2 ^ i * (C * D) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ n * (C * D) := by
        gcongr
        norm_num

theorem CB.prodMk {n : ℕ} {C D : ℝ} {f : E → F} {g : E → G} {U : Set E} (hf : CB n C f U) (hg : CB n D g U) (hU : IsOpen U) :
    CB n (max C D) (fun x => (f x, g x)) U := by
  refine ⟨hf.1.prodMk hg.1, fun i hi x hx => ?_⟩
  have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
  rw [← within_eq hU i hx, iteratedFDerivWithin_prodMk (hf.1 x hx) (hg.1 x hx) hU.uniqueDiffOn hx hin, ContinuousMultilinearMap.opNorm_prod]
  rw [within_eq hU i hx, within_eq hU i hx]
  exact max_le_max (hf.2 i hi x hx) (hg.2 i hi x hx)

/-- The derivatives of the composition with a linear map. -/
theorem norm_comp_linear {f : E → F} {U : Set E} (hU : IsOpen U) (g : G →L[ℝ] E) {i : ℕ} (hf : ContDiffOn ℝ i f U) {x : G} (hx : g x ∈ U) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * ‖g‖ ^ i := by
  have hV : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  rw [← within_eq hV i hx, g.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hV.uniqueDiffOn hx le_rfl, within_eq hU i hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

theorem CB.comp_linear {n : ℕ} {C : ℝ} {f : E → F} {U : Set E} (h : CB n C f U) (hU : IsOpen U) (g : G →L[ℝ] E) (hg : ‖g‖ ≤ 1) :
    CB n C (f ∘ g) (g ⁻¹' U) := by
  refine ⟨h.1.comp g.contDiff.contDiffOn (mapsTo_preimage g U), fun i hi x hx => ?_⟩
  refine (norm_comp_linear hU g (h.1.of_le (by exact_mod_cast hi)) hx).trans ?_
  calc ‖iteratedFDeriv ℝ i f (g x)‖ * ‖g‖ ^ i ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hg
    _ ≤ C := by rw [mul_one]; exact h.2 i hi _ hx

/-- The function `s⁻¹ f (σ x)`, where `f` vanishes at the origin to the order `m` in the sense of the first two hypotheses. -/
theorem CB.rescale {n : ℕ} {C B s σ ρ a : ℝ} {f : E → F} (h : CB n C f (ball 0 ρ)) (hs : 0 < s) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσρ : σ * a ≤ ρ)
    (h0 : ∀ x ∈ ball (0 : E) a, ‖f (σ • x)‖ ≤ s * B) (h1 : ∀ x ∈ ball (0 : E) a, σ * ‖iteratedFDeriv ℝ 1 f (σ • x)‖ ≤ s * B) (h2 : σ ^ 2 * C ≤ s * B) :
    CB n B (fun x => s⁻¹ • f (σ • x)) (ball 0 a) := by
  have hmaps : MapsTo (fun x : E => σ • x) (ball 0 a) (ball 0 ρ) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    exact (mul_lt_mul_of_pos_left hx hσ).trans_le hσρ
  have hc : ContDiffOn ℝ n (fun x : E => f (σ • x)) (ball 0 a) := h.1.comp (contDiff_id.const_smul σ).contDiffOn hmaps
  refine ⟨hc.const_smul s⁻¹, fun i hi x hx => ?_⟩
  have hin : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
  have hCi : ContDiffAt ℝ i (fun x : E => f (σ • x)) x := (hc.of_le hin).contDiffAt (isOpen_ball.mem_nhds hx)
  have e1 : iteratedFDeriv ℝ i (fun x => s⁻¹ • f (σ • x)) x = s⁻¹ • iteratedFDeriv ℝ i (fun x => f (σ • x)) x :=
    iteratedFDeriv_const_smul_apply hCi
  rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
  have e2 : ‖iteratedFDeriv ℝ i (fun x => f (σ • x)) x‖ ≤ ‖iteratedFDeriv ℝ i f (σ • x)‖ * σ ^ i := by
    have := norm_comp_linear (G := E) isOpen_ball (σ • ContinuousLinearMap.id ℝ E) (h.1.of_le hin) (x := x) (hmaps hx)
    refine this.trans ?_
    have hn : ‖σ • ContinuousLinearMap.id ℝ E‖ ≤ σ := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_le_of_le_one_right hσ.le ContinuousLinearMap.norm_id_le
    change _ ≤ ‖iteratedFDeriv ℝ i f (σ • x)‖ * σ ^ i
    gcongr
    exact le_rfl
  match i, hi, e2 with
  | 0, _, e2 => simpa using h0 x hx
  | 1, _, e2 => exact e2.trans (by rw [pow_one, mul_comm]; exact h1 x hx)
  | k + 2, hi, e2 =>
    refine e2.trans (le_trans ?_ h2)
    rw [mul_comm]
    have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_le (hmaps hx))
    refine mul_le_mul (pow_le_pow_of_le_one hσ.le hσ1 (by omega)) (h.2 _ hi _ (hmaps hx)) (norm_nonneg _) (by positivity)

/-- A smooth function near a compact ball has bounded derivatives. -/
theorem exists_CB [FiniteDimensional ℝ E] {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ CB n C f K := by
  have h1 : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := fun i => by
    have hc : ContinuousOn (iteratedFDeriv ℝ i f) K := by
      have := (hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU
      exact this.congr fun x hx => (within_eq hU i (hKU hx)).symm
    exact hK.exists_bound_of_continuousOn hc
  choose C hC using h1
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, (hf.mono hKU).of_le (by exact_mod_cast le_top), fun i hi x hx => ?_⟩
  exact (hC i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

/-- **Taylor's formula** with the bound of the class for the remainder. -/
theorem CB.taylor {n : ℕ} {C : ℝ} {f : E → F} {U : Set E} (h : CB (n + 1) C f U) (hU : IsOpen U) {x : E} (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ‖f x - ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 fun _ => x‖ ≤ C * ‖x‖ ^ (n + 1) := by
  set l : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ x with hl
  have hlt : ∀ t, l t = t • x := fun t => rfl
  have hV : IsOpen (l ⁻¹' U) := hU.preimage l.continuous
  have hIV : Icc (0 : ℝ) 1 ⊆ l ⁻¹' U := fun t ht => hx t ht
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc : ContDiffOn ℝ (n + 1 : ℕ) (f ∘ l) (l ⁻¹' U) := h.1.comp l.contDiff.contDiffOn (mapsTo_preimage l U)
  have hd : ∀ k ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin k (f ∘ l) (Icc 0 1) t = iteratedFDeriv ℝ k f (t • x) fun _ => x := fun k hk t ht => by
    have hk' : (k : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast hk
    rw [iteratedDerivWithin, iteratedFDerivWithin_subset hIV hu hV.uniqueDiffOn (hc.of_le hk') ht,
      l.iteratedFDerivWithin_comp_right (h.1.of_le hk') hU.uniqueDiffOn hV.uniqueDiffOn (hIV ht) le_rfl, within_eq hU k (hIV ht)]
    simp [hlt, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_le (hx 0 ⟨le_rfl, zero_le_one⟩))
  have key := taylor_mean_remainder_bound (f := f ∘ l) (a := 0) (b := 1) (x := 1) (n := n) (C := C * ‖x‖ ^ (n + 1)) zero_le_one (by exact_mod_cast hc.mono hIV)
    ⟨zero_le_one, le_rfl⟩ fun t ht => by
      rw [hd _ le_rfl t ht]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact h.2 _ le_rfl _ (hx t ht)
  rw [taylor_within_apply] at key
  have e : ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (1 - 0) ^ k) • iteratedDerivWithin k (f ∘ l) (Icc 0 1) 0 =
      ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 fun _ => x := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hd k (Finset.mem_range.1 hk).le 0 ⟨le_rfl, zero_le_one⟩]
    simp
  rw [e] at key
  refine (by simpa [hlt] using key : ‖f x - _‖ ≤ C * ‖x‖ ^ (n + 1) / n !).trans ?_
  exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))

end

end IsingCompleteness.Quant
