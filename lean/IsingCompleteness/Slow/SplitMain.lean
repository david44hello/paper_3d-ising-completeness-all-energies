-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitOps

/-!
# The image of the splitting map, its evolution, and values of functions that do not see the factors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- All constants of the symbols of the splitting map at once. -/
theorem exists_split_consts (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) : ∃ (M : ℕ → ℝ) (K : ℕ → ℝ) (R : ℕ), (R : ℝ) ≤ C + 3 ∧ ∀ (L L₁ : ℝ) (I : Idx), 1 ≤ L₁ → L₁ ≤ L →
    SplitLike P L₁ L M 1 R (Z.splitSym L I) ∧ IsSym P K L₁ 1 (Z.splitSym L I) ∧ IsSym P K L₁ 1 (Z.splitSym L I).adj := by
  obtain ⟨M, hM⟩ := exists_splitSym_like h hε
  refine ⟨M, splitK P M (⌈C⌉₊ + 2), ⌈C⌉₊ + 2, ?_, fun L L₁ I h1 hL => ?_⟩
  · push_cast
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans h.C_ge)).le]
  · have h2 := (hM L L₁ I h1 hL).isSym h1
    exact ⟨hM L L₁ I h1 hL, h2, h2.adj⟩

/-- The norms of the symbol and of its adjoint are at most one. -/
theorem splitSym_supLE (P : CalcParam) (Z : Cut) {L : ℝ} (hL : 0 < L) (I : Idx) : (Z.splitSym L I).SupLE P 1 ∧ (Z.splitSym L I).adj.SupLE P 1 :=
  supLE_of_lab (fun _ _ _ _ _ _ => lab_of_ne) zero_le_one fun w _ o l _ X => by rw [one_pow]; exact sum_splitSym_le Z hL w o l X

/-- There is room between the radius of the cells and the radius of tame images. -/
theorem cell_room {L₁ r₀ : ℝ} (h1 : 1 ≤ L₁) (h2 : (3 * r₀ + 1) * L₁ ≤ Real.exp (L₁ ^ (1 / 100 : ℝ))) :
    r₀ * L₁ + 2 * (r₀ * L₁) + Real.exp (2 * L₁ ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) := by
  set a : ℝ := L₁ ^ (1 / 100 : ℝ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (zero_le_one.trans h1) _
  have h3 : Real.exp (3 * a) = Real.exp a * Real.exp a * Real.exp a := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h4 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h5 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  rw [h3, h4]
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le h5 h5))]

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- **The product `⟨Op(S) v, Op(f S) v⟩`** is the value of `f` at `v`, up to `L₁^{-1/2}`. -/
theorem split_core (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) : ∀ r > 0, ∃ C' L₀ : ℝ, 0 ≤ C' ∧ 1 ≤ L₀ ∧ ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    L₁ ≤ L → FunSym P K L₁ A f → IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → Y' ≤ P.Y → IsState Em r L₁ Y' q B v →
      ‖𝒞.op L₁ B (Z.splitSym L I) v‖ ≤ C' * q ∧
      ‖⟪𝒞.op L₁ B (Z.splitSym L I) v, 𝒞.op L₁ B ((Sym.diag fun _ n _ l => f n l).comp (Z.splitSym L I)) v⟫_ℂ - ⟪v, 𝒞.op L₁ B (Sym.diag fun _ n _ l => f n l) v⟫_ℂ‖ ≤ C' * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨M, K₁, R, hR, hS⟩ := exists_split_consts h hε
  let K₂ : ℕ → ℝ := mulB (fun N => |K N|) fun N => |K₁ N|
  let K₃ : ℕ → ℝ := fun N => |K₁ N| + |K₂ N|
  have hK1 : ∀ N, K₁ N ≤ K₃ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hK2 : ∀ N, K₂ N ≤ K₃ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨Ca, La, hadj⟩ := 𝒞.adj K₃ r hr
  obtain ⟨Cc, Lc, hcomp⟩ := 𝒞.comp K₃ r hr
  obtain ⟨Cn, Ln, hnorm⟩ := 𝒞.norm_le K₃
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp (3 * |𝒞.r₀| + 1)
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, h.c_le]
  let D : ℝ := |K₃ 0| + |Cn| + 1
  have hD : 0 ≤ D := by positivity
  refine ⟨D + |Ca| * D + |Cc|, max (max La Lc) (max Ln Le), by positivity, hLe1.trans ((le_max_right _ _).trans (le_max_right _ _)), fun L₁ hL₁ L A f I B v Y' q hL hf hB hB₃ hY hv => ?_⟩
  have h1a : La ≤ L₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₁
  have h1c : Lc ≤ L₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL₁
  have h1n : Ln ≤ L₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL₁
  have h1e : Le ≤ L₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL₁
  have h1 : 1 ≤ L₁ := hLe1.trans h1e
  have hL₁0 : 0 < L₁ := one_pos.trans_le h1
  have hL0 : 0 < L := hL₁0.trans_le hL
  have hA := hf.amp
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨hlike, hsym, hsyma⟩ := hS L L₁ I h1 hL
  have hC₃0 : 0 ≤ C₃ := by linarith [h.C_ge]
  -- the symbols
  let Ψ := Z.splitSym L I
  let Φ : Sym I I.split := (Sym.diag fun _ n _ l => f n l).comp Ψ
  have hΨ : IsSym P K₃ L₁ 1 Ψ := hsym.mono hK1
  have hΨa : IsSym P K₃ L₁ 1 Ψ.adj := hsyma.mono hK1
  have hΦ : IsSym P K₃ L₁ A Φ := (hsym.diag_comp hA hf.perm hf.smooth hf.bound hf.merge).mono hK2
  have hΦΨ : ∀ w x n o t l, Φ w x n o t l ≠ 0 → Ψ w x n o t l ≠ 0 := fun w x n o t l h0 => by
    have e : Φ w x n o t l = f n l * Ψ w x n o t l := diag_comp f Ψ w x o t l fun h2 => (lab_of_ne h2).choose_spec.2.1
    rw [e] at h0
    exact right_ne_zero_of_mul h0
  -- the regions
  let B' : Reg I.split := adjReg B (2 * (𝒞.r₀ * L₁)) C₃ L
  have hB' : IsCell L₁ B' := hB₃.mono fun x => Set.inter_subset_left
  have hrad : ∀ x : I.split.W, I.split.ι x → (R : ℝ) * L ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) := fun x i => by
    have h2 := cell_radius (mul_nonneg hC₃0 hL0.le) hB₃ x i
    have h3 : (R : ℝ) * L ≤ C₃ * L := mul_le_mul_of_nonneg_right (hR.trans hC₃) hL0.le
    exact (h3.trans h2).trans (Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL₁0.le (1 / 100); linarith))
  have htS : Tame P 𝒞.r₀ L₁ B Ψ := hlike.tame hL0 B _ hrad
  have htΦ : Tame P 𝒞.r₀ L₁ B Φ := by
    obtain ⟨ζ, hζ⟩ := htS
    exact ⟨ζ, fun w x n o t l hl h0 => hζ w x n o t l hl (hΦΨ _ _ _ _ _ _ h0)⟩
  have hta : Tame P 𝒞.r₀ L₁ B' Ψ.adj := by
    refine tame_adj (s := 2 * (𝒞.r₀ * L₁)) (fun w x n o t l h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B hB ?_ B' fun x => Set.inter_subset_right
    have h2 := hLe L₁ h1e
    rw [abs_of_pos hr0] at h2
    exact cell_room h1 h2
  have hreach : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → Ψ w x n o t l ≠ 0 → InReg (nbhd (𝒞.r₀ * L₁) (B w)) o l → ∀ i, nbhd (𝒞.r₀ * L₁) {(t i, toPlane (l i).2.2)} ⊆ B' x := fun w x n o t l hl h0 hin i =>
    reach h hL₁0 hL hr0.le hr1 hC₃ B hl h0 hin i
  -- the norms
  have hdec : L₁ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [P.δ_pos])
  have hop : ∀ (Θ : Sym I I.split) (A' : ℝ), IsSym P K₃ L₁ A' Θ → Tame P 𝒞.r₀ L₁ B Θ → ‖𝒞.op L₁ B Θ v‖ ≤ D * A' * q := fun Θ A' hΘ ht => by
    have h2 := hnorm L₁ h1n I I.split Θ A' (|K₃ 0| * A') B hΘ hB ht hΘ.supLE
    have hA' := hΘ.amp
    have h3 : Cn * A' * L₁ ^ (-(P.δ / 4)) ≤ |Cn| * A' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA') (Real.rpow_nonneg hL₁0.le _)).trans (mul_le_of_le_one_right (by positivity) hdec)
    have h4 : ‖𝒞.op L₁ B Θ‖ ≤ D * A' := h2.trans (by simp only [D]; linarith)
    exact ((𝒞.op L₁ B Θ).le_opNorm v).trans (mul_le_mul h4 hv.norm (norm_nonneg v) (by positivity))
  set u := 𝒞.op L₁ B Ψ v with hu
  set g := 𝒞.op L₁ B Φ v with hg
  have hu1 : ‖u‖ ≤ D * q := by simpa using hop Ψ 1 hΨ htS
  have hg1 : ‖g‖ ≤ D * A * q := hop Φ A hΦ htΦ
  refine ⟨hu1.trans (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg Ca, abs_nonneg Cc]) hq), ?_⟩
  -- the adjoint and the product
  have hs : 0 ≤ L₁ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL₁0.le _
  have e1 := hadj L₁ h1a I I.split Ψ 1 B B' v g Y' q hΨ hB hB' hY hv hreach hta
  have e2 := hcomp L₁ h1c I I.split I Φ Ψ.adj A 1 B B' v Y' q hΦ hΨa hB hB' hY hv (fun w x n o t l hl h0 => hreach w x n o t l hl (hΦΨ _ _ _ _ _ _ h0)) hta
  have e3 : Ψ.adj.comp Φ = Sym.diag fun _ n _ l => f n l := splitSym_adj_comp_fun Z hL0 I f
  rw [e3] at e2
  set d := 𝒞.op L₁ B (Sym.diag fun _ n _ l => f n l) v with hd
  have e4 : ‖⟪𝒞.op L₁ B' Ψ.adj g, v⟫_ℂ - ⟪d, v⟫_ℂ‖ ≤ (|Cc| * A * q * L₁ ^ (-(1 / 2) : ℝ)) * q := by
    rw [← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (e2.trans ?_) hv.norm (norm_nonneg v) (by positivity))
    rw [mul_one]
    gcongr
    exact le_abs_self _
  have e5 : ‖⟪g, u⟫_ℂ - ⟪𝒞.op L₁ B' Ψ.adj g, v⟫_ℂ‖ ≤ |Ca| * q * (D * A * q) * L₁ ^ (-(1 / 2) : ℝ) := by
    refine e1.trans ?_
    rw [mul_one]
    gcongr
    exact le_abs_self _
  have e6 : ‖⟪g, u⟫_ℂ - ⟪d, v⟫_ℂ‖ ≤ (D + |Ca| * D + |Cc|) * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
    have e7 : ⟪g, u⟫_ℂ - ⟪d, v⟫_ℂ = (⟪g, u⟫_ℂ - ⟪𝒞.op L₁ B' Ψ.adj g, v⟫_ℂ) + (⟪𝒞.op L₁ B' Ψ.adj g, v⟫_ℂ - ⟪d, v⟫_ℂ) := by ring
    rw [e7]
    refine (norm_add_le _ _).trans ((add_le_add e5 e4).trans ?_)
    have : 0 ≤ D * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by positivity
    nlinarith
  rw [← inner_conj_symm u g, ← inner_conj_symm v d, ← map_sub, RCLike.norm_conj]
  exact e6

end

end IsingCompleteness
