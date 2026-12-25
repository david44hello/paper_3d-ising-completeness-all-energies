-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinLF

/-!
# One cut and the value of a function that depends on the labels

If the function `f` of the new labels agrees with the function `f'` of the old labels wherever the splitting map does not vanish, the value of `f` after the cut is the value of `f'` before the cut (`cut_value`). The proof is that of `split_value`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

section
variable {I J : Idx} {n : ℕ}

theorem dl_comp (f : LabF J) (Ψ : Sym I J) (w : I.W) (z : J.W) (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt) (h : Ψ w z n o t l ≠ 0 → Function.Surjective t) :
    ((dl J f).comp Ψ) w z n o t l = (f z n t l : ℂ) * Ψ w z n o t l := by
  classical
  unfold dl Sym.comp
  rw [tsum_eq_single z fun y hy => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_single t (fun a _ ha => ?_) fun h => absurd (Finset.mem_univ t) h]
  · by_cases h0 : Ψ w z n o t l = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [diag_self _ z t (h h0)]
  · by_contra h0
    have h1 := (diag_ne (left_ne_zero_of_mul h0)).1
    exact ha (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
  · by_contra h0
    exact hy (congrArg Sigma.fst (diag_ne (left_ne_zero_of_mul h0)).1)

/-- **`S⁺ ∘ f ∘ S = f'`** if `f` and `f'` agree on the support of the splitting map. -/
theorem split_adj_dl (Z : Cut) {L : ℝ} (hL : 0 < L) (I : Idx) (f : LabF I.split) (f' : LabF I)
    (hc : ∀ w x n (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) l, Z.splitSym L I w x n o t l ≠ 0 → f x n t l = f' w n o l) :
    ((Z.splitSym L I).adj.comp ((dl I.split f).comp (Z.splitSym L I))) = dl I f' := by
  funext w z n o t l
  have h1 : ((Z.splitSym L I).adj.comp ((dl I.split f).comp (Z.splitSym L I))) w z n o t l =
      ∑' x : I.split.W, ∑ a, star (Z.splitSym L I z x n t a l) * ((f' w n o l : ℂ) * Z.splitSym L I w x n o a l) := by
    unfold Sym.comp Sym.adj
    refine tsum_congr fun x => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine (dl_comp f (Z.splitSym L I) w x o a l fun h => (lab_of_ne h).choose_spec.2.1).trans ?_
    by_cases h0 : Z.splitSym L I w x n o a l = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hc w x n o a l h0]
  rw [h1]
  by_cases h : ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o
  · obtain ⟨h2, ho⟩ := h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl := eq_of_heq h3
    unfold dl
    rw [diag_self _ w o ho]
    have h4 : HasSum (fun x : I.split.W => (f' w n o l : ℂ) * ((∑ a, ‖Z.splitSym L I w x n o a l‖ ^ 2 : ℝ) : ℂ)) ((f' w n o l : ℂ) * ((1 : ℝ) : ℂ)) := (Complex.hasSum_ofReal.2 (hasSum_splitSym Z hL w o ho l)).mul_left _
    rw [Complex.ofReal_one, mul_one] at h4
    refine (tsum_congr fun x => ?_).trans h4.tsum_eq
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h5 : star (Z.splitSym L I w x n o a l) * Z.splitSym L I w x n o a l = ((‖Z.splitSym L I w x n o a l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; exact Complex.conj_mul' _
    rw [← h5]
    ring
  · have h2 : dl I f' w z n o t l = 0 := by_contra fun h0 => h (diag_ne h0)
    rw [h2]
    refine (tsum_congr fun x => Finset.sum_eq_zero fun a _ => ?_).trans tsum_zero
    by_contra h0
    have h3 := lab_of_ne (star_ne_zero.1 (left_ne_zero_of_mul h0))
    have h4 := lab_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h0))
    exact h ⟨h4.unique h3, h4.choose_spec.2.2⟩

/-- **The product of a function of the labels and a symbol** is a symbol. -/
theorem isSym_dl_comp {P : CalcParam} {K K₂ : ℕ → ℝ} {s L A : ℝ} {Ψ : Sym I J} (h : IsSym P K₂ L 1 Ψ) {f : LabF J} (hf : LF P.m P.Y K s L A f) (hs : P.ε₀ ≤ s) (hL1 : 1 ≤ L) :
    IsSym P (mulB (fun N => |K N|) fun N => |K₂ N|) L A ((dl J f).comp Ψ) := by
  have hL := h.scale_pos
  have hA := hf.amp
  have e : (dl J f).comp Ψ = fun w z n o t l => (f z n t l : ℂ) * Ψ w z n o t l := by
    funext w z n o t l
    exact dl_comp f Ψ w z o t l fun h0 => (h.occupied _ _ _ _ _ _ h0).2
  rw [e]
  have hg : ∀ z n (t : Fin n → J.ι z) l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (fun l => (f z n t l : ℂ)) l := fun z n t l hl => hf.smoothAt hL1 z n t l hl
  have hΨ : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (Ψ w z n o t) l := fun w z n o t l hl => (h.smooth w z n o t).contDiffAt ((isOpen_room _ _ _).mem_nhds hl)
  -- the product rule with the bounds of `f`
  have hprod : ∀ N w z n (o : Fin n → I.ι w) (t : Fin n → J.ι z) l, Room P.m P.Y (1 / 6) l →
      symDeriv L N (fun l => (f z n t l : ℂ) * Ψ w z n o t l) l ≤ ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i))) * symDeriv L (N - i) (Ψ w z n o t) l := fun N w z n o t l hl => by
    refine (symDeriv_mul_le (hg z n t l hl) (hΨ w z n o t l hl) L N).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := (hf.symDeriv_le hL1 i z n t l hl).trans (show K i * A * L ^ (P.δ * i) ≤ |K i| * A * L ^ (P.δ * i) by gcongr; exact le_abs_self _)
    have h2 := symDeriv_nonneg L (N - i) (Ψ w z n o t) l
    gcongr
  have key : ∀ (N : ℕ) (D : ℕ → ℝ), (∀ i, D i ≤ K₂ i * 1 * L ^ (P.δ * i)) → (∀ i, 0 ≤ D i) →
      ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i))) * D (N - i) ≤ mulB (fun N => |K N|) (fun N => |K₂ N|) N * A * L ^ (P.δ * N) := fun N D hD hD0 => by
    unfold mulB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 : D (N - i) ≤ |K₂ (N - i)| * L ^ (P.δ * (N - i : ℕ)) := (hD (N - i)).trans (by rw [mul_one]; gcongr; exact le_abs_self _)
    have h3 : L ^ (P.δ * N) = L ^ (P.δ * i) * L ^ (P.δ * (N - i : ℕ)) := by
      rw [← Real.rpow_add hL, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    calc _ ≤ (N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i)) * (|K₂ (N - i)| * L ^ (P.δ * (N - i : ℕ))) := by gcongr
      _ = _ := by rw [h3]; ring
  refine ⟨hL, hA, fun w z n π o t l => by rw [hf.perm, h.perm], fun w z n o t l hl => ((hg z n t l hl).mul (hΨ w z n o t l hl)).contDiffWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro N w n o l hl s
    refine le_trans ?_ (key N (fun i => ∑ z ∈ s, ∑ t, symDeriv L i (Ψ w z n o t) l) (fun i => h.row i w n o l hl s) fun i => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => symDeriv_nonneg _ _ _ _)
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hprod N w z n o t l hl).trans (le_of_eq ?_)
    exact sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i))) fun z t i => symDeriv L (N - i) (Ψ w z n o t) l
  · intro N z n t l hl s
    refine le_trans ?_ (key N (fun i => ∑ w ∈ s, ∑ o, symDeriv L i (Ψ w z n o t) l) (fun i => h.col i z n t l hl s) fun i => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => symDeriv_nonneg _ _ _ _)
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => hprod N w z n o t l hl).trans (le_of_eq ?_)
    exact sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * (|K i| * A * L ^ (P.δ * i))) fun w o i => symDeriv L (N - i) (Ψ w z n o t) l
  · intro w z n n' π o t l l' hπ hM hl hd
    rw [hf.merge z n n' π t l l' hπ hM (Room.adm P.m_pos P.Y_large hl) fun i j e => (hd i j e).trans (by gcongr), h.merge w z n n' π o t l l' hπ hM hl hd]
  · exact fun w z n o t l h0 => h.occupied w z n o t l (right_ne_zero_of_mul h0)
  · exact fun w z n o t l hl h0 => h.sep w z n o t l hl (right_ne_zero_of_mul h0)

end

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The core of `cut_value`, with the splitting map at the scale `L₁`. -/
theorem cut_core (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) {s : ℝ} (hs₀ : P.ε₀ ≤ s) : ∀ r > 0, ∃ C' L₀ : ℝ, 0 ≤ C' ∧ 1 ≤ L₀ ∧ ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (I : Idx) (f : LabF I.split) (f' : LabF I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    L₁ ≤ L → LF P.m P.Y K s L₁ A f → (∀ w x n (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) l, Z.splitSym L I w x n o t l ≠ 0 → f x n t l = f' w n o l) → IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → Y' ≤ P.Y → IsState Em r L₁ Y' q B v →
      ‖𝒞.op L₁ B (Z.splitSym L I) v‖ ≤ C' * q ∧
      ‖⟪𝒞.op L₁ B (Z.splitSym L I) v, 𝒞.op L₁ B ((dl I.split f).comp (Z.splitSym L I)) v⟫_ℂ - ⟪v, 𝒞.op L₁ B (dl I f') v⟫_ℂ‖ ≤ C' * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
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
  refine ⟨D + |Ca| * D + |Cc|, max (max La Lc) (max Ln Le), by positivity, hLe1.trans ((le_max_right _ _).trans (le_max_right _ _)), fun L₁ hL₁ L A I f f' B v Y' q hL hf hff hB hB₃ hY hv => ?_⟩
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
  let Φ : Sym I I.split := (dl I.split f).comp Ψ
  have hΨ : IsSym P K₃ L₁ 1 Ψ := hsym.mono hK1
  have hΨa : IsSym P K₃ L₁ 1 Ψ.adj := hsyma.mono hK1
  have hΦ : IsSym P K₃ L₁ A Φ := (isSym_dl_comp hsym hf hs₀ h1).mono hK2
  have hΦΨ : ∀ w x n o t l, Φ w x n o t l ≠ 0 → Ψ w x n o t l ≠ 0 := fun w x n o t l h0 => by
    have e : Φ w x n o t l = (f x n t l : ℂ) * Ψ w x n o t l := dl_comp f Ψ w x o t l fun h2 => (lab_of_ne h2).choose_spec.2.1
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
  have e3 : Ψ.adj.comp Φ = dl I f' := split_adj_dl Z hL0 I f f' hff
  rw [e3] at e2
  set d := 𝒞.op L₁ B (dl I f') v with hd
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

/-- **One cut** does not change the value of a function of the labels. -/
theorem cut_value (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) {s : ℝ} (hs₀ : P.ε₀ ≤ s) : ∀ r > 0, ∃ C' L₀ : ℝ, 0 ≤ C' ∧ 3 ≤ L₀ ∧ ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (I : Idx) (f : LabF I.split) (f' : LabF I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → LF P.m P.Y K s L₁ A f → (∀ w x n (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) l, Z.splitSym L I w x n o t l ≠ 0 → f x n t l = f' w n o l) →
    IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → Y' ≤ P.Y → IsState Em r L₁ Y' q B v → ‖𝒞.op L B (Z.splitSym L I) v‖ ≤ 3 * q →
      |qf (𝒞.op L₁ (splitReg C₃ L I) (dl I.split f)) (𝒞.op L B (Z.splitSym L I) v) - qf (𝒞.op L₁ B (dl I f')) v| ≤ C' * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨M₁, K₁, R, hR, hS⟩ := exists_split_consts h hε
  let K₂ : ℕ → ℝ := fun N => |K₁ N| + |K N|
  have hK1 : ∀ N, K₁ N ≤ K₂ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hK2 : ∀ N, K N ≤ K₂ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨C₁, Lo, hC₁, hLo, hcore⟩ := cut_core 𝒞 h hε C₃ hC₃ K hs₀ r hr
  obtain ⟨Cs, Ls, hscale⟩ := calc_scale 𝒞 K₂ r hr 1
  obtain ⟨Cc, Lc, hcomp⟩ := 𝒞.comp K₂ r hr
  obtain ⟨D, Ln, hD, hLn, hnorm⟩ := exists_norm 𝒞 K hs₀
  obtain ⟨Lt, htame⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, h.c_le]
  refine ⟨D * |Cs| * (3 + C₁) + C₁ * |Cc| + C₁, max (max Lo Ls) (max (max Lc Ln) (max Lt 3)), by positivity, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun L₁ hL₁ L A I f f' B v Y' q hL hLexp hf hff hB hB₃ hY' hv hu2 => ?_⟩
  have h1 : Lo ≤ L₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₁
  have h2 : Ls ≤ L₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL₁
  have h3 : Lc ≤ L₁ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL₁
  have h4 : Ln ≤ L₁ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL₁
  have h5 : Lt ≤ L₁ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁
  have h6 : 3 ≤ L₁ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁
  have h1' : 1 ≤ L₁ := by linarith
  have hL₁0 : 0 < L₁ := one_pos.trans_le h1'
  have hL0 : 0 < L := hL₁0.trans_le hL
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hA := hf.amp
  have hC₃0 : 0 ≤ C₃ := by linarith [h.C_ge]
  obtain ⟨hlike, hsym, -⟩ := hS L L₁ I h1' hL
  obtain ⟨-, hsymL, -⟩ := hS L L I (h1'.trans hL) le_rfl
  have hrad : ∀ x : I.split.W, I.split.ι x → (R : ℝ) * L ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) := fun x i => by
    have h7 := cell_radius (mul_nonneg hC₃0 hL0.le) hB₃ x i
    have h8 : (R : ℝ) * L ≤ C₃ * L := mul_le_mul_of_nonneg_right (hR.trans hC₃) hL0.le
    exact (h8.trans h7).trans (Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL₁0.le (1 / 100); linarith))
  have htS : Tame P 𝒞.r₀ L₁ B (Z.splitSym L I) := hlike.tame hL0 B _ hrad
  have htM : ∀ M, L₁ ≤ M → M ≤ L → Tame P 𝒞.r₀ M B (Z.splitSym L I) := fun M hM hM' => ((hS L M I (h1'.trans hM) hM').1).tame hL0 B _ fun x i => (hrad x i).trans (Real.exp_le_exp.2 (by gcongr))
  have htf : Tame P 𝒞.r₀ L₁ (splitReg C₃ L I) (dl I.split f) := htame L₁ h5 I.split _ _ hB₃
  have hfs : IsSym P K₂ L₁ A (dl I.split f) := (hf.isSym hs₀ h1').mono hK2
  have hs : 0 ≤ L₁ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL₁0.le _
  have hs1 : L₁ ^ (-((1 : ℕ) : ℝ)) ≤ L₁ ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
  obtain ⟨b1, b2⟩ := hcore L₁ h1 L A I f f' B v Y' q hL hf hff hB hB₃ hY' hv
  have b3 := hscale L₁ h2 L I I.split (Z.splitSym L I) 1 B v Y' q hL hLexp (hsym.mono hK1) (hsymL.mono hK1) hB htM hY' hv
  have b4 := hcomp L₁ h3 I I.split I.split (Z.splitSym L I) (dl I.split f) 1 A B (splitReg C₃ L I) v Y' q (hsym.mono hK1) hfs hB hB₃ hY' hv
    (fun w x n o t l hl h0 hin i => (reach h hL₁0 hL 𝒞.r₀_pos.le hr1 hC₃ B hl h0 hin i).trans Set.inter_subset_left) htf
  have b5 : ‖𝒞.op L₁ (splitReg C₃ L I) (dl I.split f)‖ ≤ D * A := hnorm L₁ h4 I.split _ A f hf hB₃
  unfold qf
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  set u := 𝒞.op L B (Z.splitSym L I) v
  set u₁ := 𝒞.op L₁ B (Z.splitSym L I) v
  set X := 𝒞.op L₁ (splitReg C₃ L I) (dl I.split f)
  set g := 𝒞.op L₁ B ((dl I.split f).comp (Z.splitSym L I)) v
  set d := ⟪v, 𝒞.op L₁ B (dl I f') v⟫_ℂ
  have c1 : ‖u - u₁‖ ≤ |Cs| * q * L₁ ^ (-(1 / 2) : ℝ) := b3.trans (by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) hs1 (Real.rpow_nonneg hL₁0.le _) (by positivity))
  have c2 : ‖⟪u - u₁, X u⟫_ℂ‖ ≤ (|Cs| * q * L₁ ^ (-(1 / 2) : ℝ)) * (D * A * (3 * q)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul c1 ((X.le_opNorm u).trans (mul_le_mul b5 hu2 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  have c3 : ‖⟪u₁, X (u - u₁)⟫_ℂ‖ ≤ (C₁ * q) * (D * A * (|Cs| * q * L₁ ^ (-(1 / 2) : ℝ))) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul b1 ((X.le_opNorm _).trans (mul_le_mul b5 c1 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  have c4 : ‖⟪u₁, X u₁ - g⟫_ℂ‖ ≤ (C₁ * q) * (|Cc| * A * q * L₁ ^ (-(1 / 2) : ℝ)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul b1 (b4.trans (by rw [mul_one]; gcongr; exact le_abs_self _)) (norm_nonneg _) (by positivity))
  have c5 : ⟪u, X u⟫_ℂ - d = ⟪u - u₁, X u⟫_ℂ + ⟪u₁, X (u - u₁)⟫_ℂ + ⟪u₁, X u₁ - g⟫_ℂ + (⟪u₁, g⟫_ℂ - d) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [c5]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c2 c3)) c4)) b2).trans (le_of_eq ?_))
  ring

end

end Kin

end IsingCompleteness.Fin6
