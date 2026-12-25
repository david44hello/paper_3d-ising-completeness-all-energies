-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitCut
public import IsingCompleteness.Slow.SplitEvol

/-!
# The weights are symbols, and the properties of the splitting maps

Lemmas 6.5, 6.7, 6.8 and 6.10 of the paper.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The constants of the clusters: `σ` is small, `c < C` are the constants of the distances of points in different clusters and in one cluster, and the parameters of the calculus fit to them. -/
structure CutFits (Z : Cut) (P : CalcParam) (c C : ℝ) : Prop where
  c_pos : 0 < c
  c_le : c ≤ 1
  C_ge : 1 ≤ C
  far : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) (l : ι → Pt) (a : Graf.Part ι), 0 < r → (∀ i, P.m / 2 ≤ (l i).1) → ∑ i, (l i).1 ≤ 2 * P.Y → Z.wt r l a ≠ 0 →
    ∀ i j, (Graf.Same a i j → ‖(l i).2.2 - (l j).2.2‖ ≤ C * r) ∧ (¬ Graf.Same a i j → c * r ≤ ‖(l i).2.2 - (l j).2.2‖)
  sep : P.ε₂ ≤ c / 8
  noise : NoiseFits Z P.m P.Y c

/-- `u` is slow: its energies are bounded, it is orthogonal to the vacuum, and at late times `t` all clusters of `e^{-itH} u` are close to each other at the resolution `ε t`, for every `ε > 0`. The cut `Z` and the parameters `P` of the calculus are arbitrary ones that fit
to each other and to `ε`; `𝒦 P` is a calculus for every `P`, and `c₀` is a fixed constant. -/
def IsSlow {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (c₀ : ℝ) (u : T.H) : Prop :=
  ⟪T.vac, u⟫_ℂ = 0 ∧ ∃ y : ℝ, T.spec u {k | y < k.2.2} = 0 ∧ ∀ ε > 0, ∀ (Z : Cut) (P : CalcParam) (h : P.m = T.m) (c C : ℝ), CutFits Z P c C → 8 * y ≤ P.Y → P.ε₂ ≤ c₀ * c * ε →
    Tendsto (fun t : ℝ => ‖(𝒦 P h).op t (ballReg (4 * t ^ (1 + P.δ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) (T.toFam (T.U (0, 0, -t) u))‖) atTop (nhds 0)

theorem exists_cutFits (m Y : ℝ) (hm : 0 < m) (hY : m ≤ Y) : ∃ (Z : Cut) (c C : ℝ), 0 < c ∧ ∀ P : CalcParam, P.m = m → P.Y = Y → P.ε₂ ≤ c / 8 → CutFits Z P c C := by
  obtain ⟨Z, c, C, h⟩ := exists_farH m Y hm hY
  refine ⟨Z, c, C, h.c_pos, fun P hPm hPY hε => ?_⟩
  subst hPm
  subst hPY
  exact ⟨h.c_pos, h.c_le, h.C_ge, h.far, hε, h.noise⟩

theorem CutFits.farH {Z : Cut} {P : CalcParam} {c C : ℝ} (h : CutFits Z P c C) : FarH Z P.m P.Y c C := ⟨P.m_pos, P.Y_large, h.c_pos, h.c_le, h.C_ge, h.far, h.noise⟩

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- A function of the configuration that does not see the factors, as a class of symbols: smooth, with the bounds of a symbol of amplitude `A` at the scale `L`, and merge-invariant up to the distance `s L`. -/
structure IsFun (P : CalcParam) (K : ℕ → ℝ) (s L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) : Prop where
  amp : 0 ≤ A
  perm : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l
  smooth : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) {l | Room P.m P.Y (1 / 6) l}
  bound : ∀ N n l, Room P.m P.Y (1 / 6) l → symDeriv L N (f n) l ≤ K N * A * L ^ (P.δ * N)
  merge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ s * L) → f n l = f n' l'

/-- Such a function gives a symbol in every family. -/
theorem IsFun.isSym {K : ℕ → ℝ} {s L A : ℝ} {f : ∀ n, (Fin n → Pt) → ℂ} (h : IsFun P K s L A f) (hs : P.ε₀ ≤ s) (hL : 0 < L) (I : Idx) :
    IsSym P K L A (Sym.diag (I := I) fun _ n _ l => f n l) :=
  FunSym.isSym ⟨h.amp, h.perm, h.smooth, h.bound, fun n n' π l l' hπ hM hl hd => h.merge n n' π l l' hπ hM hl fun i j e => (hd i j e).trans (mul_le_mul_of_nonneg_right hs hL.le)⟩ hL I

theorem IsFun.funSym {K : ℕ → ℝ} {L A : ℝ} {f : ∀ n, (Fin n → Pt) → ℂ} (h : IsFun P K P.ε₀ L A f) : FunSym P K L A f := ⟨h.amp, h.perm, h.smooth, h.bound, h.merge⟩

/-- A real function with uniform bounds and the merging property is such a function. -/
theorem isFun_of_DB {M : ℕ → ℝ} {s L : ℝ} (hL : 1 ≤ L) {g : ∀ n, (Fin n → Pt) → ℝ} (hperm : ∀ n (π : Equiv.Perm (Fin n)) l, g n (l ∘ π) = g n l)
    (hDB : ∀ n l, Room P.m P.Y (1 / 6) l → DB M (fun u => g n (movePts L l u)) 0)
    (hmerge : ∀ n n' (π : Fin n → Fin n') l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ s * L) → g n l = g n' l') :
    IsFun P (fun N => |M N|) s L 1 fun n l => (g n l : ℂ) where
  amp := zero_le_one
  perm n π l := congrArg _ (hperm n π l)
  smooth n l hl := (contDiffAt_of_movePts (zero_lt_one.trans_le hL).ne' (hDB n l hl).ofReal.1).contDiffWithinAt
  bound N n l hl := by
    refine (((hDB n l hl).ofReal.2 N).trans (le_abs_self _)).trans ?_
    rw [mul_one]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N)))
  merge n n' π l l' hπ hM hl hd := congrArg _ (hmerge n n' π l l' hπ hM hl hd)

/-- The weight of one cluster and the kinetic energy at the resolution `r ≥ L` are symbols at the scale `L`, uniformly. -/
theorem weights_isFun (h : CutFits Z P c C) : ∃ K : ℕ → ℝ, ∀ L r : ℝ, 1 ≤ L → L ≤ r → IsFun P K c L 1 (fun _ l => (Z.spread r l : ℂ)) ∧ IsFun P K c L 1 (fun _ l => (Z.kin r l : ℂ)) := by
  have hF := h.farH
  obtain ⟨W, hW⟩ := exists_wt_DB Z P.m_pos P.Y_large
  obtain ⟨Q, hQ⟩ := exists_kin_DB Z P.m_pos P.Y_large
  let one : ℕ → ℝ := fun N => if N = 0 then 1 else 0
  let U : ℕ → ℝ := fun N => |one N| + |mulB one W N|
  have hmono : ∀ {K K' : ℕ → ℝ} {L : ℝ} {f : ∀ n, (Fin n → Pt) → ℂ}, 0 < L → (∀ N, K N ≤ K' N) → IsFun P K c L 1 f → IsFun P K' c L 1 f := fun hL hK hf =>
    ⟨hf.amp, hf.perm, hf.smooth, fun N n l hl => (hf.bound N n l hl).trans (by have := hK N; gcongr), hf.merge⟩
  refine ⟨fun N => |U N| + |Q N|, fun L r hL hr => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hr0 : 0 < r := hL0.trans_le hr
  have hcut : ∀ {n n' : ℕ} (π : Fin n → Fin n') (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ c * L) → NoCut Z r π l := fun π l hl hd =>
    hF.noCut hr0 (hl.adm P.m_pos P.Y_large) fun x y e => (hd x y e).trans (mul_le_mul_of_nonneg_left hr h.c_pos.le)
  constructor
  · refine hmono hL0 (fun N => le_add_of_nonneg_right (abs_nonneg _)) (isFun_of_DB (M := U) (g := fun _ l => Z.spread r l) hL (fun n π l => ?_) (fun n l hl => ?_) fun n n' π l l' hπ hM hl hd => ?_)
    · exact congrArg (1 - ·) (one_merge hr0 π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _))
    · have h1 := ((DB.const (1 : ℝ) (0 : Fin n → Pt)).mono (M' := one) fun N => by simp [one]).abs.add
        (((DB.const (-1 : ℝ) (0 : Fin n → Pt)).mono (M' := one) fun N => by simp [one]).mul (hW (Fin n) n id Function.injective_id (kerPart fun _ => ()) L r l hL0 hr (hl.adm P.m_pos P.Y_large))).abs
      refine h1.congr (Eventually.of_forall fun u => ?_)
      simp only [Cut.spread, Cut.one, id]
      ring
    · exact congrArg (1 - ·) (one_merge hr0 hπ hM (hcut π l hl hd))
  · refine hmono hL0 (fun N => le_add_of_nonneg_left (abs_nonneg _)) (isFun_of_DB (M := Q) (g := fun _ l => Z.kin r l) hL (fun n π l => ?_) (fun n l hl => ?_) fun n n' π l l' hπ hM hl hd => ?_)
    · exact kin_merge hr0 π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _)
    · exact hQ n L r l hL0 hr (hl.adm P.m_pos P.Y_large)
    · exact kin_merge hr0 hπ hM (hcut π l hl hd)

/-- **The splitting map has a symbol of amplitude one**, at its own scale and at every smaller scale. -/
theorem splitSym_isSym (h : CutFits Z P c C) : ∃ K : ℕ → ℝ, ∀ (L L₁ : ℝ) (I : Idx), 1 ≤ L₁ → L₁ ≤ L → IsSym P K L₁ 1 (Z.splitSym L I) ∧ IsSym P K L₁ 1 (Z.splitSym L I).adj ∧ (Z.splitSym L I).SupLE P 1 ∧ (Z.splitSym L I).adj.SupLE P 1 := by
  obtain ⟨M, K, R, -, hS⟩ := exists_split_consts h.farH h.sep
  refine ⟨K, fun L L₁ I h1 hL => ?_⟩
  obtain ⟨-, h2, h3⟩ := hS L L₁ I h1 hL
  exact ⟨h2, h3, splitSym_supLE P Z ((one_pos.trans_le h1).trans_le hL) I⟩

/-- The splitting map puts the points of a new factor near its position, so it is tame; its adjoint is tame on regions that lie near one cell of the target. -/
theorem splitSym_tame (h : CutFits Z P c C) (r : ℝ) (hr : 0 ≤ r) : ∃ L₀ : ℝ, ∀ L₁ ≥ L₀, ∀ (L : ℝ) (I : Idx) (B : Reg I), L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 100 : ℝ)) → IsCell L₁ B → Tame P r L₁ B (Z.splitSym L I) ∧
    ∀ B' : Reg I.split, (∀ x, B' x ⊆ {y | ((⟨y.1.1, y.2⟩ : I.ι x.1 × Plane)) ∈ nbhd (Real.exp (L₁ ^ (1 / 100 : ℝ))) (B x.1)}) → Tame P r L₁ B' (Z.splitSym L I).adj := by
  obtain ⟨L₀, h1, hL₀⟩ := exists_scale_le_exp (|r| + C + 3)
  refine ⟨L₀, fun L₁ hL₁ L I B hL hLe hB => ?_⟩
  have h2 : 1 ≤ L₁ := h1.trans hL₁
  have hL0 : 0 < L := (one_pos.trans_le h2).trans_le hL
  have h3 := hL₀ L₁ hL₁
  have hC := h.C_ge
  set a : ℝ := L₁ ^ (1 / 100 : ℝ) with ha
  have e2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (3 * a) = Real.exp a * Real.exp a * Real.exp a := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h4 : |r| + C + 3 ≤ Real.exp a := (le_mul_of_one_le_right (by positivity) h2).trans h3
  have h5 : r * L₁ ≤ Real.exp a := (mul_le_mul_of_nonneg_right (by linarith [le_abs_self r]) (by linarith)).trans h3
  have h6 : 4 ≤ Real.exp a := by linarith [abs_nonneg r]
  have h7 : C + 2 ≤ Real.exp a := by linarith [abs_nonneg r]
  constructor
  · refine ⟨fun x f => (L * (x.2.2 f).1, L * (x.2.2 f).2), fun w x n o t l hl h0 _ i => ?_⟩
    refine (dist_grid_le hL0 ((h.farH.near hL0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 i)).trans ?_
    calc (C + 2) * L ≤ Real.exp a * Real.exp a := mul_le_mul h7 hLe hL0.le (Real.exp_pos a).le
      _ ≤ Real.exp (3 * a) := by rw [e3]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  · intro B' hB'
    refine tame_adj (s := Real.exp a) (fun w x n o t l h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B hB ?_ B' hB'
    rw [e2, e3]
    nlinarith [mul_nonneg (Real.exp_pos a).le (sub_nonneg.2 h6), mul_nonneg (mul_nonneg (Real.exp_pos a).le (Real.exp_pos a).le) (sub_nonneg.2 h6)]

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- **Lemma 6.7 (iv): the image of the splitting map** is a state on the balls of radius `C₃ L` about the positions, of the size `1 + C L^{-1/2}`. -/
theorem split_state (h : CutFits Z P c C) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) : ∀ r > 0, ∃ r' > 0, ∀ N : ℕ, ∃ C' L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → (1 + 1 / Real.log L) * Y' ≤ P.Y → IsState Em r L Y' q B v →
    (∃ u : T.Fam I.split, IsState Em r' L ((1 + 1 / Real.log L) * Y') ((1 + C' * L ^ (-(1 / 2) : ℝ)) * q) (splitReg C₃ L I) u ∧ ‖𝒞.op L B (Z.splitSym L I) v - u‖ ≤ C' * q * L ^ (-(N : ℝ))) ∧
      |‖𝒞.op L B (Z.splitSym L I) v‖ ^ 2 - ‖v‖ ^ 2| ≤ C' * L ^ (-(1 / 2) : ℝ) * q ^ 2 :=
  split_state_aux 𝒞 h.farH h.sep C₃ hC₃

/-- **Lemma 6.7 (iii): the splitting map commutes with the evolution** up to `C / L`. -/
theorem split_evol (h : CutFits Z P c C) : ∀ r > 0, ∃ C' L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ), IsCell L B → (1 + 1 / Real.log L) * Y' ≤ P.Y → |τ| ≤ 1 → IsState Em r L Y' q B v →
    ‖𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (Z.splitSym L I) (T.evolF I τ v) - T.evolF I.split τ (𝒞.op L B (Z.splitSym L I) v)‖ ≤ C' / L * q :=
  split_evol_aux 𝒞 h.farH h.sep

/-- **Lemma 6.7 (ii) and Lemma 6.8 (ii).** (The regions have to contain the images of the points, else they are no cells for the product of two operators.) -/
theorem split_value (h : CutFits Z P c C) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) : ∀ r > 0, ∃ C' L₀ : ℝ, ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) →
    IsFun P K P.ε₀ L₁ A f → IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → (1 + 1 / Real.log L₁) * Y' ≤ P.Y → IsState Em r L₁ Y' q B v → (∃ u : T.Fam I.split, IsState Em r L₁ ((1 + 1 / Real.log L₁) * Y') (2 * q) (splitReg C₃ L I) u ∧ ‖𝒞.op L B (Z.splitSym L I) v - u‖ ≤ q * L₁ ^ (-(1 : ℝ))) →
      ‖⟪𝒞.op L B (Z.splitSym L I) v, 𝒞.op L₁ (splitReg C₃ L I) (Sym.diag fun _ n _ l => f n l) (𝒞.op L B (Z.splitSym L I) v)⟫_ℂ - ⟪v, 𝒞.op L₁ B (Sym.diag fun _ n _ l => f n l) v⟫_ℂ‖ ≤ C' * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨C', L₀, h1⟩ := split_value_aux 𝒞 h.farH h.sep C₃ hC₃ K r hr
  refine ⟨C', max L₀ 1, fun L₁ hL₁ L A f I B v Y' q hL hLe hf hB hB₃ hY hv hu => h1 L₁ ((le_max_left _ _).trans hL₁) L A f I B v Y' q hL hLe hf.funSym hB hB₃ hY hv ?_⟩
  obtain ⟨u, hu1, hu2⟩ := hu
  have h2 : 1 ≤ L₁ := (le_max_right _ _).trans hL₁
  have h3 : L₁ ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have h4 := norm_add_le (𝒞.op L B (Z.splitSym L I) v - u) u
  rw [sub_add_cancel] at h4
  linarith [hu1.norm, hu2.trans (mul_le_of_le_one_right hq h3)]

end

end IsingCompleteness
