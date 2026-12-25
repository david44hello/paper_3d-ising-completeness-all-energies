-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsSym

/-!
# The matrix of a symbol for one cutting

The parts of a family with `n` clusters are named by a component and a name of `Names`. The matrix `blkF` of functions between two such names vanishes unless the cells are the same, and it has the bounds of the calculus for blocks.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section names
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

/-- The names of the cells. -/
def ids (p : Names 𝒯 (ι := ι) 𝒩 n) : Fin n → 𝒯.Z := fun i => (p.1 i).2

theorem names_ext {p q : Names 𝒯 (ι := ι) 𝒩 n} (h1 : p.fac = q.fac) (h2 : ids p = ids q) : p = q :=
  Subtype.ext (funext fun i => Prod.ext (congrFun h1 i) (congrFun h2 i))

theorem base_of_ids {κ : Type} {𝒩' : Finset (κ × 𝒯.Z)} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯 (ι := κ) 𝒩' n} (h : ids p = ids q) : p.base = q.base :=
  funext fun i => congrArg 𝒯.z (congrFun h i)

theorem cell_of_ids {κ : Type} {𝒩' : Finset (κ × 𝒯.Z)} {p : Names 𝒯 (ι := ι) 𝒩 n} {q : Names 𝒯 (ι := κ) 𝒩' n} (h : ids p = ids q) : p.cell = q.cell :=
  funext fun i => congrArg 𝒯.D (congrFun h i)

end names

section matrix
variable {𝒯 : Cutting} {I J : Idx} {n : ℕ}

/-- The names of the parts of a family with `n` clusters. -/
abbrev NIx (𝒯 : Cutting) {I : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (n : ℕ) : Type := Σ w : I.W, Names 𝒯 (ι := I.ι w) (𝒩 w) n

/-- The base points of the parts. -/
def nbase {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (x : NIx 𝒯 𝒩 n) : Fin n → Plane := x.2.base

/-- The matrix of the symbol. -/
noncomputable def blkF {P : CalcParam} (𝒟 : OpData P) (L : ℝ) (Ψ : Sym I J) {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (l : Fin n → Pt) : ℂ :=
  if ids x.2 = ids y.2 then 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) l else 0

/-- Sums over the names with given cells are sums over the factors. -/
theorem sum_names_le {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (s : Finset (NIx 𝒯 𝒩 n)) (c : Fin n → 𝒯.Z) (g : ∀ w : I.W, (Fin n → I.ι w) → ℝ) (hg : ∀ w o, 0 ≤ g w o) (B : ℝ)
    (hB : ∀ s' : Finset I.W, ∑ w ∈ s', ∑ o, g w o ≤ B) : ∑ x ∈ s, (if ids x.2 = c then g x.1 x.2.fac else 0) ≤ B := by
  classical
  rw [← Finset.sum_filter]
  set e : NIx 𝒯 𝒩 n → Σ w : I.W, (Fin n → I.ι w) := fun x => ⟨x.1, x.2.fac⟩ with he
  have hinj : Set.InjOn e (s.filter fun x => ids x.2 = c : Finset _) := by
    rintro ⟨w, p⟩ hp ⟨w', p'⟩ hp' h
    have hp1 : ids p = c := (Finset.mem_filter.1 hp).2
    have hp2 : ids p' = c := (Finset.mem_filter.1 hp').2
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    change w = w' at h1
    subst h1
    exact congrArg (Sigma.mk w) (names_ext (eq_of_heq h2) (hp1.trans hp2.symm))
  calc ∑ x ∈ s.filter (fun x => ids x.2 = c), g x.1 x.2.fac = ∑ y ∈ (s.filter fun x => ids x.2 = c).image e, g y.1 y.2 := (Finset.sum_image (f := fun y : Σ w : I.W, (Fin n → I.ι w) => g y.1 y.2) hinj).symm
    _ ≤ ∑ y ∈ (s.image Sigma.fst).sigma (fun w : I.W => (Finset.univ : Finset (Fin n → I.ι w))), g y.1 y.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : Σ w : I.W, (Fin n → I.ι w) => g y.1 y.2) (fun y hy => ?_) fun y _ _ => hg _ _
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx).1, Finset.mem_univ _⟩
    _ = ∑ w ∈ s.image Sigma.fst, ∑ o, g w o := Finset.sum_sigma _ _ _
    _ ≤ B := hB _

/-- The same for sums of finitely many terms with a bound for each. -/
theorem sum_deriv_le {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (s : Finset (NIx 𝒯 𝒩 n)) (c : Fin n → 𝒯.Z) (d : ∀ w : I.W, (Fin n → I.ι w) → ℕ → ℝ) (hd : ∀ w o i, 0 ≤ d w o i)
    (N : ℕ) (C B : ℝ) (K b : ℕ → ℝ) (hC : 0 ≤ C) (hb0 : ∀ i, 0 ≤ b i) (hb : ∀ i ≤ N, b i ≤ B) (hK : ∀ i ≤ N, ∀ s' : Finset I.W, ∑ w ∈ s', ∑ o, d w o i ≤ K i * b i) :
    ∑ x ∈ s, (if ids x.2 = c then C * ∑ i ∈ Finset.range (N + 1), d x.1 x.2.fac i else 0) ≤ C * ((∑ i ∈ Finset.range (N + 1), |K i|) * B) := by
  refine sum_names_le s c (fun w o => C * ∑ i ∈ Finset.range (N + 1), d w o i) (fun w o => mul_nonneg hC (Finset.sum_nonneg fun i _ => hd _ _ _)) _ fun s' => ?_
  have e : ∑ w ∈ s', ∑ o, C * ∑ i ∈ Finset.range (N + 1), d w o i = C * ∑ i ∈ Finset.range (N + 1), ∑ w ∈ s', ∑ o, d w o i := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
  rw [e, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hC
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact (hK i hi' s').trans (mul_le_mul (le_abs_self _) (hb i hi') (hb0 i) (abs_nonneg _))

/-- **The matrix of a symbol has the bounds of the calculus for blocks.** -/
theorem exists_isBlk {P : CalcParam} (𝒟 : OpData P) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ K' : ℕ → ℝ, ∀ (L A : ℝ) (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (n : ℕ),
    1 ≤ L → n ≤ n₁ → IsSym P K L A Ψ → IsBlk P K' L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (blkF 𝒟 L Ψ) := by
  choose C hC0 hC using fun n N => blk_deriv_le 𝒟 n N
  set D : ℕ → ℝ := fun N => (∑ n ∈ Finset.range (n₁ + 1), C n N) * ∑ i ∈ Finset.range (N + 1), |K i| with hD
  have hS0 : ∀ N, 0 ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := fun N => Finset.sum_nonneg fun n _ => hC0 n N
  have hD0 : ∀ N, 0 ≤ D N := fun N => mul_nonneg (hS0 N) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hκ := 𝒟.κ_pos
  refine ⟨fun N => 𝒟.κ + D N, fun L A 𝒯 I J 𝒩 𝒩' Ψ n hL hn hΨ => ?_⟩
  have hL0 : 0 < L := hΨ.scale_pos
  have hA := hΨ.amp
  have hδ := P.δ_pos
  -- the bound for the sums
  have hb0 : ∀ i : ℕ, 0 ≤ A * L ^ (P.δ * i) := fun i => by positivity
  have hb : ∀ N : ℕ, ∀ i ≤ N, A * L ^ (P.δ * i) ≤ A * L ^ (P.δ * N) := fun N i hi =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hδ.le)) hA
  have hsum : ∀ N : ℕ, C n N * ((∑ i ∈ Finset.range (N + 1), |K i|) * (A * L ^ (P.δ * N))) ≤ D N * A * L ^ (P.δ * N) := fun N => by
    have h2 : C n N ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := Finset.single_le_sum (f := fun n => C n N) (fun n _ => hC0 n N) (Finset.mem_range.2 (by omega))
    calc C n N * _ ≤ (∑ n ∈ Finset.range (n₁ + 1), C n N) * ((∑ i ∈ Finset.range (N + 1), |K i|) * (A * L ^ (P.δ * N))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [hD]; ring
  have hle : ∀ N, D N * A * L ^ (P.δ * N) ≤ (𝒟.κ + D N) * A * L ^ (P.δ * N) := fun N =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) (by positivity)
  have hterm : ∀ (N : ℕ) (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (l : Fin n → Pt), ‖iteratedFDeriv ℝ N (blkF 𝒟 L Ψ x y) l‖ =
      if ids x.2 = ids y.2 then ‖iteratedFDeriv ℝ N (𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac)) l‖ else 0 := fun N x y l => by
    split_ifs with h
    · have : blkF 𝒟 L Ψ x y = 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) := funext fun l => if_pos h
      rw [this]
    · have : blkF 𝒟 L Ψ x y = fun _ => 0 := funext fun l => if_neg h
      rw [this]; simp
  refine ⟨hL0, hA, fun x y h => ?_, fun x y => ?_, fun x y l h => ?_, fun N x l s => ?_, fun N y l s => ?_⟩
  · by_contra hc
    refine h (funext fun l => ?_)
    exact if_neg fun hi => hc (base_of_ids hi)
  · by_cases h : ids x.2 = ids y.2
    · have : blkF 𝒟 L Ψ x y = 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) := funext fun l => if_pos h
      rw [this]; exact blk_contDiff 𝒟 n L _ (hΨ.smooth _ _ _ _ _)
    · have : blkF 𝒟 L Ψ x y = fun _ => 0 := funext fun l => if_neg h
      rw [this]; exact contDiff_const
  · have h1 : 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) l ≠ 0 := by
      unfold blkF at h; split_ifs at h with hi
      · exact h
      · exact absurd rfl h
    have h2 := (blk_ne 𝒟 n h1).1
    refine ⟨room_of_cutf 𝒟 n h2, fun i => ?_⟩
    exact (𝒟.ρ_zero _ ((cutf_ne 𝒟 n h2).2 i)).2.2.2.trans (by linarith [hD0 0])
  · refine le_trans ?_ (hle N)
    simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun y => if ids y.2 = ids x.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase x) l) else 0) fun y _ => ?_).trans
      ((sum_deriv_le s (ids x.2) (fun z t i => symDeriv L i (Ψ x.1 z n x.2.fac t) (cfg L (nbase x) l)) (fun _ _ _ => norm_nonneg _) N (C n N) _ K _ (hC0 n N) hb0 (hb N)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · rw [if_pos h, if_pos h.symm]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [if_neg h, if_neg fun h' => h h'.symm]
    · rw [← mul_assoc]; exact hΨ.row i x.1 n x.2.fac _ ((room_cfg n).2 hr) s'
  · refine le_trans ?_ (hle N)
    simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun x => if ids x.2 = ids y.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase y) l) else 0) fun x _ => ?_).trans
      ((sum_deriv_le s (ids y.2) (fun w o i => symDeriv L i (Ψ w y.1 n o y.2.fac) (cfg L (nbase y) l)) (fun _ _ _ => norm_nonneg _) N (C n N) _ K _ (hC0 n N) hb0 (hb N)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · have hb : nbase x = nbase y := base_of_ids h
        rw [if_pos h, if_pos h, ← hb]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [if_neg h, if_neg h]
    · rw [← mul_assoc]; exact hΨ.col i y.1 n y.2.fac _ ((room_cfg n).2 hr) s'

end matrix

end Steps
end IsingCompleteness
