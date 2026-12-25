-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoGroup

/-!
# Two cuttings: the sum over the groupings

Every finer name lies over `n!` pairs of a map `σ` onto `Fin n` and a coarse name, for exactly one number `n`. So the sum over the groupings of the operators of the finer functions is the operator of the finer functions, up to pairs of names whose groupings are different; there the function vanishes where the cutoffs are one.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-! ### The number of the groupings -/

section count
variable {X : Type} {n' : ℕ} (f : Fin n' → X)

/-- The map `σ` groups the clusters by the values of `f`. -/
def Groups {n : ℕ} (σ : Fin n' → Fin n) : Prop := ∃ p : Fin n → X, Function.Injective p ∧ ∀ i, p (σ i) = f i

/-- The groupings with `n` groups are the enumerations of the values. -/
noncomputable def groupEquiv (n : ℕ) : (Fin n ≃ Set.range f) ≃ {σ : {σ : Fin n' → Fin n // Function.Surjective σ} // Groups f σ.1} := by
  classical
  refine Equiv.ofBijective (fun e => ⟨⟨fun i => e.symm (Set.rangeFactorization f i), e.symm.surjective.comp Set.rangeFactorization_surjective⟩, fun j => (e j).1, fun i j h => e.injective (Subtype.ext h), fun i => by simp⟩) ⟨fun e e' h => ?_, ?_⟩
  · have h1 : ∀ i, e.symm (Set.rangeFactorization f i) = e'.symm (Set.rangeFactorization f i) := fun i => congrFun (congrArg (fun s => s.1.1) h) i
    have h2 : e.symm = e'.symm := Equiv.ext fun x => by obtain ⟨i, rfl⟩ := Set.rangeFactorization_surjective (f := f) x; exact h1 i
    rw [← Equiv.symm_symm e, h2, Equiv.symm_symm]
  · rintro ⟨⟨σ, hσ⟩, p, hp, hpf⟩
    have hmem : ∀ j, p j ∈ Set.range f := fun j => by obtain ⟨i, rfl⟩ := hσ j; exact ⟨i, (hpf i).symm⟩
    let e : Fin n ≃ Set.range f := Equiv.ofBijective (fun j => ⟨p j, hmem j⟩) ⟨fun i j h => hp (congrArg Subtype.val h), by rintro ⟨_, i, rfl⟩; exact ⟨σ i, Subtype.ext (hpf i)⟩⟩
    refine ⟨e, Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
    change e.symm (Set.rangeFactorization f i) = σ i
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (hpf i).symm

open Classical in
/-- **The groupings, with the weights `1 / n!`, are one.** -/
theorem count_one {n₀ : ℕ} (hn : n' ≤ n₀) : ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ((n : ℕ).factorial : ℝ)⁻¹ * (if Groups f σ.1 then 1 else 0) = 1 := by
  set k := Fintype.card (Set.range f) with hk
  have hkn : k ≤ n₀ := (Fintype.card_range_le f).trans (by rw [Fintype.card_fin]; exact hn)
  have h1 : ∀ n : ℕ, ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (if Groups f σ.1 then (1 : ℝ) else 0) = if n = k then (n.factorial : ℝ) else 0 := fun n => by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_congr (groupEquiv f n)]
    split_ifs with h
    · have e : Fin n ≃ Set.range f := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h])
      rw [Fintype.card_equiv e, Fintype.card_fin]
    · have : IsEmpty (Fin n ≃ Set.range f) := ⟨fun e => h (by rw [hk, ← Fintype.card_congr e, Fintype.card_fin])⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero]
  simp only [← Finset.mul_sum, h1]
  rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n₀ + 1)) (fun n _ hne => by rw [ite_eq_right fun h => hne (Fin.ext h), mul_zero]) fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]
  exact inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero)

end count

section names
variable {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} {n n' : ℕ}

/-- The factors and coarse cells of the clusters of a finer name. -/
def crs (θ : 𝒯₁.Z → 𝒯.Z) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') : Fin n' → ι × 𝒯.Z := fun i => (q.fac i, θ (ids q i))

theorem over_iff {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (q : Names 𝒯₁ (ι := ι) 𝒩₁ n') (hq : ∀ i, crs θ q i ∈ 𝒩) : (∃ p : Names 𝒯 (ι := ι) 𝒩 n, Over θ σ p q) ↔ Groups (crs θ q) σ := by
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p.1, p.2.1, hp⟩
  · rintro ⟨p, hp, hpf⟩
    exact ⟨⟨p, hp, fun j => by obtain ⟨i, rfl⟩ := hσ j; rw [hpf]; exact hq i⟩, hpf⟩

/-- Two families with the same coincidences have the same groupings. -/
theorem groups_congr {X Y : Type} {f : Fin n' → X} {g : Fin n' → Y} (h : ∀ i j, f i = f j ↔ g i = g j) {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (hf : Groups f σ) : Groups g σ := by
  obtain ⟨p, hp, hpf⟩ := hf
  have hs : ∀ j, σ (Function.surjInv hσ j) = j := Function.surjInv_eq hσ
  have h1 : ∀ i j, σ i = σ j ↔ f i = f j := fun i j => ⟨fun e => by rw [← hpf, ← hpf, e], fun e => hp (by rw [hpf, hpf, e])⟩
  refine ⟨fun j => g (Function.surjInv hσ j), fun j j' e => ?_, fun i => ?_⟩
  · have := (h1 _ _).2 ((h _ _).2 e)
    rwa [hs, hs] at this
  · exact (h _ _).1 ((h1 _ _).1 (hs (σ i)))

end names

/-! ### The operators -/

section scale
variable {S : ScalingSequence} (T : ScalingLimit S)

theorem hatF_mul {ν : Type} [Fintype ν] (c : ℂ) (F : (ν → Pt) → ℂ) (a : ν → Par) : hatF (fun l => c * F l) a = c * hatF F a := by
  unfold hatF
  simp only [mul_assoc]
  rw [integral_const_mul]; ring

theorem quant_mul {ν : Type} [Fintype ν] (c : ℂ) {F : (ν → Pt) → ℂ} (hF : Integrable (hatF F)) (z : ν → Plane) (L : ℝ) (x : T.HH ν) : T.quant z L (fun l => c * F l) x = c • T.quant z L F x := by
  have h1 : Integrable (hatF fun l => c * F l) := by
    refine (hF.const_mul c).congr (Eventually.of_forall fun a => ?_)
    exact (hatF_mul c F a).symm
  rw [quant_spec T h1, quant_spec T hF, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp only [hatF_mul, mul_smul])

/-- A block times numbers of absolute value at most one. -/
theorem isBlk_scale {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P K L A z z' F) (c : W → W' → ℂ) (hc : ∀ w w', ‖c w w'‖ ≤ 1) :
    IsBlk P K L A z z' (fun w w' l => c w w' * F w w' l) := by
  have hd : ∀ N w w' l, ‖iteratedFDeriv ℝ N (fun l => c w w' * F w w' l) l‖ ≤ ‖iteratedFDeriv ℝ N (F w w') l‖ := fun N w w' l => by
    have h1 : (fun l => c w w' * F w w' l) = c w w' • F w w' := rfl
    rw [h1, iteratedFDeriv_const_smul_apply ((h.smooth w w').contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc w w')
  exact ⟨h.scale_pos, h.amp, fun w w' h0 => h.base w w' fun e => h0 (by funext l; simp [e]), fun w w' => contDiff_const.mul (h.smooth w w'), fun w w' l h0 => h.supp w w' l fun e => h0 (by simp [e]),
    fun N w l s => (Finset.sum_le_sum fun w' _ => hd N w w' l).trans (h.row N w l s), fun N w' l s => (Finset.sum_le_sum fun w _ => hd N w w' l).trans (h.col N w' l s)⟩

end scale

section ops
variable {S : ScalingSequence} {T : ScalingLimit S} {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {I J : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (ℳ : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) {𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z)}
  {ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)} {n' : ℕ}

open Classical in
/-- The part of the groupings that the two names have in common. -/
noncomputable def common (n₀ : ℕ) (x : NIx 𝒯₁ 𝒩₁ n') (y : NIx 𝒯₁ ℳ₂ n') : ℝ := ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, ((n : ℕ).factorial : ℝ)⁻¹ *
  (if (∃ p : Names 𝒯 (𝒩 x.1) n, Over θ σ.1 p x.2) ∧ (∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ.1 p' y.2) then 1 else 0)

variable {θ 𝒩 ℳ}

theorem common_range {n₀ : ℕ} (hn : n' ≤ n₀) (h𝒩 : ∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) (x : NIx 𝒯₁ 𝒩₁ n') (y : NIx 𝒯₁ ℳ₂ n') : 0 ≤ common θ 𝒩 ℳ n₀ x y ∧ common θ 𝒩 ℳ n₀ x y ≤ 1 := by
  classical
  have hx : ∀ i, crs θ x.2 i ∈ 𝒩 x.1 := fun i => h𝒩 _ _ _ (x.2.2.2 i)
  refine ⟨Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun σ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num), ?_⟩
  rw [← count_one (crs θ x.2) hn]
  refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : Groups (crs θ x.2) σ.1
  · rw [ite_eq_left h]; split_ifs <;> norm_num
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((over_iff σ.2 x.2 hx).1 hc.1)]

theorem common_one {n₀ : ℕ} (hn : n' ≤ n₀) (h𝒩 : ∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) (x : NIx 𝒯₁ 𝒩₁ n') (y : NIx 𝒯₁ ℳ₂ n') (h1 : ∀ i j, crs θ x.2 i = crs θ x.2 j ↔ crs θ y.2 i = crs θ y.2 j) (h2 : ∀ i, crs θ y.2 i ∈ ℳ y.1) : common θ 𝒩 ℳ n₀ x y = 1 := by
  classical
  have hx : ∀ i, crs θ x.2 i ∈ 𝒩 x.1 := fun i => h𝒩 _ _ _ (x.2.2.2 i)
  rw [← count_one (crs θ x.2) hn]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases h : Groups (crs θ x.2) σ.1
  · rw [ite_eq_left h, ite_eq_left ⟨(over_iff σ.2 x.2 hx).2 h, (over_iff σ.2 y.2 h2).2 (groups_congr h1 σ.2 h)⟩]
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((over_iff σ.2 x.2 hx).1 hc.1)]

/-- The extension of the operator of a grouping, as a sum over all finer names. -/
theorem ext_hasSum {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {G : NIx 𝒯₁ 𝒩₁ n' → NIx 𝒯₁ ℳ₂ n' → (Fin n' → Pt) → ℂ} (hG : IsBlk P K L A (fun x => nbase x) (fun y => nbase y) G) {n : ℕ} {σ : Fin n' → Fin n} (hσ : Function.Surjective σ) (v : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n') n')) (y : NIx 𝒯₁ ℳ₂ n')
    [Decidable ((∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ p' y.2))] [∀ x : NIx 𝒯₁ 𝒩₁ n', Decidable ((∃ p : Names 𝒯 (𝒩 x.1) n, Over θ σ p x.2) ∧ ∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ p' y.2)] :
    HasSum (fun x : NIx 𝒯₁ 𝒩₁ n' => if (∃ p : Names 𝒯 (𝒩 x.1) n, Over θ σ p x.2) ∧ (∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ p' y.2) then T.quant (nbase x) L (G x y) (v x : T.HH (Fin n')) else 0)
      ((extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => G (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' v))) y : T.HH (Fin n')) := by
  have hG' := isBlk_comp (X := PIx θ 𝒩 𝒩₁ σ) (X' := PIx θ ℳ ℳ₂ σ) hG (pmap_inj hσ) (pmap_inj hσ)
  by_cases hy : ∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ p' y.2
  swap
  · have h2 : (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => G (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' v))) y = 0 := by
      rw [extF_apply]
      refine extL_zero _ ?_
      rintro ⟨z', ⟨⟨p', q'⟩, h'⟩⟩ rfl
      exact hy ⟨p', h'⟩
    rw [h2]
    exact HasSum.congr_fun hasSum_zero fun x => ite_eq_right fun hc => hy hc.2
  obtain ⟨p₀, hp₀⟩ := hy
  let y₀ : PIx θ ℳ ℳ₂ σ := ⟨y.1, ⟨(p₀, y.2), hp₀⟩⟩
  have hy₀ : pmap y₀ = y := rfl
  have h1 := (blk_apply_aux T hG'.mat (L := L)).2 (pullF T (pmap_inj hσ) n' v) y₀
  have h2 : (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) hσ) n' (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => G (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' v))) y =
      (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ) (y : PIx θ ℳ ℳ₂ σ) => G (pmap x) (pmap y)) (pullF T (pmap_inj hσ) n' v)) y₀ := by
    rw [extF_apply]; exact extL_apply _ y₀ (pmap_inj hσ)
  rw [h2]
  have h3 := h1.1.of_norm.hasSum
  rw [← h1.2] at h3
  refine ((pmap_inj (θ := θ) (𝒩 := 𝒩) (𝒩₁ := 𝒩₁) hσ).hasSum_iff fun x hx => ?_).1 (HasSum.congr_fun h3 fun x => ?_)
  · exact ite_eq_right fun ⟨⟨p, hp⟩, _⟩ => hx ⟨⟨x.1, ⟨(p, x.2), hp⟩⟩, rfl⟩
  · exact ite_eq_left ⟨⟨x.2.1.1, x.2.2⟩, ⟨p₀, hp₀⟩⟩

/-- **The sum over the groupings** is the operator of the finer functions, minus the pairs of names that have not all groupings in common. -/
theorem sum_groupings {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {G : NIx 𝒯₁ 𝒩₁ n' → NIx 𝒯₁ ℳ₂ n' → (Fin n' → Pt) → ℂ} (hG : IsBlk P K L A (fun x => nbase x) (fun y => nbase y) G) {n₀ : ℕ} (hn : n' ≤ n₀) (h𝒩 : ∀ w i d, (i, d) ∈ 𝒩₁ w → (i, θ d) ∈ 𝒩 w) (v : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n') n')) :
    IsBlk P K L A (fun x => nbase x) (fun y => nbase y) (fun x y l => ((1 - common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ) * G x y l) ∧
    blkOp T (fun x => nbase x) L G v - ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n'
        (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' v)) =
      blkOp T (fun x => nbase x) L (fun x y l => ((1 - common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ) * G x y l) v := by
  classical
  have hF := isBlk_scale hG (fun x y => ((1 - common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ)) fun x y => by
    obtain ⟨h1, h2⟩ := common_range (ℳ := ℳ) hn h𝒩 x y
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine ⟨hF, lp.ext (funext fun y => ?_)⟩
  have h1 := (blk_apply_aux T hG.mat (L := L)).2 v y
  have h1' := h1.1.of_norm.hasSum
  rw [← h1.2] at h1'
  have h2 := (blk_apply_aux T hF.mat (L := L)).2 v y
  have h2' := h2.1.of_norm.hasSum
  rw [← h2.2] at h2'
  have h3 := hasSum_sum (s := Finset.univ) fun (n : Fin (n₀ + 1)) _ => hasSum_sum (s := Finset.univ) fun (σ : {σ : Fin n' → Fin n // Function.Surjective σ}) _ => (ext_hasSum (T := T) (θ := θ) (𝒩 := 𝒩) (ℳ := ℳ) hG σ.2 v y).const_smul (((n : ℕ).factorial : ℂ)⁻¹)
  have h4 := h1'.sub h3
  have e1 : (blkOp T (fun x => nbase x) L G v - ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n'
        (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' v))) y =
      (blkOp T (fun x => nbase x) L G v) y - ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • (extF T (pmap_inj (θ := θ) (𝒩 := ℳ) (𝒩₁ := ℳ₂) σ.2) n'
        (blkOp T (fun x : PIx θ 𝒩 𝒩₁ σ.1 => nbase (pmap x)) L (fun (x : PIx θ 𝒩 𝒩₁ σ.1) (y : PIx θ ℳ ℳ₂ σ.1) => G (pmap x) (pmap y)) (pullF T (pmap_inj σ.2) n' v))) y := by
    rw [lp.coeFn_sub, Pi.sub_apply]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  rw [e1]
  refine h4.unique (HasSum.congr_fun h2' fun x => ?_)
  have hD := hG.mat.hat_integrable x y
  set Q : T.HH (Fin n') := T.quant (nbase x) L (G x y) (v x : T.HH (Fin n')) with hQ
  have e2 : T.quant (nbase x) L (fun l => ((1 - common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ) * G x y l) (v x : T.HH (Fin n')) = ((1 - common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ) • Q := quant_mul T _ hD _ _ _
  refine Eq.trans ?_ e2.symm
  have e3 : ∑ n : Fin (n₀ + 1), ∑ σ : {σ : Fin n' → Fin n // Function.Surjective σ}, (((n : ℕ).factorial : ℂ)⁻¹) • (if (∃ p : Names 𝒯 (𝒩 x.1) n, Over θ σ.1 p x.2) ∧ (∃ p' : Names 𝒯 (ℳ y.1) n, Over θ σ.1 p' y.2) then Q else 0) = ((common θ 𝒩 ℳ n₀ x y : ℝ) : ℂ) • Q := by
    unfold common
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  change Q - _ = _
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← e3]

end ops

end Steps
end IsingCompleteness
