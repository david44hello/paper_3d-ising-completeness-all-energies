-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialUnit

/-!
# One cell for every factor

For finitely many points there is a cutting of the plane in which every point has a cell that contains a small ball about it; points close to each other share a cell. With one cell for every factor the parts of a state have exactly one cluster in every factor, and
the operator of a diagonal symbol is the mean over the orders of the clusters.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The cutting -/

/-- There is a scale at which being close is transitive. -/
lemma exists_scale {ι : Type} [Fintype ι] (z : ι → Plane) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    ∃ ρ, ρ₀ ≤ ρ ∧ ρ ≤ 3 ^ (Fintype.card ι * Fintype.card ι) * ρ₀ ∧ ∀ i j, dist (z i) (z j) ≤ 3 * ρ → dist (z i) (z j) ≤ ρ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : Fin (Fintype.card ι * Fintype.card ι + 1), ∃ p : ι × ι, 3 ^ (k : ℕ) * ρ₀ < dist (z p.1) (z p.2) ∧ dist (z p.1) (z p.2) ≤ 3 ^ ((k : ℕ) + 1) * ρ₀ := fun k => by
    have a1 : (1 : ℝ) ≤ 3 ^ (k : ℕ) := one_le_pow₀ (by norm_num)
    have a2 : (3 : ℝ) ^ (k : ℕ) ≤ 3 ^ (Fintype.card ι * Fintype.card ι) := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 k.2)
    obtain ⟨i, j, h2, h3⟩ := hcon (3 ^ (k : ℕ) * ρ₀) (by nlinarith) (by gcongr)
    exact ⟨(i, j), h3, h2.trans_eq (by rw [pow_succ]; ring)⟩
  choose p hp1 hp2 using h1
  obtain ⟨k, k', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp)
  have key : ∀ k k' : Fin (Fintype.card ι * Fintype.card ι + 1), p k = p k' → ¬ k < k' := fun k k' h hlt => by
    have h2 : (3 : ℝ) ^ ((k : ℕ) + 1) ≤ 3 ^ (k' : ℕ) := pow_le_pow_right₀ (by norm_num) hlt
    have h3 := hp2 k
    have h4 := hp1 k'
    rw [h] at h3
    have := mul_le_mul_of_nonneg_right h2 hρ.le
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k k' heq h
  · exact key k' k heq.symm h

/-- The constant of the size of the cells. -/
noncomputable def cellK (ι : Type) [Fintype ι] : ℝ := 5 + 3 ^ (Fintype.card ι * Fintype.card ι) * 20

lemma cellK_pos (ι : Type) [Fintype ι] : 25 ≤ cellK ι := by
  have : (1 : ℝ) ≤ 3 ^ (Fintype.card ι * Fintype.card ι) := one_le_pow₀ (by norm_num)
  unfold cellK; linarith

/-- **One cell for every point.** -/
theorem exists_cells {ι : Type} [Fintype ι] (z : ι → Plane) {r : ℝ} (hr : 0 < r) : ∃ (𝒯 : Cutting) (c : ι → 𝒯.Z), 𝒯.Fits (cellK ι * r) (50 * r) ∧
    (∀ i x, dist x (z i) ≤ 5 * r → x ∈ 𝒯.D (c i)) ∧ ∀ i, dist (𝒯.z (c i)) (z i) ≤ cellK ι * r := by
  classical
  obtain ⟨ρ, h1, h2, h3⟩ := exists_scale z (show 0 < 20 * r by positivity)
  let R : Setoid ι :=
    { r := fun i j => dist (z i) (z j) ≤ ρ
      iseqv := ⟨fun i => by rw [dist_self]; linarith, fun {i j} h => by rw [dist_comm]; exact h, fun {i j k} h h' => h3 i k ((dist_triangle _ (z j) _).trans (by linarith))⟩ }
  let rep : ι → ι := fun i => (Quotient.mk R i).out
  have hrep : ∀ i, dist (z (rep i)) (z i) ≤ ρ := fun i => Quotient.exact (s := R) (Quotient.out_eq (Quotient.mk R i))
  have hrep' : ∀ i j, rep i ≠ rep j → 3 * ρ < dist (z i) (z j) := fun i j h => by
    by_contra h4
    exact h (congrArg Quotient.out (Quotient.sound (s := R) (h3 i j (not_lt.1 h4))))
  have hK : ρ ≤ 3 ^ (Fintype.card ι * Fintype.card ι) * 20 * r := by linarith
  have hKr : cellK ι * r = 5 * r + 3 ^ (Fintype.card ι * Fintype.card ι) * 20 * r := by unfold cellK; ring
  refine ⟨{ Z := ι, dec := inferInstance, D := fun c => {x | ∃ i, rep i = c ∧ dist x (z i) ≤ 5 * r}, z := z }, rep, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro c x ⟨i, rfl, hx⟩
    change dist x (z (rep i)) ≤ _
    have := hrep i
    rw [dist_comm] at this
    exact (dist_triangle _ (z i) _).trans (by rw [hKr]; linarith)
  · rintro c c' hne x ⟨i, rfl, hx⟩ y ⟨j, rfl, hy⟩
    have h4 := hrep' i j hne
    have h5 : dist (z i) (z j) ≤ dist (z i) x + dist x y + dist y (z j) := dist_triangle4 _ _ _ _
    rw [dist_comm (z i) x] at h5
    linarith
  · exact fun i x hx => ⟨i, rfl, hx⟩
  · intro i
    exact (hrep i).trans (by rw [hKr]; linarith)

lemma Fits_mono {𝒯 : Cutting} {s s' d d' : ℝ} (h : 𝒯.Fits s d) (hs : s ≤ s') (hd : d' ≤ d) : 𝒯.Fits s' d' :=
  ⟨fun c x hx => (h.small c hx).trans hs, fun c c' hne x hx y hy => hd.trans (h.apart c c' hne x hx y hy)⟩

/-! ### The names -/

open Classical in
/-- The list with one cell for every factor. -/
noncomputable def oneCell {𝒯 : Cutting} {ι : Type} [Fintype ι] (c : ι → 𝒯.Z) : Finset (ι × 𝒯.Z) := Finset.univ.image fun i => (i, c i)

section names
variable {𝒯 : Cutting} {ι : Type} [Fintype ι] {c : ι → 𝒯.Z}

lemma mem_oneCell {x : ι × 𝒯.Z} : x ∈ oneCell c ↔ x.2 = c x.1 := by
  classical
  unfold oneCell
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩; rfl
  · intro h; exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

lemma card_oneCell_le : (oneCell c).card ≤ Fintype.card ι := by
  classical
  exact Finset.card_image_le

/-- With one cell for every factor a name is an injective map to the factors. -/
noncomputable def namesEquiv (n : ℕ) : Names 𝒯 (ι := ι) (oneCell c) n ≃ (Fin n ↪ ι) where
  toFun q := ⟨q.fac, fun i j h => q.2.1 (Prod.ext h (by rw [mem_oneCell.1 (q.2.2 i), mem_oneCell.1 (q.2.2 j)]; exact congrArg c h))⟩
  invFun f := ⟨fun i => (f i, c (f i)), fun i j h => f.injective (congrArg Prod.fst h), fun i => mem_oneCell.2 rfl⟩
  left_inv q := Subtype.ext (funext fun i => Prod.ext rfl (mem_oneCell.1 (q.2.2 i)).symm)
  right_inv f := rfl

lemma fac_injective {n : ℕ} (q : Names 𝒯 (ι := ι) (oneCell c) n) : Function.Injective q.fac := (namesEquiv n q).injective

lemma card_names : Fintype.card (Names 𝒯 (ι := ι) (oneCell c) (Fintype.card ι)) = (Fintype.card ι).factorial := by
  classical
  rw [Fintype.card_congr (namesEquiv (c := c) (Fintype.card ι)), Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

end names

/-! ### The operator of a diagonal symbol -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} {ι : Type} [Fintype ι]

open Classical in
/-- The operator of a diagonal symbol as a sum over the parts. -/
lemma entry_diag (𝒟 : OpData P) {𝒯 : Cutting} (L : ℝ) {𝒩 : Finset (ι × 𝒯.Z)} {Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ}
    (h : ∀ n o t l, ¬(o = t ∧ Function.Surjective o) → Ψ n o t l = 0) (u : T.HH ι) :
    entry Em 𝒟 𝒯 L 𝒩 𝒩 Ψ u = ∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n,
      if Function.Surjective q.fac then Em.readH q.fac q.cell (T.quant q.base L (𝒟.blk L q.base (Ψ n q.fac q.fac)) (Em.part q.fac q.cell u)) else 0 := by
  have hz : ∀ n o t (z : Fin n → Plane), ¬(o = t ∧ Function.Surjective o) → 𝒟.blk L z (Ψ n o t) = fun _ => 0 := fun n o t z h1 => funext fun l => by
    unfold OpData.blk; rw [h n o t _ h1, mul_zero]
  unfold entry
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [_root_.smul_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [_root_.sum_apply, Finset.sum_eq_single q.fac]
  · rw [if_pos (show ∀ i : Fin (n : ℕ), (q.fac i, (q.1 i).2) ∈ 𝒩 from fun i => q.2.2 i)]
    by_cases hs : Function.Surjective q.fac
    · rw [if_pos hs]; rfl
    · rw [if_neg hs, hz n q.fac q.fac q.base fun h => hs h.2, quant_zero]; simp
  · intro t _ ht
    rw [hz n q.fac t q.base fun h => ht h.1.symm, quant_zero]
    split_ifs <;> simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **One cluster in every factor.** If all terms with a surjective name are close to one vector, so is the operator. -/
lemma entry_near (𝒟 : OpData P) {𝒯 : Cutting} (L : ℝ) {c : ι → 𝒯.Z} {Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ} (hι : Fintype.card ι ≤ P.n₀)
    (h : ∀ n o t l, ¬(o = t ∧ Function.Surjective o) → Ψ n o t l = 0) (u w : T.HH ι) {e : ℝ}
    (hw : ∀ q : Names 𝒯 (ι := ι) (oneCell c) (Fintype.card ι), Function.Bijective q.fac →
      ‖Em.readH q.fac q.cell (T.quant q.base L (𝒟.blk L q.base (Ψ _ q.fac q.fac)) (Em.part q.fac q.cell u)) - w‖ ≤ e) :
    ‖entry Em 𝒟 𝒯 L (oneCell c) (oneCell c) Ψ u - w‖ ≤ e := by
  classical
  rw [entry_diag Em 𝒟 L h u]
  set N := Fintype.card ι with hN
  have hsur : ∀ n (q : Names 𝒯 (ι := ι) (oneCell c) n), Function.Surjective q.fac → n = N := fun n q hs => by
    have := Fintype.card_congr (Equiv.ofBijective q.fac ⟨fac_injective q, hs⟩)
    rwa [Fintype.card_fin] at this
  rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_of_le hι⟩ : Fin (P.n₀ + 1))]
  · have hsN : ∀ q : Names 𝒯 (ι := ι) (oneCell c) N, Function.Surjective q.fac := fun q =>
      ((Fintype.bijective_iff_injective_and_card q.fac).2 ⟨fac_injective q, by rw [Fintype.card_fin]⟩).2
    have hfac : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have e1 : w = ((N.factorial : ℂ)⁻¹) • ∑ _q : Names 𝒯 (ι := ι) (oneCell c) N, w := by
      rw [Finset.sum_const, Finset.card_univ, card_names, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfac, one_smul]
    have e2 : ∀ x : T.HH ι, ‖x - w‖ = ‖x - ((N.factorial : ℂ)⁻¹) • ∑ _q : Names 𝒯 (ι := ι) (oneCell c) N, w‖ := fun x => by rw [← e1]
    rw [e2, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [inv_mul_le_iff₀ hpos]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun q _ => ?_).trans_eq ?_)
    · rw [if_pos (hsN q)]
      exact hw q ⟨fac_injective q, hsN q⟩
    · rw [Finset.card_univ, card_names, nsmul_eq_mul]
  · intro n _ hn
    rw [Finset.sum_eq_zero fun q _ => ?_, smul_zero]
    rw [if_neg fun hs => hn (Fin.ext (hsur n q hs))]
  · exact fun h => absurd (Finset.mem_univ _) h

end

end IsingCompleteness.Spc
