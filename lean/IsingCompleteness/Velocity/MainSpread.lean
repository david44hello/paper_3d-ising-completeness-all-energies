-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Split

/-!
# The function `η_{ε t}` as a symbol at the scale `t`

1. It is zero if all points are closer to each other than `c ε t`.
2. It is a symbol at the scale `t`, if the parameters of the calculus fit to the cut and `ε₀ ≤ c min(1, ε)`.
3. It has values between zero and one.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Partitions -/

section parts
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A partition is determined by the relation of being in the same cluster. -/
lemma part_ext {a b : Graf.Part ι} (h : ∀ i j, Graf.Same a i j ↔ Graf.Same b i j) : a = b := by
  have key : ∀ a b : Graf.Part ι, (∀ i j, Graf.Same a i j ↔ Graf.Same b i j) → a.parts ⊆ b.parts := fun a b h C hC => by
    obtain ⟨i, hi⟩ := a.nonempty_of_mem_parts hC
    obtain ⟨D, hD, hiD, -⟩ := (h i i).1 ⟨C, hC, hi, hi⟩
    have h1 : C = D := by
      ext j
      constructor
      · intro hj
        obtain ⟨D', hD', hi', hj'⟩ := (h i j).1 ⟨C, hC, hi, hj⟩
        rwa [b.eq_of_mem_parts hD hD' hiD hi']
      · intro hj
        obtain ⟨C', hC', hi', hj'⟩ := (h i j).2 ⟨D, hD, hiD, hj⟩
        rwa [a.eq_of_mem_parts hC hC' hi hi']
    rwa [h1]
  exact Finpartition.ext (Finset.Subset.antisymm (key a b h) (key b a fun i j => (h i j).symm))

lemma same_one (i j : ι) : Graf.Same (kerPart fun _ : ι => ()) i j := by
  classical
  unfold kerPart
  refine ⟨(Finpartition.ofSetoid (Setoid.ker fun _ : ι => ())).part i, (Finpartition.part_mem _).2 (Finset.mem_univ i), Finpartition.mem_part _ (Finset.mem_univ i), ?_⟩
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

end parts

section spread
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- The points of a configuration with room have energies as in `CutFits.far`. -/
lemma room_energy {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) : (∀ i, P.m / 2 ≤ (l i).1) ∧ ∑ i, (l i).1 ≤ 2 * P.Y := by
  have hm := P.m_pos
  have hY := hm.trans_le P.Y_large
  exact ⟨fun i => by have := (h.1 i).1; linarith, by have := h.2; linarith⟩

lemma room_energy_pos {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) (i : Fin n) : 0 < (l i).1 := (half_pos P.m_pos).trans_le ((room_energy h).1 i)

/-- **One cluster.** If all points are close to each other, only the partition with one cluster has a weight. -/
lemma spread_eq_zero (h : CutFits Z P c C) {r : ℝ} (hr : 0 < r) {n : ℕ} {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) (hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ < c * r) : Z.spread r l = 0 := by
  have h1 : ∀ a : Graf.Part (Fin n), a ≠ (kerPart fun _ => ()) → Z.wt r l a = 0 := fun a ha => by
    by_contra hne
    refine ha (part_ext fun i j => ⟨fun _ => same_one i j, fun _ => ?_⟩)
    by_contra hs
    exact absurd ((h.far (Fin n) r l a hr (room_energy hl).1 (room_energy hl).2 hne i j).2 hs) (not_le.2 (hd i j))
  have h2 : ∑ a, Z.wt r l a = 1 := Graf.weight_sum Z.θ r Z.σ hr Z.σ_pos _ _
  rw [Finset.sum_eq_single (kerPart fun _ => ()) (fun a _ ha => h1 a ha) (fun ha => absurd (Finset.mem_univ _) ha)] at h2
  rw [Cut.spread, Cut.one, h2, sub_self]

lemma spread_mem {r : ℝ} (hr : 0 < r) {n : ℕ} (l : Fin n → Pt) : 0 ≤ Z.spread r l ∧ Z.spread r l ≤ 1 := by
  have h2 : ∑ a, Z.wt r l a = 1 := Graf.weight_sum Z.θ r Z.σ hr Z.σ_pos _ _
  have h0 : ∀ a, 0 ≤ Z.wt r l a := fun a => Graf.weight_nonneg _ _ _ _ _ _
  have h3 : Z.wt r l (kerPart fun _ => ()) ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (fun a _ => h0 a) (Finset.mem_univ _)
  exact ⟨sub_nonneg.2 h3, sub_le_self _ (h0 _)⟩

/-! ### Change of the unit of length -/

/-- The positions are divided by `s`, the energies and momenta stay. -/
noncomputable def dil (s : ℝ) (hs : s ≠ 0) (n : ℕ) : (Fin n → Pt) ≃L[ℝ] (Fin n → Pt) :=
  ContinuousLinearEquiv.piCongrRight fun _ => (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ Graf.V2).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs))))

lemma dil_apply (s : ℝ) (hs : s ≠ 0) (n : ℕ) (u : Fin n → Pt) (c : Fin n) : dil s hs n u c = ((u c).1, (u c).2.1, s⁻¹ • (u c).2.2) := rfl

lemma norm_dil_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) : ‖(dil s hs.ne' n : (Fin n → Pt) →L[ℝ] (Fin n → Pt))‖ ≤ s⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  have h2 : ‖u c‖ ≤ ‖u‖ := norm_le_pi_norm u c
  have h3 : (dil s hs.ne' n : (Fin n → Pt) →L[ℝ] (Fin n → Pt)) u c = ((u c).1, (u c).2.1, s⁻¹ • (u c).2.2) := rfl
  rw [h3]
  have a1 : ‖(u c).1‖ ≤ ‖u‖ := (norm_fst_le _).trans h2
  have a2 : ‖(u c).2.1‖ ≤ ‖u‖ := ((norm_fst_le _).trans (norm_snd_le _)).trans h2
  have a3 : ‖(u c).2.2‖ ≤ ‖u‖ := ((norm_snd_le _).trans (norm_snd_le _)).trans h2
  have h4 : ‖u‖ ≤ s⁻¹ * ‖u‖ := le_mul_of_one_le_left (norm_nonneg _) h1
  refine max_le (a1.trans h4) (max_le (a2.trans h4) ?_)
  change ‖s⁻¹ • (u c).2.2‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left a3 (by positivity)

/-- The derivatives in units of `L` and of `s L`. -/
lemma symDeriv_scale {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (L : ℝ) (N : ℕ) {n : ℕ} (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) :
    symDeriv L N F l ≤ s⁻¹ ^ N * symDeriv (s * L) N F l := by
  have h1 : (fun u => F (movePts L l u)) = (fun u => F (movePts (s * L) l u)) ∘ dil s hs.ne' n := by
    funext u
    simp only [Function.comp]
    congr 1
    funext c
    simp only [movePts, dil_apply, smul_smul]
    have : s * L * s⁻¹ = L := by field_simp
    rw [this]
  have h2 := (dil s hs.ne' n).iteratedFDerivWithin_comp_right (fun u => F (movePts (s * L) l u)) (s := Set.univ) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) N
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero] at h2
  unfold symDeriv
  rw [h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [mul_comm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_dil_le hs hs1 n) N) (norm_nonneg _)

/-- A function of the configuration at the scale `s L` is one at the scale `L`. -/
lemma isFun_scale {K : ℕ → ℝ} {s' s L A : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hL : 0 < L) {f : ∀ n, (Fin n → Pt) → ℂ} (h : IsFun P K s' (s * L) A f) :
    IsFun P (fun N => s⁻¹ ^ N * |K N|) (s' * s) L A f where
  amp := h.amp
  perm := h.perm
  smooth := h.smooth
  bound N n l hl := by
    refine (symDeriv_scale hs hs1 L N (f n) l).trans ?_
    have h1 := h.bound N n l hl
    have h2 : (s * L) ^ (P.δ * N) ≤ L ^ (P.δ * N) := Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left hL.le hs1) (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
    have hA := h.amp
    calc s⁻¹ ^ N * symDeriv (s * L) N (f n) l ≤ s⁻¹ ^ N * (|K N| * A * L ^ (P.δ * N)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) h2 (by positivity) (by positivity)
      _ = _ := by ring
  merge n n' π l l' hπ hm hl hd := h.merge n n' π l l' hπ hm hl fun i j hij => by rw [← mul_assoc]; exact hd i j hij

/-- **`η_{ε t}` is a symbol at the scale `t`.** -/
theorem spread_isSym (h : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε₀ : P.ε₀ ≤ c * min 1 ε) : ∃ (K : ℕ → ℝ) (t₁ : ℝ), 0 < t₁ ∧ ∀ t ≥ t₁,
    ∀ I : Idx, IsSym P K t 1 (Sym.diag (I := I) fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) := by
  obtain ⟨K, hK⟩ := weights_isFun h
  have hs : 0 < min 1 ε := lt_min one_pos hε
  refine ⟨fun N => (min 1 ε)⁻¹ ^ N * |K N|, (min 1 ε)⁻¹, by positivity, fun t ht I => ?_⟩
  have ht0 : 0 < t := (inv_pos.2 hs).trans_le ht
  have h1 : 1 ≤ min 1 ε * t := by rwa [ge_iff_le, inv_le_iff_one_le_mul₀' hs] at ht
  have h2 := (hK (min 1 ε * t) (ε * t) h1 (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le)).1
  exact (isFun_scale hs (min_le_left _ _) ht0 h2).isSym hε₀ ht0 I

/-! ### The matrix of a function -/

lemma diag_one_apply (f : ∀ n, (Fin n → Pt) → ℂ) (w z : Idx.one.W) (n : ℕ) (o : Fin n → Idx.one.ι w) (t : Fin n → Idx.one.ι z) (l : Fin n → Pt) :
    Sym.diag (I := Idx.one) (fun _ n _ l => f n l) w z n o t l = if Function.Surjective (fun i => (o i : Unit)) then f n l else 0 := by
  have hw : w = z := Subsingleton.elim (α := Unit) w z
  subst hw
  have ho : o = t := funext fun i => Subsingleton.elim (α := Unit) _ _
  subst ho
  unfold Sym.diag
  simp only [dite_true, true_and]

lemma supLE_diag_one (f : ∀ n, (Fin n → Pt) → ℂ) (hf : ∀ n l, Room P.m P.Y (1 / 6) l → ‖f n l‖ ≤ 1) : Sym.SupLE P (Sym.diag (I := Idx.one) fun _ n _ l => f n l) 1 := by
  refine ⟨zero_le_one, fun n l hl X X' a => ?_⟩
  have hu : ∀ (w : Idx.one.W) (o o' : Fin n → Idx.one.ι w), o = o' := fun w o o' => funext fun i => Subsingleton.elim (α := Unit) _ _
  have hW : ∀ w w' : Idx.one.W, w = w' := fun w w' => Subsingleton.elim (α := Unit) w w'
  have hun : ∀ w : Idx.one.W, Nonempty (Unique (Fin n → Idx.one.ι w)) := fun w => ⟨inferInstanceAs (Unique (Fin n → Unit))⟩
  have hs : ∀ (w : Idx.one.W) (g : (Fin n → Idx.one.ι w) → ℝ), ∑ o, g o = g (fun _ => ()) := fun w g => by
    obtain ⟨u⟩ := hun w
    exact (Fintype.sum_unique g).trans (congrArg g (hu w _ _))
  have hsC : ∀ (w : Idx.one.W) (g : (Fin n → Idx.one.ι w) → ℂ), ∑ o, g o = g (fun _ => ()) := fun w g => by
    obtain ⟨u⟩ := hun w
    exact (Fintype.sum_unique g).trans (congrArg g (hu w _ _))
  simp only [hs, hsC, diag_one_apply]
  rw [one_pow, one_mul]
  rcases X.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  have hX : X = {w₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hw₀, fun w _ => hW _ _⟩
  subst hX
  simp only [Finset.sum_singleton]
  have hv : ‖(if Function.Surjective (fun _ : Fin n => (() : Unit)) then f n l else 0) * a w₀ fun _ => ()‖ ^ 2 ≤ ‖a w₀ fun _ => ()‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    split_ifs
    · exact hf n l hl
    · simp
  rcases X'.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hX' : X' = {z₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hz₀, fun w _ => hW _ _⟩
  subst hX'
  simp only [Finset.sum_singleton]
  exact hv

end spread

end IsingCompleteness.VelMain
