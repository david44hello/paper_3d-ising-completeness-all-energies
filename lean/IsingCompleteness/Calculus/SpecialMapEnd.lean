-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialMap

/-!
# Product maps as operators of the grids

The proof of `opGrid_relabel`: for every grid the operator is the product map after the operator of the symbol one, and the sum of these over the grids is the identity.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The product map of the neighborhood of the region is bounded. -/
lemma region_norm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (𝒟 : OpData P) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (B : Set (ι × Plane)),
    (∃ z : ι → Plane, B ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) → Fintype.card ι ≤ P.n₀ → SeparatedBy β ((P.ε₂ + 3 * 𝒟.reach) * L) B → ‖S.Kread ω β (nbhd (𝒟.reach * L) B)‖ ≤ 2 := by
  obtain ⟨C, c, d, hC, hc, hd, h⟩ := K_prod (ω := ω) hIn.lattice hω
  obtain ⟨L₀, h5⟩ := part_scale 𝒟 (C := C) (d₀ := d) hc
  refine ⟨L₀, fun L hL ι κ _ _ β B hB hι hsep => ?_⟩
  obtain ⟨hL0, -, b2, -, hsR, -, -, b6⟩ := h5 L hL
  obtain ⟨p, hp1, hp2⟩ := covered_region hι hL0 (reach_pos 𝒟).le hB
  exact (h ι κ β p (L ^ (1 / 3 : ℝ)) _ b2 ⟨hp1, sep_nbhd hsep hsR, le_trans (by gcongr) b6⟩).2.2.2.1

/-- The operator of the grids as a sum over the grids. -/
lemma opGrid_sum (𝒟 : OpData P) (L : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) (v : T.Fam I) : opGrid Em 𝒟 L B Ψ v = ∑ j ∈ Finset.range P.grids,
    opCut Em 𝒟 (𝒟.grid L j) L (nearL 𝒟 L j B) (newL 𝒟 L j B Ψ) Ψ (famMap T (fun w => 𝒟.good Em L j (I.ι w)) (famMap T (fun w => 𝒟.first Em (B w)) v)) := by
  unfold opGrid opSum
  rw [ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

lemma fam_sum_apply {I : Idx} (s : Finset ℕ) (f : ℕ → T.Fam I) (w : I.W) : (∑ j ∈ s, f j) w = ∑ j ∈ s, f j w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- The new cells of a symbol that renames the factors are the images of the old cells. -/
lemma fine_relabel (𝒟 : OpData P) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (β : ι → κ) (B : Set (ι × Plane)) (Ψ : Sym (Idx.single ι) (Idx.single κ)), IsCell (I := Idx.single ι) L (fun _ => B) →
    (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → ¬(t = β ∘ o ∧ Function.Surjective o) → Ψ () () n o t l = 0) → Fine 𝒟 L (I := Idx.single ι) (J := Idx.single κ) (fun _ => B) Ψ := by
  classical
  obtain ⟨L₀, h⟩ := grid_ok 𝒟
  refine ⟨max L₀ 0, fun L hL ι κ _ _ _ _ β B Ψ hB hΨ j hj => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hF, hs⟩ := h L ((le_max_left _ _).trans hL) (Idx.single ι) (fun _ => B) (isCell_three hL0 hB) j hj
  let N₁ : Finset (ι × (𝒟.grid L j).Z) := nearL 𝒟 L j (I := Idx.single ι) (fun _ => B) ()
  let N₂ : Finset (κ × (𝒟.grid L j).Z) := N₁.image fun x => (β x.1, x.2)
  have hN₁ : NearB (𝒟.grid L j) (𝒟.ε₁ * L) B N₁ := near_nearB 𝒟 L j B
  refine short_reachL (𝒩' := fun _ => N₂) ?_ ?_
  · intro w z n o c t l hoc hne i
    have hoc' : ∀ i, ((o : Fin n → ι) i, c i) ∈ N₁ := hoc
    by_cases h1 : (t : Fin n → κ) = β ∘ (o : Fin n → ι) ∧ Function.Surjective (o : Fin n → ι)
    · refine Finset.mem_image.2 ⟨((o : Fin n → ι) i, c i), hoc' i, ?_⟩
      rw [h1.1]; rfl
    · refine absurd ?_ hne
      have h2 := blk_relabel (κ := κ) 𝒟 hL0 hF hN₁ hoc' (F := Ψ () () n o t) (a := 0) (fun l h1' h2 => hΨ n o t l h1' h2 h1) l
      rw [mul_zero] at h2; exact h2
  · intro z
    exact le_trans (by exact_mod_cast Finset.card_image_le) (hs ())

/-- **Product maps**, the first of the three properties. -/
theorem opGrid_relabel_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ →
  ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (β : ι → κ) (Ψ : Sym (Idx.single ι) (Idx.single κ)) (A : ℝ) (B : Set (ι × Plane))
    (v : T.Fam (Idx.single ι)) (Y' q : ℝ), IsSym P K L A Ψ → IsCell (I := Idx.single ι) L (fun _ => B) → Y' ≤ P.Y → IsState Em c L Y' q (I := Idx.single ι) (fun _ => B) v → SeparatedBy β ((P.ε₂ + 3 * 𝒟.reach) * L) B →
    Fintype.card ι * P.m ≤ 2 * P.Y → Function.Surjective β → (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → t = β ∘ o ∧ Function.Surjective o → Ψ () () n o t l = 1) →
    (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → ¬(t = β ∘ o ∧ Function.Surjective o) → Ψ () () n o t l = 0) →
      ‖Em.emb κ (opGrid Em 𝒟 L (fun _ => B) Ψ v ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (v ()))‖ ≤ C * (A + 1) * q * L ^ (-(N : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := opGrid_unit Em hIn hω hm
  refine ⟨C₁, hC₁, fun 𝒟 h𝒟 K c hc N => ?_⟩
  obtain ⟨C₂, L₂, hC₂, h2⟩ := h1 𝒟 h𝒟 c hc N
  obtain ⟨L₃, h3⟩ := opCut_read Em hIn hω hm 𝒟 K N
  obtain ⟨L₄, h4⟩ := grid_ok 𝒟
  obtain ⟨L₅, h5⟩ := fine_relabel (P := P) 𝒟
  obtain ⟨L₆, h6⟩ := region_norm (ω := ω) hIn hω 𝒟
  obtain ⟨L₇, h7⟩ := fine_diag (P := P) 𝒟
  obtain ⟨M₁, hM₁, f1⟩ := first_norm Em 𝒟
  obtain ⟨M₂, hM₂, f2⟩ := good_norm Em 𝒟
  refine ⟨P.grids * (M₂ * M₁) + 2 * C₂, max L₂ (max L₃ (max L₄ (max L₅ (max L₆ (max L₇ 1))))), fun L hL ι κ _ _ _ _ β Ψ A B v Y' q hΨ hB hY' hv hsep hcard hβ hrel hrel' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL2, hL3, hL4, hL5, hL6, hL7, hL0⟩ := hL
  have hL00 : 0 ≤ L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hι : Fintype.card ι ≤ P.n₀ := by
    have a1 : (Fintype.card ι : ℝ) ≤ 2 * P.Y / P.m := (le_div_iff₀ P.m_pos).2 hcard
    exact_mod_cast a1.trans (Nat.le_ceil _)
  have hB' : ∃ z : ι → Plane, B ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))} := hB ()
  have hfΨ := h5 L hL5 ι κ β B Ψ hB hrel'
  have hf1 := h7 L hL7 (Idx.single ι) (fun _ => B) (fun _ _ _ _ => 1) hB
  set nn := L ^ (-(N : ℝ)) with hnn
  have hnn0 : 0 ≤ nn := Real.rpow_nonneg hL00 _
  set v₁ := famMap T (I := Idx.single ι) (fun _ => 𝒟.first Em B) v with hv₁
  have hv₁n : ‖v₁‖ ≤ M₁ * q := ((famMap T _).le_of_opNorm_le (famMap_spec (T := T) (I := Idx.single ι) (fun w => 𝒟.first Em B) (by linarith : 0 ≤ M₁) fun w => f1 ι B).2 v).trans (mul_le_mul_of_nonneg_left hv.norm (by linarith))
  let g : ℕ → T.Fam (Idx.single ι) := fun j => famMap T (fun w => 𝒟.good Em L j ((Idx.single ι).ι w)) v₁
  have hg : ∀ j, ‖g j‖ ≤ M₂ * (M₁ * q) := fun j => ((famMap T _).le_of_opNorm_le (famMap_spec (T := T) (I := Idx.single ι) (fun w => 𝒟.good Em L j ((Idx.single ι).ι w)) (by linarith : 0 ≤ M₂) fun w => f2 L j ι).2 v₁).trans
    (mul_le_mul_of_nonneg_left hv₁n (by linarith))
  let N₁ : ∀ j, Lists (𝒟.grid L j) (Idx.single ι) := fun j => nearL 𝒟 L j fun _ => B
  let N₂ : ∀ j, Lists (𝒟.grid L j) (Idx.single κ) := fun j => newL 𝒟 L j (fun _ => B) Ψ
  have e1 : opGrid Em 𝒟 L (fun _ => B) Ψ v = ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) := opGrid_sum Em 𝒟 L _ Ψ v
  have e2 : opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v = ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) := by
    refine (opGrid_sum Em 𝒟 L _ (oneSym (Idx.single ι)) v).trans (Finset.sum_congr rfl fun j hj => ?_)
    exact congrArg (fun A => A (g j)) (opCut_lists Em 𝒟 (𝒟.grid L j) L (N₁ j) (oneSym (Idx.single ι)) (reach_reachL 𝒟 _ L _ _ (hf1 j (Finset.mem_range.1 hj)).1) (reach_diag 𝒟 (𝒟.grid L j) L (N₁ j) _))
  have key : ∀ j ∈ Finset.range P.grids, ‖Em.emb κ (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) ()))‖ ≤ nn * (M₂ * (M₁ * q)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨g1, g2⟩ := h4 L hL4 (Idx.single ι) (fun _ => B) (isCell_three hL00 hB) j hj'
    exact (h3 L hL3 (𝒟.grid L j) ι κ β B (N₁ j) (N₂ j) Ψ A g1 g2 (hfΨ j hj').2 hΨ (reach_reachL 𝒟 _ L _ Ψ (hfΨ j hj').1) hB hι hβ hsep (near_nearB 𝒟 L j B) hrel hrel' (g j)).trans (mul_le_mul_of_nonneg_left (hg j) hnn0)
  have hunit := h2 L hL2 (Idx.single ι) (fun _ => B) v Y' q hB hY' hv
  have e3 : Em.emb κ (opGrid Em 𝒟 L (fun _ => B) Ψ v ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (v ())) =
      ∑ j ∈ Finset.range P.grids, (Em.emb κ (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) ()))) +
        S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι ((opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v - v) ())) := by
    have a1 : (opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v - v) () = (∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) ()) - v () := by
      let x₀ : T.HH ι := v ()
      refine congrArg (fun x : T.HH ι => x - x₀) ?_
      exact (congrArg (fun x : T.Fam (Idx.single ι) => (x () : T.HH ι)) e2).trans
        (fam_sum_apply (I := Idx.single ι) _ (fun j => opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j)) ())
    have a2 : opGrid Em 𝒟 L (fun _ => B) Ψ v () = ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) () := by
      exact (congrArg (fun x : T.Fam (Idx.single κ) => (x () : T.HH κ)) e1).trans (fam_sum_apply (I := Idx.single κ) _ (fun j => opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j)) ())
    have a3 : Em.emb κ (opGrid Em 𝒟 L (fun _ => B) Ψ v ()) = ∑ j ∈ Finset.range P.grids, Em.emb κ (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) ()) := (congrArg (Em.emb κ) a2).trans (map_sum (Em.emb κ) _ _)
    have a4 : S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι ((opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v - v) ())) =
        (∑ j ∈ Finset.range P.grids, S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) ()))) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (v ())) := by
      refine (congrArg (fun x : T.HH ι => S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι x)) a1).trans ?_
      have a5 := map_sum ((S.Kread ω β (nbhd (𝒟.reach * L) B)).comp (Em.emb ι).toContinuousLinearMap) (fun j => (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) () : T.HH ι)) (Finset.range P.grids)
      have a6 := map_sub ((S.Kread ω β (nbhd (𝒟.reach * L) B)).comp (Em.emb ι).toContinuousLinearMap) (∑ j ∈ Finset.range P.grids, (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) () : T.HH ι)) (v ())
      exact a6.trans (congrArg (fun x => x - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (v ()))) a5)
    rw [a3, a4, Finset.sum_sub_distrib]
    abel
  rw [e3]
  have b1 : ‖∑ j ∈ Finset.range P.grids, (Em.emb κ (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₂ j) Ψ (g j) ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (opCut Em 𝒟 (𝒟.grid L j) L (N₁ j) (N₁ j) (oneSym (Idx.single ι)) (g j) ())))‖ ≤
      P.grids * (nn * (M₂ * (M₁ * q))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  have b2 : ‖S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι ((opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v - v) ()))‖ ≤ 2 * (C₂ * q * nn) := by
    refine ((S.Kread ω β (nbhd (𝒟.reach * L) B)).le_of_opNorm_le (h6 L hL6 ι κ β B hB' hι hsep) _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine ((Em.emb ι).norm_map _).trans_le ?_
    exact (lp.norm_apply_le_norm (by norm_num) (opGrid Em 𝒟 L (fun _ => B) (oneSym (Idx.single ι)) v - v) ()).trans hunit
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have hA := hΨ.amp
  have hM₁0 : 0 ≤ M₁ := by linarith
  have hM₂0 : 0 ≤ M₂ := by linarith
  have hX : 0 ≤ (P.grids * (M₂ * M₁) + 2 * C₂) * (q * nn) := by positivity
  calc P.grids * (nn * (M₂ * (M₁ * q))) + 2 * (C₂ * q * nn) = (P.grids * (M₂ * M₁) + 2 * C₂) * (q * nn) * 1 := by ring
    _ ≤ (P.grids * (M₂ * M₁) + 2 * C₂) * (q * nn) * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hX
    _ = _ := by ring

end

end IsingCompleteness.Spc
