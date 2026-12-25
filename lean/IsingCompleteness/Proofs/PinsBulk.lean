-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.PinsScreen

/-!
# Mixing with pinned spins in the bulk
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators
open MeasureTheory Filter

/-! ### Gluing a free piece into a larger finite model

The lemmas of the proof live in the namespace `PinsAux`, so that they do not meet lemmas of other files. -/

namespace PinsAux

section Patch

set_option linter.unusedSectionVars false

theorem splice_of_mem {V : Type*} {A : Finset V} {σ τ : Row V} {x : V} (h : x ∈ A) :
    splice A σ τ x = σ x := by
  simp [splice, h]

theorem splice_of_notMem {V : Type*} {A : Finset V} {σ τ : Row V} {x : V} (h : x ∉ A) :
    splice A σ τ x = τ x := by
  simp [splice, h]

theorem isingMarg_eq_margW {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (h : V → ℝ)
    (A : Finset V) (σ : Row V) : isingMarg J h A σ = margW (isingWeight J h) A σ := by
  unfold isingMarg margW
  congr!

theorem margW_pos {V : Type*} [Fintype V] [DecidableEq V] (p : Row V → ℝ) (hp : ∀ σ, 0 < p σ)
    (A : Finset V) (σ : Row V) : 0 < margW p A σ := by
  unfold margW
  refine Finset.sum_pos' (fun τ _ => ?_) ⟨σ, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hp τ).le
    · exact le_rfl
  · rw [ite_eq_left (show AgreeOn A σ σ from fun _ _ => rfl)]
    exact hp σ

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The row with the spins `ρ` on the piece `Q` and `ρ'` elsewhere. -/
noncomputable def glue (e : Q ↪ V) (ρ : Row Q) (ρ' : Row {v // v ∉ Set.range e}) : Row V := by
  classical exact fun v => if h : v ∈ Set.range e then ρ h.choose else ρ' ⟨v, h⟩

theorem glue_apply (e : Q ↪ V) (ρ : Row Q) (ρ' : Row {v // v ∉ Set.range e}) (x : Q) :
    glue e ρ ρ' (e x) = ρ x := by
  have h : e x ∈ Set.range e := ⟨x, rfl⟩
  unfold glue
  rw [dite_eq_left h]
  exact congrArg ρ (e.injective h.choose_spec)

theorem glue_comp (e : Q ↪ V) (ρ : Row Q) (ρ' : Row {v // v ∉ Set.range e}) :
    glue e ρ ρ' ∘ e = ρ := funext fun x => glue_apply e ρ ρ' x

theorem glue_of_notMem (e : Q ↪ V) (ρ : Row Q) (ρ' : Row {v // v ∉ Set.range e}) {v : V}
    (h : v ∉ Set.range e) : glue e ρ ρ' v = ρ' ⟨v, h⟩ := by
  unfold glue
  rw [dite_eq_right h]

/-- Rows are pairs of rows on the piece and on its complement. -/
noncomputable def glueEquiv (e : Q ↪ V) : (Row Q × Row {v // v ∉ Set.range e}) ≃ Row V where
  toFun ρ := glue e ρ.1 ρ.2
  invFun τ := (τ ∘ e, fun v => τ v.1)
  left_inv ρ := by
    refine Prod.ext (glue_comp e _ _) (funext fun v => ?_)
    exact glue_of_notMem e _ _ v.2
  right_inv τ := by
    funext v
    by_cases h : v ∈ Set.range e
    · obtain ⟨x, rfl⟩ := h
      exact glue_apply e _ _ x
    · exact glue_of_notMem e _ _ h

/-- The part of the weight `p` outside of the piece, summed over the spins outside. -/
noncomputable def outSum (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (ρ : Row Q) : ℝ := by
  classical exact ∑ ρ', p (glue e ρ ρ') / q ρ

theorem outSum_pos (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (hp : ∀ σ, 0 < p σ)
    (hq : ∀ ρ, 0 < q ρ) (ρ : Row Q) : 0 < outSum e p q ρ := by
  unfold outSum
  exact Finset.sum_pos (fun ρ' _ => div_pos (hp _) (hq _)) ⟨fun _ => true, Finset.mem_univ _⟩

theorem ratio_glue_eq (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (B : Finset Q)
    (hdep : DependsOnSites ((Bᶜ).map e)ᶜ fun σ => p σ / q (σ ∘ e)) {ρ₁ ρ₂ : Row Q}
    (h : AgreeOn B ρ₁ ρ₂) (ρ' : Row {v // v ∉ Set.range e}) :
    p (glue e ρ₁ ρ') / q ρ₁ = p (glue e ρ₂ ρ') / q ρ₂ := by
  have key := hdep (glue e ρ₁ ρ') (glue e ρ₂ ρ') (fun v hv => by
    by_cases hr : v ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hr
      rw [glue_apply, glue_apply]
      refine h x ?_
      by_contra hx
      exact (Finset.mem_compl.1 hv) (Finset.mem_map_of_mem e (Finset.mem_compl.2 hx))
    · rw [glue_of_notMem e _ _ hr, glue_of_notMem e _ _ hr])
  simpa only [glue_comp] using key

theorem outSum_congr (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (B : Finset Q)
    (hdep : DependsOnSites ((Bᶜ).map e)ᶜ fun σ => p σ / q (σ ∘ e)) {ρ₁ ρ₂ : Row Q}
    (h : AgreeOn B ρ₁ ρ₂) : outSum e p q ρ₁ = outSum e p q ρ₂ := by
  unfold outSum
  exact Finset.sum_congr rfl fun ρ' _ => ratio_glue_eq e p q B hdep h ρ'

theorem agreeOn_map (e : Q ↪ V) (S : Finset Q) (σ τ : Row V) :
    AgreeOn (S.map e) σ τ ↔ AgreeOn S (σ ∘ e) (τ ∘ e) := by
  simp [AgreeOn]

/-- If the weight factorizes across `B`, the marginal on a set of the piece that contains `B` factorizes. -/
theorem margW_factor (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (hq : ∀ ρ, 0 < q ρ) (B S : Finset Q)
    (hBS : B ⊆ S) (hdep : DependsOnSites ((Bᶜ).map e)ᶜ fun σ => p σ / q (σ ∘ e)) (σ : Row V) :
    margW p (S.map e) σ = margW q S (σ ∘ e) * outSum e p q (σ ∘ e) := by
  classical
  unfold margW outSum
  rw [← (glueEquiv e).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hiff : ∀ ρ', AgreeOn (S.map e) σ (glueEquiv e (ρ, ρ')) ↔ AgreeOn S (σ ∘ e) ρ := fun ρ' => by
    rw [agreeOn_map]
    change AgreeOn S (σ ∘ e) (glue e ρ ρ' ∘ e) ↔ _
    rw [glue_comp]
  simp only [hiff]
  by_cases h : AgreeOn S (σ ∘ e) ρ
  · simp only [ite_eq_left h, Finset.mul_sum]
    refine Finset.sum_congr (by congr!) fun ρ' _ => ?_
    rw [ratio_glue_eq e p q B hdep (fun x hx => h x (hBS hx)) ρ', mul_div_cancel₀ _ (hq ρ).ne']
    rfl
  · simp only [ite_eq_right h, Finset.sum_const_zero, zero_mul]

theorem splice_comp (e : Q ↪ V) (A : Finset Q) (σ τ : Row V) :
    splice (A.map e) σ τ ∘ e = splice A (σ ∘ e) (τ ∘ e) := by
  funext x
  by_cases h : x ∈ A
  · rw [Function.comp_apply, splice_of_mem (Finset.mem_map_of_mem e h), splice_of_mem h]; rfl
  · rw [Function.comp_apply, splice_of_notMem (by simpa using h), splice_of_notMem h]; rfl

/-- The factor from outside of the piece cancels in the cross ratio. -/
theorem crossRatio_eq (e : Q ↪ V) (p : Row V → ℝ) (q : Row Q → ℝ) (hp : ∀ σ, 0 < p σ)
    (hq : ∀ ρ, 0 < q ρ) (A B : Finset Q) (hAB : Disjoint A B)
    (hdep : DependsOnSites ((Bᶜ).map e)ᶜ fun σ => p σ / q (σ ∘ e)) (σ τ : Row V) :
    margW p ((A ∪ B).map e) σ * margW p ((A ∪ B).map e) τ /
      (margW p ((A ∪ B).map e) (splice (A.map e) σ τ) * margW p ((A ∪ B).map e) (splice (A.map e) τ σ)) =
    margW q (A ∪ B) (σ ∘ e) * margW q (A ∪ B) (τ ∘ e) /
      (margW q (A ∪ B) (splice A (σ ∘ e) (τ ∘ e)) * margW q (A ∪ B) (splice A (τ ∘ e) (σ ∘ e))) := by
  have hsub : B ⊆ A ∪ B := Finset.subset_union_right
  have hB : ∀ α γ : Row Q, outSum e p q (splice A α γ) = outSum e p q γ := fun α γ =>
    outSum_congr e p q B hdep fun x hx =>
      splice_of_notMem (Finset.disjoint_right.1 hAB hx)
  rw [margW_factor e p q hq B _ hsub hdep, margW_factor e p q hq B _ hsub hdep,
    margW_factor e p q hq B _ hsub hdep, margW_factor e p q hq B _ hsub hdep, splice_comp, splice_comp,
    hB, hB]
  have h1 := (outSum_pos e p q hp hq (σ ∘ e)).ne'
  have h2 := (outSum_pos e p q hp hq (τ ∘ e)).ne'
  have h3 := (margW_pos q hq (A ∪ B) (splice A (σ ∘ e) (τ ∘ e))).ne'
  have h4 := (margW_pos q hq (A ∪ B) (splice A (τ ∘ e) (σ ∘ e))).ne'
  field_simp

theorem isingWeight_pos (J : Q → Q → ℝ) (h : Q → ℝ) (ρ : Row Q) : 0 < isingWeight J h ρ :=
  Real.exp_pos _

/-- **One patch.** A free piece `Q` of a larger finite model whose weight factorizes across `B`: a set `A` in
the piece and a set `D` outside of it are independent up to twice the log cross ratio of the constant
assignments on `A` and `B`, whatever is pinned. -/
theorem patch_bound (hExt : ExtremalAssignments) (e : Q ↪ V) (p : Row V → ℝ) (hp : ∀ σ, 0 < p σ)
    (J : Q → Q → ℝ) (hJs : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (A B : Finset Q)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hdep : DependsOnSites ((Bᶜ).map e)ᶜ fun σ => p σ / isingWeight J 0 (σ ∘ e)) (D N : Finset V)
    (hD : ∀ x, e x ∉ D) (hAN : Disjoint (A.map e) N) (hDN : Disjoint D N) (Γ : ℝ)
    (hΓ : Real.log (isingMarg J 0 (A ∪ B) (fun _ => true) * isingMarg J 0 (A ∪ B) (fun _ => false) /
        (isingMarg J 0 (A ∪ B) (splice A (fun _ => true) fun _ => false) *
          isingMarg J 0 (A ∪ B) (splice A (fun _ => false) fun _ => true))) ≤ Γ) (η : Row V) :
    |logDep p (A.map e) D N η| ≤ 2 * Γ := by
  have hq := isingWeight_pos J (0 : Q → ℝ)
  have hunion : (Bᶜ).map e ∪ B.map e = Finset.univ.map e := by
    rw [← Finset.map_union, Finset.union_comm, Finset.union_compl]
  refine screening_bound p (fun σ => isingWeight J 0 (σ ∘ e)) (fun σ => p σ / isingWeight J 0 (σ ∘ e)) hp
    (fun σ => hq _) (fun σ => (mul_div_cancel₀ _ (hq _).ne').symm) ((Bᶜ).map e) (B.map e) (A.map e) D N
    ?_ ?_ hdep ?_ ?_ hAN hDN Γ ?_ η
  · rw [Finset.disjoint_map]
    exact disjoint_compl_left
  · intro σ τ h
    rw [hunion, agreeOn_map] at h
    have : σ ∘ e = τ ∘ e := funext fun x => h x (Finset.mem_univ x)
    simp only [this]
  · exact Finset.map_subset_map.2 fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 hAB hx)
  · rw [hunion, Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv'
    exact hD x hv
  · intro σ τ hστ
    let C : Finset Q := (Bᶜ).filter fun x => e x ∈ N
    have hC : N ∩ (Bᶜ).map e = C.map e := by
      ext v
      simp only [C, Finset.mem_inter, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨hv, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hv⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
        exact ⟨hv, x, hx, rfl⟩
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact Finset.disjoint_left.1 hAN (Finset.mem_map_of_mem e hx) (Finset.mem_filter.1 hx').2
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_compl.1 (Finset.mem_filter.1 hx').1) hx
    have hag : AgreeOn C (σ ∘ e) (τ ∘ e) := fun x hx =>
      hστ (e x) (Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hx).2, Finset.mem_union_left _
        (Finset.mem_map_of_mem e (Finset.mem_filter.1 hx).1)⟩)
    have hsets : A.map e ∪ B.map e ∪ N ∩ (Bᶜ).map e = (A ∪ B ∪ C).map e := by
      rw [hC, Finset.map_union, Finset.map_union]
    have hone : DependsOnSites ((Bᶜ).map e)ᶜ
        fun σ : Row V => isingWeight J 0 (σ ∘ e) / isingWeight J 0 (σ ∘ e) := fun σ τ _ => by
      simp only [div_self (hq _).ne']
    have hc : ∀ ρ₁ ρ₂ : Row Q, outSum e (fun σ : Row V => isingWeight J 0 (σ ∘ e)) (isingWeight J 0) ρ₁ =
        outSum e (fun σ : Row V => isingWeight J 0 (σ ∘ e)) (isingWeight J 0) ρ₂ := fun ρ₁ ρ₂ => by
      unfold outSum
      simp only [glue_comp, div_self (hq _).ne']
    have hm : ∀ ρ : Row V, margW (fun σ : Row V => isingWeight J 0 (σ ∘ e)) ((A ∪ B ∪ C).map e) ρ =
        margW (isingWeight J 0) (A ∪ B ∪ C) (ρ ∘ e) *
          outSum e (fun σ : Row V => isingWeight J 0 (σ ∘ e)) (isingWeight J 0) (fun _ => true) := fun ρ => by
      rw [margW_factor e _ (isingWeight J 0) hq B _
        (Finset.subset_union_right.trans Finset.subset_union_left) hone, hc (ρ ∘ e)]
    have hcpos := outSum_pos e (fun σ : Row V => isingWeight J 0 (σ ∘ e)) (isingWeight J 0)
      (fun σ => hq _) hq (fun _ => true)
    have hext := hExt Q J 0 hJs hJ0 A B C hA hB hAB hAC hBC (σ ∘ e) (τ ∘ e) hag
    refine le_trans (le_of_eq ?_) (hext.trans hΓ)
    rw [hsets, hm, hm, hm, hm, splice_comp, splice_comp]
    simp only [isingMarg_eq_margW]
    congr 1
    have h3 := (margW_pos _ hq (A ∪ B ∪ C) (splice A (σ ∘ e) (τ ∘ e))).ne'
    have h4 := (margW_pos _ hq (A ∪ B ∪ C) (splice A (τ ∘ e) (σ ∘ e))).ne'
    have h5 := hcpos.ne'
    field_simp

/-- A set that is covered by `m` pieces has at most `m` times the dependence of one piece. -/
theorem cover_bound (p : Row V → ℝ) (hp : ∀ σ, 0 < p σ) (m : ℕ) (P : Fin m → V → Prop)
    (U D N : Finset V) (hUD : Disjoint U D) (hUN : Disjoint U N) (hDN : Disjoint D N)
    (hcov : ∀ x ∈ U, ∃ i, P i x) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ (i : Fin m) (W N' : Finset V), W.Nonempty → W ⊆ U → (∀ x ∈ W, P i x) → Disjoint W N' →
      Disjoint D N' → ∀ η, |logDep p W D N' η| ≤ δ) (η : Row V) :
    |logDep p U D N η| ≤ m * δ := by
  classical
  choose c hc using hcov
  let W : Fin m → Finset V := fun i => U.filter fun x => ∃ h : x ∈ U, c x h = i
  have hWU : ∀ i, W i ⊆ U := fun i => Finset.filter_subset _ _
  have hU : Finset.univ.biUnion W = U := by
    ext x
    simp only [W, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨c x h, h, h, rfl⟩⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hx').2
    exact hij (h2.symm.trans h4)
  have key := patches_add p hp m W hdisj D N (fun i => Finset.disjoint_of_subset_left (hWU i) hUD)
    (fun i => Finset.disjoint_of_subset_left (hWU i) hUN) hDN δ (fun i N' h1 h2 ρ => by
      rcases (W i).eq_empty_or_nonempty with h | h
      · have h3 := (margW_pos p hp N' ρ).ne'
        have h4 := (margW_pos p hp (D ∪ N') ρ).ne'
        have : logDep p (W i) D N' ρ = 0 := by
          unfold logDep
          rw [h, Finset.empty_union, Finset.empty_union, mul_comm, div_self (mul_ne_zero h3 h4),
            Real.log_one]
        rw [this, abs_zero]
        exact hδ0
      · refine hδ i (W i) N' h (hWU i) (fun x hx => ?_) h1 h2 ρ
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
        exact h2 ▸ hc x h1) η
  rwa [hU] at key

/-- If a change of the spins on `A` changes the weight by a factor of at most `K`, every pattern on `A` has a
probability of at least `1 / (K 2 ^ |A|)`. -/
theorem margW_lower (p : Row V → ℝ) (hp : ∀ σ, 0 < p σ) (A : Finset V) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ σ τ, AgreeOn Aᶜ σ τ → p σ ≤ K * p τ) (η : Row V) :
    ∑ σ, p σ ≤ K * 2 ^ A.card * margW p A η := by
  classical
  let e : A ↪ V := Function.Embedding.subtype _
  have hr : ∀ v, v ∈ Set.range e ↔ v ∈ A := fun v => by simp [e]
  have h1 : ∑ ρ', p (glue e (η ∘ e) ρ') ≤ margW p A η := by
    unfold margW
    rw [← (glueEquiv e).sum_comp, Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun ρ : Row A =>
      ∑ ρ', if AgreeOn A η (glueEquiv e (ρ, ρ')) then p (glueEquiv e (ρ, ρ')) else 0)
      (fun ρ _ => Finset.sum_nonneg fun ρ' _ => ?_) (Finset.mem_univ (η ∘ e)))
    · refine Finset.sum_congr (by congr!) fun ρ' _ => ?_
      rw [ite_eq_left]
      · rfl
      · intro v hv
        exact (glue_apply e (η ∘ e) ρ' ⟨v, hv⟩).symm
    · split_ifs
      · exact (hp _).le
      · exact le_rfl
  have h2 : ∑ σ, p σ ≤ ∑ _ρ : Row A, K * ∑ ρ', p (glue e (η ∘ e) ρ') := by
    rw [← (glueEquiv e).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine (le_of_eq (Finset.sum_congr (by congr!) fun _ _ => rfl)).trans
      (Finset.sum_le_sum fun ρ' _ => ?_)
    refine h _ _ fun v hv => ?_
    have hv' : v ∉ Set.range e := fun h' => (Finset.mem_compl.1 hv) ((hr v).1 h')
    exact (glue_of_notMem e ρ ρ' hv').trans (glue_of_notMem e (η ∘ e) ρ' hv').symm
  refine h2.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Row A) : ℝ) = 2 ^ A.card := by simp [Row]
  rw [hcard]
  calc (2 : ℝ) ^ A.card * (K * ∑ ρ', p (glue e (η ∘ e) ρ'))
      ≤ 2 ^ A.card * (K * margW p A η) := by gcongr
    _ = _ := by ring

end Patch

end PinsAux

open PinsAux

section
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The inner boundary of the lattice cube of radius `r` about `x`: its points at distance `r` from `x`. -/
def cubeBoundary (x : Site) (r : ℕ) : Finset Site :=
  (Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
    Finset.Icc (x.2.2 - r) (x.2.2 + r)).filter fun y => siteDist y x = r

/-- The points of the cube of radius `r` about `x` that are not on its boundary. -/
def cubeInterior (x : Site) (r : ℕ) : Finset Site :=
  (Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
    Finset.Icc (x.2.2 - r) (x.2.2 + r)).filter fun y => siteDist y x < r

namespace PinsAux

/-- The points of `A` in the cube of radius `n`. -/
def cubeSet (n : ℕ) (A : Finset Site) : Finset (cube n) := Finset.univ.filter fun x => x.1 ∈ A

theorem mem_cubeSet {n : ℕ} {A : Finset Site} {x : cube n} : x ∈ cubeSet n A ↔ x.1 ∈ A := by
  simp [cubeSet]

theorem cubeSet_union (n : ℕ) (A B : Finset Site) : cubeSet n (A ∪ B) = cubeSet n A ∪ cubeSet n B := by
  ext x
  simp [mem_cubeSet]

/-- The probability of a pattern on the cube of radius `n`. -/
noncomputable def cubeProb (β : ℝ) (n : ℕ) (A : Finset Site) (η : Spins) : ℝ :=
  margW (cubeWeight β n) (cubeSet n A) (fun x => η x.1) / ∑ σ, cubeWeight β n σ

theorem cubeWeight_pos (β : ℝ) (n : ℕ) (σ : cube n → Bool) : 0 < cubeWeight β n σ := Real.exp_pos _

theorem cubeSum_pos (β : ℝ) (n : ℕ) : 0 < ∑ σ, cubeWeight β n σ :=
  Finset.sum_pos (fun σ _ => cubeWeight_pos β n σ) ⟨fun _ => true, Finset.mem_univ _⟩

theorem cubeProb_tendsto {β : ℝ} {μ : Measure Spins} (hμ : IsBulkLaw β μ) (A : Finset Site) (η : Spins) :
    Tendsto (fun n => cubeProb β n A η) atTop (nhds (cylProb μ A η)) := by
  refine (hμ.2 A η).congr fun n => ?_
  unfold cubeProb margW
  refine congrArg (fun u : ℝ => u / ∑ σ, cubeWeight β n σ) (Finset.sum_congr rfl fun σ _ => ?_)
  have : (∀ x : cube n, x.1 ∈ A → σ x = η x.1) ↔ AgreeOn (cubeSet n A) (fun x => η x.1) σ :=
    ⟨fun h x hx => (h x (mem_cubeSet.1 hx)).symm, fun h x hx => (h x (mem_cubeSet.2 hx)).symm⟩
  by_cases h : ∀ x : cube n, x.1 ∈ A → σ x = η x.1
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]

theorem spin_mul_sub_abs (a b c d : Bool) : |spin a * spin b - spin c * spin d| ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

theorem cubeWeight_eq (β : ℝ) (n : ℕ) (σ : cube n → Bool) :
    cubeWeight β n σ = Real.exp (β / 2 * ∑ q : cube n × cube n,
      if Adj q.1.1 q.2.1 then spin (σ q.1) * spin (σ q.2) else 0) := by
  unfold cubeWeight
  rw [Fintype.sum_prod_type]

theorem cubeWeight_change (β : ℝ) (A : Finset Site) : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (σ τ : cube n → Bool),
    AgreeOn (cubeSet n A)ᶜ σ τ → cubeWeight β n σ ≤ K * cubeWeight β n τ := by
  classical
  let F : Finset Site := A.biUnion fun a =>
    Finset.Icc (a.1 - 1) (a.1 + 1) ×ˢ Finset.Icc (a.2.1 - 1) (a.2.1 + 1) ×ˢ
      Finset.Icc (a.2.2 - 1) (a.2.2 + 1)
  let E : Finset (Site × Site) := A ×ˢ F ∪ F ×ˢ A
  have hF : ∀ a ∈ A, ∀ b, Adj a b ∨ Adj b a → b ∈ F := by
    intro a ha b hab
    refine Finset.mem_biUnion.2 ⟨a, ha, ?_⟩
    simp only [Adj, abs_eq_max_neg] at hab
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  refine ⟨Real.exp (|β| / 2 * (E.card * 2)), Real.exp_pos _, fun n σ τ h => ?_⟩
  rw [cubeWeight_eq, cubeWeight_eq, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub,
    ← Finset.sum_sub_distrib]
  let g : cube n × cube n → ℝ := fun q => (if Adj q.1.1 q.2.1 then spin (σ q.1) * spin (σ q.2) else 0) -
      if Adj q.1.1 q.2.1 then spin (τ q.1) * spin (τ q.2) else 0
  let G : Finset (cube n × cube n) := Finset.univ.filter fun q => (q.1.1, q.2.1) ∈ E
  have hG : G.card ≤ E.card :=
    Finset.card_le_card_of_injOn (fun q => (q.1.1, q.2.1)) (fun q hq => (Finset.mem_filter.1 hq).2)
      fun q _ q' _ hqq => by
        simp only [Prod.mk.injEq] at hqq
        exact Prod.ext (Subtype.ext hqq.1) (Subtype.ext hqq.2)
  have hg0 : ∀ q, q ∉ G → g q = 0 := by
    intro q hq
    by_cases hadj : Adj q.1.1 q.2.1
    · have h1 : q.1.1 ∉ A := fun hA => hq (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_product.2 ⟨hA, hF _ hA _ (Or.inl hadj)⟩)⟩)
      have h2 : q.2.1 ∉ A := fun hA => hq (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_product.2 ⟨hF _ hA _ (Or.inr hadj), hA⟩)⟩)
      have h3 := h q.1 (Finset.mem_compl.2 fun h' => h1 (mem_cubeSet.1 h'))
      have h4 := h q.2 (Finset.mem_compl.2 fun h' => h2 (mem_cubeSet.1 h'))
      simp only [g, h3, h4, sub_self]
    · simp only [g, ite_eq_right hadj, sub_self]
  have hg2 : ∀ q, |g q| ≤ 2 := by
    intro q
    by_cases hadj : Adj q.1.1 q.2.1
    · simp only [g, ite_eq_left hadj]
      exact spin_mul_sub_abs _ _ _ _
    · simp only [g, ite_eq_right hadj, sub_self, abs_zero]
      norm_num
  have hsum : |∑ q, g q| ≤ E.card * 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ G) fun q _ hq => hg0 q hq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => hg2 q).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (G.card : ℝ) ≤ E.card := by exact_mod_cast hG
    linarith
  calc β / 2 * ∑ q, g q ≤ |β / 2 * ∑ q, g q| := le_abs_self _
    _ = |β| / 2 * |∑ q, g q| := by rw [abs_mul, abs_div, abs_two]
    _ ≤ _ := by gcongr

end PinsAux

/-- Every finite pattern of spins has positive probability in the bulk. -/
theorem cylProb_pos (β : ℝ) (μ : Measure Spins) (hμ : IsBulkLaw β μ) (A : Finset Site) (η : Spins) :
    0 < cylProb μ A η := by
  obtain ⟨K, hK, h⟩ := cubeWeight_change β A
  have hlow : ∀ n, (K * 2 ^ A.card)⁻¹ ≤ cubeProb β n A η := by
    intro n
    have h1 := PinsAux.margW_lower (cubeWeight β n) (cubeWeight_pos β n) (cubeSet n A) K hK.le (h n)
      (fun x => η x.1)
    have hcard : (cubeSet n A).card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => mem_cubeSet.1 hx)
        fun x _ y _ hxy => Subtype.ext hxy
    have hm := PinsAux.margW_pos (cubeWeight β n) (cubeWeight_pos β n) (cubeSet n A) (fun x => η x.1)
    have h2 : ∑ σ, cubeWeight β n σ ≤
        K * 2 ^ A.card * margW (cubeWeight β n) (cubeSet n A) (fun x => η x.1) := by
      refine h1.trans ?_
      gcongr
      norm_num
    unfold cubeProb
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (cubeSum_pos β n)]
    linarith
  exact lt_of_lt_of_le (by positivity) (ge_of_tendsto' (cubeProb_tendsto hμ A η) hlow)

namespace PinsAux

theorem siteDist_eq (x y : Site) : siteDist x y = max (max (x.1 - y.1) (y.1 - x.1))
    (max (max (x.2.1 - y.2.1) (y.2.1 - x.2.1)) (max (x.2.2 - y.2.2) (y.2.2 - x.2.2))) := by
  simp [siteDist, abs_eq_max_neg]

theorem mem_cubeBoundary {x y : Site} {r : ℕ} : y ∈ cubeBoundary x r ↔ siteDist y x = r := by
  simp only [cubeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, siteDist_eq]
  omega

theorem mem_cubeInterior {x y : Site} {r : ℕ} : y ∈ cubeInterior x r ↔ siteDist y x < r := by
  simp only [cubeInterior, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, siteDist_eq]
  omega

theorem mem_cubePiece {x y : Site} {r : ℕ} :
    y ∈ cubeInterior x r ∪ cubeBoundary x r ↔ siteDist y x ≤ r := by
  rw [Finset.mem_union, mem_cubeBoundary, mem_cubeInterior]
  omega

theorem adj_bounds {y z : Site} (h : Adj y z) : (-1 ≤ y.1 - z.1 ∧ y.1 - z.1 ≤ 1) ∧
    (-1 ≤ y.2.1 - z.2.1 ∧ y.2.1 - z.2.1 ≤ 1) ∧ (-1 ≤ y.2.2 - z.2.2 ∧ y.2.2 - z.2.2 ≤ 1) := by
  unfold Adj at h
  have h1 := abs_nonneg (y.1 - z.1)
  have h2 := abs_nonneg (y.2.1 - z.2.1)
  have h3 := abs_nonneg (y.2.2 - z.2.2)
  exact ⟨abs_le.1 (by omega), abs_le.1 (by omega), abs_le.1 (by omega)⟩

theorem siteDist_le {x y : Site} {r : ℤ} : siteDist y x ≤ r ↔ (-r ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ r) ∧
    (-r ≤ y.2.1 - x.2.1 ∧ y.2.1 - x.2.1 ≤ r) ∧ (-r ≤ y.2.2 - x.2.2 ∧ y.2.2 - x.2.2 ≤ r) := by
  unfold siteDist
  rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le]

theorem siteDist_adj {x y z : Site} {r : ℕ} (h : siteDist y x < r) (hyz : Adj y z ∨ Adj z y) :
    siteDist z x ≤ r := by
  have h1 := siteDist_le.1 (show siteDist y x ≤ (r : ℤ) - 1 by omega)
  rw [siteDist_le]
  rcases hyz with h2 | h2
  · have h3 := adj_bounds h2
    omega
  · have h3 := adj_bounds h2
    omega

/-- The Ising weight on a finite set of sites with the coupling `β` between nearest neighbors. -/
theorem pieceWeight_eq (Q : Finset Site) (β : ℝ) (ρ : Row Q) :
    isingWeight (fun y z : Q => if Adj y.1 z.1 then β else 0) 0 ρ =
      Real.exp (β / 2 * ∑ q : Q × Q, if Adj q.1.1 q.2.1 then spin (ρ q.1) * spin (ρ q.2) else 0) := by
  unfold isingWeight
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- The lattice cube about `x` as a part of the cube of radius `n` about the origin. -/
def cubeEmb {x : Site} {r n : ℕ} (h : cubeInterior x r ∪ cubeBoundary x r ⊆ cube n) :
    ↥(cubeInterior x r ∪ cubeBoundary x r) ↪ cube n :=
  ⟨fun y => ⟨y.1, h y.2⟩, fun _ _ hyz => Subtype.ext (congrArg (fun v : cube n => v.1) hyz)⟩

/-- The weight on the large cube factorizes across the boundary of the small one. -/
theorem cube_dep (β : ℝ) {x : Site} {r n : ℕ} (h : cubeInterior x r ∪ cubeBoundary x r ⊆ cube n) :
    DependsOnSites (((Finset.univ.filter fun y : ↥(cubeInterior x r ∪ cubeBoundary x r) =>
        y.1 ∈ cubeBoundary x r)ᶜ).map (cubeEmb h))ᶜ
      fun σ => cubeWeight β n σ /
        isingWeight (fun y z : ↥(cubeInterior x r ∪ cubeBoundary x r) => if Adj y.1 z.1 then β else 0) 0
          (σ ∘ cubeEmb h) := by
  classical
  intro σ τ hστ
  have hin : ∀ v : cube n, σ v ≠ τ v → siteDist v.1 x < r := by
    intro v hv
    by_contra hd
    refine hv (hστ v (Finset.mem_compl.2 fun hv' => ?_))
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv'
    have h1 := mem_cubePiece.1 y.2
    have h2 : ¬ siteDist y.1 x = r := fun h' =>
      (Finset.mem_compl.1 hy) (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_cubeBoundary.2 h'⟩)
    exact hd (lt_of_le_of_ne h1 h2)
  let g : cube n × cube n → ℝ := fun q => (if Adj q.1.1 q.2.1 then spin (σ q.1) * spin (σ q.2) else 0) -
      if Adj q.1.1 q.2.1 then spin (τ q.1) * spin (τ q.2) else 0
  have key : ∑ q : ↥(cubeInterior x r ∪ cubeBoundary x r) × ↥(cubeInterior x r ∪ cubeBoundary x r),
      g (cubeEmb h q.1, cubeEmb h q.2) = ∑ q, g q := by
    refine Finset.sum_of_injOn (fun q => (cubeEmb h q.1, cubeEmb h q.2)) ?_ (fun _ _ => Finset.mem_univ _)
      ?_ fun _ _ => rfl
    · intro q _ q' _ hqq
      simp only [Prod.mk.injEq, (cubeEmb h).injective.eq_iff] at hqq
      exact Prod.ext hqq.1 hqq.2
    · intro q _ hq
      by_cases hadj : Adj q.1.1 q.2.1
      · have hno : ¬ (siteDist q.1.1 x ≤ r ∧ siteDist q.2.1 x ≤ r) := fun hh =>
          hq ⟨(⟨q.1.1, mem_cubePiece.2 hh.1⟩, ⟨q.2.1, mem_cubePiece.2 hh.2⟩), Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
        have h1 : σ q.1 = τ q.1 := by
          by_contra hne
          exact hno ⟨(hin _ hne).le, siteDist_adj (hin _ hne) (Or.inl hadj)⟩
        have h2 : σ q.2 = τ q.2 := by
          by_contra hne
          exact hno ⟨siteDist_adj (hin _ hne) (Or.inr hadj), (hin _ hne).le⟩
        simp only [g, h1, h2, sub_self]
      · simp only [g, ite_eq_right hadj, sub_self]
  simp only [g, Finset.sum_sub_distrib] at key
  change cubeWeight β n σ / isingWeight _ 0 (σ ∘ cubeEmb h) = cubeWeight β n τ / isingWeight _ 0 (τ ∘ cubeEmb h)
  rw [cubeWeight_eq, cubeWeight_eq, pieceWeight_eq, pieceWeight_eq, ← Real.exp_sub, ← Real.exp_sub]
  congr 1
  have key' : ∑ q : ↥(cubeInterior x r ∪ cubeBoundary x r) × ↥(cubeInterior x r ∪ cubeBoundary x r),
      (if Adj q.1.1 q.2.1 then spin ((σ ∘ cubeEmb h) q.1) * spin ((σ ∘ cubeEmb h) q.2) else 0) -
      ∑ q : ↥(cubeInterior x r ∪ cubeBoundary x r) × ↥(cubeInterior x r ∪ cubeBoundary x r),
      (if Adj q.1.1 q.2.1 then spin ((τ ∘ cubeEmb h) q.1) * spin ((τ ∘ cubeEmb h) q.2) else 0) = _ := key
  linear_combination (-β / 2) * key'

theorem eventually_subset_cube (F : Finset Site) : ∀ᶠ n in atTop, F ⊆ cube n := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F _ ih =>
    filter_upwards [ih, eventually_ge_atTop (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs)] with n h1 h2
    refine Finset.insert_subset ?_ h1
    simp only [cube, Finset.mem_product, Finset.mem_Icc]
    omega

theorem cylProb_congr (μ : Measure Spins) {A : Finset Site} {η θ : Spins} (h : AgreeOn A η θ) :
    cylProb μ A η = cylProb μ A θ := by
  unfold cylProb
  congr 1
  ext σ
  exact ⟨fun h' x hx => (h x hx).symm.trans (h' x hx), fun h' x hx => (h x hx).trans (h' x hx)⟩

/-- The scale is at least one lattice step in the scaling region. -/
theorem scale_pos (hCmp : ExteriorComparison T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 1 ≤ S.R k := by
  obtain ⟨C, d₀, k₀, hC, h⟩ := hCmp 1 ν one_pos hν hνm
  refine ⟨k₀, fun k hk => ?_⟩
  by_contra hR
  have hR0 : S.R k = 0 := by omega
  have hone : ∀ η : Spins, cylProb (S.μ k) {0} η = 1 := by
    intro η
    have hpos := cylProb_pos (S.β k) (S.μ k) (S.bulk k) {0} η
    have hle : ∀ d, d₀ ≤ d → |Real.log (cylProb (S.μ k) {0} η)| ≤ C * Real.exp (-(ν * d)) := by
      intro d hd
      have h1 := h k d hk hd 0 {0} {0} (fun a ha => by
        rw [Finset.mem_singleton.1 ha, hR0]
        simp [siteDist]) (fun y hy => by
        rw [Finset.mem_singleton.1 hy, hR0]
        simp [sqLen]) η
      rw [Finset.union_self, div_mul_cancel_left₀ hpos.ne', Real.log_inv, abs_neg] at h1
      exact h1
    have hlim : Tendsto (fun d : ℝ => C * Real.exp (-(ν * d))) atTop (nhds (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)).const_mul C
    rw [mul_zero] at hlim
    have h0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨d₀, hle⟩)
    exact Real.eq_one_of_pos_of_log_eq_zero hpos (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  have := (S.bulk k).1
  have hms : MeasurableSet {σ : Spins | σ 0 = true} :=
    (measurable_pi_apply (X := fun _ : Site => Bool) 0) (measurableSet_singleton true)
  have h1 : (S.μ k).real {σ : Spins | σ 0 = true} = 1 := by
    rw [← hone fun _ => true]
    unfold cylProb
    congr 1
    ext σ
    exact ⟨fun h' x hx => by rw [Finset.mem_singleton.1 hx]; exact h'.symm,
      fun h' => (h' 0 (Finset.mem_singleton_self 0)).symm⟩
  have h2 : (S.μ k).real {σ : Spins | σ 0 = true}ᶜ = 1 := by
    rw [← hone fun _ => false]
    unfold cylProb
    congr 1
    ext σ
    exact ⟨fun h' x hx => by rw [Finset.mem_singleton.1 hx]; exact (Bool.eq_false_iff.2 h').symm,
      fun h' h'' => Bool.noConfusion ((h' 0 (Finset.mem_singleton_self 0)).trans h'')⟩
  rw [measureReal_compl hms, h1, probReal_univ] at h2
  norm_num at h2

theorem radius_bounds {d : ℝ} {R r : ℕ} (hr : (r : ℤ) = ⌊d * R⌋ - 1) :
    1 ≤ R ∧ d * R - 2 < r ∧ (r : ℝ) ≤ d * R - 1 := by
  have h1 := Int.floor_le (d * R)
  have h2 := Int.lt_floor_add_one (d * R)
  have h3 : (r : ℝ) = (⌊d * R⌋ : ℝ) - 1 := by exact_mod_cast hr
  refine ⟨?_, by linarith, by linarith⟩
  by_contra hR
  have hR0 : R = 0 := by omega
  subst hR0
  simp at hr

theorem exists_radius {d : ℝ} {R : ℕ} (hR : 1 ≤ R) (hd : 4 ≤ d) : ∃ r : ℕ, (r : ℤ) = ⌊d * R⌋ - 1 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (1 : ℤ) ≤ ⌊d * R⌋ := Int.le_floor.2 (by push_cast; nlinarith)
  exact ⟨(⌊d * R⌋ - 1).toNat, Int.toNat_of_nonneg (by omega)⟩

theorem two_scale_lt {d : ℝ} {R r : ℕ} (hd : 4 ≤ d) (hr : (r : ℤ) = ⌊d * R⌋ - 1) : 2 * R < r := by
  obtain ⟨hR, h1, -⟩ := radius_bounds hr
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have : (2 : ℝ) * R < r := by nlinarith
  exact_mod_cast this

theorem siteDist_comm (x y : Site) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [abs_sub_comm x.1, abs_sub_comm x.2.1, abs_sub_comm x.2.2]

theorem sq_siteDist_le (x y : Site) : ((siteDist y x : ℤ) : ℝ) ^ 2 ≤ sqLen (y - x) := by
  have h1 : sqLen (y - x) = ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
      ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2 := rfl
  have h2 := sq_nonneg ((y.1 - x.1 : ℤ) : ℝ)
  have h3 := sq_nonneg ((y.2.1 - x.2.1 : ℤ) : ℝ)
  have h4 := sq_nonneg ((y.2.2 - x.2.2 : ℤ) : ℝ)
  have h5 : siteDist y x = |y.1 - x.1| ∨ siteDist y x = |y.2.1 - x.2.1| ∨
      siteDist y x = |y.2.2 - x.2.2| := by
    unfold siteDist
    rcases max_choice |y.1 - x.1| (max |y.2.1 - x.2.1| |y.2.2 - x.2.2|) with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (max_choice _ _)
  rw [h1]
  rcases h5 with h | h | h <;> rw [h, Int.cast_abs, sq_abs] <;> linarith

theorem map_cubeEmb {x : Site} {r n : ℕ} (h : cubeInterior x r ∪ cubeBoundary x r ⊆ cube n)
    (F : Finset Site) (hF : ∀ y ∈ F, siteDist y x ≤ r) :
    (Finset.univ.filter fun y : ↥(cubeInterior x r ∪ cubeBoundary x r) => y.1 ∈ F).map (cubeEmb h) =
      cubeSet n F := by
  ext v
  rw [mem_cubeSet, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.1 hy).2
  · intro hv
    exact ⟨⟨v.1, mem_cubePiece.2 (hF _ hv)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩

theorem splice_cubeSet (n : ℕ) (A : Finset Site) (η θ : Spins) :
    splice (cubeSet n A) (fun x => η x.1) (fun x => θ x.1) = fun x : cube n => splice A η θ x.1 := by
  funext x
  by_cases h : x.1 ∈ A
  · rw [splice_of_mem (mem_cubeSet.2 h), splice_of_mem h]
  · rw [splice_of_notMem (fun h' => h (mem_cubeSet.1 h')), splice_of_notMem h]

theorem ratio_cancel (a b c d z : ℝ) (hz : z ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    a / z * (b / z) / (c / z * (d / z)) = a * b / (c * d) := by
  field_simp

end PinsAux

/-- The cross ratio of the constant assignments on a set in a patch and on the boundary of a cube of radius
`⌊d R⌋ - 1` is at most `4 C e^{-νd}`, on the cube alone with free boundary, at zero field. -/
theorem free_cube_cross_ratio (hCmp : ExteriorComparison T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) :
    ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 4 ≤ d₀ ∧ ∀ (k : ℕ) (d : ℝ), k₀ ≤ k → d₀ ≤ d → ∀ (x : Site) (r : ℕ),
      (r : ℤ) = ⌊d * S.R k⌋ - 1 → ∀ A : Finset Site, A.Nonempty → (∀ a ∈ A, siteDist a x ≤ 2 * S.R k) →
      let Q : Finset Site := cubeInterior x r ∪ cubeBoundary x r
      let J : Q → Q → ℝ := fun y z => if Adj y.1 z.1 then S.β k else 0
      let A' : Finset Q := Finset.univ.filter fun y => y.1 ∈ A
      let B' : Finset Q := Finset.univ.filter fun y => y.1 ∈ cubeBoundary x r
      Real.log (isingMarg J 0 (A' ∪ B') (fun _ => true) * isingMarg J 0 (A' ∪ B') (fun _ => false) /
        (isingMarg J 0 (A' ∪ B') (splice A' (fun _ => true) fun _ => false) *
          isingMarg J 0 (A' ∪ B') (splice A' (fun _ => false) fun _ => true))) ≤
        C * Real.exp (-(ν * d)) := by
  obtain ⟨C₂, d₂, k₂, hC₂, h⟩ := hCmp 2 ν two_pos hν hνm
  refine ⟨4 * C₂ * Real.exp (2 * ν), max 5 (d₂ + 2), k₂, by positivity,
    (by norm_num : (4 : ℝ) ≤ 5).trans (le_max_left _ _), ?_⟩
  intro k d hk hd x r hr A hA hAx Q J A' B'
  have hd5 : 5 ≤ d := (le_max_left _ _).trans hd
  have hd2 : d₂ ≤ d - 2 := by linarith [(le_max_right 5 (d₂ + 2)).trans hd]
  obtain ⟨hR, hr1, hr2⟩ := radius_bounds hr
  have hR' : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR
  have hRr := two_scale_lt (by linarith) hr
  let B : Finset Site := cubeBoundary x r
  have hdisj : ∀ y ∈ B, y ∉ A := by
    intro y hy hy'
    have h1 := mem_cubeBoundary.1 hy
    have h2 := hAx y hy'
    omega
  have hbd : ∀ η : Spins, |Real.log (cylProb (S.μ k) (A ∪ B) η /
      (cylProb (S.μ k) A η * cylProb (S.μ k) B η))| ≤ C₂ * Real.exp (-(ν * (d - 2))) := by
    refine h k (d - 2) hk hd2 x A B (fun a ha => by exact_mod_cast hAx a ha) fun y hy => ?_
    refine le_trans ?_ (sq_siteDist_le x y)
    rw [mem_cubeBoundary.1 hy]
    refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) ?_ 2
    push_cast
    nlinarith
  have hpos := cylProb_pos (S.β k) (S.μ k) (S.bulk k)
  let tt : Spins := fun _ => true
  let ff : Spins := fun _ => false
  have hA1 : cylProb (S.μ k) A (splice A tt ff) = cylProb (S.μ k) A tt :=
    cylProb_congr _ fun y hy => PinsAux.splice_of_mem hy
  have hA2 : cylProb (S.μ k) A (splice A ff tt) = cylProb (S.μ k) A ff :=
    cylProb_congr _ fun y hy => PinsAux.splice_of_mem hy
  have hB1 : cylProb (S.μ k) B (splice A tt ff) = cylProb (S.μ k) B ff :=
    cylProb_congr _ fun y hy => PinsAux.splice_of_notMem (hdisj y hy)
  have hB2 : cylProb (S.μ k) B (splice A ff tt) = cylProb (S.μ k) B tt :=
    cylProb_congr _ fun y hy => PinsAux.splice_of_notMem (hdisj y hy)
  have hsplit : ∀ η : Spins, Real.log (cylProb (S.μ k) (A ∪ B) η /
      (cylProb (S.μ k) A η * cylProb (S.μ k) B η)) = Real.log (cylProb (S.μ k) (A ∪ B) η) -
        (Real.log (cylProb (S.μ k) A η) + Real.log (cylProb (S.μ k) B η)) := fun η => by
    rw [Real.log_div (hpos _ _).ne' (mul_pos (hpos _ _) (hpos _ _)).ne',
      Real.log_mul (hpos _ _).ne' (hpos _ _).ne']
  have hlim : Tendsto (fun n => cubeProb (S.β k) n (A ∪ B) tt * cubeProb (S.β k) n (A ∪ B) ff /
      (cubeProb (S.β k) n (A ∪ B) (splice A tt ff) * cubeProb (S.β k) n (A ∪ B) (splice A ff tt))) atTop
      (nhds (cylProb (S.μ k) (A ∪ B) tt * cylProb (S.μ k) (A ∪ B) ff /
        (cylProb (S.μ k) (A ∪ B) (splice A tt ff) * cylProb (S.μ k) (A ∪ B) (splice A ff tt)))) :=
    ((cubeProb_tendsto (S.bulk k) _ _).mul (cubeProb_tendsto (S.bulk k) _ _)).div
      ((cubeProb_tendsto (S.bulk k) _ _).mul (cubeProb_tendsto (S.bulk k) _ _))
      (mul_pos (hpos _ _) (hpos _ _)).ne'
  have hAB' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact hdisj y.1 (Finset.mem_filter.1 hy').2 (Finset.mem_filter.1 hy).2
  have hev : ∀ᶠ n in atTop, cubeProb (S.β k) n (A ∪ B) tt * cubeProb (S.β k) n (A ∪ B) ff /
      (cubeProb (S.β k) n (A ∪ B) (splice A tt ff) * cubeProb (S.β k) n (A ∪ B) (splice A ff tt)) =
      isingMarg J 0 (A' ∪ B') (fun _ => true) * isingMarg J 0 (A' ∪ B') (fun _ => false) /
        (isingMarg J 0 (A' ∪ B') (splice A' (fun _ => true) fun _ => false) *
          isingMarg J 0 (A' ∪ B') (splice A' (fun _ => false) fun _ => true)) := by
    filter_upwards [eventually_subset_cube Q] with n hn
    have h1 := crossRatio_eq (cubeEmb hn) (cubeWeight (S.β k) n) (isingWeight J 0)
      (cubeWeight_pos _ n) (isingWeight_pos J 0) A' B' hAB' (cube_dep (S.β k) hn)
      (fun y => tt y.1) (fun y => ff y.1)
    have hmA : A'.map (cubeEmb hn) = cubeSet n A := map_cubeEmb hn A fun y hy =>
      (hAx y hy).trans (by omega)
    have hmB : B'.map (cubeEmb hn) = cubeSet n B := map_cubeEmb hn B fun y hy =>
      (mem_cubeBoundary.1 hy).le
    rw [Finset.map_union, hmA, hmB, ← cubeSet_union, splice_cubeSet, splice_cubeSet] at h1
    simp only [PinsAux.isingMarg_eq_margW]
    refine Eq.trans ?_ h1
    exact ratio_cancel _ _ _ _ _ (cubeSum_pos _ n).ne' (PinsAux.margW_pos _ (cubeWeight_pos _ n) _ _).ne'
      (PinsAux.margW_pos _ (cubeWeight_pos _ n) _ _).ne'
  have hX := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hev
  rw [← hX, Real.log_div (mul_pos (hpos _ _) (hpos _ _)).ne' (mul_pos (hpos _ _) (hpos _ _)).ne',
    Real.log_mul (hpos _ _).ne' (hpos _ _).ne', Real.log_mul (hpos _ _).ne' (hpos _ _).ne']
  have e1 := abs_le.1 (hbd tt)
  have e2 := abs_le.1 (hbd ff)
  have e3 := abs_le.1 (hbd (splice A tt ff))
  have e4 := abs_le.1 (hbd (splice A ff tt))
  rw [hsplit] at e1 e2 e3 e4
  rw [hA1, hB1] at e3
  rw [hA2, hB2] at e4
  have hexp : C₂ * Real.exp (-(ν * (d - 2))) = C₂ * Real.exp (2 * ν) * Real.exp (-(ν * d)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp] at e1 e2 e3 e4
  linarith [e1.2, e2.2, e3.1, e4.1]

/-- **Mixing with pinned spins in the bulk**, for finite sets. -/
theorem pins_bulk (hExt : ExtremalAssignments) (hCmp : ExteriorComparison T) (ν : ℝ) (hν : 0 < ν)
    (hνm : ν < T.m) :
    ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (k : ℕ) (d : ℝ), k₀ ≤ k → d₀ ≤ d →
      S.PinsBulk k d C ν := by
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h⟩ := free_cube_cross_ratio T hCmp ν hν hνm
  obtain ⟨k₂, hk₂⟩ := scale_pos T hCmp ν hν hνm
  refine ⟨2 * C₁, d₁, max k₁ k₂, by positivity, by linarith, ?_⟩
  intro k d hk hd m U V N hUV hUN hVN hcov hfar η
  have hR : 1 ≤ S.R k := hk₂ k ((le_max_right _ _).trans hk)
  have hd4 : 4 ≤ d := hd₁.trans hd
  obtain ⟨r, hr⟩ := exists_radius hR hd4
  obtain ⟨-, hr1, hr2⟩ := radius_bounds hr
  have hRr := two_scale_lt hd4 hr
  obtain ⟨z, hz⟩ := hcov
  have hpos := cylProb_pos (S.β k) (S.μ k) (S.bulk k)
  have hlim : Tendsto (fun n => |Real.log (cubeProb (S.β k) n (U ∪ V ∪ N) η * cubeProb (S.β k) n N η /
      (cubeProb (S.β k) n (U ∪ N) η * cubeProb (S.β k) n (V ∪ N) η))|) atTop
      (nhds |Real.log (cylProb (S.μ k) (U ∪ V ∪ N) η * cylProb (S.μ k) N η /
        (cylProb (S.μ k) (U ∪ N) η * cylProb (S.μ k) (V ∪ N) η))|) :=
    ((((cubeProb_tendsto (S.bulk k) _ _).mul (cubeProb_tendsto (S.bulk k) _ _)).div
      ((cubeProb_tendsto (S.bulk k) _ _).mul (cubeProb_tendsto (S.bulk k) _ _))
      (mul_pos (hpos _ _) (hpos _ _)).ne').log
      (div_pos (mul_pos (hpos _ _) (hpos _ _)) (mul_pos (hpos _ _) (hpos _ _))).ne').abs
  refine le_of_tendsto hlim ?_
  have hdisj : ∀ (n : ℕ) (F G : Finset Site), Disjoint F G → Disjoint (cubeSet n F) (cubeSet n G) :=
    fun n F G hFG => Finset.disjoint_left.2 fun x hx hx' =>
      Finset.disjoint_left.1 hFG (mem_cubeSet.1 hx) (mem_cubeSet.1 hx')
  filter_upwards [eventually_subset_cube (U.biUnion fun x => cubeInterior x r ∪ cubeBoundary x r)] with n hn
  have key := cover_bound (cubeWeight (S.β k) n) (cubeWeight_pos (S.β k) n) m
    (fun i x => siteDist x.1 (z i) ≤ S.R k) (cubeSet n U) (cubeSet n V) (cubeSet n N) (hdisj n _ _ hUV)
    (hdisj n _ _ hUN) (hdisj n _ _ hVN) (fun x hx => hz x.1 (mem_cubeSet.1 hx))
    (2 * (C₁ * Real.exp (-(ν * d)))) (by positivity) (by
      intro i W N' hW hWU hWz h1 h2 ρ
      obtain ⟨w, hw⟩ := hW
      have hwU := mem_cubeSet.1 (hWU hw)
      have hQn : cubeInterior w.1 r ∪ cubeBoundary w.1 r ⊆ cube n := fun y hy =>
        hn (Finset.mem_biUnion.2 ⟨w.1, hwU, hy⟩)
      let A : Finset Site := W.map ⟨Subtype.val, Subtype.val_injective⟩
      have hmemA : ∀ v : cube n, v.1 ∈ A ↔ v ∈ W := fun v => by simp [A]
      have hA : ∀ a ∈ A, siteDist a w.1 ≤ 2 * S.R k := by
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 ha
        have h3 := siteDist_le.1 (hWz v hv)
        have h4 := siteDist_le.1 (hWz w hw)
        change siteDist v.1 w.1 ≤ _
        rw [siteDist_le]
        omega
      have hc := h k d ((le_max_left _ _).trans hk) hd w.1 r hr A ⟨w.1, (hmemA w).2 hw⟩ hA
      have hmap : (Finset.univ.filter fun y : ↥(cubeInterior w.1 r ∪ cubeBoundary w.1 r) =>
          y.1 ∈ A).map (cubeEmb hQn) = W := by
        rw [map_cubeEmb hQn A fun y hy => (hA y hy).trans (by omega)]
        ext v
        rw [mem_cubeSet, hmemA]
      rw [← hmap] at h1 ⊢
      refine patch_bound hExt (cubeEmb hQn) (cubeWeight (S.β k) n) (cubeWeight_pos (S.β k) n)
        (fun y z => if Adj y.1 z.1 then S.β k else 0) ?_ ?_ _
        (Finset.univ.filter fun y => y.1 ∈ cubeBoundary w.1 r) ?_ ?_ ?_ (cube_dep (S.β k) hQn) _ N' ?_ h1 h2 _
        hc ρ
      · intro y z
        have : Adj y.1 z.1 ↔ Adj z.1 y.1 := by
          unfold Adj
          rw [abs_sub_comm y.1.1, abs_sub_comm y.1.2.1, abs_sub_comm y.1.2.2]
        simp only [this]
      · intro y z
        split_ifs
        · exact (S.β_mem k).1.le
        · exact le_rfl
      · refine ⟨⟨w.1, mem_cubePiece.2 ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmemA w).2 hw⟩⟩
        exact (hA w.1 ((hmemA w).2 hw)).trans (by omega)
      · have hb : siteDist (w.1.1 + r, w.1.2.1, w.1.2.2) w.1 = r := by simp [siteDist]
        exact ⟨⟨_, mem_cubePiece.2 hb.le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_cubeBoundary.2 hb⟩⟩
      · rw [Finset.disjoint_left]
        intro y hy hy'
        have h3 := hA y.1 (Finset.mem_filter.1 hy).2
        have h4 := mem_cubeBoundary.1 (Finset.mem_filter.1 hy').2
        omega
      · intro y hy
        have h3 := hfar w.1 hwU y.1 (mem_cubeSet.1 hy)
        have h4 : ((siteDist w.1 y.1 : ℤ) : ℝ) ≤ r := by
          rw [siteDist_comm]
          exact_mod_cast mem_cubePiece.1 y.2
        linarith) (fun x => η x.1)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq (by ring)))
  unfold logDep cubeProb
  rw [ratio_cancel _ _ _ _ _ (cubeSum_pos _ n).ne' (PinsAux.margW_pos _ (cubeWeight_pos _ n) _ _).ne'
    (PinsAux.margW_pos _ (cubeWeight_pos _ n) _ _).ne']
  simp only [cubeSet_union]

end

end IsingCompleteness
