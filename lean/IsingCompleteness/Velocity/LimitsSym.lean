-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsGeom

/-!
# Bounded symbols of the velocities

`SB P K S r s A Λ`: the symbol `Λ` of the velocities has derivatives at most `K N * A`, support in the velocities at most `S`, merges points at distance at most `r` and separates points at distance `s`.
At every time `t` such a symbol gives a symbol of the calculus (`SB.isSym`).
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators
open Set Filter

/-- Bounded symbols of the velocities with explicit constants. -/
structure SB (P : CalcParam) (K : ℕ → ℝ) (S r s A : ℝ) {I J : Idx} (Λ : Sym I J) : Prop where
  amp : 0 ≤ A
  pos : ∀ N, 0 ≤ K N
  perm : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Λ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Λ w z n o t l
  smooth : ∀ w z n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Λ w z n o t) (RS P n)
  bound : ∀ N w z n o t, ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (Λ w z n o t) l‖ ≤ K N * A
  supp : ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S
  merge : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n →
    (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ r) → Λ w z n (o ∘ π) (t ∘ π) l = Λ w z n' o t l'
  occupied : ∀ w z n o t l, Λ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t
  sep : ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t l ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → s ≤ ‖(l c).2.2 - (l c').2.2‖

/-- Symbols of the velocities with some room in the distances. -/
def VS (P : CalcParam) {I J : Idx} (Λ : Sym I J) : Prop := ∃ (K : ℕ → ℝ) (S r s : ℝ), P.ε₀ < r ∧ r < s ∧ P.ε₂ < s ∧ SB P K S r s 1 Λ

section
variable {P : CalcParam} {I J J' : Idx} {K K' : ℕ → ℝ} {S S' r r' s s' A A' : ℝ} {Λ Λ' : Sym I J}

theorem SB.mono (h : SB P K S r s A Λ) (hK : ∀ N, K N ≤ K' N) (hS : S ≤ S') (hr : r' ≤ r) (hs : s' ≤ s) (hA : A ≤ A') : SB P K' S' r' s' A' Λ where
  amp := h.amp.trans hA
  pos N := (h.pos N).trans (hK N)
  perm := h.perm
  smooth := h.smooth
  bound N w z n o t l hl := (h.bound N w z n o t l hl).trans (mul_le_mul (hK N) hA h.amp ((h.pos N).trans (hK N)))
  supp w z n o t l hl h0 c := (h.supp w z n o t l hl h0 c).trans hS
  merge w z n n' π o t l l' hπ hm hl hd := h.merge w z n n' π o t l l' hπ hm hl fun c c' hc => (hd c c' hc).trans hr
  occupied := h.occupied
  sep w z n o t l hl h0 c c' hc := hs.trans (h.sep w z n o t l hl h0 c c' hc)

theorem SB.cb (h : SB P K S r s A Λ) (w z n o t) : CB (Λ w z n o t) (RS P n) :=
  ⟨h.smooth w z n o t, fun N => ⟨K N * A, fun l hl => h.bound N w z n o t l hl⟩⟩

theorem SB.norm_le (h : SB P K S r s A Λ) (w z n o t) {l : Fin n → Pt} (hl : l ∈ RS P n) : ‖Λ w z n o t l‖ ≤ K 0 * A := by
  have := h.bound 0 w z n o t l hl
  rwa [norm_iteratedFDeriv_zero] at this

theorem SB.add (h : SB P K S r s A Λ) (h' : SB P K' S r s A Λ') : SB P (fun N => K N + K' N) S r s A (fun w z n o t l => Λ w z n o t l + Λ' w z n o t l) where
  amp := h.amp
  pos N := add_nonneg (h.pos N) (h'.pos N)
  perm w z n π o t l := by rw [h.perm, h'.perm]
  smooth w z n o t := (h.smooth w z n o t).add (h'.smooth w z n o t)
  bound N w z n o t l hl := by
    have h1 := ((h.smooth w z n o t).contDiffAt (rs_open.mem_nhds hl)).of_le (m := N) (by exact_mod_cast le_top)
    have h2 := ((h'.smooth w z n o t).contDiffAt (rs_open.mem_nhds hl)).of_le (m := N) (by exact_mod_cast le_top)
    rw [fun_iteratedFDeriv_add_apply h1 h2, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.bound N w z n o t l hl) (h'.bound N w z n o t l hl))
  supp w z n o t l hl h0 c := by
    by_cases h1 : Λ w z n o t l = 0
    · rw [h1, zero_add] at h0
      exact h'.supp w z n o t l hl h0 c
    · exact h.supp w z n o t l hl h1 c
  merge w z n n' π o t l l' hπ hm hl hd := by rw [h.merge w z n n' π o t l l' hπ hm hl hd, h'.merge w z n n' π o t l l' hπ hm hl hd]
  occupied w z n o t l h0 := by
    by_cases h1 : Λ w z n o t l = 0
    · rw [h1, zero_add] at h0
      exact h'.occupied w z n o t l h0
    · exact h.occupied w z n o t l h1
  sep w z n o t l hl h0 c c' hc := by
    by_cases h1 : Λ w z n o t l = 0
    · rw [h1, zero_add] at h0
      exact h'.sep w z n o t l hl h0 c c' hc
    · exact h.sep w z n o t l hl h1 c c' hc

theorem SB.smul (h : SB P K S r s A Λ) (a : ℂ) : SB P K S r s (‖a‖ * A) (fun w z n o t l => a * Λ w z n o t l) where
  amp := mul_nonneg (norm_nonneg _) h.amp
  pos := h.pos
  perm w z n π o t l := by rw [h.perm]
  smooth w z n o t := contDiffOn_const.mul (h.smooth w z n o t)
  bound N w z n o t l hl := by
    have h1 := ((h.smooth w z n o t).contDiffAt (rs_open.mem_nhds hl)).of_le (m := N) (by exact_mod_cast le_top)
    have h2 := (((ContinuousLinearMap.mul ℝ ℂ a).norm_iteratedFDeriv_comp_left h1 le_rfl).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ a) (norm_nonneg _)))
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (h.bound N w z n o t l hl) (norm_nonneg a)
    linarith
  supp w z n o t l hl h0 c := h.supp w z n o t l hl (right_ne_zero_of_mul h0) c
  merge w z n n' π o t l l' hπ hm hl hd := by rw [h.merge w z n n' π o t l l' hπ hm hl hd]
  occupied w z n o t l h0 := h.occupied w z n o t l (right_ne_zero_of_mul h0)
  sep w z n o t l hl h0 c c' hc := h.sep w z n o t l hl (right_ne_zero_of_mul h0) c c' hc

theorem SB.adj (h : SB P K S r s A Λ) : SB P K S r s A Λ.adj where
  amp := h.amp
  pos := h.pos
  perm z w n π t o l := congrArg star (h.perm w z n π o t l)
  smooth z w n t o := Complex.conjCLE.contDiff.comp_contDiffOn (h.smooth w z n o t)
  bound N z w n t o l hl := by
    have h1 := Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (Λ w z n o t) l N
    exact h1.trans_le (h.bound N w z n o t l hl)
  supp z w n t o l hl h0 c := h.supp w z n o t l hl (fun h1 => h0 (by simp only [Sym.adj, h1, star_zero])) c
  merge z w n n' π t o l l' hπ hm hl hd := congrArg star (h.merge w z n n' π o t l l' hπ hm hl hd)
  occupied z w n t o l h0 := (h.occupied w z n o t l fun h1 => h0 (by simp only [Sym.adj, h1, star_zero])).symm
  sep z w n t o l hl h0 c c' hc := h.sep w z n o t l hl (fun h1 => h0 (by simp only [Sym.adj, h1, star_zero])) c c' fun h2 => hc h2.symm

theorem VS.adj (h : VS P Λ) : VS P Λ.adj := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  exact ⟨K, S, r, s, h1, h2, h3, h4.adj⟩

/-- Two symbols have common constants. -/
theorem VS.common {I' J' : Idx} {Λ' : Sym I' J'} (h : VS P Λ) (h' : VS P Λ') :
    ∃ (K : ℕ → ℝ) (S r s : ℝ), P.ε₀ < r ∧ r < s ∧ P.ε₂ < s ∧ SB P K S r s 1 Λ ∧ SB P K S r s 1 Λ' := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  obtain ⟨K', S', r', s', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun N => max (K N) (K' N), max S S', min r r', min s s', lt_min h1 h1', min_lt_min h2 h2', lt_min h3 h3', ?_, ?_⟩
  · exact h4.mono (fun N => le_max_left _ _) (le_max_left _ _) (min_le_left _ _) (min_le_left _ _) le_rfl
  · exact h4'.mono (fun N => le_max_right _ _) (le_max_right _ _) (min_le_right _ _) (min_le_right _ _) le_rfl

theorem VS.add (h : VS P Λ) (h' : VS P Λ') : VS P (fun w z n o t l => Λ w z n o t l + Λ' w z n o t l) := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4, h5⟩ := h.common h'
  exact ⟨_, S, r, s, h1, h2, h3, h4.add h5⟩

theorem VS.smul (h : VS P Λ) (a : ℂ) : VS P (fun w z n o t l => a * Λ w z n o t l) := by
  obtain ⟨K, S, r, s, h1, h2, h3, h4⟩ := h
  have h5 := h4.smul a
  refine ⟨fun N => K N * (‖a‖ + 1), S, r, s, h1, h2, h3, { h5 with amp := zero_le_one, pos := fun N => mul_nonneg (h4.pos N) (by positivity), bound := fun N w z n o t l hl => (h5.bound N w z n o t l hl).trans ?_ }⟩
  have := h4.pos N
  nlinarith [norm_nonneg a]

/-! ### Uniform constants -/

/-- Constants for finitely many labels and numbers of points can be replaced by one constant. -/
theorem unif [Finite I.W] [Finite J.W] (p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → (Fin n → Pt) → ℝ → Prop)
    (hmono : ∀ w z n o t l C C', C ≤ C' → p w z n o t l C → p w z n o t l C') (h : ∀ w z n o t, ∃ C : ℝ, ∀ l ∈ RS P n, p w z n o t l C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z n o t, ∀ l ∈ RS P n, p w z n o t l C := by
  choose C hC using h
  let X : Type := Σ (w : I.W) (z : J.W) (n : Fin (nmax P + 1)), (Fin n → I.ι w) × (Fin n → J.ι z)
  let g : X → ℝ := fun x => C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  obtain ⟨B, hB⟩ := (Set.finite_range g).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun w z n o t l hl => ?_⟩
  have hn : n < nmax P + 1 := Nat.lt_succ_of_le (rs_card' hl)
  have h1 : C w z n o t ≤ B := hB ⟨(⟨w, z, ⟨n, hn⟩, o, t⟩ : X), rfl⟩
  exact hmono w z n o t l _ _ (h1.trans (le_max_left _ _)) (hC w z n o t l hl)

/-- A symbol with bounded derivatives for all labels has uniform constants. -/
theorem sb_of [Finite I.W] [Finite J.W] (perm : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Λ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Λ w z n o t l) (cb : ∀ w z n o t, CB (Λ w z n o t) (RS P n))
    (supp : ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ S)
    (merge : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' → l ∈ RS P n →
      (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ r) → Λ w z n (o ∘ π) (t ∘ π) l = Λ w z n' o t l')
    (occupied : ∀ w z n o t l, Λ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t)
    (sep : ∀ w z n o t, ∀ l ∈ RS P n, Λ w z n o t l ≠ 0 → ∀ c c', ¬(o c = o c' ↔ t c = t c') → s ≤ ‖(l c).2.2 - (l c').2.2‖) :
    ∃ K, SB P K S r s 1 Λ := by
  have h1 : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ w z n o t, ∀ l ∈ RS P n, ‖iteratedFDeriv ℝ N (Λ w z n o t) l‖ ≤ C := fun N =>
    unif (P := P) (fun w z n o t l C => ‖iteratedFDeriv ℝ N (Λ w z n o t) l‖ ≤ C) (fun _ _ _ _ _ _ _ _ h h' => h'.trans h) fun w z n o t => (cb w z n o t).2 N
  choose K hK0 hK using h1
  exact ⟨K, zero_le_one, hK0, perm, fun w z n o t => (cb w z n o t).1, fun N w z n o t l hl => by rw [mul_one]; exact hK N w z n o t l hl, supp, merge, occupied, sep⟩

/-! ### Symbols of the calculus -/

/-- Positions divided by the time. -/
noncomputable def scl (t : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, t⁻¹ • (l c).2.2)

theorem scl_mem_iff {n : ℕ} {t : ℝ} {l : Fin n → Pt} : scl t l ∈ RS P n ↔ l ∈ RS P n := Iff.rfl

/-- The scaling of the positions in the increments. -/
noncomputable def sclD (a : ℝ) (n : ℕ) : (Fin n → Pt) →L[ℝ] (Fin n → Pt) :=
  ContinuousLinearMap.pi fun c => ((ContinuousLinearMap.fst ℝ ℝ (Graf.V2 × Graf.V2)).prod
    (((ContinuousLinearMap.fst ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2))).prod
      (a • (ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp (ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2))))).comp (ContinuousLinearMap.proj c)

theorem sclD_apply (a : ℝ) (n : ℕ) (u : Fin n → Pt) (c : Fin n) : sclD a n u c = ((u c).1, (u c).2.1, a • (u c).2.2) := rfl

theorem sclD_norm {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (n : ℕ) : ‖sclD a n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  rw [sclD_apply]
  refine le_trans ?_ (norm_le_pi_norm u c)
  have h2 : ‖a • (u c).2.2‖ ≤ ‖(u c).2.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max le_rfl (max_le_max le_rfl h2)

theorem symDeriv_scaled {n : ℕ} {f : (Fin n → Pt) → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (RS P n)) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hLt : L ≤ t) (N : ℕ)
    {l : Fin n → Pt} (hl : l ∈ RS P n) : symDeriv L N (fun l => f (scl t l)) l ≤ ‖iteratedFDeriv ℝ N f (scl t l)‖ := by
  have h1 : (fun u => f (scl t (movePts L l u))) = fun u => f (scl t l + sclD (L / t) n u) := by
    funext u
    congr 1
    funext c
    simp only [scl, movePts, Pi.add_apply, sclD_apply, Prod.mk_add_mk, smul_add, smul_smul]
    congr 3
    rw [div_eq_inv_mul]
  rw [symDeriv, h1]
  exact norm_iteratedFDeriv_affine_le rs_open hf _ (sclD_norm (div_nonneg hL ht.le) ((div_le_one ht).2 hLt) n) (scl_mem_iff.2 hl) N

theorem scl_diff {n : ℕ} {t : ℝ} (ht : 0 < t) (l : Fin n → Pt) (c c' : Fin n) : ‖(scl t l c).2.2 - (scl t l c').2.2‖ = ‖(l c).2.2 - (l c').2.2‖ / t := by
  change ‖t⁻¹ • (l c).2.2 - t⁻¹ • (l c').2.2‖ = _
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul]

theorem scl_merged {n n' : ℕ} {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (h : MergedPts π l l') (t : ℝ) : MergedPts π (scl t l) (scl t l') := by
  intro j
  obtain ⟨h1, h2, h3⟩ := h j
  refine ⟨h1, h2, ?_⟩
  simp only [scl, smul_comm _ t⁻¹]
  rw [h3, Finset.smul_sum]

/-- **Symbols of the velocities are symbols of the calculus** at every time `t` and at every scale `L ≤ t`. -/
theorem SB.isSym [Finite I.W] [Finite J.W] (P : CalcParam) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (K : ℕ → ℝ) (S r s A : ℝ) (Λ : Sym I J), SB P K S r s A Λ → P.ε₀ ≤ r → P.ε₂ ≤ s → ∀ L t : ℝ, 1 ≤ L → L ≤ t →
    IsSym P (fun N => M * K N) L A (Λ.scaled t) ∧ Flat P (fun N => M * K N) L A (Λ.scaled t) := by
  classical
  have := Fintype.ofFinite I.W
  have := Fintype.ofFinite J.W
  let a : ℝ := ∑ w : I.W, ((Fintype.card (I.ι w) : ℝ) + 1) ^ nmax P
  let b : ℝ := ∑ z : J.W, ((Fintype.card (J.ι z) : ℝ) + 1) ^ nmax P
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => by positivity
  have hcard : ∀ (κ : Type) [Fintype κ] (n : ℕ), n ≤ nmax P → (Fintype.card (Fin n → κ) : ℝ) ≤ ((Fintype.card κ : ℝ) + 1) ^ nmax P := fun κ _ n hn => by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    calc (Fintype.card κ : ℝ) ^ n ≤ ((Fintype.card κ : ℝ) + 1) ^ n := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]) hn
  refine ⟨a + b + 1, by linarith, fun K S r s A Λ h hr hs L t hL hLt => ?_⟩
  have ht : 0 < t := by linarith
  have hKA : ∀ N, 0 ≤ K N * A := fun N => mul_nonneg (h.pos N) h.amp
  have hd : ∀ N w z n o u, ∀ l ∈ RS P n, symDeriv L N (Λ.scaled t w z n o u) l ≤ K N * A := fun N w z n o u l hl =>
    (symDeriv_scaled (h.smooth w z n o u) (by linarith) ht hLt N hl).trans (h.bound N w z n o u _ (scl_mem_iff.2 hl))
  have h0 : ∀ N w z n o u l, 0 ≤ symDeriv L N (Λ.scaled t w z n o u) l := fun N w z n o u l => norm_nonneg _
  have hrow : ∀ N w n o l, Room P.m P.Y (1 / 6) l → ∀ s : Finset J.W, ∑ z ∈ s, ∑ u, symDeriv L N (Λ.scaled t w z n o u) l ≤ (a + b + 1) * K N * A := by
    intro N w n o l hl s
    calc ∑ z ∈ s, ∑ u, symDeriv L N (Λ.scaled t w z n o u) l ≤ ∑ z : J.W, ∑ u, symDeriv L N (Λ.scaled t w z n o u) l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun z _ _ => Finset.sum_nonneg fun u _ => h0 N w z n o u l
      _ ≤ ∑ z : J.W, ((Fintype.card (J.ι z) : ℝ) + 1) ^ nmax P * (K N * A) := by
          refine Finset.sum_le_sum fun z _ => ?_
          refine (Finset.sum_le_card_nsmul Finset.univ _ (K N * A) fun u _ => hd N w z n o u l hl).trans ?_
          rw [nsmul_eq_mul, Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hcard (J.ι z) n (rs_card' hl)) (hKA N)
      _ = b * (K N * A) := by rw [← Finset.sum_mul]
      _ ≤ (a + b + 1) * K N * A := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (hKA N)
  have hcol : ∀ N z n u l, Room P.m P.Y (1 / 6) l → ∀ s : Finset I.W, ∑ w ∈ s, ∑ o, symDeriv L N (Λ.scaled t w z n o u) l ≤ (a + b + 1) * K N * A := by
    intro N z n u l hl s
    calc ∑ w ∈ s, ∑ o, symDeriv L N (Λ.scaled t w z n o u) l ≤ ∑ w : I.W, ∑ o, symDeriv L N (Λ.scaled t w z n o u) l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun w _ _ => Finset.sum_nonneg fun o _ => h0 N w z n o u l
      _ ≤ ∑ w : I.W, ((Fintype.card (I.ι w) : ℝ) + 1) ^ nmax P * (K N * A) := by
          refine Finset.sum_le_sum fun w _ => ?_
          refine (Finset.sum_le_card_nsmul Finset.univ _ (K N * A) fun o _ => hd N w z n o u l hl).trans ?_
          rw [nsmul_eq_mul, Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hcard (I.ι w) n (rs_card' hl)) (hKA N)
      _ = a * (K N * A) := by rw [← Finset.sum_mul]
      _ ≤ (a + b + 1) * K N * A := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (hKA N)
  have hLN : ∀ N : ℕ, (1 : ℝ) ≤ L ^ (P.δ * N) := fun N => Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
  have hMK : ∀ N, 0 ≤ (a + b + 1) * K N * A := fun N => by
    rw [mul_assoc]
    exact mul_nonneg (by linarith) (hKA N)
  refine ⟨?_, hrow, hcol⟩
  refine { scale_pos := by linarith, amp := h.amp, perm := ?_, smooth := ?_, row := ?_, col := ?_, merge := ?_, occupied := ?_, sep := ?_ }
  · intro w z n π o u l
    exact h.perm w z n π o u (scl t l)
  · intro w z n o u
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun l : Fin n → Pt => scl t l) := by
      have : (fun l : Fin n → Pt => scl t l) = sclD t⁻¹ n := rfl
      rw [this]
      exact (sclD t⁻¹ n).contDiff
    exact (h.smooth w z n o u).comp h1.contDiffOn fun l hl => hl
  · intro N w n o l hl s
    exact (hrow N w n o l hl s).trans (le_mul_of_one_le_right (hMK N) (hLN N))
  · intro N z n u l hl s
    exact (hcol N z n u l hl s).trans (le_mul_of_one_le_right (hMK N) (hLN N))
  · intro w z n n' π o u l l' hπ hm hl hdd
    refine h.merge w z n n' π o u _ _ hπ (scl_merged hm t) (scl_mem_iff.2 hl) fun c c' hc => ?_
    change ‖(scl t l c).2.2 - (scl t l c').2.2‖ ≤ r
    rw [scl_diff ht, div_le_iff₀ ht]
    calc _ ≤ P.ε₀ * L := hdd c c' hc
      _ ≤ r * t := mul_le_mul hr hLt (by linarith) (P.ε₀_pos.le.trans hr)
  · intro w z n o u l h1
    exact h.occupied w z n o u _ h1
  · intro w z n o u l hl h1 c c' hc
    have h2 := h.sep w z n o u _ (scl_mem_iff.2 hl) h1 c c' hc
    rw [scl_diff ht, le_div_iff₀ ht] at h2
    have h3 : 0 ≤ P.ε₂ := by linarith [P.ε₀_pos, P.ε₀_small]
    calc P.ε₂ * L ≤ s * t := mul_le_mul hs hLt (by linarith) (h3.trans hs)
      _ ≤ _ := h2

end

end IsingCompleteness.Vel
