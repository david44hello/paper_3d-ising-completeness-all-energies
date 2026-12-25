-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinBase

/-!
# Real functions of a configuration that may depend on the factors

`LF m Y M s L A f`: the function `f` of the component, the labels and the configuration has the bounds and the merging property of `Virial.RF`. `dl I f` is the diagonal symbol. The rules for the quadratic forms
(norm, linearity, positivity, change of the scale) are those of `Slow/VirialCalc.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

/-- Functions of the component, the labels and the configuration. -/
abbrev LabF (I : Idx) := ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℝ

/-- Uniform bounds and merging for functions that may depend on the labels. -/
structure LF (m Y : ℝ) (M : ℕ → ℝ) (s L A : ℝ) {I : Idx} (f : LabF I) : Prop where
  nn : ∀ N, 0 ≤ M N
  amp : 0 ≤ A
  perm : ∀ w n (π : Equiv.Perm (Fin n)) (o : Fin n → I.ι w) l, f w n (o ∘ π) (l ∘ π) = f w n o l
  db : ∀ w n (o : Fin n → I.ι w) l, Adm m Y l → DB (fun N => M N * A) (fun u => f w n o (movePts L l u)) 0
  merge : ∀ w n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) l l', Function.Surjective π → MergedPts π l l' → Adm m Y l → (∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ s * L) → f w n (o ∘ π) l = f w n' o l'

section
variable {m Y : ℝ} {M M' : ℕ → ℝ} {s s' L L' A A' : ℝ} {I : Idx} {f g : LabF I}

theorem LF.of_RF {f : ∀ n, (Fin n → Pt) → ℝ} (h : Virial.RF m Y M s L A f) (I : Idx) : LF m Y M s L A (I := I) fun _ n _ l => f n l :=
  ⟨h.nn, h.amp, fun _ n π _ l => h.perm n π l, fun _ n _ l hl => h.db n l hl, fun _ n n' π _ l l' hπ hM hl hd => h.merge n n' π l l' hπ hM hl hd⟩

theorem LF.mono (h : LF m Y M s L A f) (hM : ∀ N, M N ≤ M' N) (hs : s' ≤ s) (hL : 0 ≤ L) (hA : A ≤ A') : LF m Y M' s' L A' f :=
  ⟨fun N => (h.nn N).trans (hM N), h.amp.trans hA, h.perm, fun w n o l hl => (h.db w n o l hl).mono fun N => mul_le_mul (hM N) hA h.amp ((h.nn N).trans (hM N)),
    fun w n n' π o l l' hπ hM hl hd => h.merge w n n' π o l l' hπ hM hl fun i j hij => (hd i j hij).trans (by gcongr)⟩

theorem LF.add (h : LF m Y M s L A f) (h' : LF m Y M s L A' g) : LF m Y M s L (A + A') (fun w n o l => f w n o l + g w n o l) :=
  ⟨h.nn, add_nonneg h.amp h'.amp, fun w n π o l => by rw [h.perm, h'.perm], fun w n o l hl => ((h.db w n o l hl).add (h'.db w n o l hl)).mono fun N => by rw [mul_add],
    fun w n n' π o l l' hπ hM hl hd => by rw [h.merge w n n' π o l l' hπ hM hl hd, h'.merge w n n' π o l l' hπ hM hl hd]⟩

theorem LF.smul (h : LF m Y M s L A f) (a : ℝ) : LF m Y M s L (|a| * A) (fun w n o l => a * f w n o l) :=
  ⟨h.nn, mul_nonneg (abs_nonneg a) h.amp, fun w n π o l => by rw [h.perm], fun w n o l hl => (Virial.db_const_mul a (h.db w n o l hl)).mono fun N => le_of_eq (by ring),
    fun w n n' π o l l' hπ hM hl hd => by rw [h.merge w n n' π o l l' hπ hM hl hd]⟩

/-- A bound at the scale `L'` is a bound at every smaller scale. -/
theorem LF.scale (h : LF m Y M s L' A f) (hs : 0 ≤ s) (hL : 0 < L) (hL' : L ≤ L') : LF m Y M s L A f :=
  ⟨h.nn, h.amp, h.perm, fun w n o l hl => Virial.db_rescale hL hL' (h.db w n o l hl), fun w n n' π o l l' hπ hM hl hd => h.merge w n n' π o l l' hπ hM hl fun i j hij => (hd i j hij).trans (by gcongr)⟩

end

/-- The diagonal symbol of a function that may depend on the labels. -/
noncomputable def dl (I : Idx) (f : LabF I) : Sym I I := Sym.diag (I := I) fun w n o l => ((f w n o l : ℝ) : ℂ)

theorem dl_add (I : Idx) (f g : LabF I) : dl I (fun w n o l => f w n o l + g w n o l) = fun w z n o t l => dl I f w z n o t l + dl I g w z n o t l := by
  funext w z n o t l
  simp only [dl, Sym.diag]
  split_ifs <;> simp

theorem dl_smul (I : Idx) (a : ℝ) (f : LabF I) : dl I (fun w n o l => a * f w n o l) = fun w z n o t l => (a : ℂ) * dl I f w z n o t l := by
  funext w z n o t l
  simp only [dl, Sym.diag]
  split_ifs <;> simp

section
variable {P : CalcParam} {K : ℕ → ℝ} {s L A : ℝ} {I : Idx} {f : LabF I}

theorem LF.symDeriv_le (h : LF P.m P.Y K s L A f) (hL : 1 ≤ L) (N : ℕ) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) :
    symDeriv L N (fun l => ((f w n o l : ℝ) : ℂ)) l ≤ K N * A * L ^ (P.δ * N) :=
  ((h.db w n o l (Room.adm P.m_pos P.Y_large hl)).ofReal.2 N).trans
    (le_mul_of_one_le_right (mul_nonneg (h.nn N) h.amp) (Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))))

theorem LF.smoothAt (h : LF P.m P.Y K s L A f) (hL : 1 ≤ L) (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) (hl : Room P.m P.Y (1 / 6) l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun l => ((f w n o l : ℝ) : ℂ)) l :=
  contDiffAt_of_movePts (F := fun l => ((f w n o l : ℝ) : ℂ)) (L := L) (by linarith : (0 : ℝ) < L).ne' (h.db w n o l (Room.adm P.m_pos P.Y_large hl)).ofReal.1

/-- **The diagonal symbols are symbols.** -/
theorem LF.isSym (h : LF P.m P.Y K s L A f) (hs : P.ε₀ ≤ s) (hL : 1 ≤ L) : IsSym P K L A (dl I f) := by
  classical
  have hL0 : 0 < L := by linarith
  have h0 : ∀ N : ℕ, 0 ≤ K N * A * L ^ (P.δ * N) := fun N => mul_nonneg (mul_nonneg (h.nn N) h.amp) (Real.rpow_nonneg hL0.le _)
  have h1 : ∀ (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z), ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ ∧ dl I f w z n o t = fun l => ((f w n o l : ℝ) : ℂ)) ∨ dl I f w z n o t = fun _ => 0 := fun w z n o t => by
    by_cases h2 : ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o
    · obtain ⟨h3, ho⟩ := h2
      obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
      obtain rfl := eq_of_heq h4
      exact Or.inl ⟨rfl, funext fun l => diag_self _ w o ho l⟩
    · exact Or.inr (funext fun l => by_contra fun h3 => h2 (diag_ne h3))
  have h2 : ∀ (N n : ℕ) (l : Fin n → Pt), symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := fun N n l => symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)
  have h3 : ∀ {α : Type} (T : Finset α) (g : α → ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ T, g x ≤ B) → (∀ x ∈ T, ∀ y ∈ T, g x ≠ 0 → g y ≠ 0 → x = y) → ∑ x ∈ T, g x ≤ B := fun T g B hB hg hu => by
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ B fun x hx => hg x (Finset.mem_filter.1 hx).1).trans ?_
    have h4 : (T.filter fun x => g x ≠ 0).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => hu x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hB (by exact_mod_cast h4)
  have hd : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, Room P.m P.Y (1 / 6) l → symDeriv L N (dl I f w z n o t) l ≤ K N * A * L ^ (P.δ * N) := fun N w z n o t l hl => by
    rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact h.symDeriv_le hL N w n o l hl
    · rw [h4, h2]; exact h0 N
  have hu : ∀ (N : ℕ) (w z : I.W) n (o : Fin n → I.ι w) (t : Fin n → I.ι z) l, symDeriv L N (dl I f w z n o t) l ≠ 0 → (⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩ := fun N w z n o t l h5 => by
    rcases h1 w z n o t with ⟨h4, -⟩ | h4
    · exact h4
    · rw [h4, h2] at h5; exact absurd rfl h5
  have hiff : ∀ {n n' : ℕ} {π : Fin n → Fin n'} (_ : Function.Surjective π) (w z : I.W) (o : Fin n' → I.ι w) (t : Fin n' → I.ι z) (l : Fin n → Pt) (l' : Fin n' → Pt), f w n (o ∘ π) l = f w n' o l' →
      dl I f w z n (o ∘ π) (t ∘ π) l = dl I f w z n' o t l' := fun {n n' π} hπ w z o t l l' he => by
    unfold dl Sym.diag
    by_cases hw : w = z
    · subst hw
      rw [dite_eq_left rfl, dite_eq_left rfl]
      have h5 : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) :=
        and_congr ⟨fun e => hπ.injective_comp_right e, fun e => by rw [e]⟩ ⟨fun e => Function.Surjective.of_comp e, fun e => e.comp hπ⟩
      simp only [h5, he]
    · rw [dite_eq_right hw, dite_eq_right hw]
  refine ⟨hL0, h.amp, fun w z n π o t l => hiff π.surjective w z o t _ _ (h.perm w n π o l), fun w z n o t => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd' => hiff hπ w z o t _ _
    (h.merge w n n' π o l l' hπ hM (Room.adm P.m_pos P.Y_large hl) fun i j hij => (hd' i j hij).trans (by gcongr)), fun w z n o t l h5 => ?_, fun w z n o t l hl h5 i j hij => ?_⟩
  · rcases h1 w z n o t with ⟨-, h4⟩ | h4
    · rw [h4]; exact fun l hl => (h.smoothAt hL w n o l hl).contDiffWithinAt
    · rw [h4]; exact contDiffOn_const
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N) (fun x _ => hd N w x.1 n o x.2 l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).symm.trans (hu N _ _ _ _ _ _ hy)
  · rw [Finset.sum_sigma']
    exact h3 _ _ _ (h0 N) (fun x _ => hd N x.1 z n x.2 t l hl) fun x _ y _ hx hy => (hu N _ _ _ _ _ _ hx).trans (hu N _ _ _ _ _ _ hy).symm
  · obtain ⟨h6, h7⟩ := diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact ⟨h7, h7⟩
  · obtain ⟨h6, h7⟩ := diag_ne h5
    obtain ⟨rfl, h8⟩ := Sigma.mk.inj_iff.1 h6
    obtain rfl := eq_of_heq h8
    exact absurd Iff.rfl hij

theorem dl_sum (I : Idx) (f : LabF I) (z : I.W) (n : ℕ) (t : Fin n → I.ι z) (l : Fin n → Pt) (X : Finset I.W) (a : ∀ w : I.W, (Fin n → I.ι w) → ℂ) :
    ∑ w ∈ X, ∑ o, dl I f w z n o t l * a w o = by classical exact if z ∈ X ∧ Function.Surjective t then (f z n t l : ℂ) * a z t else 0 := by
  classical
  have h1 : ∀ w ∈ X, w ≠ z → ∑ o, dl I f w z n o t l * a w o = 0 := fun w _ hw => Finset.sum_eq_zero fun o _ => by
    simp only [dl, Sym.diag, dite_eq_right hw, zero_mul]
  have h2 : ∑ o, dl I f z z n o t l * a z o = if Function.Surjective t then (f z n t l : ℂ) * a z t else 0 := by
    rw [Finset.sum_eq_single t]
    · by_cases ht : Function.Surjective t
      · simp [dl, Sym.diag, ht]
      · simp [dl, Sym.diag, ht]
    · intro o _ ho
      simp [dl, Sym.diag, ho]
    · exact fun h => absurd (Finset.mem_univ _) h
  by_cases hz : z ∈ X
  · rw [Finset.sum_eq_single z h1 fun h => absurd hz h, h2]
    simp [hz]
  · rw [Finset.sum_eq_zero fun w hw => h1 w hw fun e => hz (e ▸ hw)]
    simp [hz]

theorem dl_nonneg (I : Idx) {f : LabF I} (h : ∀ w n (o : Fin n → I.ι w) l, Adm P.m P.Y l → Function.Surjective o → 0 ≤ f w n o l) : (dl I f).Nonneg P := by
  classical
  intro n l hl X a
  have hadm := Room.adm P.m_pos P.Y_large hl
  have h1 : ∀ z (t : Fin n → I.ι z), ∑ w ∈ X, ∑ o, star (a z t) * dl I f w z n o t l * a w o = star (a z t) * ∑ w ∈ X, ∑ o, dl I f w z n o t l * a w o := fun z t => by
    simp only [Finset.mul_sum, mul_assoc]
  simp only [h1, dl_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => ?_
  split_ifs with hzt
  · have hf := h z n t l hadm hzt.2
    have h2 : star (a z t) * ((f z n t l : ℂ) * a z t) = ((f z n t l * ‖a z t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm]
      have : star (a z t) * a z t = ((‖a z t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [this]; push_cast; rfl
    rw [h2, Complex.ofReal_re]
    positivity
  · simp

end

/-! ### The forms -/

section
variable {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- Bounds of the operators. -/
theorem exists_norm (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (A : ℝ) (f : LabF I), LF P.m P.Y K s L A f → IsCell L B → ‖𝒞.op L B (dl I f)‖ ≤ D * A := by
  obtain ⟨C, L₀, h⟩ := 𝒞.norm_le K
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|K 0| + |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL I B A f hf hB => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hsym := hf.isSym hs hL1
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) I I (dl I f) A _ B hsym hB (h1 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) I B _ hB) hsym.supLE
  have h3 : L ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [P.δ_pos])
  have h4 : 0 ≤ L ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  have hA := hf.amp
  calc _ ≤ _ := h2
    _ ≤ |K 0| * A + |C| * A * 1 := by
      gcongr
      exact le_abs_self _
    _ = _ := by ring

/-- The forms are linear in the function. -/
theorem exists_linear (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : LabF I), LF P.m P.Y K s L A f → LF P.m P.Y K s L A' g → IsCell L B →
    qf (𝒞.op L B (dl I fun w n o l => f w n o l + g w n o l)) x = qf (𝒞.op L B (dl I f)) x + qf (𝒞.op L B (dl I g)) x ∧ ∀ a : ℝ, qf (𝒞.op L B (dl I fun w n o l => a * f w n o l)) x = a * qf (𝒞.op L B (dl I f)) x := by
  obtain ⟨L₀, h⟩ := 𝒞.add K
  obtain ⟨L₂, h2⟩ := 𝒞.smul K
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨max 1 (max L₀ (max L₁ L₂)), le_max_left _ _, fun L hL I B x A A' f g hf hg hB => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL1' : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  constructor
  · rw [dl_add, h L hL0 B (dl I f) (dl I g) A A' (hf.isSym hs hL1) (hg.isSym hs hL1) hB (h1 L hL1' I B _ hB) (h1 L hL1' I B _ hB), qf_add]
  · intro a
    rw [dl_smul, h2 L hL2 B (a : ℂ) (dl I f) A (hf.isSym hs hL1) hB (h1 L hL1' I B _ hB), qf_smul]

/-- `Calculus.scale` for symbols that are tame at all scales between the two; so the proofs below do not depend on the scales at which the interface asks for this. -/
theorem calc_scale (K : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (L' : ℝ) (I J : Idx) (Ψ : Sym I J) (A : ℝ) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) →
    IsSym P K L A Ψ → IsSym P K L' A Ψ → IsCell L B → (∀ M, L ≤ M → M ≤ L' → Tame P 𝒞.r₀ M B Ψ) → Y' ≤ P.Y → IsState Em ρ L Y' q B v → ‖𝒞.op L' B Ψ v - 𝒞.op L B Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C, L₀, h⟩ := 𝒞.scale K ρ hρ N
  refine ⟨C, L₀, fun L hL L' I J Ψ A B v Y' q h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  first
    | exact h L hL L' I J Ψ A B v Y' q h1 h2 h3 h4 h5 h6 h7 h8
    | exact h L hL L' I J Ψ A B v Y' q h1 h2 h3 h4 h5 (h6 L le_rfl h1) (h6 L' h1 le_rfl) h7 h8

/-- Change of the scale. -/
theorem exists_scale (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (L' : ℝ) (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : LabF I), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) →
    LF P.m P.Y K s L' A f → IsCell L B → IsState Em ρ L (P.Y / 2) 4 B x → |qf (𝒞.op L' B (dl I f)) x - qf (𝒞.op L B (dl I f)) x| ≤ D * A / L := by
  obtain ⟨C, L₀, h⟩ := calc_scale 𝒞 K ρ hρ 1
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨16 * |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL L' I B x A f hLL hLe hf hB hx => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hY := P.m_pos.trans_le P.Y_large
  have hf' := hf.scale (P.ε₀_pos.le.trans hs) (by linarith) hLL
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) L' I I (dl I f) A B x (P.Y / 2) 4 hLL hLe (hf'.isSym hs hL1) (hf.isSym hs (hL1.trans hLL)) hB
    (fun M hM _ => h1 M (((le_max_right _ _).trans ((le_max_right _ _).trans hL)).trans hM) I B _ (Virial.cell_mono hB (by linarith) hM)) (by linarith) hx
  have h3 : L ^ (-((1 : ℕ) : ℝ)) = L⁻¹ := by rw [Nat.cast_one, Real.rpow_neg_one]
  rw [h3] at h2
  unfold qf
  rw [← Complex.sub_re, ← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hA := hf.amp
  calc ‖x‖ * _ ≤ 4 * (|C| * A * 4 * L⁻¹) := by
        refine mul_le_mul hx.norm (h2.trans ?_) (norm_nonneg _) (by norm_num)
        gcongr
        exact le_abs_self C
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Positivity. -/
theorem exists_nonneg (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : LabF I),
    LF P.m P.Y K s L A f → (∀ w n (o : Fin n → I.ι w) l, Adm P.m P.Y l → Function.Surjective o → 0 ≤ f w n o l) → IsCell L B → IsState Em ρ L (P.Y / 2) 4 B x → -(D * A * L ^ (-(P.δ / 2))) ≤ qf (𝒞.op L B (dl I f)) x := by
  obtain ⟨C, L₀, h⟩ := 𝒞.nonneg K ρ hρ
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨16 * |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL I B x A f hf hf0 hB hx => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hY := P.m_pos.trans_le P.Y_large
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) I (dl I f) A B x (P.Y / 2) 4 (hf.isSym hs hL1) hB
    (h1 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) I B _ hB) (by linarith) hx (dl_nonneg I hf0)
  refine le_trans (neg_le_neg ?_) h2
  have h4 : 0 ≤ L ^ (-(P.δ / 2)) := Real.rpow_nonneg (by linarith) _
  have hA := hf.amp
  calc C * A * 4 ^ 2 * L ^ (-(P.δ / 2)) ≤ |C| * A * 4 ^ 2 * L ^ (-(P.δ / 2)) := by gcongr; exact le_abs_self C
    _ = _ := by ring

/-- Comparison of two functions: a pointwise inequality gives an inequality of the forms. -/
theorem exists_mono (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : LabF I),
    LF P.m P.Y K s L A f → LF P.m P.Y K s L A' g → (∀ w n (o : Fin n → I.ι w) l, Adm P.m P.Y l → Function.Surjective o → f w n o l ≤ g w n o l) → IsCell L B → IsState Em ρ L (P.Y / 2) 4 B x →
      qf (𝒞.op L B (dl I f)) x ≤ qf (𝒞.op L B (dl I g)) x + D * (A + A') * L ^ (-(P.δ / 2)) := by
  obtain ⟨D, L₀, hD, hL₀, h⟩ := exists_nonneg 𝒞 K hs ρ hρ
  obtain ⟨L₁, hL₁, h1⟩ := exists_linear 𝒞 K hs
  refine ⟨D, max L₀ L₁, hD, hL₀.trans (le_max_left _ _), fun L hL I B x A A' f g hf hg hfg hB hx => ?_⟩
  have b0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have b1 : L₁ ≤ L := (le_max_right _ _).trans hL
  have hf' : LF P.m P.Y K s L A fun w n o l => (-1) * f w n o l := by simpa using hf.smul (-1)
  have h2 := h L b0 I B x (A' + A) _ (hg.add hf') (fun w n o l hl ho => by linarith [hfg w n o l hl ho]) hB hx
  rw [(h1 L b1 I B x A' A g _ hg hf' hB).1, (h1 L b1 I B x A A f f hf hf hB).2 (-1)] at h2
  rw [add_comm A A']
  linarith

end

end Kin

end IsingCompleteness.Fin6
