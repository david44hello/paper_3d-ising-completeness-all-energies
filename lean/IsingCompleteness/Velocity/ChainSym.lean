-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDir

/-!
# Products and sums of symbols of the velocities, and the functions of the number of clusters
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {P : CalcParam} {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-! ### Products -/

lemma tsum_unitC (f : Unit → ℂ) : ∑' w, f w = f () := tsum_eq_single () fun _ hw => absurd rfl hw

lemma comp_single (Φ : Sym (Idx.single κ) (Idx.single κ')) (Ψ : Sym (Idx.single ι) (Idx.single κ)) (w z) {n : ℕ} (o : Fin n → ι) (t : Fin n → κ') (l : Fin n → Pt) :
    Φ.comp Ψ w z n o t l = ∑ a : Fin n → κ, Φ () z n a t l * Ψ w () n o a l := tsum_unitC _

lemma symDeriv_DB {n : ℕ} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F l) : DB (fun N => symDeriv 1 N F l) (fun u => F (movePts 1 l u)) 0 := ⟨contDiffAt_comp_movePts hF 1, fun _ => le_rfl⟩

lemma symDeriv_sum_le {α : Type} {n : ℕ} (A : Finset α) (F : α → (Fin n → Pt) → ℂ) {l : Fin n → Pt} (hF : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (F a) l) (N : ℕ) : symDeriv 1 N (fun l => ∑ a ∈ A, F a l) l ≤ ∑ a ∈ A, symDeriv 1 N (F a) l := by
  classical
  have key : DB (fun N => ∑ a ∈ A, symDeriv 1 N (F a) l) (fun u => ∑ a ∈ A, F a (movePts 1 l u)) 0 := by
    induction A using Finset.induction with
    | empty => simpa using (DB.const (0 : ℂ) (0 : Fin n → Pt)).mono (M' := fun _ => 0) fun N => by simp
    | insert a A ha ih =>
      simp only [Finset.sum_insert ha]
      exact (symDeriv_DB (hF a)).add ih
  exact key.2 N

lemma sym_contDiffAt {I J : Idx} {K : ℕ → ℝ} {Ψ : Sym I J} (h : IsSym P K 1 1 Ψ) (w z n o t) {l : Fin n → Pt} (hl : Room P.m P.Y (1 / 6) l) : ContDiffAt ℝ (⊤ : ℕ∞) (Ψ w z n o t) l :=
  (h.smooth w z n o t).contDiffAt ((isOpen_room _ _ _).mem_nhds hl)

/-- The bound of a double sum of products. -/
lemma schur_sum {α β γ : Type} (A : Finset α) (B : Finset β) (G : Finset γ) (N : ℕ) (f : ℕ → α → β → ℝ) (g : ℕ → β → γ → ℝ) (M M' : ℕ → ℝ) (hf0 : ∀ i a b, 0 ≤ f i a b) (hg0 : ∀ i b c, 0 ≤ g i b c)
    (hf : ∀ i, ∀ b ∈ B, ∑ a ∈ A, f i a b ≤ M i) (hg : ∀ i, ∀ c ∈ G, ∑ b ∈ B, g i b c ≤ M' i) (hM : ∀ i, 0 ≤ M i) (c : γ) (hc : c ∈ G) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * f i a b * g (N - i) b c ≤ mulB M M' N := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * f i a b * g (N - i) b c = ∑ i ∈ Finset.range (N + 1), ∑ b ∈ B, (N.choose i : ℝ) * (∑ a ∈ A, f i a b) * g (N - i) b c := by
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ i ∈ Finset.range (N + 1), ∑ b ∈ B, (N.choose i : ℝ) * M i * g (N - i) b c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b hb => ?_
        have := hf i b hb; have := hg0 (N - i) b c
        gcongr
    _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M i * ∑ b ∈ B, g (N - i) b c := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hg (N - i) c hc; have := hM i
        gcongr

lemma schur_two {α β γ : Type} [Fintype β] [Fintype γ] (A : Finset α) (N : ℕ) (f : ℕ → α → γ → β → ℝ) (g : ℕ → β → ℝ) (M M' : ℕ → ℝ) (hf0 : ∀ i z t a, 0 ≤ f i z t a) (hg0 : ∀ i a, 0 ≤ g i a)
    (hf : ∀ i a, ∑ z ∈ A, ∑ t, f i z t a ≤ M i) (hg : ∀ i, ∑ a, g i a ≤ M' i) (hM : ∀ i, 0 ≤ M i) :
    ∑ z ∈ A, ∑ t, ∑ a, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * f i z t a * g (N - i) a ≤ mulB M M' N := by
  rw [Finset.sum_sigma']
  exact schur_sum (α := Σ _ : α, γ) (β := β) (γ := Unit) (A.sigma fun _ => Finset.univ) Finset.univ Finset.univ N (fun i x a => f i x.1 x.2 a) (fun i a _ => g i a) M M'
    (fun _ _ _ => hf0 _ _ _ _) (fun _ _ _ => hg0 _ _) (fun i a _ => by rw [Finset.sum_sigma]; exact hf i a) (fun i _ _ => hg i) hM () (Finset.mem_univ _)

/-- The product rule with the factors exchanged. -/
lemma choose_swap (N : ℕ) (f g : ℕ → ℝ) : ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * f i * g (N - i) = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * g i * f (N - i) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e1 : N + 1 - 1 - i = N - i := by omega
  rw [e1, Nat.choose_symm hi', Nat.sub_sub_self hi']; ring

/-- **The product of two symbols is a symbol.** -/
theorem isSym_comp {K K' : ℕ → ℝ} {Ψ : Sym (Idx.single ι) (Idx.single κ)} {Φ : Sym (Idx.single κ) (Idx.single κ')} (hΨ : IsSym P K 1 1 Ψ) (hΦ : IsSym P K' 1 1 Φ) : IsSym P (mulB (fun N => |K' N|) fun N => |K N|) 1 1 (Φ.comp Ψ) := by
  have hsm : ∀ w z n (o : Fin n → ι) (t : Fin n → κ') (a : Fin n → κ) {l : Fin n → Pt}, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (fun l => Φ () z n a t l * Ψ w () n o a l) l := fun w z n o t a l hl =>
    (sym_contDiffAt hΦ () z n a t hl).mul (sym_contDiffAt hΨ w () n o a hl)
  have hfun : ∀ w z n (o : Fin n → ι) (t : Fin n → κ'), Φ.comp Ψ w z n o t = fun l => ∑ a : Fin n → κ, Φ () z n a t l * Ψ w () n o a l := fun w z n o t => funext fun l => comp_single Φ Ψ w z o t l
  have hd : ∀ N w z n (o : Fin n → ι) (t : Fin n → κ') {l : Fin n → Pt}, Room P.m P.Y (1 / 6) l →
      symDeriv 1 N (Φ.comp Ψ w z n o t) l ≤ ∑ a : Fin n → κ, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * symDeriv 1 i (Φ () z n a t) l * symDeriv 1 (N - i) (Ψ w () n o a) l := fun N w z n o t l hl => by
    rw [hfun]
    refine (symDeriv_sum_le _ _ (fun a => hsm w z n o t a hl) N).trans (Finset.sum_le_sum fun a _ => ?_)
    exact symDeriv_mul_le (sym_contDiffAt hΦ () z n a t hl) (sym_contDiffAt hΨ w () n o a hl) 1 N
  -- rows and columns of the factors
  have r1 : ∀ i n (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ w (o : Fin n → ι), ∑ a : Fin n → κ, symDeriv 1 i (Ψ w () n o a) l ≤ |K i| := fun i n l hl w o => by
    have h1 := (Finset.sum_singleton (fun z : Unit => ∑ a : Fin n → κ, symDeriv 1 i (Ψ w z n o a) l) ()).symm.le.trans (hΨ.row i w n o l hl {()})
    rw [Real.one_rpow, mul_one, mul_one] at h1
    exact h1.trans (le_abs_self _)
  have r2 : ∀ i n (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ (a : Fin n → κ) (s : Finset Unit), ∑ z ∈ s, ∑ t : Fin n → κ', symDeriv 1 i (Φ () z n a t) l ≤ |K' i| := fun i n l hl a s => by
    have h1 := hΦ.row i () n a l hl s
    rw [Real.one_rpow, mul_one, mul_one] at h1
    exact h1.trans (le_abs_self _)
  have c1 : ∀ i n (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ (a : Fin n → κ) (s : Finset Unit), ∑ w ∈ s, ∑ o : Fin n → ι, symDeriv 1 i (Ψ w () n o a) l ≤ |K i| := fun i n l hl a s => by
    have h1 := hΨ.col i () n a l hl s
    rw [Real.one_rpow, mul_one, mul_one] at h1
    exact h1.trans (le_abs_self _)
  have c2 : ∀ i n (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ z (t : Fin n → κ'), ∑ a : Fin n → κ, symDeriv 1 i (Φ () z n a t) l ≤ |K' i| := fun i n l hl z t => by
    have h1 := (Finset.sum_singleton (fun w : Unit => ∑ a : Fin n → κ, symDeriv 1 i (Φ w z n a t) l) ()).symm.le.trans (hΦ.col i z n t l hl {()})
    rw [Real.one_rpow, mul_one, mul_one] at h1
    exact h1.trans (le_abs_self _)
  refine ⟨one_pos, zero_le_one, fun w z n π o t l => ?_, fun w z n o t l hl => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd' => ?_, fun w z n o t l h0 => ?_, fun w z n o t l hl h0 c c' hc => ?_⟩
  · refine (comp_single Φ Ψ w z _ _ _).trans (Eq.trans ?_ (comp_single Φ Ψ w z o t l).symm)
    refine (Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl κ)).symm _ _ fun a => ?_).symm
    change Φ () z n a t l * Ψ w () n o a l = Φ () z n (a ∘ π) (t ∘ π) (l ∘ π) * Ψ w () n (o ∘ π) (a ∘ π) (l ∘ π)
    exact (congrArg₂ (· * ·) (hΦ.perm () z n π a t l) (hΨ.perm w () n π o a l)).symm
  · exact ((ContDiffAt.sum (s := Finset.univ) (f := fun (a : Fin n → κ) l => Φ () z n a t l * Ψ w () n o a l) fun a _ => hsm w z n o t a hl).congr_of_eventuallyEq (Eventually.of_forall fun l' => congrFun (hfun w z n o t) l')).contDiffWithinAt
  · rw [Real.one_rpow, mul_one, mul_one]
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hd N w z n o t hl).trans ?_
    exact schur_two (β := Fin n → κ) (γ := Fin n → κ') s N (fun i z t a => symDeriv 1 i (Φ () z n a t) l) (fun i a => symDeriv 1 i (Ψ w () n o a) l) (fun N => |K' N|) (fun N => |K N|)
      (fun _ _ _ _ => symDeriv_nonneg _ _ _ _) (fun _ _ => symDeriv_nonneg _ _ _ _) (fun i a => r2 i n l hl a s) (fun i => r1 i n l hl w o) fun _ => abs_nonneg _
  · rw [Real.one_rpow, mul_one, mul_one]
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => hd N w z n o t hl).trans ?_
    have h1 := schur_two (β := Fin n → κ) (γ := Fin n → ι) s N (fun i w o a => symDeriv 1 i (Ψ w () n o a) l) (fun i a => symDeriv 1 i (Φ () z n a t) l) (fun N => |K N|) (fun N => |K' N|)
      (fun _ _ _ _ => symDeriv_nonneg _ _ _ _) (fun _ _ => symDeriv_nonneg _ _ _ _) (fun i a => c1 i n l hl a s) (fun i => c2 i n l hl z t) fun _ => abs_nonneg _
    have h2 : mulB (fun N => |K N|) (fun N => |K' N|) N = mulB (fun N => |K' N|) (fun N => |K N|) N := choose_swap N (fun N => |K N|) fun N => |K' N|
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a _ => choose_swap N (fun i => symDeriv 1 i (Φ () z n a t) l) fun i => symDeriv 1 i (Ψ w () n o a) l
  · refine (comp_single Φ Ψ w z _ _ _).trans (Eq.trans ?_ (comp_single Φ Ψ w z o t l').symm)
    have hinj : Function.Injective fun b : Fin n' → κ => b ∘ π := hπ.injective_comp_right
    refine (Fintype.sum_of_injective (fun b : Fin n' → κ => b ∘ π) hinj _ _ (fun a ha => ?_) fun b => ?_).symm
    · by_contra h0
      have hne : Ψ w () n (o ∘ π) a l ≠ 0 := right_ne_zero_of_mul h0
      refine ha ⟨a ∘ Function.surjInv hπ, funext fun c => ?_⟩
      by_contra hac
      have h1 := hΨ.sep w () n (o ∘ π) a l hl hne (Function.surjInv hπ (π c)) c fun h2 => hac (h2.1 (congrArg o (Function.surjInv_eq hπ (π c))))
      have h2 := hd' (Function.surjInv hπ (π c)) c (Function.surjInv_eq hπ (π c))
      have := P.ε₀_pos; have := P.ε₀_small
      linarith
    · exact (congrArg₂ (· * ·) (hΦ.merge () z n n' π b t l l' hπ hM hl hd') (hΨ.merge w () n n' π o b l l' hπ hM hl hd')).symm
  · have h1 : ∑ a : Fin n → κ, Φ () z n a t l * Ψ w () n o a l ≠ 0 := fun h => h0 ((comp_single Φ Ψ w z o t l).trans h)
    obtain ⟨a, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact ⟨(hΨ.occupied _ _ _ _ _ _ (right_ne_zero_of_mul h2)).1, (hΦ.occupied _ _ _ _ _ _ (left_ne_zero_of_mul h2)).2⟩
  · have h1 : ∑ a : Fin n → κ, Φ () z n a t l * Ψ w () n o a l ≠ 0 := fun h => h0 ((comp_single Φ Ψ w z o t l).trans h)
    obtain ⟨a, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases h3 : o c = o c' ↔ a c = a c'
    · exact hΦ.sep () z n a t l hl (left_ne_zero_of_mul h2) c c' fun h4 => hc (h3.trans h4)
    · exact hΨ.sep w () n o a l hl (right_ne_zero_of_mul h2) c c' h3

/-! ### Sums -/

section sums
variable {I J : Idx} {K K' : ℕ → ℝ} {Ψ Φ : Sym I J}

/-- The sum of two symbols. -/
def symAdd (Ψ Φ : Sym I J) : Sym I J := fun w z n o t l => Ψ w z n o t l + Φ w z n o t l

lemma isSym_add (h : IsSym P K 1 1 Ψ) (h' : IsSym P K' 1 1 Φ) : IsSym P (fun N => |K N| + |K' N|) 1 1 (symAdd Ψ Φ) := by
  have hne : ∀ {w z n o t l}, symAdd Ψ Φ w z n o t l ≠ 0 → Ψ w z n o t l ≠ 0 ∨ Φ w z n o t l ≠ 0 := fun {w z n o t l} h0 => by
    by_contra! h1
    exact h0 (by rw [symAdd, h1.1, h1.2, add_zero])
  have hd : ∀ N w z n o t (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → symDeriv 1 N (symAdd Ψ Φ w z n o t) l ≤ symDeriv 1 N (Ψ w z n o t) l + symDeriv 1 N (Φ w z n o t) l := fun N w z n o t l hl =>
    ((symDeriv_DB (sym_contDiffAt h w z n o t hl)).add (symDeriv_DB (sym_contDiffAt h' w z n o t hl))).2 N
  refine ⟨one_pos, zero_le_one, fun w z n π o t l => congrArg₂ (· + ·) (h.perm w z n π o t l) (h'.perm w z n π o t l), fun w z n o t => (h.smooth w z n o t).add (h'.smooth w z n o t), fun N w n o l hl s => ?_, fun N z n t l hl s => ?_,
    fun w z n n' π o t l l' hπ hM hl hd => congrArg₂ (· + ·) (h.merge w z n n' π o t l l' hπ hM hl hd) (h'.merge w z n n' π o t l l' hπ hM hl hd), fun w z n o t l h0 => (hne h0).elim (h.occupied w z n o t l) (h'.occupied w z n o t l),
    fun w z n o t l hl h0 => (hne h0).elim (h.sep w z n o t l hl) (h'.sep w z n o t l hl)⟩
  · have h1 := h.row N w n o l hl s
    have h2 := h'.row N w n o l hl s
    rw [Real.one_rpow, mul_one, mul_one] at h1 h2 ⊢
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hd N w z n o t l hl).trans ?_
    simp only [Finset.sum_add_distrib]
    exact add_le_add (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
  · have h1 := h.col N z n t l hl s
    have h2 := h'.col N z n t l hl s
    rw [Real.one_rpow, mul_one, mul_one] at h1 h2 ⊢
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => hd N w z n o t l hl).trans ?_
    simp only [Finset.sum_add_distrib]
    exact add_le_add (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))

/-- A function of the labels that vanishes on all configurations with room. -/
lemma isSym_zero_room {Δ : Sym I J} (hp : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Δ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Δ w z n o t l) (ho : ∀ w z n o t l, Δ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t)
    (hz : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Δ w z n o t l = 0) : IsSym P (fun _ => 0) 1 1 Δ := by
  have hev : ∀ w z n o t (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → ∀ᶠ l' in nhds l, Δ w z n o t l' = 0 := fun w z n o t l hl => by
    filter_upwards [(isOpen_room _ _ _).mem_nhds hl] with l' hl' using hz w z n o t l' hl'
  refine ⟨one_pos, zero_le_one, hp, fun w z n o t l hl => ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hev w z n o t l hl)).contDiffWithinAt, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl _ => ?_, ho,
    fun w z n o t l hl h0 => absurd (hz w z n o t l hl) h0⟩
  · rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => symDeriv_eq_zero _ _ (hev w z n o t l hl)]; simp
  · rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun o _ => symDeriv_eq_zero _ _ (hev w z n o t l hl)]; simp
  · rw [hz _ _ _ _ _ _ hl, hz _ _ _ _ _ _ (room_merge P.m_pos hπ hM hl)]

lemma symAdd_sub (Ψ Φ : Sym I J) : symAdd Ψ (fun w z n o t l => Φ w z n o t l - Ψ w z n o t l) = Φ := by
  funext w z n o t l; exact add_sub_cancel _ _

/-- The difference of two symbols that agree on the configurations with room. -/
lemma isSym_diff_room (h : IsSym P K 1 1 Ψ) (hp : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Φ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Φ w z n o t l) (ho : ∀ w z n o t l, Φ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t)
    (he : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Φ w z n o t l = Ψ w z n o t l) : IsSym P (fun _ => 0) 1 1 fun w z n o t l => Φ w z n o t l - Ψ w z n o t l := by
  refine isSym_zero_room (fun w z n π o t l => by rw [hp, h.perm]) (fun w z n o t l h0 => ?_) fun w z n o t l hl => by rw [he _ _ _ _ _ _ hl, sub_self]
  by_cases h1 : Φ w z n o t l = 0
  · rw [h1, zero_sub, neg_ne_zero] at h0; exact h.occupied _ _ _ _ _ _ h0
  · exact ho _ _ _ _ _ _ h1

/-- Only the values on configurations with room matter. -/
lemma isSym_congr_room (h : IsSym P K 1 1 Ψ) (hp : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Φ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Φ w z n o t l) (ho : ∀ w z n o t l, Φ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t)
    (he : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Φ w z n o t l = Ψ w z n o t l) : IsSym P (fun N => |K N|) 1 1 Φ := by
  have h1 := isSym_add h (isSym_diff_room h hp ho he)
  rw [symAdd_sub] at h1
  exact h1.mono fun N => by simp

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

lemma opV_add (h : IsSym P K 1 1 Ψ) (h' : IsSym P K' 1 1 Φ) : ∀ᶠ t : ℝ in atTop, opV 𝒞 (symAdd Ψ Φ) t = opV 𝒞 Ψ t + opV 𝒞 Φ t := by
  obtain ⟨L₀, h1⟩ := 𝒞.add fun N => |K N| + |K' N|
  have hK := h.mono (K' := fun N => |K N| + |K' N|) fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hK' := h'.mono (K' := fun N => |K N| + |K' N|) fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, wide_tame P 𝒞.r₀_pos.le] with t a1 a2 a3 a4
  exact h1 t a1 (wide P t I) (Ψ.scaled t) (Φ.scaled t) 1 1 (isSym_scaled hK a2) (isSym_scaled hK' a2) (a3 I) (a4 I J _) (a4 I J _)

/-- The symbol `Ψ` gives nothing on the sequence `w`. -/
def Null (Ψ : Sym I J) (w : ℝ → T.Fam I) : Prop := Tendsto (fun t => ‖opV 𝒞 Ψ t (w t)‖) atTop (nhds 0)

variable {𝒞} {w : ℝ → T.Fam I}

lemma Null.add (h : IsSym P K 1 1 Ψ) (h' : IsSym P K' 1 1 Φ) (hw : Null 𝒞 Ψ w) (hw' : Null 𝒞 Φ w) : Null 𝒞 (symAdd Ψ Φ) w := by
  have h1 : Tendsto (fun t => ‖opV 𝒞 Ψ t (w t)‖ + ‖opV 𝒞 Φ t (w t)‖) atTop (nhds (0 + 0)) := Tendsto.add hw hw'
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
  filter_upwards [opV_add 𝒞 h h'] with t ht
  rw [ht]; exact norm_add_le _ _

/-- A symbol that vanishes on the configurations with room gives nothing on bounded sequences. -/
lemma null_zero_room (h : IsSym P K 1 1 Ψ) (hz : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l = 0) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᶠ t : ℝ in atTop, ‖w t‖ ≤ M) : Null 𝒞 Ψ w := by
  have hs : Ψ.SupLE P 0 := ⟨le_rfl, fun n l hl X X' a => by
    rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => by rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun o _ => by rw [hz _ _ _ _ _ _ hl, zero_mul]]; simp]
    simp⟩
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [opV_le 𝒞 h hs (e := e / (2 * (M + 1))) (by positivity), hw] with t a1 a2
  rw [dist_zero_right, norm_norm]
  refine ((opV 𝒞 Ψ t).le_opNorm _).trans_lt ?_
  rw [zero_add] at a1
  refine (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

lemma Null.congr_room (h : IsSym P K 1 1 Ψ) (hp : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, Φ w z n (o ∘ π) (t ∘ π) (l ∘ π) = Φ w z n o t l) (ho : ∀ w z n o t l, Φ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t)
    (he : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Φ w z n o t l = Ψ w z n o t l) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᶠ t : ℝ in atTop, ‖w t‖ ≤ M) (hn : Null 𝒞 Ψ w) : Null 𝒞 Φ w := by
  have h1 := isSym_diff_room h hp ho he
  have h2 := hn.add h h1 (null_zero_room h1 (fun _ _ _ _ _ _ hl => by rw [he _ _ _ _ _ _ hl, sub_self]) hM hw)
  rwa [symAdd_sub] at h2

/-- Finite sums. -/
lemma null_sum {α : Type} (A : Finset α) (Ψ : α → Sym I J) (hΨ : ∀ a ∈ A, ∃ K : ℕ → ℝ, IsSym P K 1 1 (Ψ a)) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᶠ t : ℝ in atTop, ‖w t‖ ≤ M) (hn : ∀ a ∈ A, Null 𝒞 (Ψ a) w) :
    (∃ K : ℕ → ℝ, IsSym P K 1 1 fun w z n o t l => ∑ a ∈ A, Ψ a w z n o t l) ∧ Null 𝒞 (fun w z n o t l => ∑ a ∈ A, Ψ a w z n o t l) w := by
  classical
  induction A using Finset.induction with
  | empty =>
    have h0 : IsSym P (fun _ => 0) 1 1 (fun w z n o t l => ∑ a ∈ (∅ : Finset α), Ψ a w z n o t l : Sym I J) := isSym_zero_room (fun _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ h => absurd (Finset.sum_empty) h) fun _ _ _ _ _ _ _ => Finset.sum_empty
    exact ⟨⟨_, h0⟩, null_zero_room h0 (fun _ _ _ _ _ _ _ => Finset.sum_empty) hM hw⟩
  | insert a A ha ih =>
    obtain ⟨⟨K₁, h1⟩, h2⟩ := ih (fun b hb => hΨ b (Finset.mem_insert_of_mem hb)) fun b hb => hn b (Finset.mem_insert_of_mem hb)
    obtain ⟨K₂, h3⟩ := hΨ a (Finset.mem_insert_self _ _)
    have e : (fun w z n o t l => ∑ b ∈ insert a A, Ψ b w z n o t l : Sym I J) = symAdd (Ψ a) fun w z n o t l => ∑ b ∈ A, Ψ b w z n o t l := by
      funext w z n o t l; exact Finset.sum_insert ha
    rw [e]
    exact ⟨⟨_, isSym_add h3 h1⟩, (hn a (Finset.mem_insert_self _ _)).add h3 h1 h2⟩

/-- If the inner factor gives nothing, the product gives nothing. -/
lemma null_comp {J' : Idx} {G : Sym J J'} {H : Sym I J'} {K'' : ℕ → ℝ} (hF : IsSym P K 1 1 Ψ) (hG : IsSym P K' 1 1 G) (hH : IsSym P K'' 1 1 H) (hGF : G.comp Ψ = H) {R : ℝ} (hR : VBdd P R Ψ) {y : ℝ} (hy : y ≤ P.Y) (hw : AS Em P.δ y w) (hn : Null 𝒞 Ψ w) : Null 𝒞 H w := by
  obtain ⟨M, hM, h1⟩ := opV_bdd 𝒞 hG
  have h2 := as_comp 𝒞 hF hG hH hGF hR hy hw
  have h3 : Tendsto (fun t => ‖opV 𝒞 G t (opV 𝒞 Ψ t (w t)) - opV 𝒞 H t (w t)‖ + M * ‖opV 𝒞 Ψ t (w t)‖) atTop (nhds (0 + M * 0)) := h2.add (Tendsto.const_mul M hn)
  rw [mul_zero, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h3
  filter_upwards [h1] with t a1
  have h4 := norm_sub_norm_le (opV 𝒞 H t (w t)) (opV 𝒞 G t (opV 𝒞 Ψ t (w t)))
  rw [norm_sub_rev] at h4
  have h5 := ((opV 𝒞 G t).le_opNorm (opV 𝒞 Ψ t (w t))).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
  linarith

end sums

/-! ### Functions of the configuration, for one factor -/

/-- The symbol of a function of the configuration. -/
noncomputable def dg (f : ∀ n, (Fin n → Pt) → ℂ) : Sym (Idx.single Unit) (Idx.single Unit) := Sym.diag (I := Idx.single Unit) fun _ n _ l => f n l

lemma dg_apply (f : ∀ n, (Fin n → Pt) → ℂ) (w z) {n : ℕ} (o t : Fin n → Unit) (l : Fin n → Pt) : dg f w z n o t l = if Function.Surjective o then f n l else 0 := diag_one_apply f w z n o t l

lemma surj_unit {n : ℕ} (o t : Fin n → Unit) : Function.Surjective o ↔ Function.Surjective t := by rw [show o = t from funext fun _ => rfl]

lemma dg_ne {f : ∀ n, (Fin n → Pt) → ℂ} {w z} {n : ℕ} {o t : Fin n → Unit} {l : Fin n → Pt} (h : dg f w z n o t l ≠ 0) : Function.Surjective o ∧ f n l ≠ 0 := by
  rw [dg_apply] at h
  split_ifs at h with h1
  · exact ⟨h1, h⟩
  · exact absurd rfl h

lemma dg_comp (f g : ∀ n, (Fin n → Pt) → ℂ) : (dg f).comp (dg g) = dg fun n l => f n l * g n l := by
  funext w z n o t l
  refine (comp_single (dg f) (dg g) w z o t l).trans ?_
  have h1 : ∀ a : Fin n → Unit, a = o := fun a => funext fun _ => rfl
  refine (Fintype.sum_eq_single (o : Fin n → Unit) fun a ha => absurd (h1 a) ha).trans ?_
  refine (congrArg₂ (· * ·) (dg_apply f () z o t l) (dg_apply g w () o o l)).trans (Eq.trans ?_ (dg_apply (fun n l => f n l * g n l) w z o t l).symm)
  by_cases h2 : Function.Surjective (o : Fin n → Unit)
  · exact (congrArg₂ (· * ·) (ite_eq_left h2) (ite_eq_left h2)).trans (ite_eq_left h2).symm
  · exact (congrArg₂ (· * ·) (ite_eq_right h2) (ite_eq_right h2)).trans ((zero_mul _).trans (ite_eq_right h2).symm)

lemma dg_occupied (f : ∀ n, (Fin n → Pt) → ℂ) : ∀ w z n o t l, dg f w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t := fun _ _ _ o t _ h0 => ⟨(dg_ne h0).1, (surj_unit o t).1 (dg_ne h0).1⟩

lemma dg_perm {f : ∀ n, (Fin n → Pt) → ℂ} (hf : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l) : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, dg f w z n (o ∘ π) (t ∘ π) (l ∘ π) = dg f w z n o t l := fun w z n π o t l => by
  refine (dg_apply f w z (o ∘ π) (t ∘ π) (l ∘ π)).trans (Eq.trans ?_ (dg_apply f w z o t l).symm)
  have h1 : Function.Surjective ((o : Fin n → Unit) ∘ π) ↔ Function.Surjective (o : Fin n → Unit) := π.surjective_comp _
  by_cases h2 : Function.Surjective (o : Fin n → Unit)
  · exact (ite_eq_left (h1.2 h2)).trans ((hf n π l).trans (ite_eq_left h2).symm)
  · exact (ite_eq_right fun h3 => h2 (h1.1 h3)).trans (ite_eq_right h2).symm

/-- The total weight of the partitions whose number of clusters satisfies `p`. -/
noncomputable def numW (Z : Cut) (ε : ℝ) (p : ℕ → Prop) [DecidablePred p] {n : ℕ} (l : Fin n → Pt) : ℝ := ∑ a : Graf.Part (Fin n), if p a.parts.card then Z.wt ε l a else 0

lemma numW_merge {Z : Cut} {ε : ℝ} (hε : 0 < ε) (p : ℕ → Prop) [DecidablePred p] {n n' : ℕ} {ρ : Fin n → Fin n'} (hρ : Function.Surjective ρ) {l : Fin n → Pt} {l' : Fin n' → Pt} (hM : MergedL ρ l l') (H : NoCut Z ε ρ l) : numW Z ε p l = numW Z ε p l' := by
  unfold numW
  rw [Graf.sum_pullback hρ _ fun a ha => Graf.exists_pullback hρ a (H a fun h0 => ha (by rw [h0, ite_self]))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wt_pullback hε hρ hM H, Graf.parts_pullback hρ, Finset.card_image_of_injective _ (Graf.pre_injective hρ)]

lemma numW_isSym {Z : Cut} {c C : ℝ} (hf : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (h0 : P.ε₀ ≤ c * ε) (p : ℕ → Prop) [DecidablePred p] : ∃ K : ℕ → ℝ, IsSym P K 1 1 (dg fun _ l => ((numW Z ε p l : ℝ) : ℂ)) := by
  obtain ⟨A, hA⟩ := exists_wt_DB Z P.m_pos P.Y_large
  let n₀ := ⌊4 * P.Y / P.m⌋₊
  have hs : 0 < min 1 ε := lt_min one_pos hε
  let M : ℕ → ℝ := fun N => ((2 ^ 2 ^ n₀ : ℕ) : ℝ) * |(|A N|)|
  have hDB : ∀ n (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → DB M (fun u => ((numW Z ε p (movePts (min 1 ε) l u) : ℝ) : ℂ)) 0 := fun n l hl => by
    have hla := hl.adm P.m_pos P.Y_large
    have hn : n ≤ n₀ := adm_n_le hla P.m_pos
    refine (DB.sum_le (Finset.univ : Finset (Graf.Part (Fin n))) (M := fun N => |A N|) (fun a _ => ?_) (card_part_le (Fin n) (by simpa using hn))).ofReal
    by_cases hp : p a.parts.card
    · simp only [hp, if_true]
      exact (hA (Fin n) n id Function.injective_id a (min 1 ε) ε l hs (min_le_right _ _) hla).abs
    · simp only [hp, if_false]
      exact (DB.const (0 : ℝ) (0 : Fin n → Pt)).mono fun N => by simp
  refine ⟨fun N => (min 1 ε)⁻¹ ^ N * |M N|, FunSym.isSym (L := 1) (A := 1) ⟨zero_le_one, fun n π l => ?_, fun n l hl => ?_, fun N n l hl => ?_, fun n n' π l l' hπ hM hl hd => ?_⟩ one_pos (Idx.single Unit)⟩
  · exact congrArg _ (numW_merge hε p π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _))
  · exact (contDiffAt_of_movePts (F := fun l => ((numW Z ε p l : ℝ) : ℂ)) hs.ne' (hDB n l hl).1).contDiffWithinAt
  · rw [Real.one_rpow, mul_one, mul_one]
    refine (symDeriv_scale hs (min_le_left _ _) 1 N _ l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_one]
    exact ((hDB n l hl).2 N).trans (le_abs_self _)
  · exact congrArg _ (numW_merge hε p hπ hM (hf.farH.noCut hε (hl.adm P.m_pos P.Y_large) fun x y e => (hd x y e).trans (by rw [mul_one]; exact h0)))

end IsingCompleteness.VelMain
