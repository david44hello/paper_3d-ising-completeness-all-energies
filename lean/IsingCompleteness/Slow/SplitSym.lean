-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitNorm
public import IsingCompleteness.Slow.SplitLike

/-!
# The symbol of the splitting map without empty factors

`Cut.splitSym` of `Slow/Defs.lean` vanishes if an old factor has no points: every symbol of the calculus has this property.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {Z : Cut} {L : ℝ} {I : Idx} {n : ℕ}

theorem splitSym_of_lab {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} (h : Lab w x o t) (l : Fin n → Pt) : Z.splitSym L I w x n o t l = (Z.sv L t x.2.2 l : ℂ) := by
  obtain ⟨h, h'⟩ := h
  unfold Cut.splitSym
  rw [dite_eq_left h, ite_eq_left h']
  unfold Cut.sv ptZ
  congr!

theorem splitSym_of_not {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} (h : ¬ Lab w x o t) (l : Fin n → Pt) : Z.splitSym L I w x n o t l = 0 := by
  unfold Cut.splitSym
  by_cases h1 : w = x.1
  · rw [dite_eq_left h1, ite_eq_right fun h2 => h ⟨h1, h2⟩]
  · rw [dite_eq_right h1]

theorem lab_of_ne {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l : Fin n → Pt} (h : Z.splitSym L I w x n o t l ≠ 0) : Lab w x o t := by
  by_contra h0
  exact h (splitSym_of_not h0 l)

theorem sv_ne {w : I.W} {x : I.split.W} {o : Fin n → I.ι w} {t : Fin n → I.split.ι x} {l : Fin n → Pt} (h : Z.splitSym L I w x n o t l ≠ 0) : Z.sv L t x.2.2 l ≠ 0 := fun h0 => h (by
  rw [splitSym_of_lab (lab_of_ne h), h0, Complex.ofReal_zero])

end

/-! ### Bounds, merging and distances -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem DB.ofReal {M : ℕ → ℝ} {f : E → ℝ} {x : E} (h : DB M f x) : DB M (fun y => (f y : ℂ)) x := by
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp x h.1, fun N => ?_⟩
  have h1 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left h.1 (i := N) (by exact_mod_cast le_top)
  exact h1.le.trans (h.2 N)

end

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- The bounds of the values, for all labels. -/
theorem exists_splitSym_DB (h : FarH Z P.m P.Y c C) : ∃ M : ℕ → ℝ, ∀ (L L₁ : ℝ) (I : Idx) w x n o t l, 0 < L₁ → L₁ ≤ L → Room P.m P.Y (1 / 6) l →
    DB M (fun u => Z.splitSym L I w x n o t (movePts L₁ l u)) 0 := by
  obtain ⟨M, hM⟩ := exists_sv_DB h
  refine ⟨fun N => |M N|, fun L L₁ I w x n o t l hL₁ hL hl => ?_⟩
  by_cases h0 : Lab w x o t
  · simp only [splitSym_of_lab h0]
    exact (hM _ _ n t x.2.2 L₁ L l h0.choose_spec.2.1 h0.surj hL₁ hL (hl.adm P.m_pos P.Y_large)).abs.ofReal
  · simp only [splitSym_of_not h0]
    exact (DB.const (0 : ℂ) (0 : Fin n → Pt)).mono fun N => by simp

/-- Points of one new factor may be merged up to the distance `c L`. -/
theorem splitSym_merge (h : FarH Z P.m P.Y c C) {L : ℝ} (hL : 0 < L) {I : Idx} {w : I.W} {z : I.split.W} {n n' : ℕ} {π : Fin n → Fin n'} (o : Fin n' → I.ι w) (t : Fin n' → I.split.ι z) {l : Fin n → Pt} {l' : Fin n' → Pt}
    (hπ : Function.Surjective π) (hM : MergedPts π l l') (hl : Room P.m P.Y (1 / 6) l) (hd : ∀ c₁ c₂, π c₁ = π c₂ → ‖(l c₁).2.2 - (l c₂).2.2‖ ≤ c * L) :
    Z.splitSym L I w z n (o ∘ π) (t ∘ π) l = Z.splitSym L I w z n' o t l' := by
  by_cases h0 : Lab w z o t
  · rw [splitSym_of_lab h0, splitSym_of_lab ((Lab.comp_iff hπ w z o t).2 h0)]
    congr 1
    refine sv_merge hL hπ t z.2.2 hM fun i => ?_
    exact h.noCut hL ((hl.adm P.m_pos P.Y_large).comp P.m_pos Subtype.val_injective) fun x y hxy => hd x.1 y.1 hxy
  · rw [splitSym_of_not h0, splitSym_of_not fun h1 => h0 ((Lab.comp_iff hπ w z o t).1 h1)]

theorem mergedL_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → Pt) : MergedL π (l ∘ π) l := fun j => by
  have h1 : (Finset.univ.filter fun c => π c = j) = {π.symm j} := by ext c; simp [Equiv.eq_symm_apply]
  simp [h1]

theorem splitSym_perm {L : ℝ} (hL : 0 < L) {I : Idx} (w : I.W) (z : I.split.W) (n : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → I.ι w) (t : Fin n → I.split.ι z) (l : Fin n → Pt) :
    Z.splitSym L I w z n (o ∘ π) (t ∘ π) (l ∘ π) = Z.splitSym L I w z n o t l := by
  by_cases h0 : Lab w z o t
  · rw [splitSym_of_lab h0, splitSym_of_lab ((Lab.comp_iff π.surjective w z o t).2 h0)]
    congr 1
    exact sv_merge hL π.surjective t z.2.2 (mergedL_perm π l) fun i => noCut_of_injective (fun x y hxy => Subtype.ext (π.injective hxy)) _
  · rw [splitSym_of_not h0, splitSym_of_not fun h1 => h0 ((Lab.comp_iff π.surjective w z o t).1 h1)]

/-- **The symbol of the splitting map satisfies all conditions label by label.** -/
theorem exists_splitSym_like (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) : ∃ M : ℕ → ℝ, ∀ (L L₁ : ℝ) (I : Idx), 1 ≤ L₁ → L₁ ≤ L → SplitLike P L₁ L M 1 (⌈C⌉₊ + 2) (Z.splitSym L I) := by
  obtain ⟨M, hM⟩ := exists_splitSym_DB h
  refine ⟨M, fun L L₁ I h1 hL => ?_⟩
  have hL₁ : 0 < L₁ := one_pos.trans_le h1
  have hL0 : 0 < L := hL₁.trans_le hL
  have hc := h.c_pos
  have hε₀ := P.ε₀_small
  have hε₀' := P.ε₀_pos
  refine ⟨zero_le_one, fun _ _ _ _ _ _ => lab_of_ne, splitSym_perm hL0, fun w x n o t l hl => contDiffAt_of_movePts hL₁.ne' (hM L L₁ I w x n o t l hL₁ hL hl).1,
    fun N w x n o t l hl => by rw [one_mul]; exact (hM L L₁ I w x n o t l hL₁ hL hl).2 N, fun w x n o t l hl h0 i => ?_, fun w z n n' π o t l l' hπ hM' hl hd => ?_, fun w z n o t l hl h0 i j hij => ?_⟩
  · have h2 := (h.near_closure hL0 (hl.adm P.m_pos P.Y_large) (h0.mono fun l' h' => sv_ne h')).2.2 i
    refine h2.trans ?_
    push_cast
    linarith [Nat.le_ceil C]
  · refine splitSym_merge h hL0 o t hπ hM' hl fun c₁ c₂ e => (hd c₁ c₂ e).trans ?_
    exact mul_le_mul (by linarith) hL hL₁.le hc.le
  · have h2 := h.near hL0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)
    rw [(lab_of_ne h0).iff_eq] at hij
    have h3 : t i ≠ t j := fun e => hij ⟨fun _ => e, fun _ => congrArg Sigma.fst e⟩
    have h4 : (t i).1 = (t j).1 := by_contra fun e => hij ⟨fun e' => absurd e' e, fun e' => absurd (congrArg Sigma.fst e') e⟩
    refine le_trans ?_ (h2.2.1 i j h4 h3)
    exact mul_le_mul (by linarith) hL hL₁.le hc.le

end

/-! ### Normalization -/

section
variable {I : Idx} {n : ℕ}

/-- The component with the numbers and the positions `y`. -/
def Idx.cut (I : Idx) (w : I.W) (y : Σ κ : I.ι w → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ)) : I.split.W := ⟨w, y⟩

theorem lab_cut (w : I.W) (y : Σ κ : I.ι w → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ)) (o : Fin n → I.ι w) (ho : Function.Surjective o) (t : Fin n → I.split.ι (I.cut w y)) :
    Lab w (I.cut w y) o t ↔ (∀ c, (t c).1 = o c) ∧ Function.Surjective t :=
  ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨rfl, h1, h2, ho⟩⟩

theorem sum_cut (Z : Cut) (L : ℝ) (w : I.W) (y : Σ κ : I.ι w → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ)) (o : Fin n → I.ι w) (ho : Function.Surjective o) (l : Fin n → Pt) :
    ∑ t, ‖Z.splitSym L I w (I.cut w y) n o t l‖ ^ 2 = labSum Z L o l y.1 y.2 := by
  classical
  unfold labSum
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : Lab w (I.cut w y) o t
  · have h1 : ‖Z.splitSym L I w (I.cut w y) n o t l‖ ^ 2 = Z.sv L t y.2 l ^ 2 := by
      rw [splitSym_of_lab h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    exact h1.trans (ite_eq_left ((lab_cut w y o ho t).1 h)).symm
  · have h1 : ‖Z.splitSym L I w (I.cut w y) n o t l‖ ^ 2 = 0 := by
      rw [splitSym_of_not h]; simp
    exact h1.trans (ite_eq_right fun h' => h ((lab_cut w y o ho t).2 h')).symm

/-- The squares add up to one over all components and labels. -/
theorem hasSum_splitSym (Z : Cut) {L : ℝ} (hL : 0 < L) (w : I.W) (o : Fin n → I.ι w) (ho : Function.Surjective o) (l : Fin n → Pt) : HasSum (fun x : I.split.W => ∑ t, ‖Z.splitSym L I w x n o t l‖ ^ 2) 1 := by
  classical
  let F : ∀ w' : I.W, (Σ κ : I.ι w' → ℕ, ((Σ i, Fin (κ i)) → ℤ × ℤ)) → ℝ := fun w' y => ∑ t, ‖Z.splitSym L I w (I.cut w' y) n o t l‖ ^ 2
  have h0 : ∀ w' y, 0 ≤ F w' y := fun w' y => Finset.sum_nonneg fun t _ => sq_nonneg _
  have h1 : ∀ w', HasSum (F w') (if w' = w then 1 else 0) := fun w' => by
    by_cases hw : w' = w
    · subst hw
      rw [ite_eq_left rfl, show F w' = fun y => labSum Z L o l y.1 y.2 from funext fun y => sum_cut Z L w' y o ho l]
      exact hasSum_sv Z hL o l
    · rw [ite_eq_right hw, show F w' = fun _ => 0 from funext fun y => Finset.sum_eq_zero fun t _ => by
        rw [splitSym_of_not fun h => hw h.choose.symm]; simp]
      exact hasSum_zero
  exact hasSum_sigma_fun F h0 _ h1 (hasSum_ite_eq w 1)

theorem sum_splitSym_le (Z : Cut) {L : ℝ} (hL : 0 < L) (w : I.W) (o : Fin n → I.ι w) (l : Fin n → Pt) (X : Finset I.split.W) : ∑ x ∈ X, ∑ t, ‖Z.splitSym L I w x n o t l‖ ^ 2 ≤ 1 := by
  by_cases ho : Function.Surjective o
  · exact sum_le_hasSum X (fun x _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (hasSum_splitSym Z hL w o ho l)
  · rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun t _ => by rw [splitSym_of_not fun h => ho h.choose_spec.2.2]; simp]
    exact zero_le_one

/-! ### Products with functions that do not see the factors -/

theorem diag_self (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (w : I.W) (o : Fin n → I.ι w) (ho : Function.Surjective o) (l : Fin n → Pt) : Sym.diag f w w n o o l = f w n o l := by
  simp [Sym.diag, ho]

theorem diag_ne {f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} {w z : I.W} {o : Fin n → I.ι w} {t : Fin n → I.ι z} {l : Fin n → Pt} (h : Sym.diag f w z n o t l ≠ 0) :
    ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o := by
  unfold Sym.diag at h
  by_cases h1 : w = z
  · subst h1
    rw [dite_eq_left rfl] at h
    by_cases h2 : o = t ∧ Function.Surjective o
    · exact ⟨by rw [h2.1], h2.2⟩
    · exact absurd (ite_eq_right h2) h
  · exact absurd (dite_eq_right h1) h

theorem diag_comp {J : Idx} (g : ∀ n, (Fin n → Pt) → ℂ) (Ψ : Sym I J) (w : I.W) (z : J.W) (o : Fin n → I.ι w) (t : Fin n → J.ι z) (l : Fin n → Pt) (h : Ψ w z n o t l ≠ 0 → Function.Surjective t) :
    ((Sym.diag fun _ n _ l => g n l).comp Ψ) w z n o t l = g n l * Ψ w z n o t l := by
  classical
  unfold Sym.comp
  rw [tsum_eq_single z fun y hy => Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_single t (fun a _ ha => ?_) fun h => absurd (Finset.mem_univ t) h]
  · by_cases h0 : Ψ w z n o t l = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [diag_self _ z t (h h0)]
  · by_contra h0
    have h1 := (diag_ne (left_ne_zero_of_mul h0)).1
    exact ha (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
  · by_contra h0
    exact hy (congrArg Sigma.fst (diag_ne (left_ne_zero_of_mul h0)).1)

/-- **`S⁺ ∘ g ∘ S = g`** for functions that do not see the factors, at every configuration. -/
theorem splitSym_adj_comp_fun (Z : Cut) {L : ℝ} (hL : 0 < L) (I : Idx) (g : ∀ n, (Fin n → Pt) → ℂ) :
    ((Z.splitSym L I).adj.comp ((Sym.diag fun _ n _ l => g n l).comp (Z.splitSym L I))) = Sym.diag fun _ n _ l => g n l := by
  funext w z n o t l
  have h1 : ((Z.splitSym L I).adj.comp ((Sym.diag fun _ n _ l => g n l).comp (Z.splitSym L I))) w z n o t l =
      ∑' x : I.split.W, ∑ a, star (Z.splitSym L I z x n t a l) * (g n l * Z.splitSym L I w x n o a l) := by
    unfold Sym.comp Sym.adj
    refine tsum_congr fun x => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact diag_comp g (Z.splitSym L I) w x o a l fun h => (lab_of_ne h).choose_spec.2.1
  rw [h1]
  by_cases h : ((⟨w, o⟩ : Σ w : I.W, Fin n → I.ι w) = ⟨z, t⟩) ∧ Function.Surjective o
  · obtain ⟨h2, ho⟩ := h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl := eq_of_heq h3
    rw [diag_self _ w o ho]
    have h4 : HasSum (fun x : I.split.W => g n l * ((∑ a, ‖Z.splitSym L I w x n o a l‖ ^ 2 : ℝ) : ℂ)) (g n l * ((1 : ℝ) : ℂ)) := (Complex.hasSum_ofReal.2 (hasSum_splitSym Z hL w o ho l)).mul_left (g n l)
    rw [Complex.ofReal_one, mul_one] at h4
    refine (tsum_congr fun x => ?_).trans h4.tsum_eq
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h5 : star (Z.splitSym L I w x n o a l) * Z.splitSym L I w x n o a l = ((‖Z.splitSym L I w x n o a l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; exact Complex.conj_mul' _
    rw [← h5]
    ring
  · have h2 : Sym.diag (fun _ n _ l => g n l) w z n o t l = 0 := by_contra fun h0 => h (diag_ne h0)
    rw [h2]
    refine (tsum_congr fun x => Finset.sum_eq_zero fun a _ => ?_).trans tsum_zero
    by_contra h0
    have h3 := lab_of_ne (star_ne_zero.1 (left_ne_zero_of_mul h0))
    have h4 := lab_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h0))
    exact h ⟨h4.unique h3, h4.choose_spec.2.2⟩

end

end IsingCompleteness
