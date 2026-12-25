-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalRoom

/-!
# Symbols for the key estimate

`un I` is the family in which every component has one position in the lattice for every factor; the factors keep their names. `mask` cuts a symbol to a set of labels, `mulf` multiplies it by a function that may see the labels, and `sharp R Φ` is the symbol `Φ` between the components of `un I` and
of `I.split` whose positions are near each other. All of them are symbols, with the constants of `Φ` up to a factor.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-- One position in the lattice for every factor. -/
abbrev un (I : Idx) : Idx := ⟨Σ w : I.W, (I.ι w → ℤ × ℤ), fun x => I.ι x.1⟩

section
variable {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {I J : Idx}

theorem symDeriv_zero_fun (L : ℝ) (N : ℕ) {n : ℕ} (l : Fin n → Pt) : symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)

/-! ### Masks -/

open Classical in
/-- The symbol cut to the labels that satisfy `p`. -/
noncomputable def mask (p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → Prop) (Ψ : Sym I J) : Sym I J := fun w z n o t l => if p w z n o t then Ψ w z n o t l else 0

theorem mask_pos {p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → Prop} {Ψ : Sym I J} {w z n o t} (h : p w z n o t) : mask p Ψ w z n o t = Ψ w z n o t := by
  funext l; unfold mask; rw [if_pos h]

theorem mask_neg {p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → Prop} {Ψ : Sym I J} {w z n o t} (h : ¬ p w z n o t) : mask p Ψ w z n o t = fun _ => 0 := by
  funext l; unfold mask; rw [if_neg h]

theorem symDeriv_mask_le (p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → Prop) (Ψ : Sym I J) (N : ℕ) (w z n o t) (l : Fin n → Pt) : symDeriv L N (mask p Ψ w z n o t) l ≤ symDeriv L N (Ψ w z n o t) l := by
  by_cases h : p w z n o t
  · rw [mask_pos h]
  · rw [mask_neg h, symDeriv_zero_fun]; exact symDeriv_nonneg _ _ _ _

/-- A masked symbol is a symbol. -/
theorem isSym_mask {Ψ : Sym I J} (h : IsSym P K L A Ψ) {p : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → Prop}
    (hp : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z), Function.Surjective π → (p w z n (o ∘ π) (t ∘ π) ↔ p w z n' o t)) : IsSym P K L A (mask p Ψ) := by
  have hne : ∀ {w z n o t l}, mask p Ψ w z n o t l ≠ 0 → Ψ w z n o t l ≠ 0 := fun {w z n o t l} h0 h1 => h0 (by unfold mask; rw [h1, ite_self])
  refine ⟨h.scale_pos, h.amp, fun w z n π o t l => ?_, fun w z n o t => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd => ?_, fun w z n o t l h0 => h.occupied _ _ _ _ _ _ (hne h0), fun w z n o t l hl h0 => h.sep _ _ _ _ _ _ hl (hne h0)⟩
  · by_cases h1 : p w z n o t
    · rw [mask_pos h1, mask_pos ((hp w z n n π o t π.surjective).2 h1)]; exact h.perm _ _ _ _ _ _ _
    · rw [mask_neg h1, mask_neg fun h2 => h1 ((hp w z n n π o t π.surjective).1 h2)]
  · by_cases h1 : p w z n o t
    · rw [mask_pos h1]; exact h.smooth w z n o t
    · rw [mask_neg h1]; exact contDiffOn_const
  · exact (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => symDeriv_mask_le p Ψ N w z n o t l).trans (h.row N w n o l hl s)
  · exact (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => symDeriv_mask_le p Ψ N w z n o t l).trans (h.col N z n t l hl s)
  · by_cases h1 : p w z n' o t
    · rw [mask_pos h1, mask_pos ((hp w z n n' π o t hπ).2 h1)]; exact h.merge _ _ _ _ _ _ _ _ _ hπ hM hl hd
    · rw [mask_neg h1, mask_neg fun h2 => h1 ((hp w z n n' π o t hπ).1 h2)]

/-! ### Products with a function of the labels and the configuration -/

theorem contDiffAt_of_DB {M : ℕ → ℝ} (hL : L ≠ 0) {n : ℕ} {F : (Fin n → Pt) → ℂ} {l : Fin n → Pt} (h : DB M (fun u => F (movePts L l u)) 0) : ContDiffAt ℝ (⊤ : ℕ∞) F l := contDiffAt_of_movePts hL h.1

/-- **The product of a symbol with a function**, whose bounds are needed only where the symbol does not vanish. `ε` is the size of the function. -/
theorem isSym_mulf {Ψ : Sym I J} (h : IsSym P K L A Ψ) (hL1 : 1 ≤ L) {M : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {g : ∀ (w : I.W) (z : J.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → J.ι z) → (Fin n → Pt) → ℂ}
    (hperm : ∀ w z n (π : Equiv.Perm (Fin n)) o t l, g w z n (o ∘ π) (t ∘ π) (l ∘ π) = g w z n o t l)
    (hg : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∃ᶠ l' in nhds l, Ψ w z n o t l' ≠ 0) → DB (fun N => ε * M N) (fun u => g w z n o t (movePts L l u)) 0)
    (hmerge : ∀ w z n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) (t : Fin n' → J.ι z) l l', Function.Surjective π → MergedPts π l l' → Room P.m P.Y (1 / 6) l →
      (∀ c c', π c = π c' → ‖(l c).2.2 - (l c').2.2‖ ≤ P.ε₀ * L) → Ψ w z n' o t l' ≠ 0 → g w z n (o ∘ π) (t ∘ π) l = g w z n' o t l') :
    IsSym P (mulB (fun N => |K N|) fun N => |M N|) L (A * ε) (fun w z n o t l => Ψ w z n o t l * g w z n o t l) := by
  have hL := h.scale_pos
  have hA := h.amp
  have hroom : ∀ {n : ℕ} {l : Fin n → Pt}, Room P.m P.Y (1 / 6) l → {l : Fin n → Pt | Room P.m P.Y (1 / 6) l} ∈ nhds l := fun hl => (isOpen_room _ _ _).mem_nhds hl
  have hΨ : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → ContDiffAt ℝ (⊤ : ℕ∞) (Ψ w z n o t) l := fun w z n o t l hl => (h.smooth w z n o t).contDiffAt (hroom hl)
  have hloc : ∀ w z n o t (l : Fin n → Pt), ¬ (∃ᶠ l' in nhds l, Ψ w z n o t l' ≠ 0) → ∀ᶠ l' in nhds l, Ψ w z n o t l' * g w z n o t l' = 0 := fun w z n o t l h0 => by
    rw [Filter.not_frequently] at h0
    filter_upwards [h0] with l' h1
    rw [not_not.1 h1, zero_mul]
  -- the bound for one label
  have key : ∀ N w z n o t l, Room P.m P.Y (1 / 6) l → symDeriv L N (fun l => Ψ w z n o t l * g w z n o t l) l ≤ ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) * (ε * |M (N - i)|)) * symDeriv L i (Ψ w z n o t) l := fun N w z n o t l hl => by
    by_cases h0 : ∃ᶠ l' in nhds l, Ψ w z n o t l' ≠ 0
    · have h1 := hg w z n o t l hl h0
      refine (symDeriv_mul_le (hΨ w z n o t l hl) (contDiffAt_of_DB hL.ne' h1) L N).trans (Finset.sum_le_sum fun i _ => ?_)
      have h2 : symDeriv L (N - i) (g w z n o t) l ≤ ε * |M (N - i)| := (h1.2 (N - i)).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)
      have h3 := symDeriv_nonneg L i (Ψ w z n o t) l
      calc _ ≤ (N.choose i : ℝ) * symDeriv L i (Ψ w z n o t) l * (ε * |M (N - i)|) := by gcongr
        _ = _ := by ring
    · rw [symDeriv_eq_zero L N (hloc w z n o t l h0)]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (symDeriv_nonneg _ _ _ _)
  -- the sum over the labels
  have total : ∀ (N : ℕ) (D : ℕ → ℝ), (∀ i, D i ≤ K i * A * L ^ (P.δ * i)) → ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) * (ε * |M (N - i)|)) * D i ≤ mulB (fun N => |K N|) (fun N => |M N|) N * (A * ε) * L ^ (P.δ * N) := fun N D hD => by
    unfold mulB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 : L ^ (P.δ * i) ≤ L ^ (P.δ * N) := Real.rpow_le_rpow_of_exponent_le hL1 (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) P.δ_pos.le)
    have h3 : D i ≤ |K i| * A * L ^ (P.δ * N) := (hD i).trans (by gcongr; exact le_abs_self _)
    calc _ ≤ ((N.choose i : ℝ) * (ε * |M (N - i)|)) * (|K i| * A * L ^ (P.δ * N)) := by gcongr
      _ = _ := by ring
  refine ⟨hL, mul_nonneg hA hε, fun w z n π o t l => by rw [hperm, h.perm], fun w z n o t l hl => ?_, fun N w n o l hl s => ?_, fun N z n t l hl s => ?_, fun w z n n' π o t l l' hπ hM hl hd => ?_, fun w z n o t l h0 => h.occupied _ _ _ _ _ _ (left_ne_zero_of_mul h0),
    fun w z n o t l hl h0 => h.sep _ _ _ _ _ _ hl (left_ne_zero_of_mul h0)⟩
  · by_cases h0 : ∃ᶠ l' in nhds l, Ψ w z n o t l' ≠ 0
    · exact ((hΨ w z n o t l hl).mul (contDiffAt_of_DB hL.ne' (hg w z n o t l hl h0))).contDiffWithinAt
    · exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hloc w z n o t l h0)).contDiffWithinAt
  · refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => key N w z n o t l hl).trans ?_
    rw [sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * (ε * |M (N - i)|)) fun z t i => symDeriv L i (Ψ w z n o t) l]
    exact total N _ fun i => h.row i w n o l hl s
  · refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => key N w z n o t l hl).trans ?_
    rw [sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ) * (ε * |M (N - i)|)) fun w o i => symDeriv L i (Ψ w z n o t) l]
    exact total N _ fun i => h.col i z n t l hl s
  · rw [h.merge w z n n' π o t l l' hπ hM hl hd]
    by_cases h0 : Ψ w z n' o t l' = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hmerge w z n n' π o t l l' hπ hM hl hd h0]

/-! ### Components near each other -/

/-- The positions of the points in the component `x` of `un I` and in the component `y` of `I.split` have distance at most `R`. -/
def nearP (R : ℕ) (x : (un I).W) (y : I.split.W) (n : ℕ) (o : Fin n → (un I).ι x) (t : Fin n → I.split.ι y) : Prop := ∀ c, ‖ptZ (y.2.2 (t c)) - ptZ (x.2 (o c))‖ ≤ R

theorem nearP_comp (R : ℕ) (x : (un I).W) (y : I.split.W) (n n' : ℕ) (π : Fin n → Fin n') (o : Fin n' → (un I).ι x) (t : Fin n' → I.split.ι y) (hπ : Function.Surjective π) :
    nearP R x y n (o ∘ π) (t ∘ π) ↔ nearP R x y n' o t := ⟨fun h c => by obtain ⟨d, rfl⟩ := hπ c; exact h d, fun h c => h (π c)⟩

/-- The symbol `Φ` between components that are near each other. -/
noncomputable def sharp (R : ℕ) (Φ : Sym I I.split) : Sym (un I) I.split := mask (I := un I) (J := I.split) (nearP R) fun x y n o t l => Φ x.1 y n o t l

/-- The number of the components near a given one. -/
noncomputable def cnt (P : CalcParam) (R : ℕ) : ℕ := ((2 * R + 1) * (2 * R + 1)) ^ ⌊4 * P.Y / P.m⌋₊

theorem one_le_cnt (P : CalcParam) (R : ℕ) : 1 ≤ cnt P R := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

open Classical in
/-- **Counting**: near given labels there are boundedly many components. -/
theorem card_near_le {w : I.W} {n : ℕ} {o : Fin n → I.ι w} (ho : Function.Surjective o) (y : Fin n → Graf.V2) (R : ℕ) (X : Finset (I.ι w → ℤ × ℤ)) (hX : ∀ a ∈ X, ∀ c, ‖y c - ptZ (a (o c))‖ ≤ R) : X.card ≤ ((2 * R + 1) * (2 * R + 1)) ^ n := by
  let B : Finset (Fin n → ℤ × ℤ) := Fintype.piFinset fun c => nearZ2 R (y c)
  have h1 : ∀ a ∈ X, a ∘ o ∈ B := fun a ha => Fintype.mem_piFinset.2 fun c => mem_nearZ2 (hX a ha c)
  have h2 : Set.InjOn (fun a : I.ι w → ℤ × ℤ => a ∘ o) X := fun a _ a' _ e => ho.injective_comp_right e
  refine (Finset.card_le_card_of_injOn _ h1 h2).trans ?_
  rw [Fintype.card_piFinset]
  exact (Finset.prod_le_pow_card _ _ ((2 * R + 1) * (2 * R + 1)) fun c _ => card_nearZ2 R _).trans (by simp)

open Classical in
/-- **The symbol between near components is a symbol.** -/
theorem isSym_sharp {Φ : Sym I I.split} (h : IsSym P K L A Φ) (hL1 : 1 ≤ L) (R : ℕ) : IsSym P (fun N => cnt P R * |K N|) L A (sharp R Φ) := by
  have hL := h.scale_pos
  have hA := h.amp
  have hg : ∀ N : ℕ, 0 ≤ L ^ (P.δ * N) := fun N => Real.rpow_nonneg hL.le _
  have hc1 : (1 : ℝ) ≤ cnt P R := by exact_mod_cast one_le_cnt P R
  have hle : ∀ N, K N * A * L ^ (P.δ * N) ≤ cnt P R * |K N| * A * L ^ (P.δ * N) := fun N => by
    have : K N ≤ cnt P R * |K N| := (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hc1)
    have := hg N
    gcongr
  have hne : ∀ {x y n o t l}, sharp R Φ x y n o t l ≠ 0 → Φ x.1 y n o t l ≠ 0 := fun {x y n o t l} h0 h1 => h0 (by unfold sharp mask; simp only [h1, ite_self])
  refine ⟨hL, hA, fun x y n π o t l => ?_, fun x y n o t => ?_, fun N x n o l hl s => ?_, fun N y n t l hl s => ?_, fun x y n n' π o t l l' hπ hM hl hd => ?_, fun x y n o t l h0 => h.occupied _ _ _ _ _ _ (hne h0), fun x y n o t l hl h0 => h.sep _ _ _ _ _ _ hl (hne h0)⟩
  · unfold sharp
    by_cases h1 : nearP R x y n o t
    · rw [mask_pos h1, mask_pos ((nearP_comp R x y n n π o t π.surjective).2 h1)]; exact h.perm _ _ _ _ _ _ _
    · rw [mask_neg h1, mask_neg fun h2 => h1 ((nearP_comp R x y n n π o t π.surjective).1 h2)]
  · unfold sharp
    by_cases h1 : nearP R x y n o t
    · rw [mask_pos h1]; exact h.smooth x.1 y n o t
    · rw [mask_neg h1]; exact contDiffOn_const
  · refine le_trans ?_ ((h.row N x.1 n o l hl s).trans (hle N))
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ => symDeriv_mask_le (nearP R) (fun x y n o t l => Φ x.1 y n o t l) N x y n o t l
  · -- for every component `w` and labels `o` there are boundedly many positions
    let D : ∀ w : I.W, (Fin n → I.ι w) → ℝ := fun w o => symDeriv L N (Φ w y n o t) l
    have hD0 : ∀ w o, 0 ≤ D w o := fun w o => symDeriv_nonneg _ _ _ _
    have hn : n ≤ ⌊4 * P.Y / P.m⌋₊ := hl.n_le P.m_pos P.Y_large
    have h1 : ∀ x : (un I).W, ∀ o : Fin n → I.ι x.1, symDeriv L N (sharp R Φ x y n o t) l ≤ if nearP R x y n o t then D x.1 o else 0 := fun x o => by
      unfold sharp
      by_cases h2 : nearP R x y n o t
      · rw [mask_pos h2, if_pos h2]
      · rw [mask_neg h2, if_neg h2, symDeriv_zero_fun]
    let W : Finset I.W := s.image Sigma.fst
    have h2 : ∑ x ∈ s, ∑ o, symDeriv L N (sharp R Φ x y n o t) l ≤ ∑ w ∈ W, ∑ a ∈ (s.filter fun x => x.1 = w).attach.image fun x => (Finset.mem_filter.1 x.2).2 ▸ x.1.2, ∑ o : Fin n → I.ι w, if nearP R ⟨w, a⟩ y n o t then D w o else 0 := by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun o _ => h1 x o).trans (le_of_eq ?_)
      rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := W) (g := Sigma.fst) fun x hx => Finset.mem_image_of_mem _ hx]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_image, ← Finset.sum_attach]
      · refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨⟨w', a⟩, hx⟩ := x
        obtain rfl : w' = w := (Finset.mem_filter.1 hx).2
        rfl
      · rintro ⟨⟨w₁, a₁⟩, hx₁⟩ - ⟨⟨w₂, a₂⟩, hx₂⟩ - e
        obtain rfl : w₁ = w := (Finset.mem_filter.1 hx₁).2
        obtain rfl : w₂ = w₁ := (Finset.mem_filter.1 hx₂).2
        exact Subtype.ext (congrArg (Sigma.mk w₂) e)
    refine h2.trans ?_
    have h3 : ∀ (w : I.W) (X : Finset (I.ι w → ℤ × ℤ)), ∑ a ∈ X, ∑ o : Fin n → I.ι w, (if nearP (I := I) R ⟨w, a⟩ y n o t then D w o else 0) ≤ cnt P R * ∑ o, D w o := fun w X => by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun o _ => ?_
      by_cases h0 : D w o = 0
      · rw [h0, mul_zero]; exact (Finset.sum_eq_zero fun a _ => by rw [ite_self]).le
      · have ho : Function.Surjective o := by
          obtain ⟨l', hl'⟩ := (freq_of_symDeriv h0).exists
          exact (h.occupied _ _ _ _ _ _ hl').1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hD0 w o)
        have h4 := card_near_le ho (fun c => ptZ (y.2.2 (t c))) R (X.filter fun a => nearP (I := I) R ⟨w, a⟩ y n o t) fun a ha c => (Finset.mem_filter.1 ha).2 c
        exact_mod_cast h4.trans (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hn)
    refine (Finset.sum_le_sum fun w _ => h3 w _).trans ?_
    rw [← Finset.mul_sum]
    have h5 := h.col N y n t l hl W
    have h6 : (cnt P R : ℝ) * ∑ w ∈ W, ∑ o, D w o ≤ cnt P R * (|K N| * A * L ^ (P.δ * N)) := by
      refine mul_le_mul_of_nonneg_left (h5.trans ?_) (Nat.cast_nonneg _)
      have := hg N
      gcongr
      exact le_abs_self _
    exact h6.trans (le_of_eq (by ring))
  · unfold sharp
    by_cases h1 : nearP R x y n' o t
    · rw [mask_pos h1, mask_pos ((nearP_comp R x y n n' π o t hπ).2 h1)]; exact h.merge _ _ _ _ _ _ _ _ _ hπ hM hl hd
    · rw [mask_neg h1, mask_neg fun h2 => h1 ((nearP_comp R x y n n' π o t hπ).1 h2)]

end

end IsingCompleteness.Fin6.Tight
