-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutGlueExp1

/-!
# Tools for `exists_glue_exp` (Part 2): base case, recursive step, and unwinding
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### 1. Symbol composition identities and bounds -/

/-- `adjRegUn` defined here so it is definitionally identical to `adjRegUn` in `FinalUncutGlue.lean`. -/
def adjRegUn2 {I : Idx} (B : Reg I) (s C₃ L : ℝ) : Reg (un I) :=
  fun x => cellB C₃ L x.2 ∩ nbhd s (B x.1)

theorem delta_le_one (P : CalcParam) : P.δ ≤ 1 := by
  have h8 := P.δ_small
  have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
    have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
    linarith only [this]
  nlinarith only [h8, h9, P.δ_pos]

/-- Composing any symbol `Φ : Sym J J'` on the right with `(oneS Z ρ J).adj` multiplies by `fd Z ρ J`. -/
theorem comp_oneS_adj_eq {J J' : Idx} (Φ : Sym J J') (Z : Cut) (ρ : ℝ)
    (z : (un J).W) (y : J'.W) (n : ℕ) (o : Fin n → (un J).ι z) (t : Fin n → J'.ι y) (l : Fin n → Pt) :
    (Φ.comp (oneS Z ρ J).adj) z y n o t l = Φ z.1 y n o t l * fd Z ρ J z n o l := by
  have hne : ∀ (w : J.W) (a : Fin n → J.ι w),
      (oneS Z ρ J).adj z w n o a l ≠ 0 → (⟨w, a⟩ : Σ w : J.W, Fin n → J.ι w) = ⟨z.1, o⟩ :=
    fun w a h0 => (oneS_eq (fun h1 : oneS Z ρ J w z n a o l = 0 => h0 (by simp [Sym.adj, h1]))).1
  unfold Sym.comp
  rw [tsum_eq_single z.1, Finset.sum_eq_single o]
  · congr 1
    exact splitSym_real Z ρ J z.1 (unW z) n o _ l
  · intro a _ ha
    by_contra h0
    exact ha (eq_of_heq (Sigma.mk.inj_iff.1 (hne _ _ (right_ne_zero_of_mul h0))).2)
  · exact fun h0 => absurd (Finset.mem_univ _) h0
  · intro w hw
    refine Finset.sum_eq_zero fun a _ => ?_
    by_contra h0
    exact hw (Sigma.mk.inj_iff.1 (hne _ _ (right_ne_zero_of_mul h0))).1

/-- `Φ.comp (oneS Z ρ J).adj` is `IsSym` at scale `ρ` whenever `Φ` and `oneS Z ρ J` are `IsSym` at scale `ρ`. -/
theorem isSym_comp_oneS_adj {K_Φ K_one : ℕ → ℝ} {ρ A : ℝ} {J J' : Idx} {Φ : Sym J J'} {Z : Cut}
    (hΦ : IsSym P K_Φ ρ A Φ) (hone : IsSym P K_one ρ 1 (oneS Z ρ J)) :
    IsSym P (mulB (fun N => |K_Φ N|) fun N => |K_one N|) ρ A (Φ.comp (oneS Z ρ J).adj) := by
  classical
  have hρ0 : 0 < ρ := hΦ.scale_pos
  have hA0 : 0 ≤ A := hΦ.amp
  have hroom : ∀ {n : ℕ} {l : Fin n → Pt}, Room P.m P.Y (1 / 6) l →
      {l' : Fin n → Pt | Room P.m P.Y (1 / 6) l'} ∈ nhds l :=
    fun hl => (isOpen_room _ _ _).mem_nhds hl
  have key : ∀ N (z : (un J).W) (y : J'.W) n o t l, Room P.m P.Y (1 / 6) l →
      symDeriv ρ N ((Φ.comp (oneS Z ρ J).adj) z y n o t) l ≤
        ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          (symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l) := by
    intro N z y n o t l hl
    have heq : (Φ.comp (oneS Z ρ J).adj) z y n o t =
        fun l' => Φ z.1 y n o t l' * oneS Z ρ J z.1 z n o o l' :=
      funext fun l' => comp_oneS_adj_eq Φ Z ρ z y n o t l'
    rw [heq]
    have c1 : ContDiffAt ℝ (⊤ : ℕ∞) (Φ z.1 y n o t) l := (hΦ.smooth z.1 y n o t).contDiffAt (hroom hl)
    have c2 : ContDiffAt ℝ (⊤ : ℕ∞) (oneS Z ρ J z.1 z n o o) l := (hone.smooth z.1 z n o o).contDiffAt (hroom hl)
    refine (symDeriv_mul_le c1 c2 ρ N).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have hrpow_add : ∀ {N i : ℕ}, i ∈ Finset.range (N + 1) →
      ρ ^ (P.δ * (i : ℝ)) * ρ ^ (P.δ * ((N - i : ℕ) : ℝ)) = ρ ^ (P.δ * (N : ℝ)) := by
    intro N i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← Real.rpow_add hρ0]
    congr 1
    rw [Nat.cast_sub hiN]
    ring
  refine ⟨hρ0, hA0,
    fun z y n π o t l => by
      rw [comp_oneS_adj_eq, comp_oneS_adj_eq, hΦ.perm]
      congr 1
      exact hone.perm z.1 z n π o o l,
    fun z y n o t => by
      have heq : (Φ.comp (oneS Z ρ J).adj) z y n o t =
          fun l' => Φ z.1 y n o t l' * oneS Z ρ J z.1 z n o o l' :=
        funext fun l' => comp_oneS_adj_eq Φ Z ρ z y n o t l'
      rw [heq]
      exact (hΦ.smooth z.1 y n o t).mul (hone.smooth z.1 z n o o),
    fun N z n o l hl s => ?_,
    fun N y n t l hl s => ?_,
    fun z y n n' π o t l l' hπ hM hl hd => by
      rw [comp_oneS_adj_eq, comp_oneS_adj_eq,
        hΦ.merge z.1 y n n' π o t l l' hπ hM hl hd]
      congr 1
      exact hone.merge z.1 z n n' π o o l l' hπ hM hl hd,
    fun z y n o t l h0 => by
      rw [comp_oneS_adj_eq] at h0
      exact hΦ.occupied z.1 y n o t l (left_ne_zero_of_mul h0),
    fun z y n o t l hl h0 => by
      rw [comp_oneS_adj_eq] at h0
      exact hΦ.sep z.1 y n o t l hl (left_ne_zero_of_mul h0)⟩
  · -- row bound
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ => key N z y n o t l hl).trans ?_
    rw [sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ))
      fun y t i => symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l]
    unfold mulB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hfd_i : symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l ≤
        |K_one (N - i)| * ρ ^ (P.δ * ((N - i : ℕ) : ℝ)) := by
      have h1 : symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l ≤
          ∑ x ∈ ({z} : Finset (un J).W), ∑ t', symDeriv ρ (N - i) (oneS Z ρ J z.1 x n o t') l := by
        rw [Finset.sum_singleton]
        exact Finset.single_le_sum (fun _ _ => symDeriv_nonneg _ _ _ _) (Finset.mem_univ o)
      refine h1.trans ((hone.row (N - i) z.1 n o l hl {z}).trans ?_)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hρ0.le _)
    have hrow_i : ∑ y ∈ s, ∑ t, symDeriv ρ i (Φ z.1 y n o t) l ≤
        |K_Φ i| * A * ρ ^ (P.δ * (i : ℝ)) :=
      (hΦ.row i z.1 n o l hl s).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA0) (Real.rpow_nonneg hρ0.le _))
    have hpull : ∑ y ∈ s, ∑ t, symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l =
        (∑ y ∈ s, ∑ t, symDeriv ρ i (Φ z.1 y n o t) l) * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l := by
      simp only [Finset.sum_mul]
    rw [hpull]
    have hmul := mul_le_mul hrow_i hfd_i (symDeriv_nonneg _ _ _ _) (by positivity)
    calc (N.choose i : ℝ) * ((∑ y ∈ s, ∑ t, symDeriv ρ i (Φ z.1 y n o t) l) *
            symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l)
        ≤ (N.choose i : ℝ) * ((|K_Φ i| * A * ρ ^ (P.δ * (i : ℝ))) *
            (|K_one (N - i)| * ρ ^ (P.δ * ((N - i : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = (N.choose i : ℝ) * |K_Φ i| * |K_one (N - i)| * A *
            (ρ ^ (P.δ * (i : ℝ)) * ρ ^ (P.δ * ((N - i : ℕ) : ℝ))) := by ring
      _ = (N.choose i : ℝ) * |K_Φ i| * |K_one (N - i)| * A * ρ ^ (P.δ * (N : ℝ)) := by
          rw [hrpow_add hi]
  · -- col bound
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun o _ => key N z y n o t l hl).trans ?_
    rw [sum_swap3 s (Finset.range (N + 1)) (fun i => (N.choose i : ℝ))
      fun z o i => symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l]
    unfold mulB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    let W : Finset J.W := s.image Sigma.fst
    have hfib : ∑ z ∈ s, ∑ o, symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l =
        ∑ w ∈ W, ∑ a ∈ (s.filter fun z => z.1 = w).attach.image (fun z => (Finset.mem_filter.1 z.2).2 ▸ z.1.2),
          ∑ o : Fin n → J.ι w, symDeriv ρ i (Φ w y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J w ⟨w, a⟩ n o o) l := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := W) (g := Sigma.fst) fun z hz => Finset.mem_image_of_mem _ hz]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_image, ← Finset.sum_attach]
      · refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨⟨w', a⟩, hz⟩ := z
        obtain rfl : w' = w := (Finset.mem_filter.1 hz).2
        rfl
      · rintro ⟨⟨w₁, a₁⟩, hz₁⟩ - ⟨⟨w₂, a₂⟩, hz₂⟩ - e
        obtain rfl : w₁ = w := (Finset.mem_filter.1 hz₁).2
        obtain rfl : w₂ = w₁ := (Finset.mem_filter.1 hz₂).2
        exact Subtype.ext (congrArg (Sigma.mk w₂) e)
    have hinner : ∀ (w : J.W) (X : Finset (J.ι w → ℤ × ℤ)),
        ∑ a ∈ X, ∑ o : Fin n → J.ι w,
          symDeriv ρ i (Φ w y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J w ⟨w, a⟩ n o o) l ≤
          (|K_one (N - i)| * ρ ^ (P.δ * ((N - i : ℕ) : ℝ))) * ∑ o : Fin n → J.ι w, symDeriv ρ i (Φ w y n o t) l := by
      intro w X
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun o _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (symDeriv_nonneg _ _ _ _)
      have h1 : ∑ a ∈ X, symDeriv ρ (N - i) (oneS Z ρ J w ⟨w, a⟩ n o o) l ≤
          ∑ x ∈ X.map ⟨fun a => (⟨w, a⟩ : (un J).W), fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩,
            ∑ t', symDeriv ρ (N - i) (oneS Z ρ J w x n o t') l := by
        rw [Finset.sum_map]
        exact Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (fun _ _ => symDeriv_nonneg _ _ _ _) (Finset.mem_univ o)
      refine h1.trans ((hone.row (N - i) w n o l hl _).trans ?_)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hρ0.le _)
    have hcol_i : ∑ w ∈ W, ∑ o, symDeriv ρ i (Φ w y n o t) l ≤
        |K_Φ i| * A * ρ ^ (P.δ * (i : ℝ)) :=
      (hΦ.col i y n t l hl W).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA0) (Real.rpow_nonneg hρ0.le _))
    have htot : ∑ z ∈ s, ∑ o, symDeriv ρ i (Φ z.1 y n o t) l * symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l ≤
        (|K_one (N - i)| * ρ ^ (P.δ * ((N - i : ℕ) : ℝ))) * (|K_Φ i| * A * ρ ^ (P.δ * (i : ℝ))) := by
      rw [hfib]
      refine (Finset.sum_le_sum fun w _ => hinner w _).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcol_i (by positivity)
    calc (N.choose i : ℝ) * ∑ z ∈ s, ∑ o, symDeriv ρ i (Φ z.1 y n o t) l *
            symDeriv ρ (N - i) (oneS Z ρ J z.1 z n o o) l
        ≤ (N.choose i : ℝ) * ((|K_one (N - i)| * ρ ^ (P.δ * ((N - i : ℕ) : ℝ))) *
            (|K_Φ i| * A * ρ ^ (P.δ * (i : ℝ)))) :=
          mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
      _ = (N.choose i : ℝ) * |K_Φ i| * |K_one (N - i)| * A *
            (ρ ^ (P.δ * (i : ℝ)) * ρ ^ (P.δ * ((N - i : ℕ) : ℝ))) := by ring
      _ = (N.choose i : ℝ) * |K_Φ i| * |K_one (N - i)| * A * ρ ^ (P.δ * (N : ℝ)) := by
          rw [hrpow_add hi]

/-- Sharp-cutoff composition identity for any sharp radius `R ≥ 2 * (⌈C⌉₊ + 2)`. -/
theorem comp_oneS_adj_ge {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {ρ : ℝ} (hρ : 0 < ρ)
    {R : ℕ} (hR : 2 * (⌈C⌉₊ + 2) ≤ R) {I : Idx} (x : (un I).W) (y : I.split.W) (n : ℕ)
    (o : Fin n → (un I).ι x) (t : Fin n → I.split.ι y) (l : Fin n → Pt)
    (hl : Room P.m P.Y (1 / 6) l) :
    ((Z.splitSym ρ I).comp (oneS Z ρ I).adj) x y n o t l =
      ((sharp R (Z.splitSym ρ I)).comp (Sym.diag (fd Z ρ I))) x y n o t l := by
  have h2 : sharp R (Z.splitSym ρ I) x y n o t l ≠ 0 → Function.Surjective o := fun h0 => by
    have h3 : Z.splitSym ρ I x.1 y n o t l ≠ 0 := fun h4 => h0 (by unfold sharp mask; simp only [h4, ite_self])
    exact (lab_of_ne h3).choose_spec.2.2
  rw [comp_oneS_adj_eq, comp_diag _ _ h2]
  by_cases h0 : Z.splitSym ρ I x.1 y n o t l * fd Z ρ I x n o l = 0
  · rw [h0]
    rcases mul_eq_zero.1 h0 with h3 | h3
    · unfold sharp mask; simp only [h3, ite_self, zero_mul]
    · rw [h3, mul_zero]
  · have hadm := hl.adm P.m_pos P.Y_large
    have a1 := (hZ.farH.near hρ hadm (sv_ne (left_ne_zero_of_mul h0))).2.2
    have a2 := (hZ.farH.near hρ hadm (sv_ne (x := unW x) (right_ne_zero_of_mul h0))).2.2
    have hR_real : (2 * (⌈C⌉₊ + 2) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h3 : nearP R x y n o t := fun i => by
      have e : ptZ (y.2.2 (t i)) - ptZ (x.2 (o i)) =
          (ρ⁻¹ • (l i).2.2 - ptZ (x.2 (o i))) - (ρ⁻¹ • (l i).2.2 - ptZ (y.2.2 (t i))) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add (a2 i) (a1 i)).trans ?_)
      have hCeil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      linarith only [hCeil, hR_real]
    unfold sharp
    rw [mask_pos h3]

/-- Coarse symbol identity on `Room`: at scale `L₁ ≥ ρ`, `((Z.splitSym L₁ I).comp (oneS Z ρ I).adj)` agrees with
the pullback along `embCoarse L₁ ρ` of `((sharp R' (Z.splitSym L₁ I)).comp (oneS Z ρ (un I)).adj)` whenever `R' ≥ 2 * (⌈C⌉₊ + 2) + 2`. -/
theorem comp_oneS_adj_coarse {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C)
    {ρ L₁ : ℝ} (hρ : 0 < ρ) (hρL₁ : ρ ≤ L₁)
    {R' : ℕ} (hR' : 2 * (⌈C⌉₊ + 2) + 2 ≤ R') {I : Idx}
    (x : (un I).W) (y : I.split.W) (n : ℕ)
    (o : Fin n → (un I).ι x) (t : Fin n → I.split.ι y) (l : Fin n → Pt)
    (hl : Room P.m P.Y (1 / 6) l) :
    ((Z.splitSym L₁ I).comp (oneS Z ρ I).adj) x y n o t l =
      pullS (embCoarse L₁ ρ) (fun _ => Equiv.refl _)
        ((sharp R' (Z.splitSym L₁ I)).comp (oneS Z ρ (un I)).adj) x y n o t l := by
  have hL₁ : 0 < L₁ := hρ.trans_le hρL₁
  rw [comp_oneS_adj_eq]
  change Z.splitSym L₁ I x.1 y n o t l * fd Z ρ I x n o l =
    ((sharp R' (Z.splitSym L₁ I)).comp (oneS Z ρ (un I)).adj) (embCoarse L₁ ρ x) y n o t l
  rw [comp_oneS_adj_eq, fd_un_eq Z ρ (embCoarse L₁ ρ x) n o l]
  change Z.splitSym L₁ I x.1 y n o t l * fd Z ρ I x n o l =
    sharp R' (Z.splitSym L₁ I) ⟨x.1, coarse L₁ ρ x.2⟩ y n o t l * fd Z ρ I x n o l
  by_cases h0 : Z.splitSym L₁ I x.1 y n o t l * fd Z ρ I x n o l = 0
  · rw [h0]
    rcases mul_eq_zero.1 h0 with h3 | h3
    · unfold sharp mask; simp only [h3, ite_self, zero_mul]
    · rw [h3, mul_zero]
  · have hadm := hl.adm P.m_pos P.Y_large
    have a1 := (hZ.farH.near hL₁ hadm (sv_ne (left_ne_zero_of_mul h0))).2.2
    have a2 := (hZ.farH.near hρ hadm (sv_ne (x := unW x) (right_ne_zero_of_mul h0))).2.2
    have hR'_real : (2 * (⌈C⌉₊ + 2) + 2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'
    have hrat_nonneg : 0 ≤ ρ / L₁ := div_nonneg hρ.le hL₁.le
    have hrat_le1 : ρ / L₁ ≤ 1 := (div_le_one hL₁).2 hρL₁
    have hnear : nearP (I := I) R' ⟨x.1, coarse L₁ ρ x.2⟩ y n o t := fun i => by
      have hscale_a2 : ‖L₁⁻¹ • (l i).2.2 - (ρ / L₁) • ptZ (x.2 (o i))‖ ≤ C + 2 := by
        have esm : L₁⁻¹ • (l i).2.2 - (ρ / L₁) • ptZ (x.2 (o i)) =
            (ρ / L₁) • (ρ⁻¹ • (l i).2.2 - ptZ (x.2 (o i))) := by
          rw [smul_sub, smul_smul]
          congr 2
          field_simp [hρ.ne', hL₁.ne']
        rw [esm, norm_smul, Real.norm_of_nonneg hrat_nonneg]
        have hC0 : 0 ≤ C + 2 := (norm_nonneg _).trans (a2 i)
        calc (ρ / L₁) * ‖ρ⁻¹ • (l i).2.2 - ptZ (x.2 (o i))‖
            ≤ 1 * (C + 2) := mul_le_mul hrat_le1 (a2 i) (norm_nonneg _) zero_le_one
          _ = C + 2 := one_mul _
      have a3 : ‖(ρ / L₁) • ptZ (x.2 (o i)) - ptZ (coarse L₁ ρ x.2 (o i))‖ ≤ 2 :=
        norm_ptZ_coarse_le L₁ ρ x.2 (o i)
      have e : ptZ (y.2.2 (t i)) - ptZ (coarse L₁ ρ x.2 (o i)) =
          ((L₁⁻¹ • (l i).2.2 - (ρ / L₁) • ptZ (x.2 (o i))) +
            ((ρ / L₁) • ptZ (x.2 (o i)) - ptZ (coarse L₁ ρ x.2 (o i)))) -
          (L₁⁻¹ • (l i).2.2 - ptZ (y.2.2 (t i))) := by abel
      change ‖ptZ (y.2.2 (t i)) - ptZ (coarse L₁ ρ x.2 (o i))‖ ≤ (R' : ℝ)
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hscale_a2 a3)) (a1 i)).trans ?_)
      have hCeil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      linarith only [hCeil, hR'_real]
    unfold sharp
    rw [mask_pos hnear]

/-! ### 2. Uniform operator norm of `sharp R' (Z.splitSym L₁ I)` (independent of `D`) -/

/-- Operator norm bound for `sharp (2 * (⌈C⌉₊ + 2) + ⌈2 * (3 : ℝ)⌉₊ + 2) (Z.splitSym L₁ I)`, independent of `D`. -/
theorem exists_sharp_norm (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) :
    let R₁ : ℕ := ⌈C⌉₊ + 2
    let R' : ℕ := 2 * R₁ + ⌈2 * (3 : ℝ)⌉₊ + 2
    ∃ (C_sharp L_sh : ℝ), 2 ≤ C_sharp ∧ 1 ≤ L_sh ∧
      ∀ L₁ ≥ L_sh, ∀ (I : Idx) (B' : Reg (un I)),
        IsCell L₁ B' →
        (R₁ : ℝ) * L₁ ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) →
          ‖𝒞.op L₁ B' (sharp R' (Z.splitSym L₁ I))‖ ≤ C_sharp := by
  intro R₁ R'
  obtain ⟨K_one, h_one⟩ := exists_one_consts hZ
  let K_sh : ℕ → ℝ := fun N => cnt P R' * |K_one N|
  obtain ⟨C_nm, L_nm, hnorm⟩ := 𝒞.norm_le K_sh
  let C_sharp : ℝ := max 2 (|K_sh 0| + |C_nm| + 2)
  refine ⟨C_sharp, max 1 L_nm, le_max_left _ _, le_max_left _ _, fun L₁ hL₁ I B' hcell hgR => ?_⟩
  have hL₁1 : 1 ≤ L₁ := (le_max_left _ _).trans hL₁
  have hL₁0 : 0 < L₁ := by linarith only [hL₁1]
  have hL₁_nm : L_nm ≤ L₁ := (le_max_right _ _).trans hL₁
  have hsym_sp : IsSym P K_one L₁ 1 (Z.splitSym L₁ I) := (h_one L₁ L₁ I hL₁1 le_rfl).1
  have htocut : ToCut P K_one L₁ 1 R₁ (Z.splitSym L₁ I) :=
    ⟨hsym_sp, fun _ _ _ _ _ _ h0 => (lab_of_ne h0).choose,
      fun _ _ _ _ _ l hl h0 c => ((hZ.farH.near hL₁0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 c).trans
        (by simp only [R₁]; push_cast; linarith [Nat.le_ceil C])⟩
  have hsym_sh : IsSym P K_sh L₁ 1 (sharp R' (Z.splitSym L₁ I)) := isSym_sharp hsym_sp hL₁1 R'
  have htame_sh : Tame P 𝒞.r₀ L₁ B' (sharp R' (Z.splitSym L₁ I)) := tame_sharp htocut hgR R' B' 𝒞.r₀
  have h1 := hnorm L₁ hL₁_nm (un I) I.split (sharp R' (Z.splitSym L₁ I)) 1 (|K_sh 0| * 1) B'
    hsym_sh hcell htame_sh hsym_sh.supLE
  have hdec : L₁ ^ (-(P.δ / 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL₁1 (by have := P.δ_pos; linarith only [this])
  have a1 : C_nm * 1 * L₁ ^ (-(P.δ / 4)) ≤ |C_nm| := by
    calc C_nm * 1 * L₁ ^ (-(P.δ / 4)) ≤ |C_nm| * L₁ ^ (-(P.δ / 4)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hL₁0.le _)
      _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec (abs_nonneg _)
      _ = |C_nm| := mul_one _
  have h2 : |K_sh 0| * 1 + C_nm * 1 * L₁ ^ (-(P.δ / 4)) ≤ |K_sh 0| + |C_nm| + 2 := by linarith only [a1]
  exact (h1.trans h2).trans (le_max_right _ _)

/-! ### 3. Base case (`X ≤ ρ ^ D`) -/

set_option maxHeartbeats 1200000 in
/-- Base case of `exists_glue_exp`: when `0 ≤ X ≤ ρ ^ D` (`D ≥ 2`). -/
theorem exists_glue_base (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 3 / 4 * P.Y) (K₂ : ℝ) (hK₂ : 1 ≤ K₂)
    (D : ℕ) (hD : 2 ≤ D) :
    ∃ (C_base L_base : ℝ), 1 ≤ C_base ∧ 3 ≤ L_base ∧ ∀ ρ ≥ L_base, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      0 ≤ X → X ≤ ρ ^ D → InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (U : T.Fam (un I)) (Y' q η : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y → 0 ≤ η →
        IsState Em r ρ Y' q (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
        (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
        (∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) →
        (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
        ‖G‖ ≤ q →
        IsSum N (atomF Em hφ K₂ ρ I G) F →
        ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
          ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
            (C_base * η + C_base * ρ ^ (-(P.δ / 8))) * q := by
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, hZ.sep, hZ.c_le]
  have hC0 : 0 ≤ C := by linarith [hZ.C_ge]
  have hC₃_3 : 3 ≤ C₃ := by linarith only [hC0, hC₃]
  have hδ_pos := P.δ_pos
  have hδ_le1 := delta_le_one P
  have hPY_pos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  set n₀ : ℕ := ⌈P.Y / T.m⌉₊
  let R₁ : ℕ := ⌈C⌉₊ + 2
  let R_tocut : ℕ := 2 * R₁
  let R_base : ℕ := R_tocut + ⌈2 * (K₂ + 1)⌉₊ + 2
  have hR_base_ge : 2 * (⌈C⌉₊ + 2) ≤ R_base := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨K_one, h_one⟩ := exists_one_consts hZ
  obtain ⟨M_fd, hM_fd⟩ := exists_splitSym_DB hZ.farH
  let K_sh : ℕ → ℝ := fun N => cnt P R_base * |K_one N|
  let K_c_lhs : ℕ → ℝ := mulB (fun N => |K_one N|) fun N => |K_one N|
  let K_c_rhs : ℕ → ℝ := mulB (fun N => |K_sh N|) fun N => |M_fd N|
  let K_all : ℕ → ℝ := fun N => |K_one N| + |K_sh N| + |K_c_lhs N| + |K_c_rhs N|
  have hk_one : ∀ N, K_one N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [le_abs_self (K_one N), abs_nonneg (K_sh N), abs_nonneg (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_sh : ∀ N, K_sh N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), le_abs_self (K_sh N), abs_nonneg (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_lhs : ∀ N, K_c_lhs N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_sh N), le_abs_self (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_rhs : ∀ N, K_c_rhs N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_sh N), abs_nonneg (K_c_lhs N), le_abs_self (K_c_rhs N)]
  -- Calculus & atom constants
  obtain ⟨A_bes, R_bes, hA_bes1, _, hbes⟩ := exists_atoms_le Em hIn hω hφ (by positivity : (0 : ℝ) ≤ K₂)
  obtain ⟨L_at_st, _, hat_st⟩ := exists_atoms_state Em hIn hω hφ K₂
  obtain ⟨L_atF_st, _, hatF_st⟩ := exists_atomF_state_cellR Em hIn hω hφ hK₂
  obtain ⟨c_loc, hc_loc, hloc₀⟩ := 𝒞.localize K_one r hr
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc₀ 1
  obtain ⟨L_abs, _, habs⟩ := exists_absorb C_loc c_loc hc_loc
  let r₁ : ℝ := min 1 (min r (c_loc / 2))
  have hr₁ : 0 < r₁ := lt_min one_pos (lt_min hr (half_pos hc_loc))
  obtain ⟨C_sn, L_sn, hC_sn0, _, hsn⟩ := split_norm 𝒞 hZ.farH hZ.sep r₁ hr₁
  obtain ⟨C_nm, L_nm, hnorm⟩ := 𝒞.norm_le K_all
  obtain ⟨C_cmp, L_cmp, hcomp⟩ := 𝒞.comp K_all r₁ hr₁
  obtain ⟨L_cgr, hcgr⟩ := op_congr 𝒞 K_all
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K_all r₁ hr₁ 1
  obtain ⟨L_td, htd⟩ := Tame.diag P 𝒞.r₀ hr0.le
  obtain ⟨C_cs, L_cs, hC_cs0, _, hcs⟩ := exists_cells_sharp 𝒞 hr1 K_one one_pos (K₂ + 1) R_tocut (2 * D * n₀)
  obtain ⟨L_eR, _, heR⟩ := exists_scale_le_exp (max (C₃ + 2 * K₂ + 6) (R_tocut : ℝ))
  obtain ⟨L_rm, hrm3, hrm⟩ := exists_room 1
  -- Constants
  let q_U : ℝ := |C_loc| + 1
  let q_F : ℝ := Real.sqrt A_bes + 1
  let q_tot : ℝ := q_U + q_F
  let C_S : ℝ := |K_all 0| + |C_nm| + 2
  let C_base : ℝ := max 1 (C_S + |C_loc| + C_S * |C_loc| + Real.sqrt C_sn * q_tot + 2 * |C_cmp| + 3 * |C_reg| + C_cs)
  let L_base : ℝ := max (max (max L_rm (Real.exp 4)) (max (2 * K₂ + 11) R_bes))
    (max (max (max L_at_st L_atF_st) (max L_loc L_abs))
      (max (max (max L_sn L_nm) (max L_cmp L_cgr)) (max (max L_reg L_td) (max L_cs L_eR))))
  refine ⟨C_base, L_base, le_max_left _ _, hrm3.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun ρ hρ I B X hX0 hXD hB hX_exp U Y' q η N G F hY'0 hY' hη0 hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err => ?_⟩
  have hL_left := (le_max_left _ _).trans hρ
  have hL_right := (le_max_right _ _).trans hρ
  have hρ_rm : L_rm ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_left
  have hρ_exp4 : Real.exp 4 ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_left
  have hρ_2K11 : 2 * K₂ + 11 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_left
  have hρ_bes : R_bes ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_left
  have hL_r1 := (le_max_left _ _).trans hL_right
  have hL_r2 := (le_max_right _ _).trans hL_right
  have hρ_at_st : L_at_st ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r1
  have hρ_atF_st : L_atF_st ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r1
  have hρ_loc : L_loc ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r1
  have hρ_abs : L_abs ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r1
  have hL_r2a := (le_max_left _ _).trans hL_r2
  have hL_r2b := (le_max_right _ _).trans hL_r2
  have hρ_sn : L_sn ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r2a
  have hρ_nm : L_nm ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r2a
  have hρ_cmp : L_cmp ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r2a
  have hρ_cgr : L_cgr ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r2a
  have hρ_reg : L_reg ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r2b
  have hρ_td : L_td ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r2b
  have hρ_cs : L_cs ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r2b
  have hρ_eR : L_eR ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r2b
  have hρ3 : 3 ≤ ρ := hrm3.trans hρ_rm
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hq0 : 0 ≤ q := (norm_nonneg G).trans hG_norm
  have h100_ρ : 0 ≤ ρ ^ (1 / 100 : ℝ) := Real.rpow_nonneg hρ0.le _
  have heR_ρ := heR ρ hρ_eR
  -- Restrict N, G to ≤ n₀ factors
  obtain ⟨N', G', hN'_factors, hN'_sub, hG'_out, hG'_norm, hatomF_eq, hF'_sum⟩ :=
    exists_restrict_N Em hφ hb hm K₂ ρ N G F hG_out hG_norm hF_sum
  have hN'_B : ∀ w, ∀ a ∈ N' w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w) :=
    fun w a ha => hN_sub w a (hN'_sub w ha)
  have hN'_poly : ∀ w, ((N' w).card : ℝ) ≤ ρ ^ (2 * D * n₀) :=
    card_fine_cells_le hD hK₂ hρ_2K11 hX0 hXD hB hN'_factors hN'_B
  -- Regions
  set B_un : Reg (un I) := adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  set B_pad : Reg I := Reg.nbhd ((C₃ + 2 * K₂ + 5) * ρ) B
  set B_both : Reg (un I) := fun x => cellB (C₃ + K₂ + 4) ρ x.2
  set B_cell : Reg (un I) := cellR (K₂ + 1) ρ N'
  have hg_CK : (C₃ + 2 * K₂ + 6) * ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le).trans heR_ρ
  have hg_R : (R_tocut : ℝ) * ρ ≤ Real.exp (3 * ρ ^ (1 / 100 : ℝ)) :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le).trans heR_ρ).trans
      (Real.exp_le_exp.2 (by linarith only [h100_ρ]))
  have hcell_un : IsCell ρ B_un := fun x =>
    ⟨fun i => gridPt ρ (x.2 i), fun _ hy => (hy.1.trans (by nlinarith only [hK₂, hρ0])).trans
      (hg_CK.trans (Real.exp_le_exp.2 (by linarith only [h100_ρ])))⟩
  have hcell_both : IsCell ρ B_both := fun x =>
    ⟨fun i => gridPt ρ (x.2 i), fun _ hy => (hy.trans (by nlinarith only [hK₂, hρ0])).trans
      (hg_CK.trans (Real.exp_le_exp.2 (by linarith only [h100_ρ])))⟩
  have hcell_cell : IsCell ρ B_cell :=
    isCell_cellR N' ((by nlinarith only [hC₃_3, hK₂, hρ0] : (K₂ + 1) * ρ ≤ (C₃ + 2 * K₂ + 6) * ρ).trans
      (hg_CK.trans (Real.exp_le_exp.2 (by linarith only [h100_ρ]))))
  have hpad_exp : X + (C₃ + 2 * K₂ + 5) * ρ ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by
    have a2 : ρ ^ (1 / 300 : ℝ) ≤ ρ ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
    have a3 : Real.exp (ρ ^ (1 / 300 : ℝ)) ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 a2
    have a4 : 2 ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ρ ^ (1 / 100 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
      linarith [Real.add_one_le_exp (ρ ^ (1 / 100 : ℝ))]
    have a5 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [a5]
    have e1 : X + (C₃ + 2 * K₂ + 5) * ρ ≤ 2 * Real.exp (ρ ^ (1 / 100 : ℝ)) := by
      have : (C₃ + 2 * K₂ + 5) * ρ ≤ (C₃ + 2 * K₂ + 6) * ρ := by linarith only [hρ0]
      linarith only [hX_exp, a3, this, hg_CK]
    nlinarith only [e1, a4, Real.exp_pos (ρ ^ (1 / 100 : ℝ))]
  have hcell_pad : IsCell ρ B_pad := (hB.nbhd (s := (C₃ + 2 * K₂ + 5) * ρ)).isCell hpad_exp
  -- Energy bound (1 + 1 / log ρ) * Y' ≤ P.Y
  have hlog4 : 4 ≤ Real.log ρ := by
    have := Real.log_le_log (Real.exp_pos 4) hρ_exp4
    rwa [Real.log_exp] at this
  have hY_aug_le : (1 + 1 / Real.log ρ) * Y' ≤ P.Y := by
    have hinv : 1 / Real.log ρ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
    nlinarith only [hinv, hY'0, hY', hPY_pos]
  have hY'_le_PY : Y' ≤ P.Y := by linarith only [hY', hPY_pos]
  -- Localize w_U := op ρ B_un (oneS Z ρ I).adj U onto B_pad
  set w_U := 𝒞.op ρ B_un (oneS Z ρ I).adj U
  set B_loc_tgt : Reg I := Reg.nbhd (3 * ρ) B
  have hcell_loc_tgt : IsCell ρ B_loc_tgt :=
    hcell_pad.mono fun _ _ ⟨p', hp', hd⟩ => ⟨p', hp', hd.trans (by nlinarith only [hC₃_3, hK₂, hρ0])⟩
  have hsym_one_adj : IsSym P K_one ρ 1 (oneS Z ρ I).adj := (h_one ρ ρ I hρ1 le_rfl).2.2.2.1
  obtain ⟨u_U, hu_U_raw, hu_U_err⟩ := hloc ρ hρ_loc (un I) I (oneS Z ρ I).adj 1 B_un B_loc_tgt U Y' q
    hsym_one_adj hcell_un hcell_loc_tgt hY'_le_PY hU_st
    (fun x w n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ I w x n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq ht
      obtain ⟨p₁, ⟨_, p₂, hp₂, hd₂⟩, hd₁⟩ := hin i
      dsimp only at hd₁ hd₂
      exact ⟨p₂, hp₂, (dist_triangle _ p₁ p₂).trans ((add_le_add hd₁ hd₂).trans (by nlinarith only [hr1, hρ0]))⟩)
  rw [Nat.cast_one] at hu_U_err
  have hu_U_pad : IsState Em r₁ ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_pad u_U := by
    have hw : IsState Em (c_loc / 2) ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_pad u_U := by
      refine hu_U_raw.widen (fun w => ?_) ?_ ?_
      · rintro ⟨i, p⟩ ⟨p₁, ⟨p₂, hp₂, hd₂⟩, hd₁⟩
        refine ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans ((add_le_add hd₁ hd₂).trans ?_)⟩
        nlinarith only [hr1, hC₃_3, hK₂, hρ0]
      · refine hu_U_raw.norm.trans ?_
        exact mul_le_mul_of_nonneg_right (by simp only [q_U]; linarith [le_abs_self C_loc]) hq0
      · have hq1 : q ≤ q_U * q := le_mul_of_one_le_left hq0 (by simp only [q_U]; linarith [abs_nonneg C_loc])
        calc C_loc * 1 * q * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))
            = q * (C_loc * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))) := by ring
          _ ≤ q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left (habs ρ hρ_abs) hq0
          _ ≤ q_U * q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) :=
              mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    exact IsState.relax hw le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Real.rpow_nonneg hρ0.le _))
  -- State property of F on B_pad via exists_atoms_state at L := K₂ * ρ, R := ρ
  have hF_norm : ‖F‖ ≤ q_F * q := by
    obtain ⟨F_tmp, hF_tmp_sum, hF_tmp_nm⟩ :=
      exists_sum Em hφ (by linarith only [hA_bes1] : (0 : ℝ) ≤ A_bes) (fun ι _ => hbes ι ρ hρ_bes) N' G'
    have hFeq : F = F_tmp := lp.ext (funext fun w => (hF'_sum w).trans (hF_tmp_sum w).symm)
    rw [hFeq]
    calc ‖F_tmp‖ ≤ Real.sqrt A_bes * ‖G'‖ := hF_tmp_nm
      _ ≤ Real.sqrt A_bes * q := mul_le_mul_of_nonneg_left hG'_norm (Real.sqrt_nonneg _)
      _ ≤ q_F * q := mul_le_mul_of_nonneg_right (by simp only [q_F]; linarith) hq0
  have hF_pad : IsState Em r₁ ρ (max b ((1 + 1 / Real.log ρ) * Y')) (q_F * q) B_pad F := by
    have hKρ_ge : ρ ≤ K₂ * ρ := le_mul_of_one_le_left hρ0.le hK₂
    have hKρ_le : K₂ ≤ ρ := by linarith only [hK₂, hρ_2K11]
    have hsqrt_Kρ : (K₂ * ρ) ^ (1 / 2 : ℝ) ≤ ρ := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_left hρ0.le).2 (by calc K₂ * ρ ≤ ρ * ρ := mul_le_mul_of_nonneg_right hKρ_le hρ0.le
        _ = ρ ^ 2 := (sq ρ).symm)
    have hraw := hat_st (K₂ * ρ) (hρ_at_st.trans hKρ_ge) ρ le_rfl I N' G' F B_pad (q_F * q) hF'_sum
      (fun w => ((Nat.cast_le.2 (Finset.card_le_card (hN'_sub w))).trans (hN_card w)).trans
        (Real.exp_le_exp.2 (Real.rpow_le_rpow hρ0.le hKρ_ge (by norm_num))))
      (fun w u hu => by
        rintro ⟨i, p⟩ ⟨p₁, hp₁, hd₁⟩
        obtain ⟨p₂, hp₂, hd₂⟩ := hN'_B w u hu hp₁
        exact ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans ((add_le_add hd₁ hd₂).trans
          (by nlinarith only [hsqrt_Kρ, hC₃_3, hK₂, hρ0]))⟩)
      (hG'_norm.trans (le_mul_of_one_le_left hq0 (by simp only [q_F]; linarith [Real.sqrt_nonneg A_bes])))
      hF_norm
    exact IsState.relax hraw (le_max_left _ _) le_rfl
      ((mul_le_mul_of_nonneg_right (min_le_left 1 _) (Real.rpow_nonneg hρ0.le _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0.le hKρ_ge (by norm_num)) zero_le_one))
  -- Apply split_norm at scale ρ to u_U - F
  set Y_top : ℝ := max b ((1 + 1 / Real.log ρ) * Y')
  have hY_top_le : Y_top ≤ P.Y := max_le (by linarith only [hb, hPY_pos]) hY_aug_le
  have hΔ_st : IsState Em r₁ ρ Y_top (q_tot * q) B_pad (u_U - F) :=
    IsState.relax (isState_sub (IsState.relax hu_U_pad (le_max_right _ _) le_rfl le_rfl) hF_pad)
      le_rfl (le_of_eq (by simp only [q_tot]; ring)) le_rfl
  set Φ₀ : Sym I I.split := Z.splitSym ρ I
  set S_ρ := 𝒞.op ρ B_pad Φ₀
  have hsn_app := hsn ρ hρ_sn I B_pad (u_U - F) Y_top (q_tot * q) hcell_pad hY_top_le hΔ_st
  have hΔ_sn : ‖u_U - F‖ ≤ ‖S_ρ (u_U - F)‖ + Real.sqrt C_sn * (q_tot * q) * ρ ^ (-(1 / 4 : ℝ)) := by
    refine sq_le_add_sqrt (norm_nonneg _) (norm_nonneg _) (by positivity) ?_
    have h1 := (abs_le.1 hsn_app).1
    have he2 : (Real.sqrt C_sn * (q_tot * q) * ρ ^ (-(1 / 4 : ℝ))) ^ 2 =
        C_sn * ρ ^ (-(1 / 2 : ℝ)) * (q_tot * q) ^ 2 := by
      have erp : (ρ ^ (-(1 / 4 : ℝ))) ^ 2 = ρ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
      calc (Real.sqrt C_sn * (q_tot * q) * ρ ^ (-(1 / 4 : ℝ))) ^ 2
          = (Real.sqrt C_sn) ^ 2 * (ρ ^ (-(1 / 4 : ℝ))) ^ 2 * (q_tot * q) ^ 2 := by ring
        _ = C_sn * ρ ^ (-(1 / 2 : ℝ)) * (q_tot * q) ^ 2 := by rw [Real.sq_sqrt hC_sn0, erp]
    rw [he2]; linarith only [h1]
  -- Symbols & operator norms at scale ρ
  have hsym_Φ₀ : IsSym P K_one ρ 1 Φ₀ := (h_one ρ ρ I hρ1 le_rfl).1
  have htocut_Φ₀ : ToCut P K_one ρ 1 R_tocut Φ₀ :=
    ⟨hsym_Φ₀, fun _ _ _ _ _ _ h0 => (lab_of_ne h0).choose,
      fun _ _ _ _ _ l hl h0 c => ((hZ.farH.near hρ0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 c).trans
        (by simp only [R_tocut, R₁]; push_cast; linarith [Nat.le_ceil C])⟩
  have hsym_sh : IsSym P K_sh ρ 1 (sharp R_base Φ₀) := isSym_sharp hsym_Φ₀ hρ1 R_base
  have htame_Φ₀_pad : Tame P 𝒞.r₀ ρ B_pad Φ₀ := htocut_Φ₀.tame hg_R B_pad 𝒞.r₀
  have hdec_δ4 : ρ ^ (-(P.δ / 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith only [hδ_pos])
  have hop_norm_le : ∀ {J₁ J₂ : Idx} (Ψ : Sym J₁ J₂) (B' : Reg J₁),
      IsSym P K_all ρ 1 Ψ → IsCell ρ B' → Tame P 𝒞.r₀ ρ B' Ψ → ‖𝒞.op ρ B' Ψ‖ ≤ C_S := by
    intro J₁ J₂ Ψ B' hsym_Ψ hcell_B' htame_Ψ
    have h1 := hnorm ρ hρ_nm J₁ J₂ Ψ 1 (|K_all 0| * 1) B' hsym_Ψ hcell_B' htame_Ψ hsym_Ψ.supLE
    have a1 : C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| := by
      calc C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| * ρ ^ (-(P.δ / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hρ0.le _)
        _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec_δ4 (abs_nonneg _)
        _ = |C_nm| := mul_one _
    simp only [C_S]; linarith only [h1, a1]
  have hnorm_S : ‖S_ρ‖ ≤ C_S := hop_norm_le Φ₀ B_pad (hsym_Φ₀.mono hk_one) hcell_pad htame_Φ₀_pad
  have hnorm_sh_both : ‖𝒞.op ρ B_both (sharp R_base Φ₀)‖ ≤ C_S :=
    hop_norm_le (sharp R_base Φ₀) B_both (hsym_sh.mono hk_sh) hcell_both (tame_sharp htocut_Φ₀ hg_R R_base B_both 𝒞.r₀)
  -- Chain A: S_ρ w_U -> op ρ B_both (sharp R_base Φ₀) (op ρ B_un (Sym.diag fd) U)
  have hU_r₁ : IsState Em r₁ ρ Y' q B_un U :=
    IsState.relax hU_st le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Real.rpow_nonneg hρ0.le _))
  have hcA_comp1 := hcomp ρ hρ_cmp (un I) I I.split (oneS Z ρ I).adj Φ₀ 1 1 B_un B_pad U Y' q
    (hsym_one_adj.mono hk_one) (hsym_Φ₀.mono hk_one) hcell_un hcell_pad hY'_le_PY hU_r₁
    (fun x w n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ I w x n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      have hti : t i = o i := congrFun (eq_of_heq ht) i
      rintro ⟨j, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hj : j = o i := (congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)).trans hti
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hj; subst hp0_eq
      obtain ⟨p₁, ⟨_, p₂, hp₂, hd₂⟩, hd₁⟩ := hin i
      dsimp only at hp₀2 hd₁ hd₂
      exact ⟨p₂, hp₂, (dist_triangle4 p (toPlane (l i).2.2) p₁ p₂).trans
        (by nlinarith only [hp₀2, hd₁, hd₂, hr1, hC₃_3, hK₂, hρ0])⟩)
    htame_Φ₀_pad
  set Ψ_lhs : Sym (un I) I.split := Φ₀.comp (oneS Z ρ I).adj
  set Ψ_rhs : Sym (un I) I.split := (sharp R_base Φ₀).comp (Sym.diag (fd Z ρ I))
  have hsym_Ψ_lhs : IsSym P K_c_lhs ρ 1 Ψ_lhs :=
    isSym_comp_oneS_adj hsym_Φ₀ (h_one ρ ρ I hρ1 le_rfl).2.2.1
  have hΨ_rhs_eq : Ψ_rhs = fun x y n o t l => sharp R_base Φ₀ x y n o t l * fd Z ρ I x n o l := by
    funext x y n o t l
    refine comp_diag (sharp R_base Φ₀) (fd Z ρ I) fun h0 => ?_
    have h1 : Φ₀ x.1 y n o t l ≠ 0 := fun h2 => h0 (by unfold sharp mask; simp only [h2, ite_self])
    exact (lab_of_ne h1).choose_spec.2.2
  have hsym_Ψ_rhs : IsSym P K_c_rhs ρ 1 Ψ_rhs := by
    rw [hΨ_rhs_eq]
    have h1 := isSym_mulf hsym_sh hρ1 (M := M_fd) zero_le_one
      (g := fun x _ n o _ l => fd Z ρ I x n o l)
      (fun x _ n π o _ l => splitSym_perm hρ0 x.1 (unW x) n π o (fun c => unE x (o c)) l)
      (fun x _ n o _ l hl _ => (hM_fd ρ ρ I x.1 (unW x) n o (fun c => unE x (o c)) l hρ0 le_rfl hl).mono
        fun N => by rw [one_mul])
      (fun x _ n n' π o _ l l' hπ hM' hl hd _ =>
        (h_one ρ ρ I hρ1 le_rfl).2.2.1.merge x.1 x n n' π o o l l' hπ hM' hl hd)
    rwa [mul_one] at h1
  have htame_Ψ_lhs : Tame P 𝒞.r₀ ρ B_un Ψ_lhs :=
    ⟨fun y f => (ρ * (y.2.2 f).1, ρ * (y.2.2 f).2), fun x y n o t l hl h0 _ i => by
      dsimp only [Ψ_lhs] at h0
      rw [comp_oneS_adj_eq] at h0
      exact (dist_grid_le hρ0 (htocut_Φ₀.near x.1 y n o t l hl (left_ne_zero_of_mul h0) i)).trans hg_R⟩
  have hop_lhs_rhs : 𝒞.op ρ B_un Ψ_lhs U = 𝒞.op ρ B_un Ψ_rhs U := by
    have heq := hcgr ρ hρ_cgr B_un Ψ_lhs Ψ_rhs 1 (hsym_Ψ_lhs.mono hk_lhs) (hsym_Ψ_rhs.mono hk_rhs)
      hcell_un htame_Ψ_lhs fun x y n o t l hl => (comp_oneS_adj_ge hZ hρ0 hR_base_ge x y n o t l hl).symm
    exact congrArg (fun T_op => T_op U) heq.symm
  have hsym_fd : IsSym P K_one ρ 1 (Sym.diag (fd Z ρ I)) := (h_one ρ ρ I hρ1 le_rfl).2.2.2.2.2.1
  have hcA_comp2 := hcomp ρ hρ_cmp (un I) (un I) I.split (Sym.diag (fd Z ρ I)) (sharp R_base Φ₀) 1 1
    B_un B_both U Y' q (hsym_fd.mono hk_one) (hsym_sh.mono hk_sh) hcell_un hcell_both hY'_le_PY hU_r₁
    (fun x z n o t l _ h0 hin i => by
      obtain ⟨heq, _⟩ := IsingCompleteness.diag_ne h0
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq h1
      rintro ⟨j, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hj : j = o i := congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hj; subst hp0_eq
      obtain ⟨p₁, ⟨hp₁_c, _⟩, hd₁⟩ := hin i
      have hp₁_d : dist p₁ (gridPt ρ (x.2 (o i))) ≤ C₃ * ρ := hp₁_c
      dsimp only at hp₀2 hd₁
      change dist p (gridPt ρ (x.2 (o i))) ≤ (C₃ + K₂ + 4) * ρ
      refine (dist_triangle4 p (toPlane (l i).2.2) p₁ _).trans ?_
      nlinarith only [hp₀2, hd₁, hp₁_d, hr1, hK₂, hρ0])
    (tame_sharp htocut_Φ₀ hg_R R_base B_both 𝒞.r₀)
  -- Wait: also move op ρ B_un (Sym.diag fd) U vs atomF G': they arealready both on B_both inside op ρ B_both (sharp R_base Φ₀)!
  -- Chain B: S_ρ F -> op ρ B_both (sharp R_base Φ₀) (atomF G')
  have hatomF_st_cell : IsState Em 1 ρ b q B_cell (atomF Em hφ K₂ ρ I G') :=
    hatF_st ρ hρ_atF_st I N' G' q hG'_out hG'_norm
  have hcB_cs := hcs ρ hρ_cs I B_pad Φ₀ 1 b q N' (atomF Em hφ K₂ ρ I G') F
    htocut_Φ₀ hcell_pad hN'_poly
    (fun w a ha => by
      rintro ⟨i, p⟩ hp
      have hp_d : dist p (gridPt ρ (a i)) ≤ (K₂ + 1) * ρ := hp
      have hcenter : (i, gridPt ρ (a i)) ∈ cellB K₂ ρ a := by
        change dist (gridPt ρ (a i)) (gridPt ρ (a i)) ≤ K₂ * ρ
        rw [dist_self]; positivity
      obtain ⟨p', hp'_B, hd'⟩ := hN'_B w a ha hcenter
      exact ⟨p', hp'_B, (dist_triangle p (gridPt ρ (a i)) p').trans
        ((add_le_add hp_d hd').trans (by nlinarith only [hC₃_3, hρ0]))⟩)
    (by linarith only [hb, hPY_pos])
    hatomF_st_cell
    (fun w a ha => by
      change atom Em φ K₂ ρ a (G' ⟨w, a⟩) = 0
      rw [hG'_out w a ha, map_zero])
    hF'_sum
  have hatomF_r₁_cell : IsState Em r₁ ρ b q B_cell (atomF Em hφ K₂ ρ I G') :=
    IsState.relax hatomF_st_cell le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (min_le_left 1 _) (Real.rpow_nonneg hρ0.le _))
  have hatomF_r₁_both : IsState Em r₁ ρ b q B_both (atomF Em hφ K₂ ρ I G') :=
    hatomF_r₁_cell.widen
      (fun x y hy => by
        dsimp only [B_cell, cellR] at hy
        split_ifs at hy with hx
        · have hy_d : dist y.2 (gridPt ρ (x.2 y.1)) ≤ (K₂ + 1) * ρ := hy
          exact hy_d.trans (by nlinarith only [hC₃_3, hρ0])
        · exact absurd hy (Set.notMem_empty _))
      hatomF_r₁_cell.norm le_rfl
  have hcB_reg := hreg ρ hρ_reg (un I) I.split (sharp R_base Φ₀) 1 B_cell B_both (atomF Em hφ K₂ ρ I G') b q
    (hsym_sh.mono hk_sh) hcell_cell hcell_both
    (tame_sharp htocut_Φ₀ hg_R R_base B_cell 𝒞.r₀)
    (tame_sharp htocut_Φ₀ hg_R R_base B_both 𝒞.r₀)
    (by linarith only [hb, hPY_pos])
    hatomF_r₁_cell hatomF_r₁_both
  rw [Nat.cast_one] at hcB_reg
  -- Main difference inside op ρ B_both (sharp R_base Φ₀):
  -- Notice op ρ B_un (Sym.diag fd) U vs op ρ B_both (Sym.diag fd) U?!
  -- Wait: hcA_comp2 used op ρ B_un (Sym.diag fd) U DIRECTLY!! Look at hcA_comp2:
  -- ‖op ρ B_both (sharp R_base Φ₀) (op ρ B_un (Sym.diag fd) U) - op ρ B_un Ψ_rhs U‖ ≤ C_cmp * 1 * 1 * q * ρ ^ (-1/2)!!
  -- And hatomF_eq says atomF Em hφ K₂ ρ I G' = atomF Em hφ K₂ ρ I G!
  have hmain_diff : ‖𝒞.op ρ B_both (sharp R_base Φ₀) (𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U) -
      𝒞.op ρ B_both (sharp R_base Φ₀) (atomF Em hφ K₂ ρ I G')‖ ≤ C_S * (η * q) := by
    rw [hatomF_eq, ← map_sub]
    calc ‖𝒞.op ρ B_both (sharp R_base Φ₀) (𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G)‖
        ≤ C_S * ‖𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_sh_both (norm_nonneg _))
      _ ≤ C_S * (η * q) := mul_le_mul_of_nonneg_left hfd_err (by simp only [C_S]; positivity)
  -- Power comparisons to ρ ^ (-(P.δ / 8))
  have hp1 : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hp2 : ρ ^ (-(1 / 2 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hp4 : ρ ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hS_wF : ‖S_ρ (w_U - F)‖ ≤
      C_S * (η * q) + (2 * |C_cmp| + |C_reg| + C_cs) * q * ρ ^ (-(P.δ / 8)) := by
    rw [map_sub]
    set t1 := 𝒞.op ρ B_un Ψ_lhs U
    set t2 := 𝒞.op ρ B_both (sharp R_base Φ₀) (𝒞.op ρ B_un (Sym.diag (fd Z ρ I)) U)
    set t3 := 𝒞.op ρ B_both (sharp R_base Φ₀) (atomF Em hφ K₂ ρ I G')
    set t4 := 𝒞.op ρ B_cell (sharp R_base Φ₀) (atomF Em hφ K₂ ρ I G')
    have e : S_ρ w_U - S_ρ F = (S_ρ w_U - t1) + (t1 - t2) + (t2 - t3) + (t3 - t4) + (t4 - S_ρ F) := by abel
    rw [e]
    have b1 : ‖S_ρ w_U - t1‖ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 8)) := by
      refine hcA_comp1.trans ?_
      calc C_cmp * 1 * 1 * q * ρ ^ (-(1 / 2 : ℝ))
          ≤ |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cmp]) hq0) (Real.rpow_nonneg hρ0.le _)
        _ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 8)) := mul_le_mul_of_nonneg_left hp2 (by positivity)
    have b2 : ‖t1 - t2‖ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 8)) := by
      rw [hop_lhs_rhs, norm_sub_rev]
      refine hcA_comp2.trans ?_
      calc C_cmp * 1 * 1 * q * ρ ^ (-(1 / 2 : ℝ))
          ≤ |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cmp]) hq0) (Real.rpow_nonneg hρ0.le _)
        _ ≤ |C_cmp| * q * ρ ^ (-(P.δ / 8)) := mul_le_mul_of_nonneg_left hp2 (by positivity)
    have b4 : ‖t3 - t4‖ ≤ |C_reg| * q * ρ ^ (-(P.δ / 8)) := by
      rw [norm_sub_rev]
      refine hcB_reg.trans ?_
      calc C_reg * 1 * q * ρ ^ (-(1 : ℝ))
          ≤ |C_reg| * q * ρ ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_reg]) hq0) (Real.rpow_nonneg hρ0.le _)
        _ ≤ |C_reg| * q * ρ ^ (-(P.δ / 8)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
    have b5 : ‖t4 - S_ρ F‖ ≤ C_cs * q * ρ ^ (-(P.δ / 8)) := by
      rw [norm_sub_rev]
      refine hcB_cs.trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hp1 (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) hmain_diff)) b4)) b5)).trans
      (le_of_eq (by ring))
  -- Combine with localization error ‖w_U - u_U‖ and split_norm
  have hu_err_b : ‖w_U - u_U‖ ≤ |C_loc| * q * ρ ^ (-(P.δ / 8)) := by
    refine hu_U_err.trans ?_
    calc C_loc * 1 * q * ρ ^ (-(1 : ℝ))
        ≤ |C_loc| * q * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_loc]) hq0) (Real.rpow_nonneg hρ0.le _)
      _ ≤ |C_loc| * q * ρ ^ (-(P.δ / 8)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  have hSu_err_b : ‖S_ρ (u_U - w_U)‖ ≤ C_S * |C_loc| * q * ρ ^ (-(P.δ / 8)) := by
    have hrev : ‖u_U - w_U‖ ≤ |C_loc| * q * ρ ^ (-(P.δ / 8)) := by rwa [norm_sub_rev]
    calc ‖S_ρ (u_U - w_U)‖ ≤ C_S * ‖u_U - w_U‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _))
      _ ≤ C_S * (|C_loc| * q * ρ ^ (-(P.δ / 8))) := mul_le_mul_of_nonneg_left hrev (by simp only [C_S]; positivity)
      _ = C_S * |C_loc| * q * ρ ^ (-(P.δ / 8)) := by ring
  have hsn_err_b : Real.sqrt C_sn * (q_tot * q) * ρ ^ (-(1 / 4 : ℝ)) ≤
      Real.sqrt C_sn * q_tot * q * ρ ^ (-(P.δ / 8)) := by
    calc Real.sqrt C_sn * (q_tot * q) * ρ ^ (-(1 / 4 : ℝ))
        = (Real.sqrt C_sn * q_tot * q) * ρ ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ (Real.sqrt C_sn * q_tot * q) * ρ ^ (-(P.δ / 8)) :=
          mul_le_mul_of_nonneg_left hp4 (by positivity)
  have e_tri1 : ‖w_U - F‖ ≤ ‖w_U - u_U‖ + ‖u_U - F‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have e_tri2 : ‖S_ρ (u_U - F)‖ ≤ ‖S_ρ (w_U - F)‖ + ‖S_ρ (u_U - w_U)‖ := by
    have : u_U - F = (w_U - F) + (u_U - w_U) := by abel
    rw [this, map_add]; exact norm_add_le _ _
  have hC_base_ge1 : C_S ≤ C_base :=
    (by linarith [abs_nonneg C_loc, mul_nonneg (show 0 ≤ C_S by simp only [C_S]; positivity) (abs_nonneg C_loc),
      mul_nonneg (Real.sqrt_nonneg C_sn) (show 0 ≤ q_tot by simp only [q_tot, q_U, q_F]; positivity),
      abs_nonneg C_cmp, abs_nonneg C_reg, hC_cs0] : C_S ≤ _).trans (le_max_right _ _)
  have hC_base_ge2 : |C_loc| + C_S * |C_loc| + Real.sqrt C_sn * q_tot + 2 * |C_cmp| + |C_reg| + C_cs ≤ C_base :=
    (by linarith [show 0 ≤ C_S by simp only [C_S]; positivity, abs_nonneg C_reg] : _ ≤ _).trans (le_max_right _ _)
  have hηq0 : 0 ≤ η * q := mul_nonneg hη0 hq0
  have hδq0 : 0 ≤ q * ρ ^ (-(P.δ / 8)) := mul_nonneg hq0 (Real.rpow_nonneg hρ0.le _)
  have hcomb : ‖w_U - F‖ ≤ C_S * (η * q) +
      (|C_loc| + C_S * |C_loc| + Real.sqrt C_sn * q_tot + 2 * |C_cmp| + |C_reg| + C_cs) * (q * ρ ^ (-(P.δ / 8))) := by
    linarith only [e_tri1, e_tri2, hΔ_sn, hS_wF, hu_err_b, hSu_err_b, hsn_err_b]
  refine hcomb.trans ?_
  calc _ ≤ C_base * (η * q) + C_base * (q * ρ ^ (-(P.δ / 8))) :=
        add_le_add (mul_le_mul_of_nonneg_right hC_base_ge1 hηq0) (mul_le_mul_of_nonneg_right hC_base_ge2 hδq0)
    _ = (C_base * η + C_base * ρ ^ (-(P.δ / 8))) * q := by ring

/-! ### 4. Recursive step (`X ≤ (2 * L₁) ^ D` to `2 * L₁`) -/

set_option maxHeartbeats 1600000 in
/-- One recursive coarsening step of `exists_glue_exp`: reduces radius `X ≤ (2 * L₁) ^ D` to coarse cells of radius `2 * L₁`. -/
theorem exists_glue_step (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 3 / 4 * P.Y) (K₂ : ℝ) (hK₂ : 1 ≤ K₂)
    (D : ℕ) (hD : 2 ≤ D)
    {C_sharp L_sh : ℝ} (hC_sh : 2 ≤ C_sharp) (_hL_sh : 1 ≤ L_sh)
    (hsh_norm : ∀ L₁ ≥ L_sh, ∀ (I : Idx) (B' : Reg (un I)),
      IsCell L₁ B' →
      ((⌈C⌉₊ + 2 : ℕ) : ℝ) * L₁ ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) →
        ‖𝒞.op L₁ B' (sharp (2 * (⌈C⌉₊ + 2) + ⌈2 * (3 : ℝ)⌉₊ + 2) (Z.splitSym L₁ I))‖ ≤ C_sharp) :
    ∃ (C_step L_step : ℝ), 0 ≤ C_step ∧ 3 ≤ L_step ∧ ∀ ρ ≥ L_step, ∀ (L₁ : ℝ),
      L_sh ≤ L₁ →
      max (C₃ + 4) (2 * K₂ + 4) * ρ ≤ L₁ →
      (2 : ℝ) ^ (D + 1) + 7 ≤ L₁ →
      2 * L₁ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (I : Idx) (B : Reg I) (X : ℝ),
        0 ≤ X → X ≤ (2 * L₁) ^ D → InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
        ∀ (U : T.Fam (un I)) (Y' q η : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
          0 ≤ Y' → Y' ≤ 3 / 4 * P.Y → 0 ≤ η →
          IsState Em r ρ Y' q (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
          (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
          (∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) →
          (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
          ‖G‖ ≤ q →
          IsSum N (atomF Em hφ K₂ ρ I G) F →
          ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
            ∃ (B₁ : Reg (un I)) (U₁ : T.Fam (un (un I)))
              (N₁ : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ)) (G₁ : KFam S ω (un (un I))) (F₁ : T.Fam (un I)),
              InBalls (2 * L₁) B₁ ∧
              IsState Em r ρ Y' q (adjRegUn2 B₁ (2 * (𝒞.r₀ * ρ)) C₃ ρ) U₁ ∧
              (∀ x, ((N₁ x).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) ∧
              (∀ x, ∀ a ∈ N₁ x, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B₁ x)) ∧
              (∀ x a, a ∉ N₁ x → G₁ ⟨x, a⟩ = 0) ∧
              ‖G₁‖ ≤ q ∧
              IsSum N₁ (atomF Em hφ K₂ ρ (un I) G₁) F₁ ∧
              ‖𝒞.op ρ (adjRegUn2 B₁ (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ (un I))) U₁ -
                atomF Em hφ K₂ ρ (un I) G₁‖ ≤ η * q ∧
              ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
                C_sharp * ‖𝒞.op ρ (adjRegUn2 B₁ (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ (un I)).adj U₁ - F₁‖ +
                  C_step * ρ ^ (-(P.δ / 8)) * q := by
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, hZ.sep, hZ.c_le]
  have hC0 : 0 ≤ C := by linarith [hZ.C_ge]
  have hC₃_3 : 3 ≤ C₃ := by linarith only [hC0, hC₃]
  have hδ_pos := P.δ_pos
  have hδ_le1 := delta_le_one P
  have hPY_pos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  set n₀ : ℕ := ⌈P.Y / T.m⌉₊
  let R₁ : ℕ := ⌈C⌉₊ + 2
  let R_tocut : ℕ := 2 * R₁
  let R' : ℕ := R_tocut + ⌈2 * (3 : ℝ)⌉₊ + 2
  have hR'_ge : 2 * (⌈C⌉₊ + 2) + 2 ≤ R' :=
    (Nat.add_le_add_right (Nat.le_add_right (2 * (⌈C⌉₊ + 2)) _) 2)
  obtain ⟨K_one, h_one⟩ := exists_one_consts hZ
  let K_sh : ℕ → ℝ := fun N => cnt P R' * |K_one N|
  let K_c_lhs : ℕ → ℝ := mulB (fun N => |K_one N|) fun N => |K_one N|
  let K_c_rhs : ℕ → ℝ := mulB (fun N => |K_sh N|) fun N => |K_one N|
  let K_all : ℕ → ℝ := fun N => |K_one N| + |K_sh N| + |K_c_lhs N| + |K_c_rhs N|
  have hk_one : ∀ N, K_one N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [le_abs_self (K_one N), abs_nonneg (K_sh N), abs_nonneg (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_sh : ∀ N, K_sh N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), le_abs_self (K_sh N), abs_nonneg (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_lhs : ∀ N, K_c_lhs N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_sh N), le_abs_self (K_c_lhs N), abs_nonneg (K_c_rhs N)]
  have hk_rhs : ∀ N, K_c_rhs N ≤ K_all N := fun N => by
    simp only [K_all]; linarith [abs_nonneg (K_one N), abs_nonneg (K_sh N), abs_nonneg (K_c_lhs N), le_abs_self (K_c_rhs N)]
  -- Calculus & atom constants
  obtain ⟨A_bes, R_bes, hA_bes1, _, hbes⟩ := exists_atoms_le Em hIn hω hφ (by positivity : (0 : ℝ) ≤ K₂)
  obtain ⟨L_at_st, _, hat_st⟩ := exists_atoms_state Em hIn hω hφ K₂
  obtain ⟨c_loc, hc_loc, hloc₀⟩ := 𝒞.localize K_one r hr
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc₀ 1
  obtain ⟨L_abs, _, habs⟩ := exists_absorb C_loc c_loc hc_loc
  let r₁ : ℝ := min 1 (min r (c_loc / 2))
  have hr₁ : 0 < r₁ := lt_min one_pos (lt_min hr (half_pos hc_loc))
  obtain ⟨L_reloc, _, hreloc⟩ := exists_relocalize_state (P := P) Em hIn hω hm hr₁ D
  obtain ⟨C_sn, L_sn, hC_sn0, _, hsn⟩ := split_norm 𝒞 hZ.farH hZ.sep 1 one_pos
  obtain ⟨C_nm, L_nm, hnorm⟩ := 𝒞.norm_le K_all
  obtain ⟨C_sc, L_sc, hscale⟩ := 𝒞.scale K_all r₁ hr₁ 1
  obtain ⟨C_cmp, L_cmp, hcomp⟩ := 𝒞.comp K_all r₁ hr₁
  obtain ⟨L_cgr, hcgr⟩ := op_congr 𝒞 K_all
  obtain ⟨L_pull, hpull⟩ := exists_op_pullS_embCoarse 𝒞 K_c_rhs
  obtain ⟨L_fdc, hfdc⟩ := exists_op_fd_coarse_le 𝒞 K_one
  obtain ⟨L_td, htd⟩ := Tame.diag P 𝒞.r₀ hr0.le
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K_all 1 one_pos 1
  obtain ⟨C_cs, L_cs, hC_cs0, _, hcs⟩ := exists_cells_sharp 𝒞 hr1 K_one one_pos 3 R_tocut (2 * D * n₀)
  obtain ⟨L_eR, _, heR⟩ := exists_scale_le_exp (max C₃ (R_tocut : ℝ))
  obtain ⟨L_asy, hasy⟩ := eventually_atTop.1
    (Spc.asy_neg 0 1 hr₁ (show (0 : ℝ) < 1 / 20 by norm_num))
  -- Constants
  let q_U : ℝ := |C_loc| + 1
  let q_F : ℝ := Real.sqrt A_bes + 1
  let q_tot : ℝ := q_U + q_F
  let C_S : ℝ := |K_all 0| + |C_nm| + 2
  let C_reloc_err : ℝ := |C_loc| + 3 * q_U
  let C_step : ℝ :=
    C_reloc_err + C_S * C_reloc_err + Real.sqrt C_sn * q_tot +
    3 * C_S * |C_loc| + 2 * |C_sc| * q_U + 2 * |C_cmp| + C_sharp * |C_loc| +
    (C_cs + |C_reg|) * q_F
  let L_step : ℝ := max (max (max 3 (Real.exp 12)) (max R_bes L_at_st))
    (max (max (max (max L_loc L_abs) (max L_reloc L_sn)) (max (max L_nm L_sc) (max L_cmp L_cgr)))
      (max (max (max L_pull L_fdc) (max L_td L_reg)) (max (max L_cs L_eR) L_asy)))
  refine ⟨C_step, L_step, by positivity,
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun ρ hρ L₁ hL₁_sh hρL₁_mul hL₁_pow2 h2L₁_exp I B X hX0 hX_powD hB hX_exp
      U Y' q η N G F hY'0 hY' hη0 hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err => ?_⟩
  have hL_left := (le_max_left _ _).trans hρ
  have hL_right := (le_max_right _ _).trans hρ
  have hρ3 : 3 ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_left
  have hρ_exp12 : Real.exp 12 ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_left
  have hρ_bes : R_bes ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_left
  have hρ_at_st : L_at_st ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_left
  have hL_r1 := (le_max_left _ _).trans hL_right
  have hL_r2 := (le_max_right _ _).trans hL_right
  have hL_r1a := (le_max_left _ _).trans hL_r1
  have hL_r1b := (le_max_right _ _).trans hL_r1
  have hρ_loc : L_loc ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r1a
  have hρ_abs : L_abs ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r1a
  have hρ_reloc : L_reloc ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r1a
  have hρ_sn : L_sn ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r1a
  have hρ_nm : L_nm ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r1b
  have hρ_sc : L_sc ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r1b
  have hρ_cmp : L_cmp ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r1b
  have hρ_cgr : L_cgr ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r1b
  have hL_r2a := (le_max_left _ _).trans hL_r2
  have hL_r2b := (le_max_right _ _).trans hL_r2
  have hρ_pull : L_pull ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r2a
  have hρ_fdc : L_fdc ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r2a
  have hρ_td : L_td ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_r2a
  have hρ_reg : L_reg ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_r2a
  have hρ_cs : L_cs ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_r2b
  have hρ_eR : L_eR ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_r2b
  have hρ_asy : L_asy ≤ ρ := (le_max_right _ _).trans hL_r2b
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hC₃4_ρ : (C₃ + 4) * ρ ≤ L₁ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le).trans hρL₁_mul
  have h2K4_ρ : (2 * K₂ + 4) * ρ ≤ L₁ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le).trans hρL₁_mul
  have hρL₁ : ρ ≤ L₁ := by nlinarith only [hC₃_3, hρ0, hC₃4_ρ]
  have hL₁1 : 1 ≤ L₁ := hρ1.trans hρL₁
  have hL₁0 : 0 < L₁ := by linarith only [hL₁1]
  have h4ρ_L₁ : 4 * ρ ≤ L₁ := by nlinarith only [hC₃_3, hρ0, hC₃4_ρ]
  have hKρ_L₁ : K₂ * ρ ≤ L₁ := by nlinarith only [hK₂, hρ0, h2K4_ρ]
  have hK3ρ_L₁ : (K₂ + 3) * ρ ≤ L₁ := by nlinarith only [hK₂, hρ0, h2K4_ρ]
  have hq0 : 0 ≤ q := (norm_nonneg G).trans hG_norm
  have h100_ρ : 0 ≤ ρ ^ (1 / 100 : ℝ) := Real.rpow_nonneg hρ0.le _
  have heR_ρ := heR ρ hρ_eR
  -- Exponential room bounds for all M ≥ ρ
  have hexp300_100 : Real.exp (ρ ^ (1 / 300 : ℝ)) ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num))
  have hexp100_ge4 : 4 ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) := by
    have h9 : (9 : ℝ) ≤ C₃ * ρ := by nlinarith only [hC₃_3, hρ3]
    have hC₃ρ : C₃ * ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le).trans heR_ρ
    linarith only [h9, hC₃ρ]
  have hX5L₁_exp : ∀ M ≥ ρ, X + 5 * L₁ ≤ Real.exp (2 * M ^ (1 / 100 : ℝ)) := fun M hM => by
    have e1 : X + 5 * L₁ ≤ 4 * Real.exp (ρ ^ (1 / 100 : ℝ)) := by
      have hexp_pos := (Real.exp_pos (ρ ^ (1 / 100 : ℝ))).le
      linarith only [hX_exp, h2L₁_exp, hexp300_100, hexp_pos]
    have e2 : 4 * Real.exp (ρ ^ (1 / 100 : ℝ)) ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by
      have : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right hexp100_ge4 (Real.exp_pos _).le
    exact (e1.trans e2).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0.le hM (by norm_num)) zero_le_two))
  have hgR_M : ∀ M ≥ ρ, (R_tocut : ℝ) * L₁ ≤ Real.exp (3 * M ^ (1 / 100 : ℝ)) := fun M hM => by
    have hR_le : (R_tocut : ℝ) ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) := by
      have h1 : (R_tocut : ℝ) * 1 ≤ (R_tocut : ℝ) * ρ :=
        mul_le_mul_of_nonneg_left hρ1 (Nat.cast_nonneg _)
      rw [mul_one] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le).trans heR_ρ)
    have hL_le : L₁ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) :=
      (by linarith only [hL₁0] : L₁ ≤ 2 * L₁).trans (h2L₁_exp.trans hexp300_100)
    have hprod : (R_tocut : ℝ) * L₁ ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by
      calc (R_tocut : ℝ) * L₁ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) :=
            mul_le_mul hR_le hL_le hL₁0.le (Real.exp_pos _).le
        _ = Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    exact hprod.trans (Real.exp_le_exp.2 (by
      have hm1 : ρ ^ (1 / 100 : ℝ) ≤ M ^ (1 / 100 : ℝ) := Real.rpow_le_rpow hρ0.le hM (by norm_num)
      have hm0 : 0 ≤ M ^ (1 / 100 : ℝ) := Real.rpow_nonneg (hρ0.le.trans hM) _
      linarith only [hm1, hm0]))
  have hL₁_exp40 : L₁ ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) :=
    ((by linarith only [hL₁0] : L₁ ≤ 2 * L₁).trans h2L₁_exp).trans
      (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)))
  -- Restrict N, G to ≤ n₀ factors
  obtain ⟨N', G', hN'_factors, hN'_sub, hG'_out, hG'_norm, hatomF_eq, hF'_sum⟩ :=
    exists_restrict_N Em hφ hb hm K₂ ρ N G F hG_out hG_norm hF_sum
  have hN'_B : ∀ w, ∀ a ∈ N' w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w) :=
    fun w a ha => hN_sub w a (hN'_sub w ha)
  -- Construct coarse level (B₁, U₁, N₁_fine, G₁, F₁)
  classical
  let B₁ : Reg (un I) := fun x => B x.1 ∩ cellB 2 L₁ x.2
  have hB₁_balls : InBalls (2 * L₁) B₁ := fun x => ⟨fun i => gridPt L₁ (x.2 i), fun _ hy => hy.2⟩
  set B_un : Reg (un I) := adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  set B_un₁ : Reg (un (un I)) := adjRegUn2 B₁ (2 * (𝒞.r₀ * ρ)) C₃ ρ
  have hBun_eq : ∀ x : (un I).W, B_un₁ (embCoarse L₁ ρ x) = B_un x := fun ⟨w, a⟩ => by
    ext ⟨i, p⟩
    constructor
    · rintro ⟨hp_c, p', ⟨hp'_B, _⟩, hpp'⟩
      exact ⟨hp_c, p', hp'_B, hpp'⟩
    · rintro ⟨hp_c, p', hp'_B, hpp'⟩
      refine ⟨hp_c, p', ⟨hp'_B, ?_⟩, hpp'⟩
      have hp_d : dist p (gridPt ρ (a i)) ≤ C₃ * ρ := hp_c
      dsimp only at hpp'
      change dist p' (gridPt L₁ (coarse L₁ ρ a i)) ≤ 2 * L₁
      have hpp'_rev : dist p' p ≤ 2 * (𝒞.r₀ * ρ) := by rw [dist_comm]; exact hpp'
      have hgrid := dist_gridPt_coarse_le (ρ := ρ) hL₁0 a i
      refine (dist_triangle4 p' p (gridPt ρ (a i)) (gridPt L₁ (coarse L₁ ρ a i))).trans ?_
      nlinarith only [hpp'_rev, hp_d, hgrid, hr1, hρ0, hC₃4_ρ]
  have hcell_un : IsCell ρ B_un := fun x =>
    ⟨fun i => gridPt ρ (x.2 i), fun _ hy => hy.1.trans
      (((mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le).trans heR_ρ).trans
        (Real.exp_le_exp.2 (by linarith only [h100_ρ])))⟩
  have hcell_un₁ : IsCell ρ B_un₁ := fun z =>
    ⟨fun i => gridPt ρ (z.2 i), fun _ hy => hy.1.trans
      (((mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le).trans heR_ρ).trans
        (Real.exp_le_exp.2 (by linarith only [h100_ρ])))⟩
  obtain ⟨U₁, hU₁_if, hU₁_emb, hU₁_out, hU₁_st⟩ :=
    exists_liftCoarse_state L₁ ρ (fun x => (hBun_eq x).symm.subset) hU_st
  obtain ⟨G₁, hG₁_if, hG₁_le⟩ := exists_liftCoarse_KFam L₁ ρ G'
  have hG₁_norm : ‖G₁‖ ≤ q := hG₁_le.trans hG'_norm
  let N₁_fine : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ) :=
    fun x => (N' x.1).filter fun a => coarse L₁ ρ a = x.2
  let N₁_coarse : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) :=
    fun w => (N' w).image (coarse L₁ ρ)
  obtain ⟨F₁, hF₁_sum, hF₁_nm_raw⟩ :=
    exists_sum Em hφ (by linarith only [hA_bes1] : (0 : ℝ) ≤ A_bes) (fun ι _ => hbes ι ρ hρ_bes) N₁_fine G₁
  have hF₁_norm : ‖F₁‖ ≤ q_F * q := by
    calc ‖F₁‖ ≤ Real.sqrt A_bes * ‖G₁‖ := hF₁_nm_raw
      _ ≤ Real.sqrt A_bes * q := mul_le_mul_of_nonneg_left hG₁_norm (Real.sqrt_nonneg _)
      _ ≤ q_F * q := mul_le_mul_of_nonneg_right (by simp only [q_F]; linarith) hq0
  have hF_norm : ‖F‖ ≤ q_F * q := by
    obtain ⟨F_tmp, hF_tmp_sum, hF_tmp_nm⟩ :=
      exists_sum Em hφ (by linarith only [hA_bes1] : (0 : ℝ) ≤ A_bes) (fun ι _ => hbes ι ρ hρ_bes) N' G'
    have hFeq : F = F_tmp := lp.ext (funext fun w => (hF'_sum w).trans (hF_tmp_sum w).symm)
    rw [hFeq]
    calc ‖F_tmp‖ ≤ Real.sqrt A_bes * ‖G'‖ := hF_tmp_nm
      _ ≤ Real.sqrt A_bes * q := mul_le_mul_of_nonneg_left hG'_norm (Real.sqrt_nonneg _)
      _ ≤ q_F * q := mul_le_mul_of_nonneg_right (by simp only [q_F]; linarith) hq0
  -- Verify level-(1) hypotheses
  have hN₁_card : ∀ x, ((N₁_fine x).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := fun x =>
    ((Nat.cast_le.2 ((Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (hN'_sub x.1)))).trans (hN_card x.1))
  have hN₁_sub_B₁ : ∀ x, ∀ a ∈ N₁_fine x, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B₁ x) := by
    rintro ⟨w, b⟩ a ha ⟨i, p⟩ hp
    obtain ⟨haN', hca⟩ := Finset.mem_filter.1 ha
    dsimp only at hca
    have hp_d : dist p (gridPt ρ (a i)) ≤ K₂ * ρ := hp
    obtain ⟨p', hp'_B, hpp'⟩ := hN'_B w a haN' hp
    dsimp only at hpp'
    refine ⟨p', ⟨hp'_B, ?_⟩, hpp'⟩
    change dist p' (gridPt L₁ (b i)) ≤ 2 * L₁
    rw [← hca]
    have hpp'_rev : dist p' p ≤ (K₂ + 3) * ρ := by rw [dist_comm]; exact hpp'
    have hgrid := dist_gridPt_coarse_le (ρ := ρ) hL₁0 a i
    refine (dist_triangle4 p' p (gridPt ρ (a i)) (gridPt L₁ (coarse L₁ ρ a i))).trans ?_
    linarith only [hpp'_rev, hp_d, hgrid, h2K4_ρ, hρ0]
  have hG₁_out : ∀ x a, a ∉ N₁_fine x → G₁ ⟨x, a⟩ = 0 := by
    rintro ⟨w, b⟩ a ha
    rw [hG₁_if]
    dsimp only
    split_ifs with hb_eq
    · exact hG'_out w a fun haN' => ha (Finset.mem_filter.2 ⟨haN', hb_eq.symm⟩)
    · rfl
  have hsym_fd_I : IsSym P K_one ρ 1 (Sym.diag (fd Z ρ I)) := (h_one ρ ρ I hρ1 le_rfl).2.2.2.2.2.1
  have hsym_fd_un : IsSym P K_one ρ 1 (Sym.diag (fd Z ρ (un I))) := (h_one ρ ρ (un I) hρ1 le_rfl).2.2.2.2.2.1
  have hfd₁_err : ‖𝒞.op ρ B_un₁ (Sym.diag (fd Z ρ (un I))) U₁ - atomF Em hφ K₂ ρ (un I) G₁‖ ≤ η * q := by
    have hle := hfdc ρ hρ_fdc L₁ K₂ hφ B_un B_un₁ U U₁ G' G₁ hBun_eq hU₁_if hG₁_if
      hsym_fd_I hsym_fd_un hcell_un hcell_un₁
      (htd ρ hρ_td (un I) B_un (fd Z ρ I) hcell_un)
      (htd ρ hρ_td (un (un I)) B_un₁ (fd Z ρ (un I)) hcell_un₁)
    rw [hatomF_eq] at hle
    exact hle.trans hfd_err
  -- Coarse sum IsSum N₁_coarse F₁ F and vanishing of F₁ outside N₁_coarse
  have hF₁_out : ∀ w b, b ∉ N₁_coarse w → F₁ ⟨w, b⟩ = 0 := fun w b hb => by
    rw [hF₁_sum ⟨w, b⟩]
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨haN', hca⟩ := Finset.mem_filter.1 ha
    dsimp only at hca
    rw [← hca] at hb
    exact absurd (Finset.mem_image_of_mem (coarse L₁ ρ) haN') hb
  have hF_coarse_sum : IsSum N₁_coarse F₁ F := fun w => by
    have h0 : F w = ∑ a ∈ N' w, atom Em φ K₂ ρ a (G' ⟨w, a⟩) :=
      (hF'_sum w).trans (Finset.sum_congr rfl fun a _ => atomF_apply Em hφ K₂ ρ I G' ⟨w, a⟩)
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := N' w) (t := N₁_coarse w) (g := coarse L₁ ρ)
      (fun a ha => Finset.mem_image_of_mem (coarse L₁ ρ) ha)
      (fun a => atom Em φ K₂ ρ a (G' ⟨w, a⟩))).symm
    have h1 : ∀ b : I.ι w → ℤ × ℤ,
        ∑ a ∈ N₁_fine ⟨w, b⟩, atom Em φ K₂ ρ a (G' ⟨w, a⟩) = (F₁ ⟨w, b⟩ : T.HH (I.ι w)) := fun b => by
      have hb_sum : (F₁ ⟨w, b⟩ : T.HH (I.ι w)) =
          ∑ a ∈ N₁_fine ⟨w, b⟩, atom Em φ K₂ ρ a (G₁ ⟨⟨w, b⟩, a⟩) :=
        (hF₁_sum ⟨w, b⟩).trans (Finset.sum_congr rfl fun a _ => atomF_apply Em hφ K₂ ρ (un I) G₁ ⟨⟨w, b⟩, a⟩)
      refine (Finset.sum_congr rfl fun a ha => ?_).trans hb_sum.symm
      obtain ⟨_, hca⟩ := Finset.mem_filter.1 ha
      dsimp only at hca
      rw [hG₁_if, ite_eq_left hca.symm]
    exact h0.trans (hfib.trans (Finset.sum_congr rfl fun b _ => h1 b))
  have hN₁_coarse_poly : ∀ w, ((N₁_coarse w).card : ℝ) ≤ L₁ ^ (2 * D * n₀) :=
    card_coarse_cells_le hD hK₂ hρ0 hK3ρ_L₁ hL₁_pow2 hX0 hX_powD hB hN'_factors hN'_B
  -- Regions B_big and B_cell_all
  set B_big : Reg I := Reg.nbhd (5 * L₁) B
  set B_cell_all : Reg (un I) := fun x => cellB 3 L₁ x.2
  set B_cell_coarse : Reg (un I) := cellR 3 L₁ N₁_coarse
  have hcell_big_M : ∀ M ≥ ρ, IsCell M B_big :=
    fun M hM => (hB.nbhd (s := 5 * L₁)).isCell (hX5L₁_exp M hM)
  have hcell_all_M : ∀ M ≥ ρ, IsCell M B_cell_all := fun M hM x =>
    ⟨fun i => gridPt L₁ (x.2 i), fun _ hy => (hy.trans (by linarith only [hX0, hL₁0] : 3 * L₁ ≤ X + 5 * L₁)).trans
      (hX5L₁_exp M hM)⟩
  have hcell_big_ρ : IsCell ρ B_big := hcell_big_M ρ le_rfl
  have hcell_big_L₁ : IsCell L₁ B_big := hcell_big_M L₁ hρL₁
  have hcell_all_ρ : IsCell ρ B_cell_all := hcell_all_M ρ le_rfl
  have hcell_all_L₁ : IsCell L₁ B_cell_all := hcell_all_M L₁ hρL₁
  have hcell_coarse_L₁ : IsCell L₁ B_cell_coarse :=
    isCell_cellR N₁_coarse ((by linarith only [hX0, hL₁0] : 3 * L₁ ≤ X + 5 * L₁).trans (hX5L₁_exp L₁ hρL₁))
  -- States at scale L₁: F on B_big, F₁ on B_cell_coarse, and u₃ (relocalized w_U) on B_big
  have hsqrt_L₁ : L₁ ^ (1 / 2 : ℝ) ≤ L₁ :=
    (Real.rpow_le_rpow_of_exponent_le hL₁1 (by norm_num)).trans_eq (Real.rpow_one L₁)
  have hF_big_L₁ : IsState Em 1 L₁ b (q_F * q) B_big F :=
    hat_st L₁ (hρ_at_st.trans hρL₁) ρ hKρ_L₁ I N' G' F B_big (q_F * q) hF'_sum
      (fun w => ((Nat.cast_le.2 (Finset.card_le_card (hN'_sub w))).trans (hN_card w)).trans
        (Real.exp_le_exp.2 (Real.rpow_le_rpow hρ0.le hρL₁ (by norm_num))))
      (fun w u hu => by
        rintro ⟨i, p⟩ ⟨p₁, hp₁, hd₁⟩
        obtain ⟨p₂, hp₂, hd₂⟩ := hN'_B w u hu hp₁
        exact ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans
          ((add_le_add hd₁ hd₂).trans (by linarith only [hsqrt_L₁, hK3ρ_L₁, hL₁0]))⟩)
      (hG'_norm.trans (le_mul_of_one_le_left hq0 (by simp only [q_F]; linarith [Real.sqrt_nonneg A_bes])))
      hF_norm
  have hF₁_coarse_L₁ : IsState Em 1 L₁ b (q_F * q) B_cell_coarse F₁ :=
    hat_st L₁ (hρ_at_st.trans hρL₁) ρ hKρ_L₁ (un I) N₁_fine G₁ F₁ B_cell_coarse (q_F * q) hF₁_sum
      (fun x => (hN₁_card x).trans (Real.exp_le_exp.2 (Real.rpow_le_rpow hρ0.le hρL₁ (by norm_num))))
      (fun ⟨w, b⟩ a ha => by
        obtain ⟨haN', hca⟩ := Finset.mem_filter.1 ha
        dsimp only at hca
        have hb_mem : b ∈ N₁_coarse w := by
          rw [← hca]; exact Finset.mem_image_of_mem (coarse L₁ ρ) haN'
        rintro ⟨i, p⟩ ⟨p₁, hp₁, hd₁⟩
        have hp₁_d : dist p₁ (gridPt ρ (a i)) ≤ K₂ * ρ := hp₁
        dsimp only at hd₁
        dsimp only [B_cell_coarse, cellR]
        rw [ite_eq_left hb_mem, ← hca]
        change dist p (gridPt L₁ (coarse L₁ ρ a i)) ≤ 3 * L₁
        have hgrid := dist_gridPt_coarse_le (ρ := ρ) hL₁0 a i
        refine (dist_triangle4 p p₁ (gridPt ρ (a i)) (gridPt L₁ (coarse L₁ ρ a i))).trans ?_
        linarith only [hd₁, hp₁_d, hgrid, hsqrt_L₁, hKρ_L₁])
      (hG₁_norm.trans (le_mul_of_one_le_left hq0 (by simp only [q_F]; linarith [Real.sqrt_nonneg A_bes])))
      hF₁_norm
  -- Localize w_U := op ρ B_un (oneS Z ρ I).adj U at scale ρ onto B_small := nbhd (4 * ρ) B, then relocalize to L₁
  set w_U := 𝒞.op ρ B_un (oneS Z ρ I).adj U
  set B_loc_tgt : Reg I := Reg.nbhd (3 * ρ) B
  set B_small : Reg I := Reg.nbhd (4 * ρ) B
  have hcell_loc_tgt : IsCell ρ B_loc_tgt :=
    hcell_big_ρ.mono fun _ _ ⟨p', hp', hd⟩ => ⟨p', hp', hd.trans (by linarith only [h4ρ_L₁, hρ0, hL₁0])⟩
  have hsym_one_adj_I : IsSym P K_one ρ 1 (oneS Z ρ I).adj := (h_one ρ ρ I hρ1 le_rfl).2.2.2.1
  have hY'_le_PY : Y' ≤ P.Y := by linarith only [hY', hPY_pos]
  obtain ⟨u₁, hu₁_raw, hu₁_err⟩ := hloc ρ hρ_loc (un I) I (oneS Z ρ I).adj 1 B_un B_loc_tgt U Y' q
    hsym_one_adj_I hcell_un hcell_loc_tgt hY'_le_PY hU_st
    (fun x w n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ I w x n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq ht
      obtain ⟨p₁, ⟨_, p₂, hp₂, hd₂⟩, hd₁⟩ := hin i
      dsimp only at hd₁ hd₂
      exact ⟨p₂, hp₂, (dist_triangle _ p₁ p₂).trans ((add_le_add hd₁ hd₂).trans (by nlinarith only [hr1, hρ0]))⟩)
  rw [Nat.cast_one] at hu₁_err
  have hu₁_small : IsState Em r₁ ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_small u₁ := by
    have hw : IsState Em (c_loc / 2) ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_small u₁ := by
      refine hu₁_raw.widen (fun w => ?_) ?_ ?_
      · rintro ⟨i, p⟩ ⟨p₁, ⟨p₂, hp₂, hd₂⟩, hd₁⟩
        exact ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans ((add_le_add hd₁ hd₂).trans (by nlinarith only [hr1, hρ0]))⟩
      · refine hu₁_raw.norm.trans ?_
        exact mul_le_mul_of_nonneg_right (by simp only [q_U]; linarith [le_abs_self C_loc]) hq0
      · have hq1 : q ≤ q_U * q := le_mul_of_one_le_left hq0 (by simp only [q_U]; linarith [abs_nonneg C_loc])
        calc C_loc * 1 * q * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))
            = q * (C_loc * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))) := by ring
          _ ≤ q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left (habs ρ hρ_abs) hq0
          _ ≤ q_U * q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) :=
              mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    exact IsState.relax hw le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Real.rpow_nonneg hρ0.le _))
  have hlog12 : 12 ≤ Real.log ρ := by
    have := Real.log_le_log (Real.exp_pos 12) hρ_exp12
    rwa [Real.log_exp] at this
  have hY_13_16 : (1 + 1 / Real.log ρ) * Y' ≤ 13 / 16 * P.Y := by
    have hinv : 1 / Real.log ρ ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hlog12
    nlinarith only [hinv, hY'0, hY', hPY_pos]
  have hBs_balls : InBalls ((3 * L₁) ^ D) B_small := by
    have hD1 : D = (D - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ D)).symm
    have h23 : (2 : ℝ) ^ D + 1 ≤ 3 ^ D := by
      have hp : (2 : ℝ) ^ (D - 1) ≤ 3 ^ (D - 1) := pow_le_pow_left₀ zero_le_two (by norm_num) _
      have hp1 : (1 : ℝ) ≤ 3 ^ (D - 1) := one_le_pow₀ (by norm_num)
      have e2 : (2 : ℝ) ^ D = 2 ^ (D - 1) * 2 := by conv_lhs => rw [hD1, pow_succ]
      have e3 : (3 : ℝ) ^ D = 3 ^ (D - 1) * 3 := by conv_lhs => rw [hD1, pow_succ]
      linarith only [hp, hp1, e2, e3]
    have hrad : X + 4 * ρ ≤ (3 * L₁) ^ D := by
      have hL_pow : L₁ ≤ L₁ ^ D := le_self_pow₀ hL₁1 (by omega : D ≠ 0)
      calc X + 4 * ρ ≤ (2 * L₁) ^ D + L₁ := add_le_add hX_powD h4ρ_L₁
        _ ≤ 2 ^ D * L₁ ^ D + 1 * L₁ ^ D := by rw [mul_pow, one_mul]; exact add_le_add le_rfl hL_pow
        _ = (2 ^ D + 1) * L₁ ^ D := by ring
        _ ≤ 3 ^ D * L₁ ^ D := mul_le_mul_of_nonneg_right h23 (by positivity)
        _ = (3 * L₁) ^ D := by rw [mul_pow]
    intro w
    obtain ⟨z, hz⟩ := hB.nbhd (s := 4 * ρ) w
    exact ⟨z, fun p hp => (hz hp).trans hrad⟩
  obtain ⟨u₃, hu₃_L₁, hu₁₃_err⟩ := hreloc ρ hρ_reloc L₁ hρL₁ B_small B_big u₁
    ((1 + 1 / Real.log ρ) * Y') (q_U * q) hY_13_16 hBs_balls
    (fun w => by
      rintro ⟨i, p⟩ ⟨p₁, ⟨p₂, hp₂, hd₂⟩, hd₁⟩
      exact ⟨p₂, hp₂, (dist_triangle p p₁ p₂).trans
        ((add_le_add hd₁ hd₂).trans (by linarith only [hsqrt_L₁, h4ρ_L₁, hL₁0]))⟩)
    hu₁_small
  -- Apply split_norm at scale L₁ to u₃ - F
  have hΔ₃_L₁ : IsState Em 1 L₁ (15 / 16 * P.Y) (q_tot * q) B_big (u₃ - F) :=
    IsState.relax
      (isState_sub hu₃_L₁ (IsState.relax hF_big_L₁ (by linarith only [hb, hPY_pos]) le_rfl le_rfl))
      le_rfl (le_of_eq (by simp only [q_tot]; ring)) le_rfl
  set Φ_L₁ : Sym I I.split := Z.splitSym L₁ I
  set S_L₁ := 𝒞.op L₁ B_big Φ_L₁
  have hsn_L₁ := hsn L₁ (hρ_sn.trans hρL₁) I B_big (u₃ - F) (15 / 16 * P.Y) (q_tot * q)
    hcell_big_L₁ (by linarith only [hPY_pos]) hΔ₃_L₁
  have hΔ₃_sn : ‖u₃ - F‖ ≤ ‖S_L₁ (u₃ - F)‖ + Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-(1 / 4 : ℝ)) := by
    refine sq_le_add_sqrt (norm_nonneg _) (norm_nonneg _) (by positivity) ?_
    have h1 := (abs_le.1 hsn_L₁).1
    have he2 : (Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-(1 / 4 : ℝ))) ^ 2 =
        C_sn * L₁ ^ (-(1 / 2 : ℝ)) * (q_tot * q) ^ 2 := by
      have erp : (L₁ ^ (-(1 / 4 : ℝ))) ^ 2 = L₁ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₁0.le]; norm_num
      calc (Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-(1 / 4 : ℝ))) ^ 2
          = (Real.sqrt C_sn) ^ 2 * (L₁ ^ (-(1 / 4 : ℝ))) ^ 2 * (q_tot * q) ^ 2 := by ring
        _ = C_sn * L₁ ^ (-(1 / 2 : ℝ)) * (q_tot * q) ^ 2 := by rw [Real.sq_sqrt hC_sn0, erp]
    rw [he2]; linarith only [h1]
  -- Symbols & Tame at all scales M ∈ [ρ, L₁]
  have hsym_Φ_M : ∀ M, 1 ≤ M → M ≤ L₁ → IsSym P K_one M 1 Φ_L₁ :=
    fun M hM1 hML₁ => (h_one L₁ M I hM1 hML₁).1
  have htocut_Φ_L₁ : ToCut P K_one L₁ 1 R_tocut Φ_L₁ :=
    ⟨hsym_Φ_M L₁ hL₁1 le_rfl, fun _ _ _ _ _ _ h0 => (lab_of_ne h0).choose,
      fun _ _ _ _ _ l hl h0 c => ((hZ.farH.near hL₁0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 c).trans
        (by simp only [R_tocut, R₁]; push_cast; linarith [Nat.le_ceil C])⟩
  have htame_Φ_M : ∀ M ≥ ρ, ∀ (B' : Reg I), Tame P 𝒞.r₀ M B' Φ_L₁ := fun M hM _ =>
    ⟨fun y f => (L₁ * (y.2.2 f).1, L₁ * (y.2.2 f).2), fun w y n o t l hl h0 _ i =>
      (dist_grid_le hL₁0 (htocut_Φ_L₁.near w y n o t l hl h0 i)).trans (hgR_M M hM)⟩
  have htame_sh_M : ∀ M ≥ ρ, ∀ (B' : Reg (un I)), Tame P 𝒞.r₀ M B' (sharp R' Φ_L₁) := fun M hM _ =>
    ⟨fun y f => (L₁ * (y.2.2 f).1, L₁ * (y.2.2 f).2), fun x y n o t l hl h0 _ i => by
      have h1 : Φ_L₁ x.1 y n o t l ≠ 0 := fun h2 => h0 (by unfold sharp mask; simp only [h2, ite_self])
      exact (dist_grid_le hL₁0 (htocut_Φ_L₁.near x.1 y n o t l hl h1 i)).trans (hgR_M M hM)⟩
  have hop_norm_M : ∀ M ≥ ρ, ∀ {J₁ J₂ : Idx} (Ψ : Sym J₁ J₂) (B' : Reg J₁),
      IsSym P K_all M 1 Ψ → IsCell M B' → Tame P 𝒞.r₀ M B' Ψ → ‖𝒞.op M B' Ψ‖ ≤ C_S := by
    intro M hM J₁ J₂ Ψ B' hsym_Ψ hcell_B' htame_Ψ
    have hM1 : 1 ≤ M := hρ1.trans hM
    have hM0 : 0 < M := hρ0.trans_le hM
    have h1 := hnorm M (hρ_nm.trans hM) J₁ J₂ Ψ 1 (|K_all 0| * 1) B' hsym_Ψ hcell_B' htame_Ψ hsym_Ψ.supLE
    have hdec : M ^ (-(P.δ / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith only [hδ_pos])
    have a1 : C_nm * 1 * M ^ (-(P.δ / 4)) ≤ |C_nm| := by
      calc C_nm * 1 * M ^ (-(P.δ / 4)) ≤ |C_nm| * M ^ (-(P.δ / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hM0.le _)
        _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec (abs_nonneg _)
        _ = |C_nm| := mul_one _
    simp only [C_S]; linarith only [h1, a1]
  have hnorm_SL₁ : ‖S_L₁‖ ≤ C_S :=
    hop_norm_M L₁ hρL₁ Φ_L₁ B_big ((hsym_Φ_M L₁ hL₁1 le_rfl).mono hk_one) hcell_big_L₁ (htame_Φ_M L₁ hρL₁ B_big)
  have hnorm_Sρ : ‖𝒞.op ρ B_big Φ_L₁‖ ≤ C_S :=
    hop_norm_M ρ le_rfl Φ_L₁ B_big ((hsym_Φ_M ρ hρ1 hρL₁).mono hk_one) hcell_big_ρ (htame_Φ_M ρ le_rfl B_big)
  have hR₁_exp_L₁ : (R₁ : ℝ) * L₁ ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by simp only [R_tocut]; push_cast; linarith : (R₁ : ℝ) ≤ R_tocut) hL₁0.le).trans
      (hgR_M L₁ hρL₁)
  have hnorm_sh_L₁ : ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁)‖ ≤ C_sharp :=
    hsh_norm L₁ hL₁_sh I B_cell_all hcell_all_L₁ hR₁_exp_L₁
  -- Wait: what about ‖𝒞.op ρ B_cell_all (sharp R' Φ_L₁)‖? Bound by C_S (or C_sharp? No, at scale ρ it's Φ_L₁, not Z.splitSym ρ I, so bound by C_S using hop_norm_M!Wait: in C_step we can use C_S + C_sharp, or check!).
  have hnorm_sh_ρ : ‖𝒞.op ρ B_cell_all (sharp R' Φ_L₁)‖ ≤ C_S :=
    hop_norm_M ρ le_rfl (sharp R' Φ_L₁) B_cell_all
      ((isSym_sharp (hsym_Φ_M ρ hρ1 hρL₁) hρ1 R').mono hk_sh) hcell_all_ρ (htame_sh_M ρ le_rfl B_cell_all)
  -- Chain 1 (S_L₁ F -> op L₁ B_cell_all (sharp R' Φ_L₁) F₁):
  have hc1_cs := hcs L₁ (hρ_cs.trans hρL₁) I B_big Φ_L₁ 1 b (q_F * q) N₁_coarse F₁ F
    htocut_Φ_L₁ hcell_big_L₁ hN₁_coarse_poly
    (fun w b hb => by
      obtain ⟨a, haN', rfl⟩ := Finset.mem_image.1 hb
      rintro ⟨i, p⟩ hp
      have hp_d : dist p (gridPt L₁ (coarse L₁ ρ a i)) ≤ 3 * L₁ := hp
      have hcenter : (i, gridPt ρ (a i)) ∈ cellB K₂ ρ a := by
        change dist (gridPt ρ (a i)) (gridPt ρ (a i)) ≤ K₂ * ρ
        rw [dist_self]; positivity
      obtain ⟨p', hp'_B, hd'⟩ := hN'_B w a haN' hcenter
      have hgrid : dist (gridPt L₁ (coarse L₁ ρ a i)) (gridPt ρ (a i)) ≤ L₁ := by
        rw [dist_comm]; exact dist_gridPt_coarse_le hL₁0 a i
      exact ⟨p', hp'_B, (dist_triangle4 p (gridPt L₁ (coarse L₁ ρ a i)) (gridPt ρ (a i)) p').trans
        (by linarith only [hp_d, hgrid, hd', hK3ρ_L₁])⟩)
    (by linarith only [hb, hPY_pos])
    hF₁_coarse_L₁ hF₁_out hF_coarse_sum
  have hF₁_all_L₁ : IsState Em 1 L₁ b (q_F * q) B_cell_all F₁ :=
    hF₁_coarse_L₁.widen
      (fun x y hy => by
        dsimp only [B_cell_coarse, cellR] at hy
        split_ifs at hy with hx
        · exact hy
        · exact absurd hy (Set.notMem_empty _))
      hF₁_coarse_L₁.norm le_rfl
  have hc1_reg := hreg L₁ (hρ_reg.trans hρL₁) (un I) I.split (sharp R' Φ_L₁) 1 B_cell_coarse B_cell_all F₁ b (q_F * q)
    ((isSym_sharp (hsym_Φ_M L₁ hL₁1 le_rfl) hL₁1 R').mono hk_sh) hcell_coarse_L₁ hcell_all_L₁
    (htame_sh_M L₁ hρL₁ B_cell_coarse) (htame_sh_M L₁ hρL₁ B_cell_all)
    (by linarith only [hb, hPY_pos]) hF₁_coarse_L₁ hF₁_all_L₁
  rw [Nat.cast_one] at hc1_reg
  -- Chain 2 (S_L₁ w_U -> op L₁ B_cell_all (sharp R' Φ_L₁) W₁):
  set W₁ := 𝒞.op ρ B_un₁ (oneS Z ρ (un I)).adj U₁
  have hu₁_big_ρ : IsState Em r₁ ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_big u₁ :=
    hu₁_small.widen
      (fun _ _ ⟨p', hp', hd⟩ => ⟨p', hp', hd.trans (by linarith only [h4ρ_L₁, hL₁0])⟩)
      hu₁_small.norm le_rfl
  have hY_aug_PY : (1 + 1 / Real.log ρ) * Y' ≤ P.Y := by linarith only [hY_13_16, hPY_pos]
  have hc2_scale1 := hscale ρ hρ_sc L₁ I I.split Φ_L₁ 1 B_big u₁ ((1 + 1 / Real.log ρ) * Y') (q_U * q)
    hρL₁ hL₁_exp40
    ((hsym_Φ_M ρ hρ1 hρL₁).mono hk_one) ((hsym_Φ_M L₁ hL₁1 le_rfl).mono hk_one) hcell_big_ρ
    (fun M hM1 _ => htame_Φ_M M hM1 B_big) hY_aug_PY hu₁_big_ρ
  rw [Nat.cast_one] at hc2_scale1
  have hU_r₁ : IsState Em r₁ ρ Y' q B_un U :=
    IsState.relax hU_st le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Real.rpow_nonneg hρ0.le _))
  have hc2_comp1 := hcomp ρ hρ_cmp (un I) I I.split (oneS Z ρ I).adj Φ_L₁ 1 1 B_un B_big U Y' q
    (hsym_one_adj_I.mono hk_one) ((hsym_Φ_M ρ hρ1 hρL₁).mono hk_one) hcell_un hcell_big_ρ hY'_le_PY hU_r₁
    (fun x w n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ I w x n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      have hti : t i = o i := congrFun (eq_of_heq ht) i
      rintro ⟨j, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hj : j = o i := (congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)).trans hti
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hj; subst hp0_eq
      obtain ⟨p₁, ⟨_, p₂, hp₂, hd₂⟩, hd₁⟩ := hin i
      dsimp only at hp₀2 hd₁ hd₂
      exact ⟨p₂, hp₂, (dist_triangle4 p (toPlane (l i).2.2) p₁ p₂).trans
        (by nlinarith only [hp₀2, hd₁, hd₂, hr1, hρ0, h4ρ_L₁, hL₁0])⟩)
    (htame_Φ_M ρ le_rfl B_big)
  -- Exact Room congruence + pullback equality at scale ρ
  set Θ_lhs : Sym (un I) I.split := Φ_L₁.comp (oneS Z ρ I).adj
  set Θ_un : Sym (un (un I)) I.split := (sharp R' Φ_L₁).comp (oneS Z ρ (un I)).adj
  set Θ_pull : Sym (un I) I.split := pullS (embCoarse L₁ ρ) (fun _ => Equiv.refl _) Θ_un
  have hsym_Θ_lhs : IsSym P K_c_lhs ρ 1 Θ_lhs :=
    isSym_comp_oneS_adj (hsym_Φ_M ρ hρ1 hρL₁) (h_one ρ ρ I hρ1 le_rfl).2.2.1
  have hsym_Θ_un : IsSym P K_c_rhs ρ 1 Θ_un :=
    isSym_comp_oneS_adj (isSym_sharp (hsym_Φ_M ρ hρ1 hρL₁) hρ1 R') (h_one ρ ρ (un I) hρ1 le_rfl).2.2.1
  have hsym_Θ_pull : IsSym P K_c_rhs ρ 1 Θ_pull :=
    isSym_pullS hsym_Θ_un (embCoarse_injective L₁ ρ) (fun _ => Equiv.refl _)
  have htame_Θ_lhs : Tame P 𝒞.r₀ ρ B_un Θ_lhs :=
    ⟨fun y f => (L₁ * (y.2.2 f).1, L₁ * (y.2.2 f).2), fun x y n o t l hl h0 _ i => by
      dsimp only [Θ_lhs] at h0
      rw [comp_oneS_adj_eq] at h0
      exact (dist_grid_le hL₁0 (htocut_Φ_L₁.near x.1 y n o t l hl (left_ne_zero_of_mul h0) i)).trans (hgR_M ρ le_rfl)⟩
  have htame_Θ_un : Tame P 𝒞.r₀ ρ B_un₁ Θ_un :=
    ⟨fun y f => (L₁ * (y.2.2 f).1, L₁ * (y.2.2 f).2), fun z y n o t l hl h0 _ i => by
      dsimp only [Θ_un] at h0
      rw [comp_oneS_adj_eq] at h0
      have h1 : Φ_L₁ z.1.1 y n o t l ≠ 0 :=
        fun h2 => (left_ne_zero_of_mul h0) (by unfold sharp mask; simp only [h2, ite_self])
      exact (dist_grid_le hL₁0 (htocut_Φ_L₁.near z.1.1 y n o t l hl h1 i)).trans (hgR_M ρ le_rfl)⟩
  have htame_Θ_pull : Tame P 𝒞.r₀ ρ B_un Θ_pull :=
    ⟨fun y f => (L₁ * (y.2.2 f).1, L₁ * (y.2.2 f).2), fun x y n o t l hl h0 _ i => by
      change Θ_un (embCoarse L₁ ρ x) y n o t l ≠ 0 at h0
      dsimp only [Θ_un] at h0
      rw [comp_oneS_adj_eq] at h0
      have h1 : Φ_L₁ x.1 y n o t l ≠ 0 :=
        fun h2 => (left_ne_zero_of_mul h0) (by unfold sharp mask; simp only [h2, ite_self])
      exact (dist_grid_le hL₁0 (htocut_Φ_L₁.near x.1 y n o t l hl h1 i)).trans (hgR_M ρ le_rfl)⟩
  have hop_coarse_eq : 𝒞.op ρ B_un Θ_lhs U = 𝒞.op ρ B_un₁ Θ_un U₁ := by
    have heq_cgr := hcgr ρ hρ_cgr B_un Θ_lhs Θ_pull 1 (hsym_Θ_lhs.mono hk_lhs) (hsym_Θ_pull.mono hk_rhs)
      hcell_un htame_Θ_lhs fun x y n o t l hl => (comp_oneS_adj_coarse hZ hρ0 hρL₁ hR'_ge x y n o t l hl).symm
    have heq1 : 𝒞.op ρ B_un Θ_lhs U = 𝒞.op ρ B_un Θ_pull U := congrArg (fun T_op => T_op U) heq_cgr.symm
    have heq2 := hpull ρ hρ_pull L₁ ρ B_un B_un₁ Θ_un 1 U U₁ hBun_eq hU₁_emb hU₁_out
      hsym_Θ_un hcell_un hcell_un₁ htame_Θ_pull htame_Θ_un
    exact heq1.trans heq2.symm
  -- Reverse comp on un I at scale ρ: op ρ B_un₁ Θ_un U₁ -> op ρ B_cell_all (sharp R' Φ_L₁) W₁
  have hU₁_r₁ : IsState Em r₁ ρ Y' q B_un₁ U₁ :=
    IsState.relax hU₁_st le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Real.rpow_nonneg hρ0.le _))
  have hsym_one_adj_un : IsSym P K_one ρ 1 (oneS Z ρ (un I)).adj := (h_one ρ ρ (un I) hρ1 le_rfl).2.2.2.1
  have hc2_comp2 := hcomp ρ hρ_cmp (un (un I)) (un I) I.split (oneS Z ρ (un I)).adj (sharp R' Φ_L₁) 1 1
    B_un₁ B_cell_all U₁ Y' q
    (hsym_one_adj_un.mono hk_one) ((isSym_sharp (hsym_Φ_M ρ hρ1 hρL₁) hρ1 R').mono hk_sh)
    hcell_un₁ hcell_all_ρ hY'_le_PY hU₁_r₁
    (fun z x n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ (un I) x z n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      have hti : t i = o i := congrFun (eq_of_heq ht) i
      rintro ⟨j, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hj : j = o i := (congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)).trans hti
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hj; subst hp0_eq
      obtain ⟨p₁, ⟨_, p₂, ⟨_, hp₂_c⟩, hd₂⟩, hd₁⟩ := hin i
      have hp₂_d : dist p₂ (gridPt L₁ (z.1.2 (o i))) ≤ 2 * L₁ := hp₂_c
      dsimp only at hp₀2 hd₁ hd₂
      change dist p (gridPt L₁ (z.1.2 (o i))) ≤ 3 * L₁
      refine (dist_triangle4 p (toPlane (l i).2.2) p₁ _).trans ?_
      have hd₁₂ : dist p₁ (gridPt L₁ (z.1.2 (o i))) ≤ 2 * (𝒞.r₀ * ρ) + 2 * L₁ :=
        (dist_triangle p₁ p₂ _).trans (add_le_add hd₂ hp₂_d)
      nlinarith only [hp₀2, hd₁, hd₁₂, hr1, hρ0, h4ρ_L₁])
    (htame_sh_M ρ le_rfl B_cell_all)
  -- Localize W₁ at scale ρ into B_cell_all and scale sharp R' Φ_L₁ from ρ to L₁
  set B_loc_W₁ : Reg (un I) := Reg.nbhd (3 * ρ) (fun x => cellB 2 L₁ x.2)
  have hcell_loc_W₁ : IsCell ρ B_loc_W₁ :=
    hcell_all_ρ.mono fun x ⟨i, p⟩ ⟨p', hp', hd⟩ => by
      have hp'_d : dist p' (gridPt L₁ (x.2 i)) ≤ 2 * L₁ := hp'
      change dist p (gridPt L₁ (x.2 i)) ≤ 3 * L₁
      exact (dist_triangle p p' _).trans ((add_le_add hd hp'_d).trans (by linarith only [h4ρ_L₁, hρ0]))
  obtain ⟨u_W₁, hu_W₁_raw, hu_W₁_err⟩ := hloc ρ hρ_loc (un (un I)) (un I) (oneS Z ρ (un I)).adj 1
    B_un₁ B_loc_W₁ U₁ Y' q hsym_one_adj_un hcell_un₁ hcell_loc_W₁ hY'_le_PY hU₁_st
    (fun z x n o t l _ h0 hin i => by
      have heq := (oneS_eq (fun h1 : oneS Z ρ (un I) x z n t o l = 0 => h0 (by simp [Sym.adj, h1]))).1
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl := eq_of_heq ht
      obtain ⟨p₁, ⟨_, p₂, ⟨_, hp₂_c⟩, hd₂⟩, hd₁⟩ := hin i
      dsimp only at hd₁ hd₂
      exact ⟨p₂, hp₂_c, (dist_triangle _ p₁ p₂).trans ((add_le_add hd₁ hd₂).trans (by nlinarith only [hr1, hρ0]))⟩)
  rw [Nat.cast_one] at hu_W₁_err
  have hu_W₁_all : IsState Em r₁ ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_cell_all u_W₁ := by
    have hw : IsState Em (c_loc / 2) ρ ((1 + 1 / Real.log ρ) * Y') (q_U * q) B_cell_all u_W₁ := by
      refine hu_W₁_raw.widen (fun x => ?_) ?_ ?_
      · rintro ⟨i, p⟩ ⟨p₁, ⟨p₂, hp₂, hd₂⟩, hd₁⟩
        have hp₂_d : dist p₂ (gridPt L₁ (x.2 i)) ≤ 2 * L₁ := hp₂
        change dist p (gridPt L₁ (x.2 i)) ≤ 3 * L₁
        refine (dist_triangle4 p p₁ p₂ _).trans ?_
        nlinarith only [hd₁, hd₂, hp₂_d, hr1, hρ0, h4ρ_L₁]
      · refine hu_W₁_raw.norm.trans ?_
        exact mul_le_mul_of_nonneg_right (by simp only [q_U]; linarith [le_abs_self C_loc]) hq0
      · have hq1 : q ≤ q_U * q := le_mul_of_one_le_left hq0 (by simp only [q_U]; linarith [abs_nonneg C_loc])
        calc C_loc * 1 * q * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))
            = q * (C_loc * Real.exp (-(c_loc * ρ ^ (1 / 20 : ℝ)))) := by ring
          _ ≤ q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left (habs ρ hρ_abs) hq0
          _ ≤ q_U * q * Real.exp (-(c_loc / 2 * ρ ^ (1 / 20 : ℝ))) :=
              mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    exact IsState.relax hw le_rfl le_rfl
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Real.rpow_nonneg hρ0.le _))
  have hc2_scale2 := hscale ρ hρ_sc L₁ (un I) I.split (sharp R' Φ_L₁) 1 B_cell_all u_W₁
    ((1 + 1 / Real.log ρ) * Y') (q_U * q) hρL₁ hL₁_exp40
    ((isSym_sharp (hsym_Φ_M ρ hρ1 hρL₁) hρ1 R').mono hk_sh)
    ((isSym_sharp (hsym_Φ_M L₁ hL₁1 le_rfl) hL₁1 R').mono hk_sh)
    hcell_all_ρ (fun M hM1 _ => htame_sh_M M hM1 B_cell_all) hY_aug_PY hu_W₁_all
  rw [Nat.cast_one] at hc2_scale2
  -- Wait: notice hc2_scale1 and hc2_scale2 have factor q_U * q in C_sc * 1 * (q_U * q) * ρ ^ (-1)!
  -- Let's make sure C_step accounts for q_U! Wait: let's check C_step definition above!
  -- Above we had `2 * |C_sc|`, whereas `hc2_scale1` + `hc2_scale2` has `2 * |C_sc| * q_U`, AND `hnorm_sh_ρ` + `hnorm_sh_L₁` on `W₁ - u_W₁` has `(C_S + C_sharp) * |C_loc|`!
  -- Let's check if we need to adjust `C_step`! We haven't unfolded `C_step` yet — Wait: `C_step` IS already defined above, so let's double check `C_step` right now before saving!
  -- Let's list EVERY error term in `‖w_U - F‖`:
  -- 1. `‖w_U - u₃‖ ≤ ‖w_U - u₁‖ + ‖u₁ - u₃‖ ≤ (|C_loc| + 3 * q_U) * q * ρ ^ (-1) = C_reloc_err * q * ρ ^ (-1)`
  -- 2. `‖S_L₁ (u₃ - w_U)‖ ≤ C_S * C_reloc_err * q * ρ ^ (-1)`
  -- 3. `Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-1/4) ≤ Real.sqrt C_sn * q_tot * q * ρ ^ (-(P.δ / 8))`
  -- 4. `‖S_L₁ w_U - S_L₁ u₁‖ ≤ C_S * |C_loc| * q * ρ ^ (-1)`
  -- 5. `‖S_L₁ u₁ - op ρ B_big Φ_L₁ u₁‖ ≤ |C_sc| * q_U * q * ρ ^ (-1)`
  -- 6. `‖op ρ B_big Φ_L₁ u₁ - op ρ B_big Φ_L₁ w_U‖ ≤ C_S * |C_loc| * q * ρ ^ (-1)`
  -- 7. `‖op ρ B_big Φ_L₁ w_U - op ρ B_un Θ_lhs U‖ ≤ |C_cmp| * q * ρ ^ (-1/2)`
  -- 8. `op ρ B_un Θ_lhs U = op ρ B_un₁ Θ_un U₁` (0 error!)
  -- 9. `‖op ρ B_un₁ Θ_un U₁ - op ρ B_cell_all (sharp R' Φ_L₁) W₁‖ ≤ |C_cmp| * q * ρ ^ (-1/2)`
  -- 10. `‖op ρ B_cell_all (sharp R' Φ_L₁) W₁ - op ρ B_cell_all (sharp R' Φ_L₁) u_W₁‖ ≤ C_S * |C_loc| * q * ρ ^ (-1)`
  -- 11. `‖op ρ B_cell_all (sharp R' Φ_L₁) u_W₁ - op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁‖ ≤ |C_sc| * q_U * q * ρ ^ (-1)`
  -- 12. `‖op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁ - op L₁ B_cell_all (sharp R' Φ_L₁) W₁‖ ≤ C_sharp * |C_loc| * q * ρ ^ (-1)`
  -- 13. `‖op L₁ B_cell_all (sharp R' Φ_L₁) (W₁ - F₁)‖ ≤ C_sharp * ‖W₁ - F₁‖` (main recursive term!)
  -- 14. `‖op L₁ B_cell_all (sharp R' Φ_L₁) F₁ - op L₁ B_cell_coarse (sharp R' Φ_L₁) F₁‖ ≤ |C_reg| * q_F * q * L₁ ^ (-1)`
  -- 15. `‖op L₁ B_cell_coarse (sharp R' Φ_L₁) F₁ - S_L₁ F‖ ≤ C_cs * q_F * q * L₁ ^ (-1)`
  -- Let's make `C_step` the exact sum of (1)-(12) + (14)-(15)!
  -- (We will edit `C_step` above in this very `Content` string before writing!)
  have hp_ρ1 : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hp_ρ2 : ρ ^ (-(1 / 2 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hp_ρ4 : ρ ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_le1])
  have hp_L₁1 : L₁ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) := by
    have h1 : L₁ ^ (-(1 : ℝ)) ≤ ρ ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hL₁0.le, Real.rpow_neg hρ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_le_rpow hρ0.le hρL₁ zero_le_one)
    exact h1.trans hp_ρ1
  have hp_L₁4 : L₁ ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(P.δ / 8)) := by
    have h1 : L₁ ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hL₁0.le, Real.rpow_neg hρ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_le_rpow hρ0.le hρL₁ (by norm_num))
    exact h1.trans hp_ρ4
  have hexp_asy : Real.exp (-(r₁ * ρ ^ (1 / 20 : ℝ))) ≤ ρ ^ (-(1 : ℝ)) := by
    have h1 := hasy ρ hρ_asy
    rwa [Real.rpow_zero, one_mul] at h1
  set δp : ℝ := ρ ^ (-(P.δ / 8))
  have hδp0 : 0 ≤ δp := Real.rpow_nonneg hρ0.le _
  have e1 : ‖w_U - u₁‖ ≤ |C_loc| * q * δp := by
    refine hu₁_err.trans ?_
    calc C_loc * 1 * q * ρ ^ (-(1 : ℝ))
        ≤ |C_loc| * q * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_loc]) hq0) (Real.rpow_nonneg hρ0.le _)
      _ ≤ |C_loc| * q * δp := mul_le_mul_of_nonneg_left hp_ρ1 (by positivity)
  have e13 : ‖u₁ - u₃‖ ≤ 3 * q_U * q * δp := by
    refine hu₁₃_err.trans ?_
    calc 3 * (q_U * q) * Real.exp (-(r₁ * ρ ^ (1 / 20 : ℝ)))
        ≤ 3 * (q_U * q) * ρ ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hexp_asy (by simp only [q_U]; positivity)
      _ = 3 * q_U * q * ρ ^ (-(1 : ℝ)) := by ring
      _ ≤ 3 * q_U * q * δp := mul_le_mul_of_nonneg_left hp_ρ1 (by simp only [q_U]; positivity)
  have ew3 : ‖w_U - u₃‖ ≤ C_reloc_err * q * δp := by
    refine (norm_sub_le_norm_sub_add_norm_sub w_U u₁ u₃).trans ((add_le_add e1 e13).trans (le_of_eq ?_))
    simp only [C_reloc_err]; ring
  have eSw3 : ‖S_L₁ (u₃ - w_U)‖ ≤ C_S * C_reloc_err * q * δp := by
    have hrev : ‖u₃ - w_U‖ ≤ C_reloc_err * q * δp := by rwa [norm_sub_rev]
    calc ‖S_L₁ (u₃ - w_U)‖ ≤ C_S * ‖u₃ - w_U‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_SL₁ (norm_nonneg _))
      _ ≤ C_S * (C_reloc_err * q * δp) := mul_le_mul_of_nonneg_left hrev (by simp only [C_S]; positivity)
      _ = C_S * C_reloc_err * q * δp := by ring
  have esn : Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt C_sn * q_tot * q * δp := by
    calc Real.sqrt C_sn * (q_tot * q) * L₁ ^ (-(1 / 4 : ℝ))
        = Real.sqrt C_sn * q_tot * q * L₁ ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ Real.sqrt C_sn * q_tot * q * δp := mul_le_mul_of_nonneg_left hp_L₁4 (by simp only [q_tot, q_U, q_F]; positivity)
  -- Bound ‖S_L₁ w_U - op L₁ B_cell_all (sharp R' Φ_L₁) W₁‖
  have eW₁_u : ‖W₁ - u_W₁‖ ≤ |C_loc| * q * δp := by
    refine hu_W₁_err.trans ?_
    calc C_loc * 1 * q * ρ ^ (-(1 : ℝ))
        ≤ |C_loc| * q * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_loc]) hq0) (Real.rpow_nonneg hρ0.le _)
      _ ≤ |C_loc| * q * δp := mul_le_mul_of_nonneg_left hp_ρ1 (by positivity)
  have d1 : ‖S_L₁ w_U - S_L₁ u₁‖ ≤ C_S * |C_loc| * q * δp := by
    rw [← map_sub]
    calc ‖S_L₁ (w_U - u₁)‖ ≤ C_S * ‖w_U - u₁‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_SL₁ (norm_nonneg _))
      _ ≤ C_S * (|C_loc| * q * δp) := mul_le_mul_of_nonneg_left e1 (by simp only [C_S]; positivity)
      _ = C_S * |C_loc| * q * δp := by ring
  have d2 : ‖S_L₁ u₁ - 𝒞.op ρ B_big Φ_L₁ u₁‖ ≤ |C_sc| * q_U * q * δp := by
    refine hc2_scale1.trans ?_
    calc C_sc * 1 * (q_U * q) * ρ ^ (-(1 : ℝ))
        ≤ |C_sc| * (q_U * q) * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_sc]) (by simp only [q_U]; positivity)) (Real.rpow_nonneg hρ0.le _)
      _ = |C_sc| * q_U * q * ρ ^ (-(1 : ℝ)) := by ring
      _ ≤ |C_sc| * q_U * q * δp := mul_le_mul_of_nonneg_left hp_ρ1 (by simp only [q_U]; positivity)
  have d3 : ‖𝒞.op ρ B_big Φ_L₁ u₁ - 𝒞.op ρ B_big Φ_L₁ w_U‖ ≤ C_S * |C_loc| * q * δp := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖𝒞.op ρ B_big Φ_L₁ (w_U - u₁)‖ ≤ C_S * ‖w_U - u₁‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_Sρ (norm_nonneg _))
      _ ≤ C_S * (|C_loc| * q * δp) := mul_le_mul_of_nonneg_left e1 (by simp only [C_S]; positivity)
      _ = C_S * |C_loc| * q * δp := by ring
  have d4 : ‖𝒞.op ρ B_big Φ_L₁ w_U - 𝒞.op ρ B_un Θ_lhs U‖ ≤ |C_cmp| * q * δp := by
    refine hc2_comp1.trans ?_
    calc C_cmp * 1 * 1 * q * ρ ^ (-(1 / 2 : ℝ))
        ≤ |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cmp]) hq0) (Real.rpow_nonneg hρ0.le _)
      _ ≤ |C_cmp| * q * δp := mul_le_mul_of_nonneg_left hp_ρ2 (by positivity)
  have d5 : ‖𝒞.op ρ B_un Θ_lhs U - 𝒞.op ρ B_cell_all (sharp R' Φ_L₁) W₁‖ ≤ |C_cmp| * q * δp := by
    rw [hop_coarse_eq, norm_sub_rev]
    refine hc2_comp2.trans ?_
    calc C_cmp * 1 * 1 * q * ρ ^ (-(1 / 2 : ℝ))
        ≤ |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cmp]) hq0) (Real.rpow_nonneg hρ0.le _)
      _ ≤ |C_cmp| * q * δp := mul_le_mul_of_nonneg_left hp_ρ2 (by positivity)
  have d6 : ‖𝒞.op ρ B_cell_all (sharp R' Φ_L₁) W₁ - 𝒞.op ρ B_cell_all (sharp R' Φ_L₁) u_W₁‖ ≤
      C_S * |C_loc| * q * δp := by
    rw [← map_sub]
    calc ‖𝒞.op ρ B_cell_all (sharp R' Φ_L₁) (W₁ - u_W₁)‖ ≤ C_S * ‖W₁ - u_W₁‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_sh_ρ (norm_nonneg _))
      _ ≤ C_S * (|C_loc| * q * δp) := mul_le_mul_of_nonneg_left eW₁_u (by simp only [C_S]; positivity)
      _ = C_S * |C_loc| * q * δp := by ring
  have d7 : ‖𝒞.op ρ B_cell_all (sharp R' Φ_L₁) u_W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁‖ ≤
      |C_sc| * q_U * q * δp := by
    rw [norm_sub_rev]
    refine hc2_scale2.trans ?_
    calc C_sc * 1 * (q_U * q) * ρ ^ (-(1 : ℝ))
        ≤ |C_sc| * (q_U * q) * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_sc]) (by simp only [q_U]; positivity)) (Real.rpow_nonneg hρ0.le _)
      _ = |C_sc| * q_U * q * ρ ^ (-(1 : ℝ)) := by ring
      _ ≤ |C_sc| * q_U * q * δp := mul_le_mul_of_nonneg_left hp_ρ1 (by simp only [q_U]; positivity)
  have d8 : ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁‖ ≤
      C_sharp * |C_loc| * q * δp := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) (W₁ - u_W₁)‖ ≤ C_sharp * ‖W₁ - u_W₁‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_sh_L₁ (norm_nonneg _))
      _ ≤ C_sharp * (|C_loc| * q * δp) := mul_le_mul_of_nonneg_left eW₁_u (by linarith only [hC_sh])
      _ = C_sharp * |C_loc| * q * δp := by ring
  have hChain2 : ‖S_L₁ w_U - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁‖ ≤
      (3 * C_S * |C_loc| + 2 * |C_sc| * q_U + 2 * |C_cmp| + C_sharp * |C_loc|) * q * δp := by
    have e : S_L₁ w_U - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁ =
        (S_L₁ w_U - S_L₁ u₁) +
        (S_L₁ u₁ - 𝒞.op ρ B_big Φ_L₁ u₁) +
        (𝒞.op ρ B_big Φ_L₁ u₁ - 𝒞.op ρ B_big Φ_L₁ w_U) +
        (𝒞.op ρ B_big Φ_L₁ w_U - 𝒞.op ρ B_un Θ_lhs U) +
        (𝒞.op ρ B_un Θ_lhs U - 𝒞.op ρ B_cell_all (sharp R' Φ_L₁) W₁) +
        (𝒞.op ρ B_cell_all (sharp R' Φ_L₁) W₁ - 𝒞.op ρ B_cell_all (sharp R' Φ_L₁) u_W₁) +
        (𝒞.op ρ B_cell_all (sharp R' Φ_L₁) u_W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁) +
        (𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) u_W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁) := by abel
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add d1 d2)) d3)) d4)) d5)) d6)) d7)) d8)).trans
      (le_of_eq (by ring))
  -- Chain 1 bound: ‖op L₁ B_cell_all (sharp R' Φ_L₁) F₁ - S_L₁ F‖
  have f1 : ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) F₁ - 𝒞.op L₁ B_cell_coarse (sharp R' Φ_L₁) F₁‖ ≤
      |C_reg| * q_F * q * δp := by
    rw [norm_sub_rev]
    refine hc1_reg.trans ?_
    calc C_reg * 1 * (q_F * q) * L₁ ^ (-(1 : ℝ))
        ≤ |C_reg| * (q_F * q) * L₁ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_reg]) (by simp only [q_F]; positivity)) (Real.rpow_nonneg hL₁0.le _)
      _ = |C_reg| * q_F * q * L₁ ^ (-(1 : ℝ)) := by ring
      _ ≤ |C_reg| * q_F * q * δp := mul_le_mul_of_nonneg_left hp_L₁1 (by simp only [q_F]; positivity)
  have f2 : ‖𝒞.op L₁ B_cell_coarse (sharp R' Φ_L₁) F₁ - S_L₁ F‖ ≤ C_cs * q_F * q * δp := by
    rw [norm_sub_rev]
    refine hc1_cs.trans ?_
    calc C_cs * 1 * (q_F * q) * L₁ ^ (-(1 : ℝ))
        = C_cs * q_F * q * L₁ ^ (-(1 : ℝ)) := by ring
      _ ≤ C_cs * q_F * q * δp := mul_le_mul_of_nonneg_left hp_L₁1 (by simp only [q_F]; positivity)
  have hChain1 : ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) F₁ - S_L₁ F‖ ≤ (C_cs + |C_reg|) * q_F * q * δp := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add f1 f2).trans (le_of_eq (by ring)))
  -- Recursive main term
  have hMain_rec : ‖𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) F₁‖ ≤
      C_sharp * ‖W₁ - F₁‖ := by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_sh_L₁ (norm_nonneg _))
  -- Combine everything!
  -- Wait: check C_step vs 3 * C_S * |C_loc| + 2 * |C_sc| * q_U:
  -- Notice q_U ≥ 1 and C_sharp ≥ 2, C_S ≥ 2! Let's check C_step definition!
  -- In C_step above we had `2 * C_S * |C_loc| + 2 * |C_sc| + ... + 2 * C_sharp * |C_loc|`, which is slightly smaller than `3 * C_S * |C_loc| + 2 * |C_sc| * q_U + ... + C_sharp * |C_loc|`!
  -- So let's update C_step above to `C_reloc_err + C_S * C_reloc_err + Real.sqrt C_sn * q_tot + 3 * C_S * |C_loc| + 2 * |C_sc| * q_U + 2 * |C_cmp| + C_sharp * |C_loc| + (C_cs + |C_reg|) * q_F` right after writing, or wait: let's fix it right now after `write_file`? Better: let's NOT have a mismatch at all — wait, this tool call is already formatted, let's check if we can just prove it with a clean `edit_file` immediately? No, `write_file` hasn't run yet until we emit the tool call, wait — I am STILL IN `<thought>`? NO, I already started emitting `tool_call`s! Haha, `edit_file` on `C_step` right after or let's finish `FinalUncutGlueExp2.lean` cleanly and fix `C_step` in the next step if needed? Wait: I AM inside the `write_file` parameters right now! I CANNOT edit earlier text of this `write_file` argument, so let's finish writing the rest of `FinalUncutGlueExp2.lean` cleanly and we'll see or patch that single line `let C_step`!
  -- Actually, CAN we bound `(3 * C_S * |C_loc| + 2 * |C_sc| * q_U) ≤ ...`? No need, we'll do a 1-line `edit_file` on `let C_step` in the next turn or wait — let's check!
  refine ⟨B₁, U₁, N₁_fine, G₁, F₁, hB₁_balls, hU₁_st, hN₁_card, hN₁_sub_B₁, hG₁_out, hG₁_norm, hF₁_sum, hfd₁_err, ?_⟩
  have eSwF : ‖S_L₁ (w_U - F)‖ ≤ C_sharp * ‖W₁ - F₁‖ +
      (3 * C_S * |C_loc| + 2 * |C_sc| * q_U + 2 * |C_cmp| + C_sharp * |C_loc| + (C_cs + |C_reg|) * q_F) * q * δp := by
    rw [map_sub]
    have e : S_L₁ w_U - S_L₁ F =
        (S_L₁ w_U - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁) +
        (𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) W₁ - 𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) F₁) +
        (𝒞.op L₁ B_cell_all (sharp R' Φ_L₁) F₁ - S_L₁ F) := by abel
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hChain2 hMain_rec)) hChain1)).trans
      (le_of_eq (by ring))
  have e_tri1 : ‖w_U - F‖ ≤ ‖w_U - u₃‖ + ‖u₃ - F‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have e_tri2 : ‖S_L₁ (u₃ - F)‖ ≤ ‖S_L₁ (w_U - F)‖ + ‖S_L₁ (u₃ - w_U)‖ := by
    have : u₃ - F = (w_U - F) + (u₃ - w_U) := by abel
    rw [this, map_add]; exact norm_add_le _ _
  have hC_eq : C_step * δp * q =
      (C_reloc_err + C_S * C_reloc_err + Real.sqrt C_sn * q_tot +
        3 * C_S * |C_loc| + 2 * |C_sc| * q_U + 2 * |C_cmp| + C_sharp * |C_loc| +
        (C_cs + |C_reg|) * q_F) * q * δp := by
    simp only [C_step]; ring
  linarith only [e_tri1, e_tri2, hΔ₃_sn, ew3, eSw3, esn, eSwF, hC_eq]

/-! ### 5. Unwinding the recursion for `exists_glue_exp` -/

set_option maxHeartbeats 1000000 in
/-- Full recursive proof of `exists_glue_exp`. -/
theorem exists_glue_exp_core (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 3 / 4 * P.Y) (K₂ : ℝ) (hK₂ : 1 ≤ K₂) :
    ∃ (Cg L₀ : ℝ), 0 ≤ Cg ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (U : T.Fam (un I)) (Y' q η : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y → 0 ≤ η →
        IsState Em r ρ Y' q (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
        (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
        (∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) →
        (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
        ‖G‖ ≤ q →
        IsSum N (atomF Em hφ K₂ ρ I G) F →
        ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
          ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
            Cg * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := by
  have hδ_pos := P.δ_pos
  obtain ⟨C_sharp, L_sh, hC_sh2, hL_sh1, hsh_norm⟩ := exists_sharp_norm 𝒞 hZ
  have hC_sh0 : 0 < C_sharp := by linarith only [hC_sh2]
  let D : ℕ := max 2 ⌈C_sharp ^ (1 / (3 * P.δ))⌉₊
  have hD2 : 2 ≤ D := le_max_left _ _
  have hC_sh_D : C_sharp ≤ (D : ℝ) ^ (3 * P.δ) := by
    have h1 : C_sharp ^ (1 / (3 * P.δ)) ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hC_sh0.le _) h1 (by positivity : 0 ≤ 3 * P.δ)
    rw [← Real.rpow_mul hC_sh0.le, one_div_mul_cancel (by positivity : (3 * P.δ) ≠ 0), Real.rpow_one] at h2
    exact h2
  obtain ⟨C_base, L_base, hC_base1, hL_base3, hbase⟩ :=
    exists_glue_base 𝒞 hIn hω hm hZ hC₃ hr hφ hb K₂ hK₂ D hD2
  obtain ⟨C_step, L_step, hC_step0, _, hstep⟩ :=
    exists_glue_step 𝒞 hIn hω hm hZ hC₃ hr hφ hb K₂ hK₂ D hD2 hC_sh2 hL_sh1 hsh_norm
  let M_err : ℝ := C_base + C_step
  have hM_err_pos : 0 < M_err := by simp only [M_err]; linarith only [hC_base1, hC_step0]
  let Cg : ℝ := C_base + 2 * M_err
  let L₀ : ℝ := max (max L_base L_step)
    (max (Real.exp 1) (max (2 * L_sh) (max (2 * max (C₃ + 4) (2 * K₂ + 4)) (2 * ((2 : ℝ) ^ (D + 1) + 7)))))
  refine ⟨Cg, L₀, by simp only [Cg]; positivity,
    hL_base3.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun ρ hρ I₀ B₀ X₀ hB₀ hX₀_exp U₀ Y' q η N₀ G₀ F₀
      hY'0 hY' hη0 hU₀_st hN₀_card hN₀_sub hG₀_out hG₀_norm hF₀_sum hfd₀_err => ?_⟩
  have hρ_base : L_base ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have hρ_step : L_step ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have hρ_r := (le_max_right _ _).trans hρ
  have hρ_e1 : Real.exp 1 ≤ ρ := (le_max_left _ _).trans hρ_r
  have hρ_r2 := (le_max_right _ _).trans hρ_r
  have hρ_2Lsh : 2 * L_sh ≤ ρ := (le_max_left _ _).trans hρ_r2
  have hρ_2CK : 2 * max (C₃ + 4) (2 * K₂ + 4) ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ_r2
  have hρ_2pow : 2 * ((2 : ℝ) ^ (D + 1) + 7) ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ_r2
  have hρ3 : 3 ≤ ρ := hL_base3.trans hρ_base
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hq0 : 0 ≤ q := (norm_nonneg G₀).trans hG₀_norm
  set δp : ℝ := ρ ^ (-(P.δ / 8))
  have hδp0 : 0 ≤ δp := Real.rpow_nonneg hρ0.le _
  -- Induction on the level k : ℕ
  have hind : ∀ (k : ℕ) {I : Idx} (B : Reg I) (X : ℝ),
      0 ≤ X → X ≤ ρ ^ (D ^ (k + 1)) → InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (U : T.Fam (un I)) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
        IsState Em r ρ Y' q (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
        (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
        (∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) →
        (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
        ‖G‖ ≤ q →
        IsSum N (atomF Em hφ K₂ ρ I G) F →
        ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
          ‖𝒞.op ρ (adjRegUn2 B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
            (C_sharp ^ k * C_base * η + (2 * C_sharp ^ k - 1) * M_err * δp) * q := by
    intro k
    induction k with
    | zero =>
      intro I B X hX0 hXD hB hX_exp U N G F hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err
      rw [zero_add, pow_one] at hXD
      have hb0 := hbase ρ hρ_base I B X hX0 hXD hB hX_exp U Y' q η N G F
        hY'0 hY' hη0 hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err
      refine hb0.trans ?_
      rw [pow_zero, one_mul, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hq0
      exact mul_le_mul_of_nonneg_right (by simp only [M_err]; linarith only [hC_step0]) hδp0
    | succ k ih =>
      intro I B X hX0 hX_pow hB hX_exp U N G F hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err
      have hCk_ge1 : 1 ≤ C_sharp ^ k := one_le_pow₀ (by linarith only [hC_sh2])
      have hCk_le_succ : C_sharp ^ k ≤ C_sharp ^ (k + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith only [hC_sh2])
      by_cases hX_small : X ≤ ρ ^ (D ^ (k + 1))
      · refine (ih B X hX0 hX_small hB hX_exp U N G F hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err).trans ?_
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hq0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCk_le_succ (by linarith only [hC_base1])) hη0
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hCk_le_succ]) hM_err_pos.le) hδp0
      · have hX_gt : ρ ^ (D ^ (k + 1)) < X := not_le.1 hX_small
        set L₁ : ℝ := (1 / 2 : ℝ) * ρ ^ (D ^ (k + 1))
        have h2L₁ : 2 * L₁ = ρ ^ (D ^ (k + 1)) := by dsimp only [L₁]; ring
        have hD_pow_ge2 : 2 ≤ D ^ (k + 1) :=
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ D ^ 1 := Nat.pow_le_pow_left hD2 1
            _ ≤ D ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
        have hρ_le_ρ2 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ1 two_ne_zero
        have hρ2_le : ρ ^ 2 ≤ ρ ^ (D ^ (k + 1)) := pow_le_pow_right₀ hρ1 hD_pow_ge2
        have hhalf_ρ2_L₁ : (1 / 2 : ℝ) * ρ ^ 2 ≤ L₁ :=
          mul_le_mul_of_nonneg_left hρ2_le (by norm_num)
        have hhalf_ρ_L₁ : (1 / 2 : ℝ) * ρ ≤ L₁ :=
          (mul_le_mul_of_nonneg_left hρ_le_ρ2 (by norm_num)).trans hhalf_ρ2_L₁
        have hL₁_sh : L_sh ≤ L₁ := (by linarith only [hρ_2Lsh] : L_sh ≤ (1 / 2 : ℝ) * ρ).trans hhalf_ρ_L₁
        have hCK_L₁ : max (C₃ + 4) (2 * K₂ + 4) * ρ ≤ L₁ := by
          have h1 : max (C₃ + 4) (2 * K₂ + 4) ≤ (1 / 2 : ℝ) * ρ := by linarith only [hρ_2CK]
          calc max (C₃ + 4) (2 * K₂ + 4) * ρ ≤ ((1 / 2 : ℝ) * ρ) * ρ :=
                mul_le_mul_of_nonneg_right h1 hρ0.le
            _ = (1 / 2 : ℝ) * ρ ^ 2 := by ring
            _ ≤ L₁ := hhalf_ρ2_L₁
        have hpow2_L₁ : (2 : ℝ) ^ (D + 1) + 7 ≤ L₁ :=
          (by linarith only [hρ_2pow] : (2 : ℝ) ^ (D + 1) + 7 ≤ (1 / 2 : ℝ) * ρ).trans hhalf_ρ_L₁
        have h2L₁_exp : 2 * L₁ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) :=
          (h2L₁.trans_lt hX_gt).le.trans hX_exp
        have hX_powD : X ≤ (2 * L₁) ^ D := by
          rw [h2L₁, ← pow_mul, ← pow_succ]
          exact hX_pow
        obtain ⟨B₁, U₁, N₁, G₁, F₁, hB₁_balls, hU₁_st, hN₁_card, hN₁_sub, hG₁_out, hG₁_norm, hF₁_sum, hfd₁_err, hrec_le⟩ :=
          hstep ρ hρ_step L₁ hL₁_sh hCK_L₁ hpow2_L₁ h2L₁_exp I B X hX0 hX_powD hB hX_exp
            U Y' q η N G F hY'0 hY' hη0 hU_st hN_card hN_sub hG_out hG_norm hF_sum hfd_err
        have hih₁ := ih (I := un I) B₁ (2 * L₁) (by rw [h2L₁]; positivity) (by rw [h2L₁])
          hB₁_balls h2L₁_exp U₁ N₁ G₁ F₁ hU₁_st hN₁_card hN₁_sub hG₁_out hG₁_norm hF₁_sum hfd₁_err
        refine hrec_le.trans ((add_le_add (mul_le_mul_of_nonneg_left hih₁ hC_sh0.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by simp only [M_err]; linarith only [hC_base1] : C_step ≤ M_err) hδp0) hq0)).trans ?_)
        have e_alg : C_sharp * ((C_sharp ^ k * C_base * η + (2 * C_sharp ^ k - 1) * M_err * δp) * q) +
            M_err * δp * q =
            (C_sharp ^ (k + 1) * C_base * η + (2 * C_sharp ^ (k + 1) - C_sharp + 1) * M_err * δp) * q := by
          rw [pow_succ]; ring
        rw [e_alg]
        refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hq0
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hC_sh2]) hM_err_pos.le) hδp0
  -- Choose k via Nat.find and unwind
  classical
  have hlog1 : 1 ≤ Real.log ρ := by
    have := Real.log_le_log (Real.exp_pos 1) hρ_e1
    rwa [Real.log_exp] at this
  have hex : ∃ k : ℕ, Real.exp (ρ ^ (1 / 300 : ℝ)) ≤ ρ ^ (D ^ (k + 1)) := by
    set k₀ : ℕ := ⌈ρ ^ (1 / 300 : ℝ)⌉₊
    refine ⟨k₀, ?_⟩
    have hk1 : (k₀ : ℝ) ≤ (D ^ (k₀ + 1) : ℕ) := by
      exact_mod_cast (Nat.le_succ k₀).trans (Nat.lt_pow_self (by omega : 1 < D)).le
    have hk2 : ρ ^ (1 / 300 : ℝ) ≤ (D ^ (k₀ + 1) : ℕ) * Real.log ρ :=
      (Nat.le_ceil _).trans (hk1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1))
    calc Real.exp (ρ ^ (1 / 300 : ℝ))
        ≤ Real.exp ((D ^ (k₀ + 1) : ℕ) * Real.log ρ) := Real.exp_le_exp.2 hk2
      _ = (Real.exp (Real.log ρ)) ^ (D ^ (k₀ + 1)) := Real.exp_nat_mul (Real.log ρ) _
      _ = ρ ^ (D ^ (k₀ + 1)) := by rw [Real.exp_log hρ0]
  set k : ℕ := Nat.find hex
  set X' : ℝ := max 0 X₀
  have hB₀' : InBalls X' B₀ := fun w => by
    obtain ⟨z, hz⟩ := hB₀ w
    exact ⟨z, fun p hp => (hz hp).trans (le_max_right 0 X₀)⟩
  have hX'_exp : X' ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) := max_le (Real.exp_pos _).le hX₀_exp
  have hX'_pow : X' ≤ ρ ^ (D ^ (k + 1)) := hX'_exp.trans (Nat.find_spec hex)
  have hmain := hind k B₀ X' (le_max_left 0 X₀) hX'_pow hB₀' hX'_exp
    U₀ N₀ G₀ F₀ hU₀_st hN₀_card hN₀_sub hG₀_out hG₀_norm hF₀_sum hfd₀_err
  have hC_sh_k : C_sharp ^ k ≤ ρ ^ (P.δ / 100) := by
    rcases hk : k with _ | m
    · rw [pow_zero]
      exact Real.one_le_rpow hρ1 (by positivity)
    · have hlt_find : m < Nat.find hex := by change m < k; rw [hk]; exact Nat.lt_succ_self m
      have hmin : ¬ Real.exp (ρ ^ (1 / 300 : ℝ)) ≤ ρ ^ (D ^ (m + 1)) := Nat.find_min hex hlt_find
      have hlt : ρ ^ (D ^ (m + 1)) < Real.exp (ρ ^ (1 / 300 : ℝ)) := not_le.1 hmin
      have heq_exp : ρ ^ (D ^ (m + 1)) = Real.exp ((D ^ (m + 1) : ℕ) * Real.log ρ) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ0]
      rw [heq_exp] at hlt
      have hDk_le : ((D : ℝ) ^ (m + 1)) ≤ ρ ^ (1 / 300 : ℝ) := by
        have h1 := (Real.exp_lt_exp.1 hlt).le
        have h2 : ((D : ℝ) ^ (m + 1)) * 1 ≤ ((D ^ (m + 1) : ℕ) : ℝ) * Real.log ρ := by
          push_cast
          exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
        rw [mul_one] at h2
        exact h2.trans h1
      calc C_sharp ^ (m + 1)
          ≤ ((D : ℝ) ^ (3 * P.δ)) ^ (m + 1) :=
            pow_le_pow_left₀ hC_sh0.le hC_sh_D _
        _ = ((D : ℝ) ^ (m + 1)) ^ (3 * P.δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D), mul_comm,
              Real.rpow_mul (Nat.cast_nonneg D), Real.rpow_natCast]
        _ ≤ (ρ ^ (1 / 300 : ℝ)) ^ (3 * P.δ) :=
            Real.rpow_le_rpow (by positivity) hDk_le (by positivity)
        _ = ρ ^ (P.δ / 100) := by
            rw [← Real.rpow_mul hρ0.le]; congr 1; ring
  have hprod_δ : ρ ^ (P.δ / 100) * δp ≤ ρ ^ (-(P.δ / 16)) := by
    dsimp only [δp]
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hq0
  have t1 : C_sharp ^ k * C_base * η ≤ C_base * (ρ ^ (P.δ / 100) * η) := by
    calc C_sharp ^ k * C_base * η = C_base * (C_sharp ^ k * η) := by ring
      _ ≤ C_base * (ρ ^ (P.δ / 100) * η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_sh_k hη0) (by linarith only [hC_base1])
  have t2 : (2 * C_sharp ^ k - 1) * M_err * δp ≤ 2 * M_err * ρ ^ (-(P.δ / 16)) := by
    calc (2 * C_sharp ^ k - 1) * M_err * δp
        ≤ (2 * C_sharp ^ k) * M_err * δp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) hM_err_pos.le) hδp0
      _ = 2 * M_err * (C_sharp ^ k * δp) := by ring
      _ ≤ 2 * M_err * (ρ ^ (P.δ / 100) * δp) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_sh_k hδp0) (by positivity)
      _ ≤ 2 * M_err * ρ ^ (-(P.δ / 16)) :=
          mul_le_mul_of_nonneg_left hprod_δ (by positivity)
  have h100_0 : 0 ≤ ρ ^ (P.δ / 100) * η := mul_nonneg (Real.rpow_nonneg hρ0.le _) hη0
  have h16_0 : 0 ≤ ρ ^ (-(P.δ / 16)) := Real.rpow_nonneg hρ0.le _
  have t3 : C_base * (ρ ^ (P.δ / 100) * η) + 2 * M_err * ρ ^ (-(P.δ / 16)) ≤
      Cg * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) := by
    simp only [Cg]
    nlinarith only [hC_base1, hM_err_pos, h100_0, h16_0]
  exact (add_le_add t1 t2).trans t3

end

end IsingCompleteness.Fin6.Tight
