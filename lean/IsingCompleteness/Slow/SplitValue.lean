-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitDB
public import IsingCompleteness.Slow.SplitCount

/-!
# The values of the symbol of the splitting map

`Z.sv L t p l` is the value for the labels `t` of the new clusters, their positions `p` and the configuration `l`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {κ : ι₀ → ℕ} {n : ℕ} {m Y c C : ℝ} {Z : Cut}

/-- The value of the symbol of the splitting map for given labels. -/
noncomputable def Cut.sv (Z : Cut) (L : ℝ) (t : Fin n → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) (l : Fin n → Pt) : ℝ :=
  (∏ i, (Real.sqrt (κ i).factorial)⁻¹ * Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1)) *
    ∏ f, Z.ϖ (L⁻¹ • centre (fun c : {c // t c = f} => l c.1) - ptZ (p f))

theorem MergedL.restrict {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : ι → κ} {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (Q : κ → Prop) [DecidablePred Q] :
    MergedL (fun c : {c // Q (ρ c)} => (⟨ρ c.1, c.2⟩ : {d // Q d})) (fun c => l c.1) fun d => l' d.1 := by
  have h : ∀ {X : Type} [AddCommMonoid X] (g : ι → X) (j : {d // Q d}), ∑ c : {c // Q (ρ c)} with (⟨ρ c.1, c.2⟩ : {d // Q d}) = j, g c.1 = ∑ c with ρ c = j.1, g c := fun g j => by
    refine Finset.sum_bij (fun c _ => c.1) (fun c hc => ?_) (fun c _ c' _ e => Subtype.ext e) (fun c hc => ?_) fun _ _ => rfl
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, congrArg Subtype.val hc.2⟩
    · rw [Finset.mem_filter] at hc
      exact ⟨⟨c, hc.2 ▸ j.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext hc.2⟩, rfl⟩
  intro j
  rw [h fun c => (l c).1, h fun c => (l c).2.1, h fun c => (l c).1 • (l c).2.2]
  exact hM j.1

/-- The value does not change if points with the same labels are merged. -/
theorem sv_merge {L : ℝ} (hL : 0 < L) {n' : ℕ} {π : Fin n → Fin n'} (hπ : Function.Surjective π) (t : Fin n' → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) {l : Fin n → Pt} {l' : Fin n' → Pt}
    (hM : MergedL π l l') (H : ∀ i, NoCut Z L (fun c : {c // (t (π c)).1 = i} => π c.1) fun c => l c.1) : Z.sv L (t ∘ π) p l = Z.sv L t p l' := by
  unfold Cut.sv
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hs : Function.Surjective fun c : {c // (t (π c)).1 = i} => (⟨π c.1, c.2⟩ : {d // (t d).1 = i}) := by
      rintro ⟨d, hd⟩
      obtain ⟨c, rfl⟩ := hπ d
      exact ⟨⟨c, hd⟩, rfl⟩
    have h1 := amp_pullback (Z := Z) hL hs (hM.restrict fun d => (t d).1 = i) (fun a ha x y hxy => H i a ha x y (congrArg Subtype.val hxy)) (kerPart fun c : {c // (t c).1 = i} => t c.1)
    rw [Graf.pullback_kerPart] at h1
    rw [← h1]
    rfl
  · refine Finset.prod_congr rfl fun f _ => ?_
    have h1 := centre_merge (hM.restrict fun d => t d = f)
    rw [← h1]
    rfl

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem norm_sub_centre_le {ι : Type} [Fintype ι] {l : ι → Pt} (hE : ∀ i, 0 < (l i).1) (i : ι) {D : ℝ} (hD : ∀ j, ‖(l i).2.2 - (l j).2.2‖ ≤ D) : ‖(l i).2.2 - centre l‖ ≤ D := by
  have hs : 0 < ∑ j, (l j).1 := Finset.sum_pos (fun j _ => hE j) ⟨i, Finset.mem_univ i⟩
  have h : (l i).2.2 - centre l = (∑ j, (l j).1)⁻¹ • ∑ j, (l j).1 • ((l i).2.2 - (l j).2.2) := by
    simp only [centre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [h, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hE j).le]
  exact mul_le_mul_of_nonneg_left (hD j) (hE j).le

/-- The geometry of a configuration where the value is not zero. -/
def Near (c C L : ℝ) (t : Fin n → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) (l : Fin n → Pt) : Prop :=
  (∀ i j, t i = t j → ‖(l i).2.2 - (l j).2.2‖ ≤ C * L) ∧ (∀ i j, (t i).1 = (t j).1 → t i ≠ t j → c * L ≤ ‖(l i).2.2 - (l j).2.2‖) ∧ ∀ i, ‖L⁻¹ • (l i).2.2 - ptZ (p (t i))‖ ≤ C + 2

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem isClosed_near (c C L : ℝ) (t : Fin n → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) : IsClosed {l | Near c C L t p l} := by
  simp only [Near, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

theorem FarH.near (h : FarH Z m Y c C) {L : ℝ} (hL : 0 < L) {t : Fin n → Σ i, Fin (κ i)} {p : (Σ i, Fin (κ i)) → ℤ × ℤ} {l : Fin n → Pt} (hl : Adm m Y l) (h0 : Z.sv L t p l ≠ 0) : Near c C L t p l := by
  have h1 : ∀ i, Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1) ≠ 0 := fun i =>
    right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) i (Finset.mem_univ i))
  have h2 := fun f => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) f (Finset.mem_univ f)
  have h3 : ∀ i j (e : (t i).1 = (t j).1), (t i = t j → ‖(l i).2.2 - (l j).2.2‖ ≤ C * L) ∧ (t i ≠ t j → c * L ≤ ‖(l i).2.2 - (l j).2.2‖) := fun i j e => by
    have ha := hl.comp h.m_pos (ρ := (Subtype.val : {c // (t c).1 = (t j).1} → Fin n)) Subtype.val_injective
    have h4 := h.far _ L _ _ hL (fun c => (ha.1 c).1.le) ha.2.le (wt_ne_zero_of_amp (h1 (t j).1)) ⟨i, e⟩ ⟨j, rfl⟩
    rw [Graf.same_kerPart] at h4
    exact h4
  refine ⟨fun i j e => (h3 i j (congrArg Sigma.fst e)).1 e, fun i j e hne => (h3 i j e).2 hne, fun i => ?_⟩
  have h5 : ‖L⁻¹ • centre (fun c : {c // t c = t i} => l c.1) - ptZ (p (t i))‖ < 2 := not_le.1 fun hle => h2 (t i) (Z.support _ hle)
  have h6 : ‖(l i).2.2 - centre (fun c : {c // t c = t i} => l c.1)‖ ≤ C * L :=
    norm_sub_centre_le (l := fun c : {c // t c = t i} => l c.1) (fun c => hl.pos h.m_pos c.1) ⟨i, rfl⟩ fun c => (h3 i c.1 (congrArg Sigma.fst c.2).symm).1 c.2.symm
  have h7 : L⁻¹ • (l i).2.2 - ptZ (p (t i)) = L⁻¹ • ((l i).2.2 - centre (fun c : {c // t c = t i} => l c.1)) + (L⁻¹ • centre (fun c : {c // t c = t i} => l c.1) - ptZ (p (t i))) := by module
  rw [h7]
  refine (norm_add_le _ _).trans (add_le_add ?_ h5.le)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_le_iff₀ hL, mul_comm]
  exact h6

/-- The geometry holds in the closure too. -/
theorem FarH.near_closure (h : FarH Z m Y c C) {L : ℝ} (hL : 0 < L) {t : Fin n → Σ i, Fin (κ i)} {p : (Σ i, Fin (κ i)) → ℤ × ℤ} {l : Fin n → Pt} (hl : Adm m Y l)
    (h0 : ∃ᶠ l' in nhds l, Z.sv L t p l' ≠ 0) : Near c C L t p l :=
  (isClosed_near c C L t p).mem_of_frequently_of_tendsto ((h0.and_eventually (isOpen_adm.mem_nhds hl)).mono fun _ hl' => h.near hL hl'.2 hl'.1) tendsto_id

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem continuous_movePts (L : ℝ) (l : Fin n → Pt) : Continuous (movePts L l) := by unfold movePts; fun_prop

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem movePts_zero (L : ℝ) (l : Fin n → Pt) : movePts L l 0 = l := by funext c; simp [movePts]

/-- **The values have uniform bounds.** -/
theorem exists_sv_DB (h : FarH Z m Y c C) : ∃ M : ℕ → ℝ, ∀ (ι₀ : Type) [Fintype ι₀] [DecidableEq ι₀] (κ : ι₀ → ℕ) (n : ℕ) (t : Fin n → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) (L₁ L : ℝ) (l : Fin n → Pt),
    Function.Surjective t → (Function.Surjective fun c => (t c).1) → 0 < L₁ → L₁ ≤ L → Adm m Y l → DB M (fun u => Z.sv L t p (movePts L₁ l u)) 0 := by
  obtain ⟨A, hA⟩ := exists_amp_DB Z h.m_pos h.Y_ge
  obtain ⟨V, hV⟩ := exists_centre_DB Z h.m_pos h.Y_ge C
  let one : ℕ → ℝ := fun N => if N = 0 then 1 else 0
  let n₀ := ⌊4 * Y / m⌋₊
  let M₁ : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (n₀ + 1), |powB (mulB one A) j N|
  let M₂ : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (n₀ + 1), |powB V j N|
  refine ⟨fun N => |mulB M₁ M₂ N|, fun ι₀ _ _ κ n t p L₁ L l ht ht' hL₁ hL hl => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  by_cases h0 : ∀ᶠ l' in nhds l, Z.sv L t p l' = 0
  · have h1 : ∀ᶠ u in nhds (0 : Fin n → Pt), Z.sv L t p (movePts L₁ l u) = 0 := (continuous_movePts L₁ l).continuousAt.eventually (by rw [movePts_zero]; exact h0)
    exact ((DB.const (0 : ℝ) (0 : Fin n → Pt)).mono (M' := fun N => |mulB M₁ M₂ N|) fun N => by simp).congr h1
  · have hN := h.near_closure hL0 hl (Filter.not_eventually.1 h0)
    have hn : n ≤ n₀ := adm_n_le hl h.m_pos
    have hc1 : (Finset.univ : Finset ι₀).card ≤ n₀ := by simpa using (Fintype.card_le_of_surjective _ ht').trans (by simpa using hn)
    have hc2 : (Finset.univ : Finset (Σ i, Fin (κ i))).card ≤ n₀ := by simpa using (Fintype.card_le_of_surjective _ ht).trans (by simpa using hn)
    refine ((DB.prod_le Finset.univ (fun i _ => ?_) hc1).mul (DB.prod_le Finset.univ (fun f _ => ?_) hc2)).abs
    · refine DB.mul (M := one) ((DB.const _ _).mono fun N => ?_) (hA _ n Subtype.val Subtype.val_injective _ L₁ L l hL₁ hL hl)
      simp only [one]
      split_ifs
      · rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      · exact le_rfl
    · obtain ⟨c, hc⟩ := ht f
      exact hV _ n Subtype.val Subtype.val_injective ⟨⟨c, hc⟩⟩ _ L₁ L l hL₁ hL hl fun i j => hN.1 i.1 j.1 (i.2.trans j.2.symm)

/-- Smoothness at zero in the shifted variables is smoothness at the configuration. -/
theorem contDiffAt_of_movePts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : ℝ} (hL : L ≠ 0) {l : Fin n → Pt} {F : (Fin n → Pt) → X} (h : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => F (movePts L l u)) 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) F l := by
  let g : (Fin n → Pt) → Fin n → Pt := fun l' c => ((l' c).1 - (l c).1, (l' c).2.1 - (l c).2.1, L⁻¹ • ((l' c).2.2 - (l c).2.2))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    simp only [g]
    fun_prop
  have g0 : g l = 0 := by funext c; simp [g]
  have hF : F = fun l' => (fun u => F (movePts L l u)) (g l') := by
    funext l'
    congr 1
    funext c
    simp [movePts, g, smul_smul, mul_inv_cancel₀ hL]
  rw [hF]
  exact ContDiffAt.comp (g := fun u => F (movePts L l u)) l (by rw [g0]; exact h) hg.contDiffAt

/-- The squares of the values add up to one. -/
theorem hasSum_window (Z : Cut) (y : Graf.V2) : HasSum (fun z => Z.ϖ (y - ptZ z) ^ 2) 1 := by
  have h1 : ∑' z, Z.ϖ (y - ptZ z) ^ 2 = 1 := Z.sum_sq y
  rw [← h1]
  exact Summable.hasSum (by_contra fun h => zero_ne_one ((tsum_eq_zero_of_not_summable h).symm.trans h1))

theorem window_eq_zero (Z : Cut) (y : Graf.V2) (z : ℤ × ℤ) (hz : z ∉ nearZ2 2 y) : Z.ϖ (y - ptZ z) ^ 2 = 0 := by
  rw [Z.support, sq, zero_mul]
  by_contra h
  exact hz (mem_nearZ2 (by push_cast; exact (not_le.1 h).le))

theorem sv_sq (Z : Cut) (L : ℝ) (t : Fin n → Σ i, Fin (κ i)) (p : (Σ i, Fin (κ i)) → ℤ × ℤ) (l : Fin n → Pt) : Z.sv L t p l ^ 2 =
    (∏ i, (((κ i).factorial : ℝ))⁻¹ * Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1) ^ 2) *
      ∏ f, Z.ϖ (L⁻¹ • centre (fun c : {c // t c = f} => l c.1) - ptZ (p f)) ^ 2 := by
  unfold Cut.sv
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The sum over the positions. -/
theorem hasSum_sv_pos (Z : Cut) (L : ℝ) (t : Fin n → Σ i, Fin (κ i)) (l : Fin n → Pt) : HasSum (fun p : (Σ i, Fin (κ i)) → ℤ × ℤ => Z.sv L t p l ^ 2)
    (∏ i, (((κ i).factorial : ℝ))⁻¹ * Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1) ^ 2) := by
  simp only [sv_sq]
  have h2 := (hasSum_prod_fin (fun f z => Z.ϖ (L⁻¹ • centre (fun c : {c // t c = f} => l c.1) - ptZ z) ^ 2) (fun _ => 1) (fun f => nearZ2 2 _) (fun f z hz => window_eq_zero Z _ z hz)
    fun f => hasSum_window Z _).mul_left (∏ i, (((κ i).factorial : ℝ))⁻¹ * Z.amp L (fun c : {c // (t c).1 = i} => l c.1) (kerPart fun c : {c // (t c).1 = i} => t c.1) ^ 2)
  rw [Finset.prod_const_one, mul_one] at h2
  exact h2

end

end IsingCompleteness
