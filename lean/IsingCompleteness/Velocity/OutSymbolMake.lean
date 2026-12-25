-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutSymbol
public import IsingCompleteness.Velocity.OutGeo

/-!
# The symbol of the outgoing states belongs to the class `𝒮`
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section symbol
variable {n : ℕ}

/-- The factors are not empty, and the points of the factor `i` lie in `D i`. -/
def InD (D : Fin n → Set (ℝ × ℝ)) {k : ℕ} (o : Fin k → Fin n) (l : Fin k → Pt) : Prop := Function.Surjective o ∧ ∀ c, toPlane (l c).2.2 ∈ D (o c)

/-- The symbol of the outgoing states. -/
noncomputable def outF (Z : Cut) (ε : ℝ) (φ : Fin n → Graf.V2 → ℝ) (D : Fin n → Set (ℝ × ℝ)) : Sym (Idx.single (Fin n)) Idx.one := by
  classical exact fun _ _ k (o : Fin k → Fin n) _ l => if InD D o l then (outR Z ε φ o l : ℂ) else 0

variable {Z : Cut} {ε : ℝ} {φ : Fin n → Graf.V2 → ℝ} {D : Fin n → Set (ℝ × ℝ)} {m Y c C : ℝ}

lemma outF_in {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (h : InD D o l) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (t : Fin k → Idx.one.ι z) :
    outF Z ε φ D w z k o t l = (outR Z ε φ o l : ℂ) := ite_eq_left h

lemma outF_not_in {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (h : ¬ InD D o l) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (t : Fin k → Idx.one.ι z) :
    outF Z ε φ D w z k o t l = 0 := ite_eq_right h

lemma outF_ne {k : ℕ} {o : Fin k → Fin n} {w : (Idx.single (Fin n)).W} {z : Idx.one.W} {t : Fin k → Idx.one.ι z} {l : Fin k → Pt} (h : outF Z ε φ D w z k o t l ≠ 0) :
    InD D o l ∧ outR Z ε φ o l ≠ 0 := by
  by_cases ho : InD D o l
  · rw [outF_in ho] at h
    exact ⟨ho, fun h0 => h (by rw [h0, Complex.ofReal_zero])⟩
  · exact absurd (outF_not_in ho w z t) h

/-- The cutoffs fit to the regions: points closer than `C ε` to the support of the cutoff `i` are in `D i`. -/
def CutIn (φ : Fin n → Graf.V2 → ℝ) (D : Fin n → Set (ℝ × ℝ)) (s : ℝ) : Prop := ∀ i x y, φ i x ≠ 0 → ‖y - x‖ ≤ s → toPlane y ∈ D i

/-- On the admissible configurations the regions need not be mentioned. -/
lemma outF_adm (hF : FarH Z m Y c C) (hε : 0 < ε) (hD : CutIn φ D (C * ε)) {k : ℕ} {o : Fin k → Fin n} (ho : Function.Surjective o) {l : Fin k → Pt} (hl : Adm m Y l) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (t : Fin k → Idx.one.ι z) :
    outF Z ε φ D w z k o t l = (outR Z ε φ o l : ℂ) := by
  by_cases h : InD D o l
  · exact outF_in h w z t
  · rw [outF_not_in h]
    by_contra h0
    refine h ⟨ho, fun j => ?_⟩
    obtain ⟨h1, h2⟩ := outR_near hF hε hl (fun h3 => h0 (by rw [h3, Complex.ofReal_zero])) j
    exact hD _ _ _ h2 h1

lemma outF_not_surj {k : ℕ} {o : Fin k → Fin n} (h : ¬ Function.Surjective o) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (t : Fin k → Idx.one.ι z) (l : Fin k → Pt) :
    outF Z ε φ D w z k o t l = 0 := outF_not_in (fun h1 => h h1.1) w z t

lemma outF_perm (hε : 0 < ε) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (k : ℕ) (π : Equiv.Perm (Fin k)) (o : Fin k → Fin n) (t : Fin k → Idx.one.ι z) (l : Fin k → Pt) :
    outF Z ε φ D w z k (o ∘ π) (t ∘ π) (l ∘ π) = outF Z ε φ D w z k o t l := by
  have h1 : InD D (o ∘ π) (l ∘ π) ↔ InD D o l := by
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨Function.Surjective.of_comp h2, fun c => by simpa using h3 (π.symm c)⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h2.comp π.surjective, fun c => h3 (π c)⟩
  by_cases h : InD D o l
  · have h2 : outR Z ε φ (o ∘ π) (l ∘ π) = outR Z ε φ o l := outR_merge hε π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _) o
    exact (outF_in (h1.2 h) w z (t ∘ π)).trans ((congrArg (fun r : ℝ => (r : ℂ)) h2).trans (outF_in h w z t).symm)
  · exact (outF_not_in (fun h2 => h (h1.1 h2)) w z (t ∘ π)).trans (outF_not_in h w z t).symm

/-- **Uniform bounds of the derivatives**, for the symbol. -/
lemma outF_DB (hF : FarH Z m Y c C) (hε : 0 < ε) (hD : CutIn φ D (C * ε)) {M : ℕ → ℝ} (hM : ∀ (k : ℕ) (o : Fin k → Fin n) (l : Fin k → Pt), Function.Surjective o → Adm m Y l → DB M (fun u => outR Z ε φ o (movePts 1 l u)) 0)
    {k : ℕ} (o : Fin k → Fin n) {l : Fin k → Pt} (hl : Adm m Y l) (w : (Idx.single (Fin n)).W) (z : Idx.one.W) (t : Fin k → Idx.one.ι z) :
    DB (fun N => |M N|) (fun u => outF Z ε φ D w z k o t (movePts 1 l u)) 0 := by
  by_cases ho : Function.Surjective o
  · refine ((hM k o l ho hl).abs.ofReal).congr ?_
    have hc : Continuous (movePts 1 l) := by unfold movePts; fun_prop
    have h1 : movePts 1 l 0 = l := by funext c; simp [movePts]
    have h2 : ∀ᶠ u in nhds 0, Adm m Y (movePts 1 l u) := hc.continuousAt.eventually (by rw [h1]; exact isOpen_adm.mem_nhds hl)
    exact h2.mono fun u hu => outF_adm hF hε hD ho hu w z t
  · refine ((DB.const (0 : ℂ) (0 : Fin k → Pt)).mono fun N => ?_).congr (Eventually.of_forall fun u => outF_not_surj ho w z t _)
    simp

/-- **The symbol belongs to the class `𝒮`.** -/
theorem outF_InS (hn : 0 < n) {P : CalcParam} (hF : FarH Z P.m P.Y c C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε) {R : ℝ} (hφ : CutOK φ R) (hD : CutIn φ D (C * ε)) {R₁ : ℝ} (hR₁ : ∀ i, ∀ x ∈ D i, ‖x‖ ≤ R₁) :
    ∃ K : ℕ → ℝ, InS Z P {ε} K (outF Z ε φ D) := by
  classical
  have hm := P.m_pos
  have hY := P.Y_large
  obtain ⟨M, hM⟩ := exists_outR_DB hF hε hε1 hφ
  obtain ⟨Kd, hKd⟩ := exists_outR_dir hF hε hφ
  set n₀ := ⌊4 * P.Y / P.m⌋₊ with hn₀
  let B : ℝ := (n + 1 : ℝ) ^ n₀
  have hB1 : 1 ≤ B := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  let K : ℕ → ℝ := fun N => B * |M N| + |Kd N| + |3 / 2 * R₁|
  have hK1 : ∀ N, |M N| ≤ K N := fun N => by
    have h1 : |M N| ≤ B * |M N| := le_mul_of_one_le_left (abs_nonneg _) hB1
    have := abs_nonneg (Kd N)
    have := abs_nonneg (3 / 2 * R₁)
    simp only [K]; linarith
  have hK2 : ∀ N, B * |M N| ≤ K N := fun N => by
    have := abs_nonneg (Kd N)
    have := abs_nonneg (3 / 2 * R₁)
    simp only [K]; linarith
  have hK0 : ∀ N, 0 ≤ K N := fun N => (abs_nonneg _).trans (hK1 N)
  -- one derivative at the scale `t`
  have hone : ∀ t ≥ (1 : ℝ), ∀ N w z k (o : Fin k → Fin n) (u : Fin k → Idx.one.ι z) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l ≤ |M N| := by
    intro t ht N w z k o u l hl
    exact (le_of_eq (symDeriv_scaled (outF Z ε φ D) (zero_lt_one.trans_le ht).ne' N w z k o u l)).trans ((outF_DB hF hε hD hM o ((room_scl t hl).adm hm hY) w z u).2 N)
  have hrow : ∀ t ≥ (1 : ℝ), ∀ N w k (o : Fin k → Fin n) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → ∀ s : Finset Idx.one.W, ∑ z ∈ s, ∑ u, symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l ≤ K N := by
    intro t ht N w k o l hl s
    have h1 : ∀ z : Idx.one.W, ∑ u, symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l ≤ |M N| := fun z => by
      have hs : Subsingleton (Fin k → Idx.one.ι z) := inferInstanceAs (Subsingleton (Fin k → Unit))
      let u₀ : Fin k → Idx.one.ι z := fun _ => (() : Unit)
      exact (le_of_eq (Fintype.sum_subsingleton (fun u : Fin k → Idx.one.ι z => symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l) u₀)).trans (hone t ht N w z k o u₀ l hl)
    have hs : Subsingleton Idx.one.W := inferInstanceAs (Subsingleton Unit)
    have h2 : (s.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one_of_subsingleton s
    refine (Finset.sum_le_card_nsmul s _ _ fun z _ => h1 z).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (hK1 N)
  have hcol : ∀ t ≥ (1 : ℝ), ∀ N z k (u : Fin k → Idx.one.ι z) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → ∀ s : Finset (Idx.single (Fin n)).W,
      ∑ w ∈ s, ∑ o, symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l ≤ K N := by
    intro t ht N z k u l hl s
    have hk : k ≤ n₀ := adm_n_le (hl.adm hm hY) hm
    have h1 : ∀ w : (Idx.single (Fin n)).W, ∑ o, symDeriv t N ((outF Z ε φ D).scaled t w z k o u) l ≤ B * |M N| := fun w => by
      refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun o _ => hone t ht N w z k o u l hl).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h3 : (Finset.univ : Finset (Fin k → (Idx.single (Fin n)).ι w)).card = n ^ k := by
        change Fintype.card (Fin k → (Idx.single (Fin n)).ι w) = n ^ k
        have h4 : Fintype.card (Fin k → (Idx.single (Fin n)).ι w) = Fintype.card (Fin k → Fin n) := Fintype.card_congr (Equiv.refl _)
        rw [h4, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      refine (le_of_eq (congrArg (fun j : ℕ => (j : ℝ)) h3)).trans ?_
      push_cast
      calc (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
        _ ≤ B := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hk
    have hs : Subsingleton (Idx.single (Fin n)).W := inferInstanceAs (Subsingleton Unit)
    have h2 : (s.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one_of_subsingleton s
    refine (Finset.sum_le_card_nsmul s _ _ fun w _ => h1 w).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_of_le_one_left (mul_nonneg hB0 (abs_nonneg _)) h2).trans (hK2 N)
  refine ⟨K, fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩
  · have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hg : ∀ N : ℕ, 1 ≤ t ^ (P.δ * N) := fun N => Real.one_le_rpow ht (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
    refine ⟨ht0, zero_le_one, fun w z k π o u l => ?_, fun w z k o u l hl => ?_, fun N w k o l hl s => ?_, fun N z k u l hl s => ?_, fun w z k k' π o u l l' hπ hMp hl hd => ?_, fun w z k o u l h0 => ?_, fun w z k o u l hl h0 i j hij => ?_⟩
    · exact outF_perm hε w z k π o u (sclPts t l)
    · have h1 := outF_DB hF hε hD hM o ((room_scl t hl).adm hm hY) w z u
      refine (contDiffAt_of_movePts ht0.ne' (l := l) ?_).contDiffWithinAt
      simp only [out_scaled_apply, scl_movePts ht0.ne']
      exact h1.1
    · refine (hrow t ht N w k o l hl s).trans ?_
      rw [mul_one]
      exact le_mul_of_one_le_right (hK0 N) (hg N)
    · refine (hcol t ht N z k u l hl s).trans ?_
      rw [mul_one]
      exact le_mul_of_one_le_right (hK0 N) (hg N)
    · -- merging
      have hl1 := (room_scl t hl).adm hm hY
      have hl2 := (room_scl t (room_merged hm hπ hMp hl)).adm hm hY
      have hM1 := merged_scl t hMp
      by_cases ho : Function.Surjective o
      · have ho' : Function.Surjective (o ∘ π) := ho.comp hπ
        refine (outF_adm hF hε hD ho' hl1 w z (u ∘ π)).trans (Eq.trans ?_ (outF_adm hF hε hD ho hl2 w z u).symm)
        refine congrArg _ (outR_merge hε hπ hM1 (hF.noCut hε hl1 fun x y hxy => ?_) o)
        have h1 := hd x y hxy
        change ‖t⁻¹ • (l x).2.2 - t⁻¹ • (l y).2.2‖ ≤ c * ε
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
        have h2 := P.ε₀_small
        have h3 := P.ε₀_pos
        have h4 : P.ε₀ * t ≤ c * ε * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
        linarith
      · exact (outF_not_surj (fun h => ho (Function.Surjective.of_comp h)) w z _ _).trans (outF_not_surj ho w z _ _).symm
    · obtain ⟨h1, -⟩ := outF_ne h0
      refine ⟨h1.1, fun y => ?_⟩
      obtain ⟨c, -⟩ := h1.1 ⟨0, hn⟩
      exact ⟨c, rfl⟩
    · obtain ⟨h1, h2⟩ := outF_ne h0
      have hne : o i ≠ o j := fun h3 => hij ⟨fun _ => rfl, fun _ => h3⟩
      have h3 := outR_sep hF hε ((room_scl t hl).adm hm hY) h2 hne
      have h4 : ‖t⁻¹ • (l i).2.2 - t⁻¹ • (l j).2.2‖ = t⁻¹ * ‖(l i).2.2 - (l j).2.2‖ := by rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
      change c * ε ≤ ‖t⁻¹ • (l i).2.2 - t⁻¹ • (l j).2.2‖ at h3
      rw [h4, le_inv_mul_iff₀ ht0] at h3
      have h5 : P.ε₂ * t ≤ c * ε * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht0.le
        have h6 := P.ε₀_small
        have h7 := P.ε₀_pos
        linarith
      linarith
  · exact ⟨fun N w k o l hl s => by rw [mul_one]; exact hrow t ht N w k o l hl s, fun N z k u l hl s => by rw [mul_one]; exact hcol t ht N z k u l hl s⟩
  · intro w z k o u l h0 c
    obtain ⟨h1, -⟩ := outF_ne h0
    have h2 := (norm_le_toPlane (l c).2.2).trans (mul_le_mul_of_nonneg_left (hR₁ _ _ (h1.2 c)) (by norm_num))
    have h3 : |3 / 2 * R₁| ≤ K 0 := by
      have := mul_nonneg hB0 (abs_nonneg (M 0))
      have := abs_nonneg (Kd 0)
      simp only [K]; linarith
    exact (h2.trans (le_abs_self _)).trans h3
  · intro j hj w z k o u l η hl
    rw [Finset.sum_singleton]
    have hadm := hl.adm hm hY
    set r := Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    by_cases ho : Function.Surjective o
    · have h1 : (fun s : ℝ => outF Z ε φ D w z k o u (dirPts l η s)) = fun s => ((outR Z ε φ o (dirPts l η s) : ℝ) : ℂ) := funext fun s => outF_adm hF hε hD ho (show Adm P.m P.Y (dirPts l η s) from hadm) w z u
      change ‖iteratedDeriv j (fun s : ℝ => outF Z ε φ D w z k o u (dirPts l η s)) 0‖ ≤ K j * r ^ j
      rw [h1]
      have h2 := (dir_smooth (Z := Z) hε hφ o (fun c => hadm.pos hm c) η).2
      have h3 : ‖iteratedDeriv j (fun s => ((outR Z ε φ o (dirPts l η s) : ℝ) : ℂ)) 0‖ = |iteratedDeriv j (fun s => outR Z ε φ o (dirPts l η s)) 0| := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (h2.contDiffAt (x := 0)) (by exact_mod_cast le_top)
      rw [h3]
      refine (hKd j hj k o l η ho hadm).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_nonneg hB0 (abs_nonneg (M j))
      have := abs_nonneg (3 / 2 * R₁)
      have := le_abs_self (Kd j)
      simp only [K]; linarith
    · have h1 : (fun s : ℝ => outF Z ε φ D w z k o u (dirPts l η s)) = fun _ => (0 : ℂ) := funext fun s => outF_not_surj ho w z u _
      change ‖iteratedDeriv j (fun s : ℝ => outF Z ε φ D w z k o u (dirPts l η s)) 0‖ ≤ K j * r ^ j
      rw [h1, iteratedDeriv_const]
      simp only [show j ≠ 0 by omega, if_false, norm_zero]
      exact mul_nonneg (hK0 j) (by positivity)

/-- **There is a symbol for the outgoing states.** -/
theorem exists_symbol (hn : 0 < n) {D K : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i)) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ D i)
    (hd : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) (hF : FarH Z m Y c C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ P : CalcParam, P.m = m → P.Y = Y → 8 * P.ε₂ ≤ c * ε → ∃ (M : ℕ → ℝ) (F : Sym (Idx.single (Fin n)) Idx.one) (V : Fin n → Set (ℝ × ℝ)), InS Z P {ε} M F ∧ (∀ i, IsOpen (V i) ∧ K i ⊆ V i) ∧
      (∀ (o : Equiv.Perm (Fin n)) (t : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o t l = 1) ∧
        ∀ (k : ℕ) (o : Fin k → Fin n) (t : Fin k → Unit) (l : Fin k → Pt), F () () k o t l ≠ 0 → ∀ i, toPlane (l i).2.2 ∈ D (o i) := by
  obtain ⟨d, hd0, hdist⟩ := exists_dist (fun i => (hD i).2) hd
  obtain ⟨δ, hδ, hδD⟩ := exists_radius (fun i => (hD i).1) hK
  obtain ⟨R₁, hR₁0, hR₁⟩ := exists_bound_all fun i => (hD i).2
  have hC := hF.C_ge
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hψ := fun i => Span.exists_bump ((hK i).1.cthickening (r := δ / 4)) (Metric.isOpen_thickening (δ := δ / 2) (E := K i))
    (Metric.cthickening_subset_thickening' (by linarith) (by linarith) _)
  choose ψ hψs hψc hψt hψ01 hψ1 using hψ
  set ε := min 1 (min (δ / (4 * C)) (d / (2 * C))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : C * ε ≤ δ / 4 := by
    have h1 : ε ≤ δ / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
    calc C * ε ≤ C * (δ / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = δ / 4 := by field_simp
  have hεd : C * ε ≤ d / 2 := by
    have h1 : ε ≤ d / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    calc C * ε ≤ C * (d / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = d / 2 := by field_simp
  let φ : Fin n → Graf.V2 → ℝ := fun i x => ψ i (toPlane x)
  have hsub : ∀ i, Metric.thickening (δ / 2) (K i) ⊆ D i := fun i => (Metric.thickening_subset_cthickening_of_le (by linarith) _).trans (hδD i)
  have hφ : CutOK φ (3 / 2 * R₁ + 1) := ⟨fun i => (hψs i).comp contDiff_toPlane, fun i x hx => by
    by_contra h0
    have h1 : toPlane x ∈ D i := hsub i (hψt i (subset_tsupport _ h0))
    have h2 := (norm_le_toPlane x).trans (mul_le_mul_of_nonneg_left (hR₁ i _ h1) (by norm_num))
    linarith⟩
  have hcut : CutIn φ D (C * ε) := fun i x y h0 hxy => by
    have h1 : toPlane x ∈ Metric.thickening (δ / 2) (K i) := hψt i (subset_tsupport _ h0)
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 h1
    refine hδD i (Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_)
    have h2 := dist_toPlane_le y x
    exact (dist_triangle _ (toPlane x) _).trans (by linarith)
  refine ⟨ε, hε0, hε1, fun P hPm hPY hε₂ => ?_⟩
  subst hPm
  subst hPY
  obtain ⟨M, hM⟩ := outF_InS hn hF hε0 hε1 hε₂ hφ hcut hR₁
  refine ⟨M, outF Z ε φ D, fun i => Metric.thickening (δ / 4) (K i), hM, fun i => ⟨Metric.isOpen_thickening, Metric.self_subset_thickening (by linarith) _⟩, fun o t l hl hV => ?_, fun k o t l h0 => (outF_ne h0).1.2⟩
  have hadm := hl.adm P.m_pos P.Y_large
  have hVD : ∀ i, toPlane (l i).2.2 ∈ D (o i) := fun i => hsub _ (Metric.thickening_mono (by linarith) _ (hV i))
  refine (outF_in (show InD D (⇑o) l from ⟨o.surjective, hVD⟩) () () t).trans ?_
  rw [outR, wt_single hF hε0 o.injective hadm fun i j hij => ?_, one_mul, Finset.prod_eq_one fun i _ => ?_, Complex.ofReal_one]
  · obtain ⟨j, rfl⟩ := o.surjective i
    rw [cenL_single o.injective j (hadm.pos P.m_pos j)]
    exact hψ1 _ _ (Metric.thickening_subset_cthickening _ _ (hV j))
  · have h1 := hdist (o i) (o j) (fun h => hij (o.injective h)) _ (hVD i) _ (hVD j)
    have h2 := dist_toPlane_le (l i).2.2 (l j).2.2
    linarith

end symbol

end IsingCompleteness.VelMain
