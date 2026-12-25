-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutSymbolMake

/-!
# The symbol of the outgoing states and a symbol that sees its gradient

`F` is the symbol of `OutSymbolMake.lean` at the resolution `ε`. The function `ξ = 1 - outR` is formed in the same way at a much finer resolution and for smaller sets. So `ξ` is one near every configuration at which `F` is not locally
constant, and it vanishes if there is one point in every factor, near the velocities that occur.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section diag
variable {n : ℕ}

/-- The diagonal symbol of a function of the configuration and of the factors. -/
noncomputable abbrev dgS (f : ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ) : Sym (Idx.single (Fin n)) (Idx.single (Fin n)) := Sym.diag (I := Idx.single (Fin n)) fun _ => f

variable {f : ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ}

lemma dgS_self (w z : (Idx.single (Fin n)).W) {k : ℕ} {o : Fin k → Fin n} (ho : Function.Surjective o) : dgS f w z k o o = f k o := by
  funext l
  obtain rfl : w = z := Subsingleton.elim (α := Unit) w z
  exact diag_self (I := Idx.single (Fin n)) (fun _ => f) w o ho l

lemma dgS_ne (w z : (Idx.single (Fin n)).W) {k : ℕ} {o u : Fin k → Fin n} (h : ¬(o = u ∧ Function.Surjective o)) : dgS f w z k o u = fun _ => 0 := by
  funext l
  by_contra h0
  obtain ⟨h1, h2⟩ := diag_ne (I := Idx.single (Fin n)) h0
  exact h ⟨eq_of_heq (Sigma.mk.inj h1).2, h2⟩

/-- **Functions of the factors and of the configuration are diagonal symbols**, if they do not see the merging of close points and have uniform bounds. -/
theorem dgS_symbol {P : CalcParam} {K : ℕ → ℝ} (hK : ∀ N, 0 ≤ K N) {L : ℝ} (hL : 1 ≤ L) (hperm : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (o : Fin k → Fin n) (l : Fin k → Pt), f k (o ∘ π) (l ∘ π) = f k o l)
    (hDB : ∀ (k : ℕ) (o : Fin k → Fin n) (l : Fin k → Pt), Function.Surjective o → Room P.m P.Y (1 / 6) l → DB K (fun u => f k o (movePts L l u)) 0)
    (hmerge : ∀ (k k' : ℕ) (π : Fin k → Fin k') (o : Fin k' → Fin n) (l : Fin k → Pt) (l' : Fin k' → Pt), Function.Surjective π → Function.Surjective o → MergedPts π l l' → Room P.m P.Y (1 / 6) l →
      (∀ x y, π x = π y → ‖(l x).2.2 - (l y).2.2‖ ≤ P.ε₀ * L) → f k (o ∘ π) l = f k' o l') : IsSym P K L 1 (dgS f) ∧ Flat P K L 1 (dgS f) := by
  classical
  have hL0 : 0 < L := one_pos.trans_le hL
  have hsub : Subsingleton (Idx.single (Fin n)).W := inferInstanceAs (Subsingleton Unit)
  have hzero : ∀ N (k : ℕ) (l : Fin k → Pt), symDeriv L N (fun _ : Fin k → Pt => (0 : ℂ)) l = 0 := fun N k l => symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)
  have hone : ∀ N (w z : (Idx.single (Fin n)).W) (k : ℕ) (o : Fin k → Fin n) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → symDeriv L N (dgS f w z k o o) l ≤ K N := fun N w z k o l hl => by
    by_cases ho : Function.Surjective o
    · rw [dgS_self w z ho]; exact (hDB k o l ho hl).2 N
    · rw [dgS_ne w z fun h => ho h.2, hzero]; exact hK N
  have hrow : ∀ N (w : (Idx.single (Fin n)).W) (k : ℕ) (o : Fin k → (Idx.single (Fin n)).ι w) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → ∀ s : Finset (Idx.single (Fin n)).W,
      ∑ z ∈ s, ∑ u, symDeriv L N (dgS f w z k o u) l ≤ K N := fun N w k o l hl s => by
    have h1 : ∀ z ∈ s, ∑ u, symDeriv L N (dgS f w z k o u) l ≤ K N := fun z _ => by
      refine (Finset.sum_eq_single (M := ℝ) (o : Fin k → Fin n) (fun u _ hu => ?_) fun h0 => absurd (Finset.mem_univ _) h0).le.trans (hone N w z k o l hl)
      exact (congrArg (fun g => symDeriv L N g l) (dgS_ne w z fun h => hu h.1.symm)).trans (hzero N k l)
    refine (Finset.sum_le_card_nsmul s _ (K N) h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (hK N) (by exact_mod_cast Finset.card_le_one_of_subsingleton s)
  have hcol : ∀ N (z : (Idx.single (Fin n)).W) (k : ℕ) (u : Fin k → (Idx.single (Fin n)).ι z) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l → ∀ s : Finset (Idx.single (Fin n)).W,
      ∑ w ∈ s, ∑ o, symDeriv L N (dgS f w z k o u) l ≤ K N := fun N z k u l hl s => by
    have h1 : ∀ w ∈ s, ∑ o, symDeriv L N (dgS f w z k o u) l ≤ K N := fun w _ => by
      refine (Finset.sum_eq_single (M := ℝ) (u : Fin k → Fin n) (fun o _ ho => ?_) fun h0 => absurd (Finset.mem_univ _) h0).le.trans (hone N w z k u l hl)
      exact (congrArg (fun g => symDeriv L N g l) (dgS_ne w z fun h => ho h.1)).trans (hzero N k l)
    refine (Finset.sum_le_card_nsmul s _ (K N) h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (hK N) (by exact_mod_cast Finset.card_le_one_of_subsingleton s)
  have hg : ∀ N : ℕ, 1 ≤ L ^ (P.δ * N) := fun N => Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
  refine ⟨⟨hL0, zero_le_one, fun w z k π o u l => ?_, fun w z k o u l hl => ?_, fun N w k o l hl s => ?_, fun N z k u l hl s => ?_, fun w z k k' π o u l l' hπ hM hl hd => ?_, fun w z k o u l h0 => ?_, fun w z k o u l hl h0 x y hxy => ?_⟩,
    fun N w k o l hl s => by rw [mul_one]; exact hrow N w k o l hl s, fun N z k u l hl s => by rw [mul_one]; exact hcol N z k u l hl s⟩
  · by_cases h : (o : Fin k → Fin n) = u ∧ Function.Surjective o
    · obtain ⟨rfl, ho⟩ := h
      have e1 := congrFun (dgS_self (f := f) w z (o := (o : Fin k → Fin n) ∘ π) (ho.comp π.surjective)) (l ∘ π)
      have e2 := congrFun (dgS_self (f := f) w z (o := (o : Fin k → Fin n)) ho) l
      exact e1.trans ((hperm k π o l).trans e2.symm)
    · have h' : ¬((o : Fin k → Fin n) ∘ π = (u : Fin k → Fin n) ∘ π ∧ Function.Surjective ((o : Fin k → Fin n) ∘ π)) := fun h1 => h ⟨by
        funext x
        have := congrFun h1.1 (π.symm x)
        simpa using this, Function.Surjective.of_comp h1.2⟩
      exact (congrFun (dgS_ne (f := f) w z h') _).trans (congrFun (dgS_ne (f := f) w z h) _).symm
  · by_cases h : (o : Fin k → Fin n) = u ∧ Function.Surjective o
    · obtain ⟨rfl, ho⟩ := h
      have e1 : ContDiffAt ℝ (⊤ : ℕ∞) (f k o) l := contDiffAt_of_movePts hL0.ne' (hDB k o l ho hl).1
      have e2 : dgS f w z k o o = f k o := dgS_self w z ho
      change ContDiffWithinAt ℝ _ (dgS f w z k o o) _ _
      rw [e2]
      exact e1.contDiffWithinAt
    · change ContDiffWithinAt ℝ _ (dgS f w z k o u) _ _
      rw [dgS_ne w z h]
      exact contDiffWithinAt_const
  · rw [mul_one]
    exact (hrow N w k o l hl s).trans (le_mul_of_one_le_right (hK N) (hg N))
  · rw [mul_one]
    exact (hcol N z k u l hl s).trans (le_mul_of_one_le_right (hK N) (hg N))
  · by_cases h : (o : Fin k' → Fin n) = u ∧ Function.Surjective o
    · obtain ⟨rfl, ho⟩ := h
      have e1 := congrFun (dgS_self (f := f) w z (o := (o : Fin k' → Fin n) ∘ π) (ho.comp hπ)) l
      have e2 := congrFun (dgS_self (f := f) w z (o := (o : Fin k' → Fin n)) ho) l'
      exact e1.trans ((hmerge k k' π o l l' hπ ho hM hl hd).trans e2.symm)
    · have h' : ¬((o : Fin k' → Fin n) ∘ π = (u : Fin k' → Fin n) ∘ π ∧ Function.Surjective ((o : Fin k' → Fin n) ∘ π)) := fun h1 => h ⟨by
        funext x
        obtain ⟨y, rfl⟩ := hπ x
        exact congrFun h1.1 y, Function.Surjective.of_comp h1.2⟩
      exact (congrFun (dgS_ne (f := f) w z h') _).trans (congrFun (dgS_ne (f := f) w z h) _).symm
  · have h : (o : Fin k → Fin n) = u ∧ Function.Surjective o := by
      by_contra h
      exact h0 (congrFun (dgS_ne (f := f) w z h) l)
    obtain ⟨rfl, ho⟩ := h
    exact ⟨ho, ho⟩
  · have h : (o : Fin k → Fin n) = u ∧ Function.Surjective o := by
      by_contra h
      exact h0 (congrFun (dgS_ne (f := f) w z h) l)
    obtain ⟨rfl, -⟩ := h
    exact absurd Iff.rfl hxy

end diag

section pair
variable {n : ℕ} {Z : Cut} {ε : ℝ} {φ : Fin n → Graf.V2 → ℝ} {D : Fin n → Set (ℝ × ℝ)} {m Y c C : ℝ}

/-- `1 - outR`, at the positions in units of `t`. -/
noncomputable def xiT (Z : Cut) (ε : ℝ) (φ : Fin n → Graf.V2 → ℝ) (t : ℝ) : ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ := fun _ o l => ((1 - outR Z ε φ o (sclPts t l) : ℝ) : ℂ)

/-- This function is a symbol at every time, without growth. -/
theorem xiT_symbol {P : CalcParam} (hF : FarH Z P.m P.Y c C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₀ : P.ε₀ ≤ c * ε) {R : ℝ} (hφ : CutOK φ R) :
    ∃ K : ℕ → ℝ, (∀ N, 0 ≤ K N) ∧ ∀ t ≥ 1, IsSym P K t 1 (dgS (xiT Z ε φ t)) ∧ Flat P K t 1 (dgS (xiT Z ε φ t)) := by
  obtain ⟨M, hM⟩ := exists_outR_DB hF hε hε1 hφ
  let one : ℕ → ℝ := fun N => if N = 0 then 1 else 0
  refine ⟨fun N => |one N| + |mulB one M N|, fun N => by positivity, fun t ht => dgS_symbol (fun N => by positivity) ht (fun k π o l => ?_) (fun k o l ho hl => ?_) fun k k' π o l l' hπ ho hMp hl hd => ?_⟩
  · have h1 : outR Z ε φ (o ∘ π) (sclPts t l ∘ π) = outR Z ε φ o (sclPts t l) := outR_merge hε π.surjective (mergedL_perm π _) (noCut_of_injective π.injective _) o
    exact congrArg (fun r : ℝ => ((1 - r : ℝ) : ℂ)) h1
  · have hadm := (room_scl t hl).adm P.m_pos P.Y_large
    have h1 := ((DB.const (1 : ℝ) (0 : Fin k → Pt)).mono (M' := one) fun N => by simp [one]).abs.add
      (((DB.const (-1 : ℝ) (0 : Fin k → Pt)).mono (M' := one) fun N => by simp [one]).mul (hM k o (sclPts t l) ho hadm)).abs
    refine h1.ofReal.congr (Eventually.of_forall fun u => ?_)
    simp only [xiT, scl_movePts (one_pos.trans_le ht).ne']
    congr 1
    ring
  · have ht0 : 0 < t := one_pos.trans_le ht
    have hl1 := (room_scl t hl).adm P.m_pos P.Y_large
    refine congrArg (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (outR_merge hε hπ (merged_scl t hMp) (hF.noCut hε hl1 fun x y hxy => ?_) o)
    change ‖t⁻¹ • (l x).2.2 - t⁻¹ • (l y).2.2‖ ≤ c * ε
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0, mul_comm]
    exact (hd x y hxy).trans (mul_le_mul_of_nonneg_right hε₀ ht0.le)

/-- If the points of every factor are close to each other and the factors are far from each other, the partition by the factors has the weight one. -/
lemma wt_labels (hF : FarH Z m Y c C) (hε : 0 < ε) {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (hl : Adm m Y l) (h1 : ∀ i j, o i = o j → ‖(l i).2.2 - (l j).2.2‖ ≤ c * ε)
    (h2 : ∀ i j, o i ≠ o j → C * ε < ‖(l i).2.2 - (l j).2.2‖) : Z.wt ε l (kerPart o) = 1 := by
  rw [← wt_sum Z hε l]
  symm
  refine Finset.sum_eq_single _ (fun a _ ha => ?_) fun h0 => absurd (Finset.mem_univ _) h0
  by_contra h3
  refine ha (Graf.part_ext fun x y => ?_)
  rw [Graf.same_kerPart]
  constructor
  · intro h4
    by_contra h5
    exact absurd ((hF.far (Fin k) ε l a hε (fun i => (hl.1 i).1.le) hl.2.le h3 x y).1 h4) (not_le.2 (h2 x y h5))
  · intro h4
    by_contra h5
    exact h3 (hF.wt_eq_zero hε hl (h1 x y h4) h5)

/-- **The symbols of the boosts.** `F` is a symbol of the outgoing states, `ξ` is one where `F` is not locally constant, and it vanishes for one point in every factor near the velocities that occur. -/
theorem exists_pair (hn : 0 < n) {D K : Fin n → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i)) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ D i)
    (hd : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) (hm : 0 < m) (hY : m ≤ Y) :
    ∃ (Z : Cut) (c C : ℝ) (P : CalcParam) (ε : ℝ) (M K' : ℕ → ℝ) (F : Sym (Idx.single (Fin n)) Idx.one) (ξ : ℝ → ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ) (V : Fin n → Set (ℝ × ℝ)),
      P.m = m ∧ P.Y = Y ∧ CutFits Z P c C ∧ (0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) ∧ InS Z P {ε} M F ∧ (∀ i, IsOpen (V i) ∧ K i ⊆ V i) ∧
      (∀ (o : Equiv.Perm (Fin n)) (t : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o t l = 1) ∧
      (∀ (k : ℕ) (o : Fin k → Fin n) (t : Fin k → Unit) (l : Fin k → Pt), F () () k o t l ≠ 0 → ∀ i, toPlane (l i).2.2 ∈ D (o i)) ∧
      (∀ N, 0 ≤ K' N) ∧ (∀ t ≥ 1, IsSym P K' t 1 (dgS (ξ t)) ∧ Flat P K' t 1 (dgS (ξ t))) ∧
      (∀ (t : ℝ) (o : Equiv.Perm (Fin n)) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (t⁻¹ • (l i).2.2) ∈ V (o i)) → ξ t n o l = 0) ∧
      ∀ (t : ℝ) (k : ℕ) (o : Fin k → Fin n) (u : Fin k → Unit) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l →
        (∀ᶠ l' in nhds l, F.scaled t () () k o u l' = F.scaled t () () k o u l) ∨ ∀ᶠ l' in nhds l, ξ t k o l' = 1 := by
  obtain ⟨Z, c, C, hF⟩ := exists_farH m Y hm hY
  obtain ⟨d, hd0, hdist⟩ := exists_dist (fun i => (hD i).2) hd
  obtain ⟨δ, hδ, hδD⟩ := exists_radius (fun i => (hD i).1) hK
  obtain ⟨R₁, hR₁0, hR₁⟩ := exists_bound_all fun i => (hD i).2
  have hc0 := hF.c_pos
  have hc1 := hF.c_le
  have hC := hF.C_ge
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  -- the cutoffs
  choose ψ hψs hψc hψt hψ01 hψ1 using fun i => Span.exists_bump ((hK i).1.cthickening (r := δ / 2)) (Metric.isOpen_thickening (δ := 3 * δ / 4) (E := K i))
    (Metric.cthickening_subset_thickening' (by linarith) (by linarith) _)
  choose ψ₂ hψ₂s hψ₂c hψ₂t hψ₂01 hψ₂1 using fun i => Span.exists_bump ((hK i).1.cthickening (r := δ / 16)) (Metric.isOpen_thickening (δ := δ / 8) (E := K i))
    (Metric.cthickening_subset_thickening' (by linarith) (by linarith) _)
  -- the resolutions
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
  have hcC : c * ε ≤ C * ε := mul_le_mul_of_nonneg_right (hc1.trans hC) hε0.le
  set ε' := c * ε / (4 * C) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hCε' : C * ε' = c * ε / 4 := by rw [hε']; field_simp
  have hε'ε : ε' ≤ ε := by
    have h1 : ε' ≤ C * ε' := le_mul_of_one_le_left hε'0.le hC
    have h2 : c * ε ≤ ε := mul_le_of_le_one_left hε0.le hc1
    have h3 : 0 < c * ε := by positivity
    linarith
  -- the functions
  let φ : Fin n → Graf.V2 → ℝ := fun i x => ψ i (toPlane x)
  let φ₂ : Fin n → Graf.V2 → ℝ := fun i x => ψ₂ i (toPlane x)
  have hthD : ∀ i (s : ℝ), s ≤ δ → Metric.thickening s (K i) ⊆ D i := fun i s hs => (Metric.thickening_subset_cthickening_of_le hs _).trans (hδD i)
  have hφ : CutOK φ (3 / 2 * R₁ + 1) := ⟨fun i => (hψs i).comp contDiff_toPlane, fun i x hx => by
    by_contra h0
    have h1 : toPlane x ∈ D i := hthD i _ (by linarith) (hψt i (subset_tsupport _ h0))
    have h2 := (norm_le_toPlane x).trans (mul_le_mul_of_nonneg_left (hR₁ i _ h1) (by norm_num))
    linarith⟩
  have hφ₂ : CutOK φ₂ (3 / 2 * R₁ + 1) := ⟨fun i => (hψ₂s i).comp contDiff_toPlane, fun i x hx => by
    by_contra h0
    have h1 : toPlane x ∈ D i := hthD i _ (by linarith) (hψ₂t i (subset_tsupport _ h0))
    have h2 := (norm_le_toPlane x).trans (mul_le_mul_of_nonneg_left (hR₁ i _ h1) (by norm_num))
    linarith⟩
  have hcut : CutIn φ D (C * ε) := fun i x y h0 hxy => by
    have h1 : toPlane x ∈ Metric.thickening (3 * δ / 4) (K i) := hψt i (subset_tsupport _ h0)
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 h1
    refine hδD i (Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_)
    have h2 := dist_toPlane_le y x
    exact (dist_triangle _ (toPlane x) _).trans (by linarith)
  -- the parameters
  have hq : 0 < 1000 * (1 + Y / m) ^ 4 := by have : 0 < Y := hm.trans_le hY; positivity
  let P : CalcParam :=
    { m := m, Y := Y, δ := 1 / (1000 * (1 + Y / m) ^ 4), ε₀ := c * ε' / 32, ε₂ := c * ε' / 8, m_pos := hm, Y_large := hY, δ_pos := by positivity
      δ_small := by rw [one_div, inv_mul_cancel₀ hq.ne'], ε₀_pos := by positivity, ε₀_small := by linarith }
  have hcε' : 0 < c * ε' := by positivity
  have hP₂ : P.ε₂ = c * ε' / 8 := rfl
  have hP₀ : P.ε₀ ≤ c * ε' := by change c * ε' / 32 ≤ c * ε'; linarith
  have hε₂ : 8 * P.ε₂ ≤ c * ε := by rw [hP₂]; have := mul_le_mul_of_nonneg_left hε'ε hc0.le; linarith
  have hfit : CutFits Z P c C := ⟨hF.c_pos, hF.c_le, hF.C_ge, hF.far, by
    rw [hP₂]
    have : c * ε' ≤ c * 1 := mul_le_mul_of_nonneg_left (hε'ε.trans hε1) hc0.le
    linarith, hF.noise⟩
  have hFP : FarH Z P.m P.Y c C := hF
  obtain ⟨M, hM⟩ := outF_InS hn hFP hε0 hε1 hε₂ hφ hcut hR₁
  obtain ⟨K', hK'0, hK'⟩ := xiT_symbol hFP hε'0 (hε'ε.trans hε1) hP₀ hφ₂
  -- near the set where the finer weight does not vanish the symbol is one
  have hvalue : ∀ (k : ℕ) (o : Fin k → Fin n) (u : Fin k → Unit) (l : Fin k → Pt), Function.Surjective o → Adm m Y l → (∀ i j, o i = o j → ‖(l i).2.2 - (l j).2.2‖ ≤ c * ε) →
      (∀ j, toPlane (l j).2.2 ∈ Metric.thickening (δ / 4) (K (o j))) → outF Z ε φ D () () k o u l = 1 := by
    intro k o u l ho hl h1 h2
    have h3 : ∀ j, toPlane (l j).2.2 ∈ D (o j) := fun j => hthD _ _ (by linarith) (h2 j)
    refine (outF_in (show InD D o l from ⟨ho, h3⟩) () () u).trans ?_
    rw [outR, wt_labels hF hε0 hl h1 fun i j hij => ?_, one_mul, Finset.prod_eq_one fun i _ => ?_, Complex.ofReal_one]
    · obtain ⟨j, rfl⟩ := ho i
      refine hψ1 _ _ ?_
      have h4 := cen_near (fun c => hl.pos hm c) j fun c hc => h1 j c hc.symm
      obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 (h2 j)
      refine Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_
      have h5 := dist_toPlane_le (cenL o l (o j)) (l j).2.2
      rw [norm_sub_rev] at h5
      exact (dist_triangle _ (toPlane (l j).2.2) _).trans (by linarith)
    · have h4 := hdist (o i) (o j) hij _ (h3 i) _ (h3 j)
      have h5 := dist_toPlane_le (l i).2.2 (l j).2.2
      linarith
  have hVK : ∀ i, Metric.thickening (δ / 16) (K i) ⊆ Metric.cthickening (δ / 16) (K i) := fun i => Metric.thickening_subset_cthickening _ _
  refine ⟨Z, c, C, P, ε, M, K', outF Z ε φ D, xiT Z ε' φ₂, fun i => Metric.thickening (δ / 16) (K i), rfl, rfl, hfit, ⟨hε0, hε1, hε₂⟩, hM, fun i => ⟨Metric.isOpen_thickening, Metric.self_subset_thickening (by linarith) _⟩,
    fun o u l hl hV => ?_, fun k o u l h0 => (outF_ne h0).1.2, hK'0, hK', fun t o l hl hV => ?_, fun t k o u l hl => ?_⟩
  · refine hvalue n o u l o.surjective (hl.adm hm hY) (fun i j hij => ?_) fun j => Metric.thickening_mono (by linarith) _ (hV j)
    rw [o.injective hij, sub_self, norm_zero]; positivity
  · -- one point in every factor
    have hadm : Adm m Y (sclPts t l) := (room_scl t hl).adm hm hY
    have hVD : ∀ i, toPlane (sclPts t l i).2.2 ∈ D (o i) := fun i => hthD _ _ (by linarith) (hV i)
    have h1 : outR Z ε' φ₂ o (sclPts t l) = 1 := by
      rw [outR, wt_single hF hε'0 o.injective hadm fun i j hij => ?_, one_mul, Finset.prod_eq_one fun i _ => ?_]
      · obtain ⟨j, rfl⟩ := o.surjective i
        rw [cenL_single o.injective j (hadm.pos hm j)]
        exact hψ₂1 _ _ (hVK _ (hV j))
      · have h1 := hdist (o i) (o j) (fun h => hij (o.injective h)) _ (hVD i) _ (hVD j)
        have h2 := dist_toPlane_le (sclPts t l i).2.2 (sclPts t l j).2.2
        rw [hCε']
        linarith
    change ((1 - outR Z ε' φ₂ o (sclPts t l) : ℝ) : ℂ) = 0
    rw [h1, sub_self, Complex.ofReal_zero]
  · -- the gradient
    have hscl : Continuous (sclPts t : (Fin k → Pt) → Fin k → Pt) := by unfold sclPts; fun_prop
    by_cases hfr : ∃ᶠ l' in nhds l, outR Z ε' φ₂ o (sclPts t l') ≠ 0
    swap
    · right
      have h1 : ∀ᶠ l' in nhds l, outR Z ε' φ₂ o (sclPts t l') = 0 := by simpa only [Filter.Frequently, not_not] using hfr
      filter_upwards [h1] with l' h2
      change ((1 - outR Z ε' φ₂ o (sclPts t l') : ℝ) : ℂ) = 1
      rw [h2, sub_zero, Complex.ofReal_one]
    left
    by_cases ho : Function.Surjective o
    swap
    · exact Eventually.of_forall fun l' => (outF_not_surj ho () () u _).trans (outF_not_surj ho () () u _).symm
    have hadm : ∀ᶠ l' in nhds l, Adm m Y (sclPts t l') := hscl.continuousAt.eventually (isOpen_adm.mem_nhds ((room_scl t hl).adm hm hY))
    -- closed conditions
    have hnear : ∀ᶠ l' in nhds l, outR Z ε' φ₂ o (sclPts t l') ≠ 0 → (∀ i j, o i = o j → ‖(sclPts t l' i).2.2 - (sclPts t l' j).2.2‖ ≤ c * ε / 2) ∧ ∀ j, toPlane (sclPts t l' j).2.2 ∈ Metric.cthickening (3 * δ / 16) (K (o j)) := by
      filter_upwards [hadm] with l' h1 h2
      have h3 := fun j => outR_near hF hε'0 h1 h2 j
      refine ⟨fun i j hij => ?_, fun j => ?_⟩
      · have h4 := (h3 i).1
        have h5 := (h3 j).1
        rw [hij] at h4
        rw [hCε'] at h4 h5
        have h6 := norm_sub_le_norm_sub_add_norm_sub (sclPts t l' i).2.2 (cenL o (sclPts t l') (o j)) (sclPts t l' j).2.2
        rw [norm_sub_rev (cenL o (sclPts t l') (o j))] at h6
        linarith
      · obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 (hψ₂t (o j) (subset_tsupport _ (h3 j).2))
        refine Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_
        have h4 := (dist_toPlane_le _ _).trans (h3 j).1
        rw [hCε'] at h4
        exact (dist_triangle _ (toPlane (cenL o (sclPts t l') (o j))) _).trans (by linarith)
    have hfr' := hfr.and_eventually hnear
    have hcl1 : ∀ i j, o i = o j → ‖(sclPts t l i).2.2 - (sclPts t l j).2.2‖ ≤ c * ε / 2 := fun i j hij => by
      have hc : Continuous fun l' : Fin k → Pt => ‖(sclPts t l' i).2.2 - (sclPts t l' j).2.2‖ := by unfold sclPts; fun_prop
      by_contra hlt
      obtain ⟨l', ⟨h1, h2⟩, h3⟩ := (hfr'.and_eventually (hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt)))).exists
      exact absurd ((h2 h1).1 i j hij) (not_le.2 h3)
    have hpos : ∀ j, Continuous fun l' : Fin k → Pt => toPlane (sclPts t l' j).2.2 := fun j => continuous_toPlane.comp (by unfold sclPts; fun_prop)
    have hcl2 : ∀ j, toPlane (sclPts t l j).2.2 ∈ Metric.cthickening (3 * δ / 16) (K (o j)) := fun j => by
      by_contra hn'
      obtain ⟨l', ⟨h1, h2⟩, h3⟩ := (hfr'.and_eventually ((hpos j).continuousAt.eventually (Metric.isClosed_cthickening.isOpen_compl.mem_nhds hn'))).exists
      exact h3 ((h2 h1).2 j)
    -- open conditions
    have hop1 : ∀ᶠ l' in nhds l, ∀ i j, o i = o j → ‖(sclPts t l' i).2.2 - (sclPts t l' j).2.2‖ ≤ c * ε := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : o i = o j
      · have hc : Continuous fun l' : Fin k → Pt => ‖(sclPts t l' i).2.2 - (sclPts t l' j).2.2‖ := by unfold sclPts; fun_prop
        have h1 : ‖(sclPts t l i).2.2 - (sclPts t l j).2.2‖ < c * ε := (hcl1 i j hij).trans_lt (by have : 0 < c * ε := by positivity
                                                                                                   linarith)
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with l' h2 _ using h2.le
      · exact Eventually.of_forall fun _ h => absurd h hij
    have hop2 : ∀ᶠ l' in nhds l, ∀ j, toPlane (sclPts t l' j).2.2 ∈ Metric.thickening (δ / 4) (K (o j)) := eventually_all.2 fun j =>
      (hpos j).continuousAt.eventually (Metric.isOpen_thickening.mem_nhds (Metric.cthickening_subset_thickening' (by linarith) (by linarith) _ (hcl2 j)))
    have hF1 : ∀ᶠ l' in nhds l, (outF Z ε φ D).scaled t () () k o u l' = 1 := by
      filter_upwards [hadm, hop1, hop2] with l' h1 h2 h3 using hvalue k o u (sclPts t l') ho h1 h2 h3
    have hF2 := hF1.self_of_nhds
    filter_upwards [hF1] with l' h1
    rw [h1, hF2]

end pair

end IsingCompleteness.VelMain.OutBoost
