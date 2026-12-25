-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs

/-!
# The symbol of the outgoing states

The symbol gives all points the same label. Its value is the weight of the partition of the points by their factors, at a small resolution `ε`, times smooth cutoffs of the centres of the points of every factor. So it is one if there is one
point in each factor, near the velocities that occur, and it vanishes unless the points of the factor `i` lie in `D i`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Derivatives and linear maps -/

section DB
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma DB_comp_clm {M : ℕ → ℝ} {f : F → G} (Λ : E →L[ℝ] F) {A : ℝ} (hΛ : ‖Λ‖ ≤ A) {x : E} (h : DB M f (Λ x)) : DB (fun N => M N * A ^ N) (fun y => f (Λ y)) x := by
  refine ⟨h.1.comp x Λ.contDiff.contDiffAt, fun N => ?_⟩
  rw [iteratedFDeriv_comp_clm Λ h.1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (h.2 N) (pow_le_pow_left₀ (norm_nonneg _) hΛ N) (by positivity) (h.nonneg N)

end DB

/-! ### The symbol -/

section symbol
variable {n : ℕ}

/-- The centre of the points of the factor `i`. -/
noncomputable def cenL {k : ℕ} (o : Fin k → Fin n) (l : Fin k → Pt) (i : Fin n) : Graf.V2 := (∑ c with o c = i, (l c).1)⁻¹ • ∑ c with o c = i, (l c).1 • (l c).2.2

/-- The weight of the partition by the factors times the cutoffs of the centres. -/
noncomputable def outR (Z : Cut) (ε : ℝ) (φ : Fin n → Graf.V2 → ℝ) {k : ℕ} (o : Fin k → Fin n) (l : Fin k → Pt) : ℝ := Z.wt ε l (kerPart o) * ∏ i, φ i (cenL o l i)

variable {Z : Cut} {ε : ℝ} {φ : Fin n → Graf.V2 → ℝ} {m Y c C : ℝ}

/-! ### Merging -/

lemma cenL_merge {k k' : ℕ} {π : Fin k → Fin k'} {l : Fin k → Pt} {l' : Fin k' → Pt} (hM : MergedPts π l l') (o : Fin k' → Fin n) (i : Fin n) : cenL (o ∘ π) l i = cenL o l' i := by
  classical
  have h1 : ∀ {X : Type} [AddCommMonoid X] (g : Fin k → X), ∑ c with (o ∘ π) c = i, g c = ∑ d with o d = i, ∑ c with π c = d, g c := fun {X} _ g => by
    have h2 := Graf.sum_pre π (Finset.univ.filter fun d => o d = i) g
    rw [← h2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp [Graf.pre]
  unfold cenL
  rw [h1, h1]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun d _ => ((hM d).1).symm
  · exact Finset.sum_congr rfl fun d _ => ((hM d).2.2).symm

lemma outR_merge (hε : 0 < ε) {k k' : ℕ} {π : Fin k → Fin k'} (hπ : Function.Surjective π) {l : Fin k → Pt} {l' : Fin k' → Pt} (hM : MergedPts π l l') (H : NoCut Z ε π l) (o : Fin k' → Fin n) :
    outR Z ε φ (o ∘ π) l = outR Z ε φ o l' := by
  unfold outR
  rw [← Graf.pullback_kerPart π o, wt_pullback hε hπ hM H]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [cenL_merge hM]

/-! ### Where the symbol does not vanish -/

lemma cen_near {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) {s : ℝ} (j : Fin k) (h : ∀ c, o c = o j → ‖(l j).2.2 - (l c).2.2‖ ≤ s) : ‖(l j).2.2 - cenL o l (o j)‖ ≤ s := by
  classical
  set A := Finset.univ.filter fun c => o c = o j
  have hj : j ∈ A := by simp [A]
  have hpos : 0 < ∑ c ∈ A, (l c).1 := Finset.sum_pos (fun c _ => hE c) ⟨j, hj⟩
  have h1 : (l j).2.2 - cenL o l (o j) = (∑ c ∈ A, (l c).1)⁻¹ • ∑ c ∈ A, (l c).1 • ((l j).2.2 - (l c).2.2) := by
    unfold cenL
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hE c).le]
  exact mul_le_mul_of_nonneg_left (h c (by simpa [A] using hc)) (hE c).le

/-- Where the symbol does not vanish the points of a factor are close to their centre, and the centre is in the support of the cutoff. -/
lemma outR_near (hF : FarH Z m Y c C) (hε : 0 < ε) {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (hl : Adm m Y l) (h : outR Z ε φ o l ≠ 0) (j : Fin k) :
    ‖(l j).2.2 - cenL o l (o j)‖ ≤ C * ε ∧ φ (o j) (cenL o l (o j)) ≠ 0 := by
  have h1 : Z.wt ε l (kerPart o) ≠ 0 := left_ne_zero_of_mul h
  have h2 : ∏ i, φ i (cenL o l i) ≠ 0 := right_ne_zero_of_mul h
  refine ⟨cen_near (fun c => hl.pos hF.m_pos c) j fun c hc => ?_, fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ (o j)) h0)⟩
  exact (hF.far (Fin k) ε l (kerPart o) hε (fun i => (hl.1 i).1.le) hl.2.le h1 j c).1 ((Graf.same_kerPart o j c).2 hc.symm)

/-- Points of different factors are far from each other. -/
lemma outR_sep (hF : FarH Z m Y c C) (hε : 0 < ε) {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (hl : Adm m Y l) (h : outR Z ε φ o l ≠ 0) {i j : Fin k} (hij : o i ≠ o j) :
    c * ε ≤ ‖(l i).2.2 - (l j).2.2‖ := by
  have h1 : Z.wt ε l (kerPart o) ≠ 0 := left_ne_zero_of_mul h
  exact (hF.far (Fin k) ε l (kerPart o) hε (fun i => (hl.1 i).1.le) hl.2.le h1 i j).2 fun h2 => hij ((Graf.same_kerPart o i j).1 h2)

/-- With one point in every factor, and points far from each other, the weight is one. -/
lemma wt_single (hF : FarH Z m Y c C) (hε : 0 < ε) {k : ℕ} {o : Fin k → Fin n} (ho : Function.Injective o) {l : Fin k → Pt} (hl : Adm m Y l) (h : ∀ i j, i ≠ j → C * ε < ‖(l i).2.2 - (l j).2.2‖) :
    Z.wt ε l (kerPart o) = 1 := by
  rw [← wt_sum Z hε l]
  symm
  refine Finset.sum_eq_single _ (fun a _ ha => ?_) fun h0 => absurd (Finset.mem_univ _) h0
  by_contra h1
  refine ha (Graf.part_ext fun x y => ?_)
  rw [Graf.same_kerPart]
  constructor
  · intro h2
    by_contra h3
    have h4 := (hF.far (Fin k) ε l a hε (fun i => (hl.1 i).1.le) hl.2.le h1 x y).1 h2
    exact absurd h4 (not_le.2 (h x y fun h5 => h3 (congrArg o h5)))
  · intro h2
    rw [ho h2]
    exact Graf.Same.refl a y

lemma cenL_single {k : ℕ} {o : Fin k → Fin n} (ho : Function.Injective o) {l : Fin k → Pt} (j : Fin k) (hE : 0 < (l j).1) : cenL o l (o j) = (l j).2.2 := by
  classical
  have h1 : (Finset.univ.filter fun c => o c = o j) = {j} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => ho h, fun h => by rw [h]⟩
  unfold cenL
  rw [h1, Finset.sum_singleton, Finset.sum_singleton, smul_smul, inv_mul_cancel₀ hE.ne', one_smul]

/-! ### Uniform bounds of the derivatives -/

/-- What the cutoffs have to satisfy: they are smooth, they vanish outside of the ball of radius `R`. -/
structure CutOK (φ : Fin n → Graf.V2 → ℝ) (R : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)
  supp : ∀ i x, R ≤ ‖x‖ → φ i x = 0

lemma freq_near (hF : FarH Z m Y c C) (hε : 0 < ε) {R : ℝ} (hφ : CutOK φ R) {k : ℕ} {o : Fin k → Fin n} {l : Fin k → Pt} (hl : Adm m Y l) (h : ∃ᶠ l' in nhds l, outR Z ε φ o l' ≠ 0) (j : Fin k) : ‖(l j).2.2‖ ≤ R + C * ε := by
  by_contra hlt
  have hc : Continuous fun l : Fin k → Pt => ‖(l j).2.2‖ := by fun_prop
  have h1 : ∀ᶠ l' in nhds l, Adm m Y l' := isOpen_adm.mem_nhds hl
  obtain ⟨l', ⟨h3, h4⟩, h5⟩ := ((h.and_eventually h1).and_eventually (hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt)))).exists
  obtain ⟨h6, h7⟩ := outR_near hF hε h4 h3 j
  have h8 : ‖cenL o l' (o j)‖ < R := not_le.1 fun h9 => h7 (hφ.supp _ _ h9)
  have h10 := norm_sub_norm_le (l' j).2.2 (cenL o l' (o j))
  linarith

lemma exists_position_DB (R : ℝ) (k : ℕ) (l : Fin k → Pt) (c : Fin k) (h : ‖(l c).2.2‖ ≤ R) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    DB (fun N => if N = 0 then R else 1) (fun u => (movePts s l u c).2.2) 0 := by
  refine DB.affine (l c).2.2 (s • (ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Pt) c))) 0 ?_ ?_
  · rw [map_zero, add_zero]; exact h
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    change ‖s • (u c).2.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖(u c).2.2‖ ≤ 1 * ‖u‖ := mul_le_mul hs ((norm_pt_le _).2.2.trans (norm_le_pi_norm u c)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- **The derivatives of the symbol are bounded**, uniformly in the configuration. -/
lemma exists_outR_DB (hF : FarH Z m Y c C) (hε : 0 < ε) (hε1 : ε ≤ 1) {R : ℝ} (hφ : CutOK φ R) :
    ∃ M : ℕ → ℝ, ∀ (k : ℕ) (o : Fin k → Fin n) (l : Fin k → Pt), Function.Surjective o → Adm m Y l → DB M (fun u => outR Z ε φ o (movePts 1 l u)) 0 := by
  classical
  have hm := hF.m_pos
  have hY := hF.Y_ge
  obtain ⟨W, hW⟩ := exists_wt_DB Z hm hY
  obtain ⟨I, hI⟩ := exists_invE_DB hm hY
  choose Q hQ using fun i => exists_DB_of_support (hφ.smooth i) (hφ.supp i)
  set B := ⌊4 * Y / m⌋₊ with hB
  set R' := R + C * ε
  let e₁ : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  let e₂ : ℕ → ℝ := fun N => if N = 0 then R' else 1
  let s₁ : ℕ → ℝ := fun N => (B : ℝ) * |mulB e₁ e₂ N|
  let q : ℕ → ℝ := fun N => ∑ i, |compB (Q i) (mulB I s₁) N|
  let p : ℕ → ℝ := powB q (Finset.univ : Finset (Fin n)).card
  refine ⟨fun N => |mulB W p N * (ε⁻¹) ^ N|, fun k o l ho hl => ?_⟩
  by_cases hfr : ∃ᶠ l' in nhds l, outR Z ε φ o l' ≠ 0
  · have hR := freq_near hF hε hφ hl hfr
    have h1 : DB W (fun u => Z.wt ε (movePts ε l u) (kerPart o)) 0 := hW (Fin k) k id Function.injective_id (kerPart o) ε ε l hε le_rfl hl
    have h2 : ∀ i, DB q (fun u => φ i (cenL o (movePts ε l u) i)) 0 := fun i => by
      have hne : (Finset.univ.filter fun c => o c = i).Nonempty := by
        obtain ⟨c, hc⟩ := ho i
        exact ⟨c, by simp [hc]⟩
      have a1 := (hI (Fin k) k id Function.injective_id (Finset.univ.filter fun c => o c = i) ε l hne hl).1
      have a2 : DB s₁ (fun u => ∑ c with o c = i, (movePts ε l u c).1 • (movePts ε l u c).2.2) 0 :=
        DB.sum_le _ (fun c _ => (DB_energy hm hl ε c).smul (exists_position_DB R' k l c (hR c) hε.le hε1)) ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact adm_n_le hl hm))
      have a3 : DB (mulB I s₁) (fun u => cenL o (movePts ε l u) i) 0 := a1.smul a2
      refine (DB.comp (hQ i _) a3).mono fun N => ?_
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |compB (Q i) (mulB I s₁) N|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have h3 : DB p (fun u => ∏ i, φ i (cenL o (movePts ε l u) i)) 0 := DB.prod Finset.univ fun i _ => h2 i
    have h4 : DB (mulB W p) (fun u => outR Z ε φ o (movePts ε l u)) 0 := h1.mul h3
    have h5 := DB_comp_clm (dil ε hε.ne' k : (Fin k → Pt) →L[ℝ] (Fin k → Pt)) (norm_dil_le hε hε1 k) (x := 0) (f := fun u => outR Z ε φ o (movePts ε l u)) (M := mulB W p) (by rw [map_zero]; exact h4)
    refine (h5.mono fun N => le_abs_self _).congr (Eventually.of_forall fun u => ?_)
    have h6 : movePts 1 l u = movePts ε l (dil ε hε.ne' k u) := by
      funext c
      simp only [movePts, dil_apply, one_smul, smul_smul, mul_inv_cancel₀ hε.ne']
    exact congrArg (outR Z ε φ o) h6
  · have h0 : ∀ᶠ l' in nhds l, outR Z ε φ o l' = 0 := by
      simpa only [Filter.Frequently, not_not] using hfr
    have hc : Continuous (movePts 1 l) := by unfold movePts; fun_prop
    have h1 : movePts 1 l 0 = l := by funext c; simp [movePts]
    have h2 : ∀ᶠ u in nhds 0, outR Z ε φ o (movePts 1 l u) = 0 := hc.continuousAt.eventually (by rw [h1]; exact h0)
    exact ((DB.const (0 : ℝ) (0 : Fin k → Pt)).mono (M' := fun N => |mulB W p N * (ε⁻¹) ^ N|) fun N => by
      simp only [norm_zero, ite_self]; exact abs_nonneg _).congr h2

/-! ### Derivatives in one direction -/

lemma scale_iter (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) (j : ℕ) : iteratedDeriv j (fun s => f (a * s)) 0 = a ^ j * iteratedDeriv j f 0 := by
  have h1 := iteratedDeriv_comp_const_mul (n := j) (f := f) (hf.of_le (by exact_mod_cast le_top)) a
  have h2 := congrFun h1 0
  simp only [mul_zero, smul_eq_mul] at h2
  exact h2

/-- The bound is a bound for the function in the scaled variable. -/
lemma RB_iff {K : ℕ → ℝ} {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : (∀ j, |iteratedDeriv j f 0| ≤ K j * r ^ j) ↔ DB K (fun s => f (r⁻¹ * s)) 0 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun s => f (r⁻¹ * s) := hf.comp (contDiff_const.mul contDiff_id)
  have h2 : ∀ j, ‖iteratedFDeriv ℝ j (fun s => f (r⁻¹ * s)) 0‖ = (r ^ j)⁻¹ * |iteratedDeriv j f 0| := fun j => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, scale_iter f hf, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hr.le, inv_pow, Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨h1.contDiffAt, fun j => ?_⟩
    rw [h2, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h j
  · intro h j
    have := h.2 j
    rw [h2, inv_mul_le_iff₀ (by positivity), mul_comm] at this
    exact this

/-- The points moved in the direction `η` of the variables `k = E x`. -/
noncomputable def dirPts {k : ℕ} (l : Fin k → Pt) (η : Fin k → Graf.V2) (s : ℝ) : Fin k → Pt := fun c => ((l c).1, (l c).2.1, (l c).2.2 + (s / (l c).1) • η c)

lemma dirPts_k {k : ℕ} {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) (η : Fin k → Graf.V2) (s : ℝ) (c : Fin k) : (dirPts l η s c).1 • (dirPts l η s c).2.2 = (l c).1 • (l c).2.2 + s • η c := by
  simp only [dirPts]
  rw [smul_add, smul_smul, mul_div_cancel₀ _ (hE c).ne']

lemma wt_dir {k : ℕ} {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) (η : Fin k → Graf.V2) (s : ℝ) (a : Graf.Part (Fin k)) :
    Z.wt ε (dirPts l η s) a = Graf.weight Z.θ ε Z.σ (fun c => (l c).1) ((fun c => (l c).1 • (l c).2.2) + s • η) a := by
  unfold Cut.wt
  have h1 : (fun c => (dirPts l η s c).1 • (dirPts l η s c).2.2) = (fun c => (l c).1 • (l c).2.2) + s • η := funext fun c => dirPts_k hE η s c
  rw [h1]
  rfl

lemma cenL_dir {k : ℕ} {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) (o : Fin k → Fin n) (η : Fin k → Graf.V2) (s : ℝ) (i : Fin n) :
    cenL o (dirPts l η s) i = cenL o l i + s • ((∑ c with o c = i, (l c).1)⁻¹ • ∑ c with o c = i, η c) := by
  unfold cenL
  simp only [dirPts_k hE]
  have h1 : ∀ c, (dirPts l η s c).1 = (l c).1 := fun _ => rfl
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm s]

/-- A partition that is not relevant is not relevant nearby. -/
lemma not_relevant_near {k : ℕ} {E : Fin k → ℝ} {x η : Fin k → Graf.V2} {σ : ℝ} {a : Graf.Part (Fin k)} (h : ¬ Graf.Relevant ε σ E x a) : ∀ᶠ s : ℝ in nhds 0, ¬ Graf.Relevant ε σ E (x + s • η) a := by
  unfold Graf.Relevant at h ⊢
  push Not at h ⊢
  obtain ⟨b, hb⟩ := h
  have hc : ∀ b : Graf.Part (Fin k), Continuous fun s : ℝ => Graf.val ε E (x + s • η) b := fun b => by
    unfold Graf.val Graf.part
    simp only [Pi.add_apply, Pi.smul_apply]
    fun_prop
  have h1 : ∀ᶠ s : ℝ in nhds 0, Graf.val ε E (x + s • η) a < Graf.val ε E (x + s • η) b - 2 * σ * ε ^ 2 * (Fintype.card (Fin k) + 1) :=
    (hc a).continuousAt.eventually_lt ((hc b).sub continuous_const).continuousAt (by simpa using hb)
  exact h1.mono fun s hs => ⟨b, hs⟩

/-- The sum over the points of one factor is one of the terms of `etaSq`, if the partition by the factors is relevant. -/
lemma sum_le_etaSq {k : ℕ} {o : Fin k → Fin n} {E : Fin k → ℝ} {x η : Fin k → Graf.V2} {σ : ℝ} (h : Graf.Relevant ε σ E x (kerPart o)) {i : Fin n} (hi : ∃ c, o c = i) :
    ‖∑ c with o c = i, η c‖ ≤ Real.sqrt (Graf.etaSq ε σ E x η) := by
  classical
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (Finset.univ.filter fun c => o c = i) ∈ (kerPart o).parts := by
    obtain ⟨c, hc⟩ := hi
    refine (Graf.mem_parts_iff _ _).2 ⟨c, ?_⟩
    ext y
    rw [← Graf.same_iff, Graf.same_kerPart]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
    exact eq_comm
  have h2 : ‖∑ c with o c = i, η c‖ ^ 2 ≤ ∑ D ∈ (kerPart o).parts, ‖∑ c ∈ D, η c‖ ^ 2 := Finset.single_le_sum (f := fun D => ‖∑ c ∈ D, η c‖ ^ 2) (fun _ _ => sq_nonneg _) h1
  refine h2.trans ?_
  unfold Graf.etaSq
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a : Graf.Part (Fin k) => if Graf.Relevant ε σ E x a then ∑ C ∈ a.parts, ‖∑ c ∈ C, η c‖ ^ 2 else 0) (fun a _ => ?_) (Finset.mem_univ (kerPart o)))
  · rw [ite_eq_left h]
  · split_ifs
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl

lemma weight_line_smooth (θ : Graf.Noise) (hε : 0 < ε) {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (E : Fin k → ℝ) (hE : ∀ c, 0 < E c) (x η : Fin k → Graf.V2) (a : Graf.Part (Fin k)) :
    ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => Graf.weight θ ε σ E (x + s • η) a := by
  let f : ℝ → (Fin k → ℝ) × (Fin k → Graf.V2) := fun s => (E, x + s • η)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) f := by simp only [f]; fun_prop
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : (Fin k → ℝ) × (Fin k → Graf.V2) => Graf.weight θ ε σ y.1 y.2 a) (f s) :=
    (Graf.weight_smooth θ ε σ hε hσ a).contDiffAt (isOpen_posE.mem_nhds hE)
  exact ContDiffAt.comp (f := f) (g := fun y : (Fin k → ℝ) × (Fin k → Graf.V2) => Graf.weight θ ε σ y.1 y.2 a) s h1 h2.contDiffAt

/-- The functions on the line are smooth. -/
lemma dir_smooth (hε : 0 < ε) {R : ℝ} (hφ : CutOK φ R) {k : ℕ} (o : Fin k → Fin n) {l : Fin k → Pt} (hE : ∀ c, 0 < (l c).1) (η : Fin k → Graf.V2) :
    (ContDiff ℝ (⊤ : ℕ∞) fun s => Z.wt ε (dirPts l η s) (kerPart o)) ∧ ContDiff ℝ (⊤ : ℕ∞) fun s => outR Z ε φ o (dirPts l η s) := by
  have hws : ContDiff ℝ (⊤ : ℕ∞) fun s => Z.wt ε (dirPts l η s) (kerPart o) := by
    simp only [wt_dir hE]
    exact weight_line_smooth Z.θ hε Z.σ_pos (fun c => (l c).1) hE _ η (kerPart o)
  have hcs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun s => φ i (cenL o (dirPts l η s) i) := fun i => by
    simp only [cenL_dir hE]
    exact (hφ.smooth i).comp (by fun_prop)
  exact ⟨hws, hws.mul (contDiff_prod fun i _ => hcs i)⟩

/-- **The derivatives in the directions of the clusters.** -/
lemma exists_outR_dir (hF : FarH Z m Y c C) (hε : 0 < ε) {R : ℝ} (hφ : CutOK φ R) :
    ∃ K : ℕ → ℝ, ∀ j ≥ 1, ∀ (k : ℕ) (o : Fin k → Fin n) (l : Fin k → Pt) (η : Fin k → Graf.V2), Function.Surjective o → Adm m Y l →
      |iteratedDeriv j (fun s => outR Z ε φ o (dirPts l η s)) 0| ≤ K j * Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) ^ j := by
  classical
  have hm := hF.m_pos
  have hY := hF.Y_ge
  set R' := R + C * ε with hR'
  -- the weight
  have hW := fun j (hj : 1 ≤ j) => Graf.R_local Z.θ (m / 2) (2 * Y) ε Z.σ (2 * Y * |R'|) (half_pos hm) (by linarith) hε Z.σ_pos j hj
  let W : ℕ → ℝ := fun j => if hj : 1 ≤ j then |(hW j hj).choose| else 1
  choose Q hQ using fun i => exists_DB_of_support (hφ.smooth i) (hφ.supp i)
  let e : ℕ → ℝ := fun N => if N = 0 then 0 else 1
  let q : ℕ → ℝ := fun N => ∑ i, |Q i N * (2 / m) ^ N|
  let p : ℕ → ℝ := powB q (Finset.univ : Finset (Fin n)).card
  refine ⟨fun j => |mulB W p j|, fun j hj k o l η ho hl => ?_⟩
  have hE : ∀ c, 0 < (l c).1 := fun c => hl.pos hm c
  set r := Real.sqrt (Graf.etaSq ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hzero : (∀ᶠ s : ℝ in nhds 0, outR Z ε φ o (dirPts l η s) = 0) → |iteratedDeriv j (fun s => outR Z ε φ o (dirPts l η s)) 0| ≤ |mulB W p j| * r ^ j := fun h => by
    have h1 : (fun s => outR Z ε φ o (dirPts l η s)) =ᶠ[nhds 0] fun _ => (0 : ℝ) := h
    rw [h1.iteratedDeriv_eq j, iteratedDeriv_const]
    simp only [show j ≠ 0 by omega, if_false, abs_zero]
    positivity
  by_cases hrel : Graf.Relevant ε Z.σ (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) (kerPart o)
  swap
  · refine hzero ?_
    filter_upwards [not_relevant_near (η := η) hrel] with s hs
    have h1 : Z.wt ε (dirPts l η s) (kerPart o) = 0 := by
      rw [wt_dir hE]
      by_contra h2
      exact hs (Graf.relevant_of_weight Z.θ ε Z.σ Z.σ_pos _ _ _ h2)
    rw [outR, h1, zero_mul]
  by_cases hbig : ∀ c, ‖(l c).2.2‖ ≤ R'
  swap
  · refine hzero ?_
    have hcont : Tendsto (dirPts l η) (nhds 0) (nhds l) := by
      have h1 : Continuous (dirPts l η) := by unfold dirPts; fun_prop
      have h2 : dirPts l η 0 = l := by funext c; simp [dirPts]
      simpa only [h2] using h1.tendsto 0
    by_contra h1
    have h2 : ∃ᶠ l' in nhds l, outR Z ε φ o l' ≠ 0 := hcont.frequently (by simpa only [Filter.Frequently, not_not] using h1)
    exact hbig fun c => freq_near hF hε hφ hl h2 c
  -- the smooth functions on the line
  have hadm : Graf.Admissible (m / 2) (2 * Y) fun c => (l c).1 := ⟨fun c => (hl.1 c).1.le, hl.2.le⟩
  have hk : ∀ c, ‖(l c).1 • (l c).2.2‖ ≤ 2 * Y * |R'| := fun c => by
    rw [norm_smul, Real.norm_of_nonneg (hE c).le]
    exact mul_le_mul (hl.le hm c) ((hbig c).trans (le_abs_self _)) (norm_nonneg _) (by linarith)
  obtain ⟨hws, hall⟩ := dir_smooth (Z := Z) hε hφ o hE η
  -- the bound for every larger number
  have key : ∀ r' > r, |iteratedDeriv j (fun s => outR Z ε φ o (dirPts l η s)) 0| ≤ |mulB W p j| * r' ^ j := by
    intro r' hr'
    have hr'0 : 0 < r' := hr0.trans_lt hr'
    have h1 : DB W (fun s => Z.wt ε (dirPts l η (r'⁻¹ * s)) (kerPart o)) 0 := by
      refine (RB_iff hr'0 hws).1 fun i => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [iteratedDeriv_zero, pow_zero, mul_one]
        have h2 : Z.wt ε (dirPts l η 0) (kerPart o) ≤ 1 := by
          rw [← wt_sum Z hε (dirPts l η 0)]
          exact Finset.single_le_sum (f := fun a => Z.wt ε (dirPts l η 0) a) (fun a _ => wt_nonneg _ _ _ _) (Finset.mem_univ _)
        rw [abs_of_nonneg (wt_nonneg _ _ _ _)]
        exact h2.trans (le_of_eq (by simp [W]))
      · have h2 := ((hW i hi).choose_spec (Fin k) (fun c => (l c).1) (fun c => (l c).1 • (l c).2.2) η hadm hk).2 (kerPart o)
        simp only [wt_dir hE]
        refine h2.trans ?_
        have h3 : W i = |(hW i hi).choose| := dite_eq_left (c := 1 ≤ i) hi
        rw [h3]
        exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hr0 hr'.le i) (by positivity) (abs_nonneg _)
    have h2 : ∀ i, DB q (fun s => φ i (cenL o (dirPts l η (r'⁻¹ * s)) i)) 0 := fun i => by
      have hi : ∃ c, o c = i := ho i
      set Es := ∑ c with o c = i, (l c).1 with hEs
      have hEs0 : m / 2 ≤ Es := by
        obtain ⟨c, hc⟩ := hi
        exact (hl.1 c).1.le.trans (Finset.single_le_sum (f := fun c => (l c).1) (fun c _ => (hE c).le) (by simp [hc]))
      have hEp : 0 < Es := (half_pos hm).trans_le hEs0
      set v := r'⁻¹ • (Es⁻¹ • ∑ c with o c = i, η c) with hv
      have hvn : ‖v‖ ≤ 2 / m := by
        have h3 := sum_le_etaSq (η := η) hrel hi
        rw [hv, norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hr'0.le, Real.norm_of_nonneg hEp.le]
        have h4 : r'⁻¹ * ‖∑ c with o c = i, η c‖ ≤ 1 := by
          rw [inv_mul_le_iff₀ hr'0, mul_one]; exact h3.trans hr'.le
        have h5 : Es⁻¹ ≤ 2 / m := by
          rw [inv_le_comm₀ hEp (by positivity), inv_div]; exact hEs0
        calc r'⁻¹ * (Es⁻¹ * ‖∑ c with o c = i, η c‖) = Es⁻¹ * (r'⁻¹ * ‖∑ c with o c = i, η c‖) := by ring
          _ ≤ Es⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ 2 / m := by rw [mul_one]; exact h5
      let Λ : ℝ →L[ℝ] Graf.V2 := ContinuousLinearMap.toSpanSingleton ℝ v
      have hΛ : ‖Λ‖ ≤ 2 / m := by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hvn
      have h3 : DB (Q i) (fun x => φ i (cenL o l i + x)) (Λ 0) := DB.shift (hQ i _)
      have h4 := DB_comp_clm Λ hΛ h3
      refine (h4.mono fun N => ?_).congr (Eventually.of_forall fun s => ?_)
      · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Q i N * (2 / m) ^ N|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      · change φ i (cenL o (dirPts l η (r'⁻¹ * s)) i) = φ i (cenL o l i + s • v)
        rw [cenL_dir hE, hv, smul_smul s, mul_comm s]
    have h3 : DB p (fun s => ∏ i, φ i (cenL o (dirPts l η (r'⁻¹ * s)) i)) 0 := DB.prod Finset.univ fun i _ => h2 i
    have h4 : DB (mulB W p) (fun s => outR Z ε φ o (dirPts l η (r'⁻¹ * s))) 0 := h1.mul h3
    have h5 := (RB_iff (f := fun s => outR Z ε φ o (dirPts l η s)) hr'0 hall).2 h4 j
    exact h5.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hlim : Tendsto (fun r' => |mulB W p j| * r' ^ j) (nhdsWithin r (Set.Ioi r)) (nhds (|mulB W p j| * r ^ j)) :=
    ((continuous_const.mul (continuous_pow j)).tendsto r).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end symbol

end IsingCompleteness.VelMain
