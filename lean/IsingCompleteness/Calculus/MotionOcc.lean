-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionSynth

/-!
# Occupied vectors of the limit theory and of the ultraproduct, and cutoffs of the energy

A vector of the limit theory is occupied if its image in the ultraproduct has mean zero over every copy. A cutoff of the energy
commutes with the product maps, and it maps localized vectors of the ultraproduct into the limit theory.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]

/-- The projection to the vacuum in the factor `a`. -/
noncomputable def vacP (T : ScalingLimit S) {ι : Type} [Fintype ι] (a : ι) : T.HH ι →L[ℂ] T.HH ι := by
  classical exact HT.map (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) a ((innerSL ℂ T.vac).smulRight T.vac))

/-- Functions of the copies `K` on the lattice. -/
theorem vec_copy_mem {k : ℕ} (K : Set ι) {G : ι → Spins → ℂ} (hG : ∀ i, Emb.Future (G i)) (hK : ∀ i ∉ K, G i = fun _ => 1) :
    Emb.vec S k (Emb.prodF G) ∈ lpMeas ℂ ℂ (copyAlg (copyS K)) 2 (S.lawN ι k) := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  have h1 : ∀ i, Measurable[copyAlg (copyS K)] fun σ : ι → Spins => G i (σ i) := by
    intro i
    by_cases hi : i ∈ K
    · have h2 : Measurable[copyAlg (copyS K)] fun σ : ι → Spins => σ i := by
        refine @measurable_pi_iff _ _ _ (copyAlg (copyS K)) _ _ |>.2 fun z => ?_
        exact measurable_spin (copyS K) (z := (i, z)) hi
      exact (hG i).measurable.comp h2
    · rw [hK i hi]
      exact measurable_const
  have h3 : Measurable[copyAlg (copyS K)] (Emb.prodF G) := Finset.measurable_prod _ fun i _ => h1 i
  exact ⟨Emb.prodF G, h3.stronglyMeasurable, Emb.coe_vec (Emb.Future.memLp hG)⟩

/-- Vectors with the vacuum in the factor `a` do not depend on the copy `a`. -/
theorem KE_vacP (hω : (ω : Filter ℕ) ≤ atTop) (a : ι) (w : T.HH ι) : S.KE ω (copyReg {a}ᶜ) (Em.emb ι (vacP T a w)) = Em.emb ι (vacP T a w) := by
  classical
  have e : (S.KE ω (copyReg {a}ᶜ)).comp ((Em.emb ι).toContinuousLinearMap.comp (vacP T a)) = (Em.emb ι).toContinuousLinearMap.comp (vacP T a) := by
    refine Emb.ext_total T fun B => ?_
    let B' : ι → LocalFunctional := Function.update B a Emb.oneL
    have h1 : vacP T a (HT.tp fun i => T.vecOf (B i)) = ⟪T.vac, T.vecOf (B a)⟫_ℂ • HT.tp fun i => T.vecOf (B' i) := by
      unfold vacP
      rw [HT.map_tp]
      have e1 : (fun i => (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) a ((innerSL ℂ T.vac).smulRight T.vac) i) (T.vecOf (B i))) =
          Function.update (fun i => T.vecOf (B i)) a (⟪T.vac, T.vecOf (B a)⟫_ℂ • T.vac) := by
        funext i
        by_cases hi : i = a
        · subst hi
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          rfl
      have e2 : (fun i => T.vecOf (B' i)) = Function.update (fun i => T.vecOf (B i)) a T.vac := by
        funext i
        by_cases hi : i = a
        · subst hi
          simp only [B', Function.update_self]
          exact Emb.vecOf_one T
        · simp only [B', Function.update_of_ne hi]
      rw [e1, e2]
      exact HT.tp_update_smul _ _ _ _
    change S.KE ω (copyReg {a}ᶜ) (Em.emb ι (vacP T a (HT.tp fun i => T.vecOf (B i)))) = Em.emb ι (vacP T a (HT.tp fun i => T.vecOf (B i)))
    rw [h1, map_smul, map_smul]
    congr 1
    rw [Em.emb_product ι (Emb.cop B') _ B' rfl fun k σ => congrFun (Emb.cop_onLattice B' k) σ]
    unfold ScalingSequence.KE
    rw [Ultra.map_mk _ (opBdd_EB _) _ (Emb.rowVec_bdd _)]
    obtain ⟨k₀, hk₀⟩ := Clus.R_pos_eventually T
    refine Ultra.mk_congr _ _ ((opBdd_EB _).apply (Emb.rowVec_bdd _)) (Emb.rowVec_bdd _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev_ge hω k₀] with k hk
    have hR : 1 ≤ S.R k := hk₀ k hk
    symm
    rw [norm_eq_zero, sub_eq_zero, Emb.cop_rowVec]
    refine (cE_eq_iff _ _).2 ?_
    have h2 := cE_copy_range' S k {a}ᶜ (onRow (S.R k) (Set.univ : Set (ι × Plane))) (vec_copy_mem (S := S) (k := k) {a}ᶜ (G := fun i => Emb.locF S (B' i) k) (fun i => Emb.locF_future _ hR) fun i hi => ?_)
    · have h3 : onRow (S.R k) (copyReg ({a}ᶜ : Set ι)) = onRow (S.R k) (Set.univ : Set (ι × Plane)) ∩ copyS {a}ᶜ := by
        ext z
        simp only [onRow, copyReg, copyS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, and_true]
      rw [h3]
      exact h2
    · have hi' : i = a := by simpa using hi
      subst hi'
      funext σ
      simp only [B', Function.update_self]
      rfl
  exact congrArg (fun L : T.HH ι →L[ℂ] S.KK ω ι => L w) e

theorem vacP_symm (a : ι) (v w : T.HH ι) : ⟪vacP T a v, w⟫_ℂ = ⟪v, vacP T a w⟫_ℂ := by
  classical
  have h : ContinuousLinearMap.adjoint (vacP T a) = vacP T a := by
    unfold vacP
    rw [HT.adjoint_map]
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi
      rw [Function.update_self]
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    · rw [Function.update_of_ne hi]
      exact ContinuousLinearMap.adjoint_id
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

theorem vacP_idem (a : ι) (v : T.HH ι) : vacP T a (vacP T a v) = vacP T a v := by
  classical
  have h : (vacP T a).comp (vacP T a) = vacP T a := by
    unfold vacP
    rw [HT.map_comp]
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi
      rw [Function.update_self]
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, HR.vac_inner, mul_one]
    · rw [Function.update_of_ne hi]
      rfl
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h

/-- A vector without vacuum parts is occupied. -/
theorem occupied_of_vacP {v : T.HH ι} (h : ∀ a, vacP T a v = 0) : T.Occupied v := by
  classical
  have key : ∀ s : Finset ι, HT.map (fun i => if i ∈ s then occ1 T else ContinuousLinearMap.id ℂ T.H) v = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun i : ι => if i ∈ (∅ : Finset ι) then occ1 T else ContinuousLinearMap.id ℂ T.H) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => if_neg (Finset.notMem_empty i)
      rw [e, HT.map_id]
      rfl
    | insert a s ha ih =>
      have e1 : HT.map (fun i => if i ∈ insert a s then occ1 T else ContinuousLinearMap.id ℂ T.H) =
          (HT.map fun i => if i ∈ s then occ1 T else ContinuousLinearMap.id ℂ T.H).comp (HT.map (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) a (occ1 T))) := by
        rw [HT.map_comp]
        congr 1
        funext i
        by_cases hi : i = a
        · subst hi
          rw [if_pos (Finset.mem_insert_self _ _), if_neg ha, Function.update_self]
          rfl
        · rw [Function.update_of_ne hi]
          by_cases his : i ∈ s
          · rw [if_pos (Finset.mem_insert_of_mem his), if_pos his]; rfl
          · rw [if_neg his, if_neg fun h => (Finset.mem_insert.1 h).elim hi his]; rfl
      have e2 : HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) a (occ1 T)) + vacP T a = ContinuousLinearMap.id ℂ (T.HH ι) := by
        unfold vacP
        rw [← HT.map_update_add, ← HT.map_id]
        congr 1
        funext i
        by_cases hi : i = a
        · subst hi
          rw [Function.update_self]
          exact sub_add_cancel _ _
        · rw [Function.update_of_ne hi]
      have e3 : HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) a (occ1 T)) v = v := by
        have := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e2
        simp only [ContinuousLinearMap.add_apply, h a, add_zero] at this
        exact this
      rw [e1, ContinuousLinearMap.comp_apply, e3, ih]
  have h1 := key Finset.univ
  have e : (fun i : ι => if i ∈ (Finset.univ : Finset ι) then occ1 T else ContinuousLinearMap.id ℂ T.H) = fun _ => occ1 T := funext fun i => if_pos (Finset.mem_univ i)
  rw [e] at h1
  exact h1

/-- **The converse of `kocc_emb`.** -/
theorem occ_of_kocc (hω : (ω : Filter ℕ) ≤ atTop) {v : T.HH ι} (h : KOcc (Em.emb ι v)) : T.Occupied v := by
  refine occupied_of_vacP fun a => ?_
  rw [← norm_eq_zero, ← sq_eq_zero_iff]
  have h1 : ⟪vacP T a v, vacP T a v⟫_ℂ = 0 := by
    rw [← vacP_symm, vacP_idem, ← (Em.emb ι).inner_map_map, ← KE_vacP Em hω a v, KE_symm, h a, inner_zero_right]
  rw [inner_self_eq_zero.1 h1, norm_zero, zero_pow two_ne_zero]

/-! ### Cutoffs of the energy -/

/-- **A cutoff of the energy and the product maps.** -/
theorem Kread_fun (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (C₀ : ℝ) (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (P D Λ P₁ D₁ P₂ D₂ : ℝ) (F : ℝ → ℝ) (B : Set (ν × Plane)), d₀ ≤ D → 1 ≤ Λ → F ∈ Gevrey Λ a b → Cov P B → SeparatedBy β D B → C * P * Real.exp (-(c * D)) ≤ 1 →
      KRead T ω C₀ β P₁ D₁ B → KRead T ω C₀ β P₂ D₂ (nbhd (D / 3) B) → ∀ f : S.KK ω ν,
        ‖funOf F (S.Kheat ω fun _ : κ => 1) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (funOf F (S.Kheat ω fun _ : ν => 1) (S.KE ω B f))‖ ≤ C * P * Λ ^ 3 * Real.exp (-(c * Real.sqrt (D / Λ))) * ‖f‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := Clus.prop_products_fun' T hIn a b ha hab
  refine ⟨C, c, d₀, hC, hc, fun C₀ ν κ _ _ β P D Λ P₁ D₁ P₂ D₂ F B hD hΛ hF hB hsep hsm hK hK' f => ?_⟩
  obtain ⟨_, p, hp, hcov⟩ := hB
  obtain ⟨hOν, eν⟩ := funOf_Kheat hIn hω ν hF
  obtain ⟨hOκ, eκ⟩ := funOf_Kheat hIn hω κ hF
  have hO1 := hOκ.comp hK.opBdd
  have hO2 := hK'.opBdd.comp (hOν.comp (opBdd_EB B))
  have e : funOf F (S.Kheat ω fun _ : κ => 1) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (funOf F (S.Kheat ω fun _ : ν => 1) (S.KE ω B f)) =
      Ultra.map ω (fun k => (funOf F (S.step1 κ k)).comp (S.readN k β B) - (S.readN k β (nbhd (D / 3) B)).comp ((funOf F (S.step1 ν k)).comp (S.EB k B))) f := by
    rw [Ultra.map_sub _ _ hO1 hO2, ← Ultra.map_comp _ _ hOκ hK.opBdd, ← Ultra.map_comp _ _ hK'.opBdd (hOν.comp (opBdd_EB B)), ← Ultra.map_comp _ _ hOν (opBdd_EB B), eκ, eν]
    rfl
  rw [e]
  refine (norm_map_apply_le (hO1.sub hO2) (C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (D / Λ)))) ?_ f).trans ?_
  · filter_upwards [ev_ge hω k₀] with k hk
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    exact h k hk ν κ β p D Λ F B hD hΛ hF hcov hsep (le_trans (by gcongr) hsm) x
  · gcongr

/-- **A cutoff of the energy maps localized vectors into the limit theory.** -/
theorem fun_range (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {a b Λ : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {P : ℝ} {B : Set (ι × Plane)} (hB : Cov P B) (f : S.KK ω ι) (hf : S.KE ω B f = f) :
    ∃ y : T.HH ι, Em.emb ι y = funOf F (S.Kheat ω fun _ : ι => 1) f ∧ EnergiesIn (T.stepH ι) (Set.Icc a b) y ∧ ‖y‖ ≤ ‖f‖ := by
  have hlat := hIn.lattice
  have hpos := Kheat_one_pos (S := S) (ω := ω) (ι := ι) hlat hω
  obtain ⟨-, p, -, hcov⟩ := hB
  obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := ι) 1 one_pos B (Covered.bounded hcov)
  have hcont : Continuous (ofEnergy F) := continuous_ofEnergy hF
  have h0 : ∀ E, E ∉ Set.Icc a b → F E = 0 := fun E hE => by
    by_contra hne
    exact hE (hF.2.1 (subset_tsupport F (Function.mem_support.2 hne)))
  set m₀ := Real.exp (-(b + 1)) with hm₀
  have hm₀0 : 0 < m₀ := Real.exp_pos _
  let g : ℝ → ℝ := fun x => ofEnergy F x / max x m₀
  have hg : Continuous g := hcont.div (continuous_id.max continuous_const) fun x => (lt_of_lt_of_le hm₀0 (le_max_right _ _)).ne'
  have hgx : (fun x => g x * x) = ofEnergy F := by
    funext x
    change ofEnergy F x / max x m₀ * x = ofEnergy F x
    by_cases hx : m₀ ≤ x
    · rw [max_eq_left hx, div_mul_cancel₀ _ (hm₀0.trans_le hx).ne']
    · have h1 : ofEnergy F x = 0 := by
        unfold ofEnergy
        split_ifs with hx0
        · rfl
        · refine h0 _ fun h2 => hx ?_
          have h3 : -(b + 1) ≤ Real.log x := by linarith [h2.2]
          exact (Real.le_log_iff_exp_le (not_le.1 hx0)).1 h3
      rw [h1, zero_div, zero_mul]
  have e : Em.emb ι (fc g (T.stepH ι) (Q f)) = funOf F (S.Kheat ω fun _ : ι => 1) f := by
    rw [emb_fc Em hlat hω hg, hQ, hf]
    have h1 := fc_mul (A := S.Kheat ω fun _ : ι => 1) hg continuous_id f
    have h2 : fc (fun x => id x) (S.Kheat ω fun _ : ι => 1) = S.Kheat ω fun _ : ι => 1 := fc_id hpos
    rw [h2] at h1
    rw [h1]
    exact congrArg (fun G : ℝ → ℝ => fc G (S.Kheat ω fun _ : ι => 1) f) hgx
  refine ⟨_, e, fun h hh hz => ?_, ?_⟩
  · have h1 : Em.emb ι (fc h (T.stepH ι) (fc g (T.stepH ι) (Q f))) = 0 := by
      rw [emb_fc Em hlat hω hh, e]
      have h2 : EnergiesIn (S.Kheat ω fun _ : ι => 1) (Set.Icc a b) (fc (ofEnergy F) (S.Kheat ω fun _ : ι => 1) f) := by
        refine energiesIn_fc hpos Kheat_one_norm hcont (by unfold ofEnergy; exact if_pos le_rfl) (fun E _ hE => ?_) f
        unfold ofEnergy
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg]
        exact h0 E hE
      exact h2 h hh hz
    exact (Em.emb ι).injective (h1.trans (map_zero _).symm)
  · rw [← (Em.emb ι).norm_map, e]
    refine (norm_fc_le hpos Kheat_one_norm zero_le_one (fun x _ => ?_) f).trans_eq (one_mul _)
    unfold ofEnergy
    split_ifs
    · simp
    · rw [abs_of_nonneg (h01 _).1]
      exact (h01 _).2

end

end IsingCompleteness.Mot
