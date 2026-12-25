-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutGlue

/-!
# Structural and calculus lemmas for `uncut_localized`

Part 1 of the proof of `uncut_localized`:
- `uncutVec` and `uncut_cons_eq`: commuting `compP` with `tower` and `back`.
- `op_reg_eq_of_support`: exact region replacement when regions agree on supported components.
- `exists_cutoff_low`, `state_sub_compP_le`, `atom_approx_one`, `card_cells_inBalls`.
- `exists_glue_exp_wide`: quadrant decomposition wrapper around `exists_glue_exp`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter
open IsingCompleteness.Fin6.Tight

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- The uncut part pulled back along the adjoint tower: `W⁺ Π₁ W v`. -/
noncomputable def uncutVec (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) (ρs : List ℝ) (I : Idx) (B : Reg I) (v : T.Fam I) : T.Fam I :=
  𝒞.back Z C₃ ρs I B (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))

theorem uncutVec_nil (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) (I : Idx) (B : Reg I) (v : T.Fam I) :
    uncutVec 𝒞 Z C₃ [] I B v = v := by
  refine lp.ext (funext fun w => ?_)
  change compP T I (fun j => ¬ isCut (fun x => x) j) v w = v w
  exact compP_pos (fun h => h rfl) v

/-- **Exact region replacement**: if two cell regions agree on every component where `z` is nonzero, the operators agree on `z`. -/
theorem op_reg_eq_of_support (𝒞 : Calculus Em P) (K : ℕ → ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B₁ B₂ : Reg I) (Ψ : Sym I J) (A : ℝ) (z : T.Fam I),
      IsSym P K L A Ψ → IsCell L B₁ → IsCell L B₂ → Tame P 𝒞.r₀ L B₁ Ψ → Tame P 𝒞.r₀ L B₂ Ψ →
      (∀ w, z w ≠ 0 → B₁ w = B₂ w) → 𝒞.op L B₁ Ψ z = 𝒞.op L B₂ Ψ z := by
  obtain ⟨L₀, hcomp⟩ := 𝒞.component K
  refine ⟨L₀, fun L hL I J B₁ B₂ Ψ A z hΨ hB₁ hB₂ ht₁ ht₂ hz => lp.ext (funext fun x => ?_)⟩
  have h1 := ((famSingle_hasSum z).mapL (𝒞.op L B₁ Ψ)).mapL (evalF J x)
  have h2 := ((famSingle_hasSum z).mapL (𝒞.op L B₂ Ψ)).mapL (evalF J x)
  refine h1.unique (h2.congr_fun fun w => ?_)
  by_cases hw : z w = 0
  · simp [hw]
  · change 𝒞.op L B₁ Ψ (T.famSingle I w (z w)) x = 𝒞.op L B₂ Ψ (T.famSingle I w (z w)) x
    rw [hcomp L hL B₁ Ψ A w x (z w) hΨ hB₁ ht₁, hcomp L hL B₂ Ψ A w x (z w) hΨ hB₂ ht₂, hz w hw]

/-- Component locality of `𝒞.back`: component `w` of `W⁺ z` depends only on the components `j` with `orig j = w`. -/
theorem back_loc (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) (C₃ : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
      ∀ (z₁ z₂ : T.Fam (𝒞.tower Z C₃ ρs I B).J) (w : I.W),
        (∀ j, 𝒞.orig Z C₃ ρs I B j = w → z₁ j = z₂ j) →
        𝒞.back Z C₃ ρs I B z₁ w = 𝒞.back Z C₃ ρs I B z₂ w := by
  obtain ⟨K, hK⟩ := splitSym_isSym hZ
  obtain ⟨L₁, hloc⟩ := op_local 𝒞 K
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp (3 * |𝒞.r₀| + 1)
  obtain ⟨Lr, hLr3, hroom⟩ := exists_room 1
  have hr0 := 𝒞.r₀_pos
  refine ⟨max Lr (max L₁ (max Le |C₃|)), hLr3.trans (le_max_left _ _), fun M hM ρs => ?_⟩
  have hM1 : 1 ≤ M := by linarith [hLr3.trans ((le_max_left _ _).trans hM)]
  have hMsq : M ≤ M ^ 2 := le_self_pow₀ hM1 (by norm_num)
  induction ρs with
  | nil =>
    intro I B X _ _ z₁ z₂ w hw
    exact hw w rfl
  | cons ρ rest ih =>
    intro I B X hB hadm z₁ z₂ w hw
    obtain ⟨a1, -, a3, a4⟩ := hadm
    have hρM : M ≤ ρ := hMsq.trans a1
    have br : Lr ≤ ρ := ((le_max_left _ _).trans hM).trans hρM
    have b1 : L₁ ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans hM).trans hρM
    have be : Le ≤ ρ := (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM).trans hρM
    have b3 : |C₃| ≤ ρ := (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM).trans hρM
    have hρ1 : 1 ≤ ρ := by linarith [hLr3.trans br]
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨e1, e2, -⟩ := hroom ρ br
    have hcell : IsCell ρ B := hB.isCell (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)])
    have hcell₃ : IsCell ρ (splitReg C₃ ρ I) := (inBalls_split C₃ ρ I).isCell (by
      have e3 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e3]
      exact mul_le_mul (((le_abs_self _).trans b3).trans e1) e1 hρ0.le (Real.exp_pos _).le)
    set B' : Reg I.split := adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ
    have hcell' : IsCell ρ B' := hcell₃.mono fun x => Set.inter_subset_left
    have hta : Tame P 𝒞.r₀ ρ B' (Z.splitSym ρ I).adj := by
      refine tame_adj (s := 2 * (𝒞.r₀ * ρ)) (fun w' x n o t l h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B hcell ?_ B' fun x => Set.inter_subset_right
      have h2 := hLe ρ be
      rw [abs_of_pos hr0] at h2
      exact cell_room hρ1 h2
    have hsyma := (hK ρ ρ I hρ1 le_rfl).2.1
    change 𝒞.op ρ B' (Z.splitSym ρ I).adj (𝒞.back Z C₃ rest I.split (splitReg C₃ ρ I) z₁) w =
      𝒞.op ρ B' (Z.splitSym ρ I).adj (𝒞.back Z C₃ rest I.split (splitReg C₃ ρ I) z₂) w
    refine hloc ρ b1 B' (Z.splitSym ρ I).adj 1 hsyma hcell' hta w _ _ fun x => ?_
    by_cases hx : x.1 = w
    · left
      exact ih I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) a4 z₁ z₂ x fun j hj => hw j (by change (𝒞.orig Z C₃ rest I.split (splitReg C₃ ρ I) j).1 = w; rw [hj, hx])
    · right
      intro n t o l
      by_contra h0
      have h0' : Z.splitSym ρ I w x n o t l ≠ 0 := fun e => h0 (by simp [Sym.adj, e])
      exact hx (lab_of_ne h0').choose.symm

/-- `compP` commutes with `𝒞.back` along `𝒞.orig`. -/
theorem back_compP (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) (C₃ : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
      ∀ (p : I.W → Prop) (z : T.Fam (𝒞.tower Z C₃ ρs I B).J),
        𝒞.back Z C₃ ρs I B (compP T _ (fun j => p (𝒞.orig Z C₃ ρs I B j)) z) = compP T I p (𝒞.back Z C₃ ρs I B z) := by
  obtain ⟨L₀, hL₀, hloc⟩ := back_loc 𝒞 hZ C₃
  refine ⟨L₀, hL₀, fun M hM ρs I B X hB hadm p z => lp.ext (funext fun w => ?_)⟩
  by_cases hw : p w
  · rw [compP_pos hw]
    exact hloc M hM ρs I B X hB hadm _ z w fun j hj => compP_pos (by rw [hj]; exact hw) z
  · rw [compP_neg hw]
    have h1 := hloc M hM ρs I B X hB hadm (compP T _ (fun j => p (𝒞.orig Z C₃ ρs I B j)) z) 0 w
      fun j hj => compP_neg (p := fun k => p (𝒞.orig Z C₃ ρs I B k)) (by rw [hj]; exact hw) z
    rw [h1, map_zero]; rfl

/-- A component of `I.split` with a surjection to `I.ι x.1` has the same number of factors iff it lies in `Set.range unW`. -/
theorem mem_range_unW_iff {I : Idx} (x : I.split.W) (hsurj : ∀ i : I.ι x.1, ∃ f : I.split.ι x, f.1 = i) :
    Fintype.card (I.split.ι x) = Fintype.card (I.ι x.1) ↔ x ∈ Set.range (unW (I := I)) := by
  constructor
  · intro hcard
    have hge : ∀ i ∈ (Finset.univ : Finset (I.ι x.1)), 1 ≤ x.2.1 i := fun i _ => by
      obtain ⟨⟨i', j⟩, hi⟩ := hsurj i
      simp only at hi
      subst hi
      exact Nat.zero_lt_of_lt j.isLt
    have hsum : ∑ _i : I.ι x.1, 1 = ∑ i : I.ι x.1, x.2.1 i := by
      have e1 : Fintype.card (I.split.ι x) = ∑ i : I.ι x.1, x.2.1 i := by
        change Fintype.card (Σ i : I.ι x.1, Fin (x.2.1 i)) = _
        simp
      have e2 : Fintype.card (I.ι x.1) = ∑ _i : I.ι x.1, 1 := by simp
      exact e2.symm.trans (hcard.symm.trans e1)
    have h1 := (Finset.sum_eq_sum_iff_of_le hge).1 hsum
    obtain ⟨w, κ, pos⟩ := x
    have hκ : κ = fun _ => 1 := funext fun i => (h1 i (Finset.mem_univ i)).symm
    subst hκ
    refine ⟨⟨w, fun i => pos ⟨i, 0⟩⟩, ?_⟩
    unfold unW
    congr 1; congr 1
    funext ⟨i, j⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
  · rintro ⟨y, rfl⟩
    exact Fintype.card_congr (unE y).symm

/-- **Key structural commutation identity** for `uncutVec` on `ρ :: rest`. -/
theorem uncut_cons_eq (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) (C₃ : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρ : ℝ) (rest : List ℝ) (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → Adm C₃ M (ρ :: rest) X → ∀ (v : T.Fam I),
        uncutVec 𝒞 Z C₃ (ρ :: rest) I B v =
          𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj
            (compP T I.split (fun x => x ∈ Set.range unW)
              (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (𝒞.op ρ B (Z.splitSym ρ I) v))) := by
  obtain ⟨L₁, hL₁, hsplit⟩ := split_cutLike 𝒞 hZ
  obtain ⟨L₂, hL₂, horig⟩ := tower_orig 𝒞 hZ C₃
  obtain ⟨L₃, hL₃, hbcomp⟩ := back_compP 𝒞 hZ C₃
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), fun M hM ρ rest I B X hB hadm v => ?_⟩
  obtain ⟨a1, -, a3, a4⟩ := hadm
  have hM1 : 1 ≤ M := by linarith [hL₁.trans ((le_max_left _ _).trans hM)]
  have hρM : M ≤ ρ := (le_self_pow₀ hM1 (by norm_num)).trans a1
  have b1 : L₁ ≤ ρ := ((le_max_left _ _).trans hM).trans hρM
  have b2 : L₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b3 : L₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hcS := hsplit ρ b1 I B X hB a3
  obtain ⟨parW, hcW⟩ := horig M b2 rest I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) a4
  let S_v : T.Fam I.split := 𝒞.op ρ B (Z.splitSym ρ I) v
  let r_tw := 𝒞.tower Z C₃ rest I.split (splitReg C₃ ρ I)
  let orig_r := 𝒞.orig Z C₃ rest I.split (splitReg C₃ ρ I)
  let p_all : r_tw.J.W → Prop := fun j => ¬ isCut (𝒞.orig Z C₃ (ρ :: rest) I B) j
  let p_un : r_tw.J.W → Prop := fun j => orig_r j ∈ Set.range unW
  let p_r : r_tw.J.W → Prop := fun j => ¬ isCut orig_r j
  have hproj_pt : ∀ j : r_tw.J.W,
      compP T r_tw.J p_all (r_tw.map S_v) j =
      compP T r_tw.J p_un (compP T r_tw.J p_r (r_tw.map S_v)) j := fun j => by
    by_cases hw0 : r_tw.map S_v j = 0
    · have lhs0 : compP T r_tw.J p_all (r_tw.map S_v) j = 0 := by
        by_cases h1 : p_all j
        · exact (compP_pos h1 (r_tw.map S_v)).trans hw0
        · exact compP_neg h1 (r_tw.map S_v)
      have mid0 : compP T r_tw.J p_r (r_tw.map S_v) j = 0 := by
        by_cases h3 : p_r j
        · exact (compP_pos h3 (r_tw.map S_v)).trans hw0
        · exact compP_neg h3 (r_tw.map S_v)
      have rhs0 : compP T r_tw.J p_un (compP T r_tw.J p_r (r_tw.map S_v)) j = 0 := by
        by_cases h2 : p_un j
        · exact (compP_pos h2 (compP T r_tw.J p_r (r_tw.map S_v))).trans mid0
        · exact compP_neg h2 (compP T r_tw.J p_r (r_tw.map S_v))
      exact lhs0.trans rhs0.symm
    · have hsurjW : Function.Surjective (parW j) := hcW.surj S_v j hw0
      have hSv0 : S_v (orig_r j) ≠ 0 := fun e => hw0 (hcW.zero S_v j e)
      have hsurjS : Function.Surjective (fun f : I.split.ι (orig_r j) => f.1) := hcS.surj v (orig_r j) hSv0
      have hle1 : Fintype.card (I.split.ι (orig_r j)) ≤ Fintype.card (r_tw.J.ι j) := Fintype.card_le_of_surjective _ hsurjW
      have hle2 : Fintype.card (I.ι (orig_r j).1) ≤ Fintype.card (I.split.ι (orig_r j)) := Fintype.card_le_of_surjective _ hsurjS
      have hiff_un : Fintype.card (I.split.ι (orig_r j)) = Fintype.card (I.ι (orig_r j).1) ↔ orig_r j ∈ Set.range unW :=
        mem_range_unW_iff (orig_r j) fun i => hsurjS i
      have hiff : p_all j ↔ p_un j ∧ p_r j := by
        simp only [p_all, p_un, p_r, isCut]
        change ¬ (Fintype.card (r_tw.J.ι j) ≠ Fintype.card (I.ι (orig_r j).1)) ↔
          orig_r j ∈ Set.range unW ∧ ¬ (Fintype.card (r_tw.J.ι j) ≠ Fintype.card (I.split.ι (orig_r j)))
        rw [not_not, not_not, ← hiff_un]
        omega
      by_cases h1 : p_all j
      · obtain ⟨h2, h3⟩ := hiff.1 h1
        exact (compP_pos h1 (r_tw.map S_v)).trans
          ((compP_pos h3 (r_tw.map S_v)).symm.trans (compP_pos h2 (compP T r_tw.J p_r (r_tw.map S_v))).symm)
      · refine (compP_neg h1 (r_tw.map S_v)).trans ?_
        by_cases h2 : p_un j
        · have h3 : ¬ p_r j := fun h3 => h1 (hiff.2 ⟨h2, h3⟩)
          exact ((compP_pos h2 (compP T r_tw.J p_r (r_tw.map S_v))).trans (compP_neg h3 (r_tw.map S_v))).symm
        · exact (compP_neg h2 (compP T r_tw.J p_r (r_tw.map S_v))).symm
  have hproj : compP T r_tw.J p_all (r_tw.map S_v) =
      compP T r_tw.J p_un (compP T r_tw.J p_r (r_tw.map S_v)) := lp.ext (funext hproj_pt)
  unfold uncutVec
  change 𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj
      (𝒞.back Z C₃ rest I.split (splitReg C₃ ρ I) (compP T r_tw.J p_all (r_tw.map S_v))) = _
  rw [hproj]
  exact congrArg (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj)
    (hbcomp M b3 rest I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) a4 (fun x => x ∈ Set.range unW) _)

/-- Component locality and uniform norm bound for `uncutVec`. -/
theorem uncutVec_facts (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
      (∀ v : T.Fam I, ‖uncutVec 𝒞 Z C₃ ρs I B v‖ ≤ 4 * ‖v‖) ∧
      (∀ (v₁ v₂ : T.Fam I) (w : I.W), v₁ w = v₂ w → uncutVec 𝒞 Z C₃ ρs I B v₁ w = uncutVec 𝒞 Z C₃ ρs I B v₂ w) := by
  obtain ⟨D₁, L₁, hD₁, hL₁, htf⟩ := tower_facts 𝒞 hZ hC₃
  obtain ⟨D₂, L₂, hD₂, hL₂, htb⟩ := tower_back 𝒞 hZ hC₃
  obtain ⟨L₃, hL₃, horig⟩ := tower_orig 𝒞 hZ C₃
  obtain ⟨L₄, hL₄, hbloc⟩ := back_loc 𝒞 hZ C₃
  obtain ⟨L₅, hL₅, hsm⟩ := exists_small P (add_nonneg hD₁ hD₂) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨max (max L₁ L₂) (max L₃ (max L₄ L₅)), hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun M hM ρs I B X hB hadm => ?_⟩
  have b1 : L₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have b2 : L₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have b3 : L₃ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b4 : L₄ ≤ M := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have b5 : L₅ ≤ M := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  obtain ⟨s0, s1, -, -⟩ := (hsm M b5).2 C₃ ρs X hadm
  have h1 : ‖(𝒞.tower Z C₃ ρs I B).map‖ ≤ 2 :=
    (htf M b1 ρs I B X hB hadm).norm.trans (exp_half_le (((mul_le_mul_of_nonneg_right (by linarith) s0).trans s1).trans (by norm_num)))
  have h2 : ‖𝒞.back Z C₃ ρs I B‖ ≤ 2 :=
    (htb M b2 ρs I B X hB hadm).norm.trans (exp_half_le (((mul_le_mul_of_nonneg_right (by linarith) s0).trans s1).trans (by norm_num)))
  obtain ⟨par, hcut⟩ := horig M b3 ρs I B X hB hadm
  refine ⟨fun v => ?_, fun v₁ v₂ w hw => ?_⟩
  · unfold uncutVec
    have e1 := (𝒞.back Z C₃ ρs I B).le_of_opNorm_le h2 (compP T _ (fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v))
    have e2 := (norm_compP_le (p := fun j => ¬ isCut (𝒞.orig Z C₃ ρs I B) j) ((𝒞.tower Z C₃ ρs I B).map v)).trans ((𝒞.tower Z C₃ ρs I B).map.le_of_opNorm_le h1 v)
    linarith
  · refine hbloc M b4 ρs I B X hB hadm _ _ w fun j hj => ?_
    by_cases hc : ¬ isCut (𝒞.orig Z C₃ ρs I B) j
    · rw [compP_pos hc, compP_pos hc]
      exact hcut.loc v₁ v₂ j (by rw [hj]; exact hw)
    · rw [compP_neg hc, compP_neg hc]

/-! ### Low energy cutoff and state lemmas -/

/-- A low energy cutoff that fixes occupied vectors with energies at most `9 / 16 * Y` and vanishes above `5 / 8 * Y`. -/
theorem exists_cutoff_low (T : ScalingLimit S) {Y : ℝ} (hY : T.m ≤ Y) :
    ∃ (b₁ Λ₁ : ℝ) (φ₁ : ℝ → ℝ), Cutoff T (9 / 16 * Y) b₁ Λ₁ φ₁ ∧ b₁ ≤ 5 / 8 * Y := by
  have hm := T.m_pos
  obtain ⟨A₀, hA₀, h⟩ := Steps.exists_sharp T.m hm
  by_cases h1 : T.m ≤ 9 / 16 * Y
  · obtain ⟨φ₁, hφ₁, h01, hone⟩ := h (9 / 16 * Y) (1 / 10) h1 (by norm_num) (by norm_num)
    refine ⟨_, _, φ₁, ⟨hφ₁, ?_, by linarith, h01, fun ι _ _ y hy hE => Steps.funOf_id (by positivity) hφ₁ hone hy hE⟩, by linarith⟩
    rw [le_div_iff₀ (by norm_num)]; linarith
  · refine ⟨5 / 8 * Y, 1, fun _ => 0, ⟨⟨contDiff_const, ?_, fun k x => ?_⟩, le_rfl, by linarith, fun _ => ⟨le_rfl, zero_le_one⟩, fun ι _ hne y hy hE => ?_⟩, le_rfl⟩
    · have : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := by simp [tsupport]
      rw [this]; exact Set.empty_subset _
    · have h2 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by simp
      rw [h2, abs_zero]; positivity
    · have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast @Fintype.card_pos ι _ hne
      have h3 : y = 0 := Steps.eq_zero_of_energies hy hE (by nlinarith)
      rw [h3, map_zero]

/-- `IsState` may be widened to any region that contains `B w` wherever `v w ≠ 0`. -/
theorem IsState.widen_on {I : Idx} {c L Y' q : ℝ} {B B' : Reg I} {v : T.Fam I}
    (hv : IsState Em c L Y' q B v) (hB : ∀ w, v w ≠ 0 → B w ⊆ B' w) : IsState Em c L Y' q B' v := by
  have h1 : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w => by
    by_cases hw : v w = 0
    · simp [hw]
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_KE_le (hB w hw) _) 2
  have h2 : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h1 hv.summable
  exact ⟨hv.occupied, hv.energy, hv.norm, h2, (h2.tsum_le_tsum h1 hv.summable).trans hv.tail⟩

/-- Pulling a state on `adjReg` back to `un I` along `unProj`. -/
theorem IsState.unProj {I : Idx} {c L Y' q s C' : ℝ} {B : Reg I} {y : T.Fam I.split}
    (hω : (ω : Filter ℕ) ≤ atTop) (hy : IsState Em c L Y' q (adjReg B s C' L) y) :
    IsState Em c L Y' q (adjRegUn B s C' L) (Tight.unProj T I y) := by
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := (OG.isState_iff Em).1 hy
  have hout_le : ∀ x : (un I).W,
      OG.out (adjRegUn B s C' L x) (Em.emb _ (Tight.unProj T I y x)) ≤
      OG.out (adjReg B s C' L (unW x)) (Em.emb _ (y (unW x))) := fun x => by
    unfold OG.out
    rw [unProj_apply, ← renK_emb Em hω (unE x).symm]
    have hke : S.KE ω (adjRegUn B s C' L x) (renK S ω (unE x).symm (Em.emb _ (y (unW x)))) =
        renK S ω (unE x).symm (S.KE ω (adjReg B s C' L (unW x)) (Em.emb _ (y (unW x)))) := by
      have e1 := renK_KE S ω (unE x).symm (adjReg B s C' L (unW x)) (Em.emb _ (y (unW x)))
      have e2 : Clus.imgReg (unE x).symm (adjReg B s C' L (unW x)) = adjRegUn B s C' L x := by
        rw [← imgReg_adjRegUn B s C' L x, imgReg_symm]
      rwa [e2] at e1
    rw [hke, ← map_sub]
    exact renK_norm_le S ω (unE x).symm _
  refine (OG.isState_iff Em).2 ⟨fun x => ?_, ⟨Tight.unProj T I u, fun x => ?_, ?_⟩,
    (OG.sqLe_norm (Tight.unProj T I y)).mono (fun _ => ⟨norm_nonneg _, le_rfl⟩) ((unProj_norm_le T I y).trans hy.norm), ?_⟩
  · rw [unProj_apply]
    change T.occ (renH T (unE x).symm (y (unW x))) = _
    rw [← renH_occ, h1 (unW x)]
  · rw [unProj_apply]
    intro g hg h0
    rw [← renH_cfc (unE x).symm g hg, hu (unW x) g hg h0, map_zero]
  · refine ⟨hvu.1, fun s_fin => ?_⟩
    have heq : ∀ x : (un I).W, ‖Tight.unProj T I y x - Tight.unProj T I u x‖ ^ 2 = ‖y (unW x) - u (unW x)‖ ^ 2 := fun x => by
      rw [unProj_apply, unProj_apply, ← map_sub, (renH T (unE x).symm).norm_map]
    simp_rw [heq]
    have hs := hvu.2 (s_fin.map ⟨unW, unW_injective⟩)
    rwa [Finset.sum_map] at hs
  · refine ⟨h4.1, fun s_fin => (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (OG.out_nonneg _ _) (hout_le x) 2).trans ?_⟩
    have hs := h4.2 (s_fin.map ⟨unW, unW_injective⟩)
    rwa [Finset.sum_map] at hs

/-- Components of a state with more than `maxF P` factors or with an empty factor slice in `B` are exponentially small. -/
theorem state_sub_compP_le (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {I : Idx} {r L Y' q : ℝ} {B : Reg I} {v : T.Fam I}
    (hv : IsState Em r L Y' q B v) (hY : Y' < P.Y) (p : I.W → Prop)
    (hp : ∀ w, ¬ p w → maxF P < Fintype.card (I.ι w) ∨ ∃ i : I.ι w, ∀ pt : Plane, (i, pt) ∉ B w) :
    ‖v - compP T I p v‖ ≤ 2 * q * Real.exp (-(r * L ^ (1 / 20 : ℝ))) := by
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  obtain ⟨u, hu, hu'⟩ := hv.energy
  have hcomp : ∀ w, ¬ p w → ‖v w‖ ^ 2 ≤ ‖v w - u w‖ ^ 2 + ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w hnw => by
    rcases hp w hnw with hcard | ⟨i, hi⟩
    · have hu_occ : T.Occupied (T.occ (u w)) := occ_idem (u w)
      have hu_en : EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') (T.occ (u w)) :=
        energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ (hu w)
      have hlt : Y' < Fintype.card (I.ι w) * T.m := by
        have h1 : (maxF P : ℝ) + 1 ≤ Fintype.card (I.ι w) := by exact_mod_cast Nat.succ_le_of_lt hcard
        have h2 : P.Y / P.m ≤ maxF P := Nat.le_ceil _
        have h3 : P.Y ≤ maxF P * T.m := by rw [← hm, ← div_le_iff₀ P.m_pos]; exact h2
        have h4 : 0 < T.m := T.m_pos
        nlinarith
      have h0 : T.occ (u w) = 0 := Steps.eq_zero_of_energies hu_occ hu_en hlt
      have hv_occ : (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (v w) = v w := hv.occupied w
      have hv_eq : (v w : T.HH (I.ι w)) = (T.occ : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) ((v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w))) := by
        rw [map_sub, hv_occ, h0, sub_zero]
      have hle : ‖(v w : T.HH (I.ι w))‖ ≤ ‖(v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w))‖ := by
        conv_lhs => rw [hv_eq]
        exact norm_occ_le ((v w : T.HH (I.ι w)) - (u w : T.HH (I.ι w)))
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have hsub : B w ⊆ Spc.cpl ({i}ᶜ : Set (I.ι w)) := fun x hx hxi => hi x.2 (by
        have : x.1 = i := Set.mem_singleton_iff.1 hxi
        rw [← this]; exact hx)
      have hke0 : S.KE ω (B w) (Em.emb _ (v w)) = 0 := by
        rw [← OG.KE_left hsub, mean_zero Em hω (hv.occupied w) i, map_zero]
      have hle : ‖v w‖ = ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ := by
        rw [hke0, sub_zero, (Em.emb _).norm_map]
      rw [hle]
      exact le_add_of_nonneg_left (sq_nonneg _)
  refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
  have hsum1 : ∑ w ∈ s, ‖(v - compP T I p v) w‖ ^ 2 ≤ ∑ w ∈ s, (‖(v - u) w‖ ^ 2 + ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2) := by
    refine Finset.sum_le_sum fun w _ => ?_
    change ‖v w - compP T I p v w‖ ^ 2 ≤ ‖v w - u w‖ ^ 2 + _
    by_cases hw : p w
    · rw [compP_pos hw, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [compP_neg hw, sub_zero]
      exact hcomp w hw
  rw [Finset.sum_add_distrib] at hsum1
  have ha : ∑ w ∈ s, ‖(v - u) w‖ ^ 2 ≤ (q * Real.exp (-(r * L ^ (1 / 20 : ℝ)))) ^ 2 :=
    ((OG.sqLe_norm (v - u)).2 s).trans (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
  have hb : ∑ w ∈ s, ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 ≤ (q * Real.exp (-(r * L ^ (1 / 20 : ℝ)))) ^ 2 :=
    (hv.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans hv.tail
  nlinarith [sq_nonneg (q * Real.exp (-(r * L ^ (1 / 20 : ℝ))))]

/-- Single-component approximation by an atom. -/
theorem atom_approx_one {Y₁ b Λ K σ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ)
    {ι : Type} [Fintype ι] (hne : Nonempty ι) (z : ι → ℤ × ℤ) {B : Set (ι × Plane)} (hB : B ⊆ cellB K σ z)
    {x u : T.HH ι} (hx : T.Occupied x) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y₁) u) :
    ‖x - atom Em φ K σ z (Em.emb ι x)‖ ≤ 2 * ‖x - u‖ + ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖ := by
  have hu_occ : T.Occupied (T.occ u) := occ_idem u
  have hu_en : EnergiesIn (T.stepH ι) (Set.Iic Y₁) (T.occ u) :=
    energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ hu
  have hid : T.occ (funOf φ (T.stepH ι) u) = T.occ u := by
    change T.occ (cfc (ofEnergy φ) (T.stepH ι) u) = T.occ u
    rw [← occ_cfc]
    exact hφ.id ι hne (T.occ u) hu_occ hu_en
  have heq : x - atom Em φ K σ z (Em.emb ι x) =
      T.occ (x - u) + T.occ (funOf φ (T.stepH ι) (u - x)) +
      T.occ (funOf φ (T.stepH ι) (Em.back ι (Em.emb ι x - S.KE ω (cellB K σ z) (Em.emb ι x)))) := by
    rw [atom_apply, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, hid, show T.occ x = x from hx, OG.back_emb Em x]
    abel
  rw [heq]
  refine norm_add₃_le.trans ?_
  have n1 : ‖T.occ (x - u)‖ ≤ ‖x - u‖ := norm_occ_le _
  have n2 : ‖T.occ (funOf φ (T.stepH ι) (u - x))‖ ≤ ‖x - u‖ :=
    (norm_occ_le _).trans ((funOf_norm_le hφ.mem _ _).trans (by rw [norm_sub_rev]))
  have n3 : ‖T.occ (funOf φ (T.stepH ι) (Em.back ι (Em.emb ι x - S.KE ω (cellB K σ z) (Em.emb ι x))))‖ ≤
      ‖Em.emb ι x - S.KE ω B (Em.emb ι x)‖ :=
    (norm_occ_le _).trans ((funOf_norm_le hφ.mem _ _).trans ((OG.back_norm_le Em _).trans (norm_sub_KE_le hB _)))
  linarith

/-! ### Counting lattice points in balls -/

/-- Number of lattice tuples `a : ι → ℤ × ℤ` with `gridPt σ (a i)` within `R` of `ζ i`. -/
theorem card_cells_inBalls {ι : Type} [Fintype ι] {k₀ : ℕ} (hk : Fintype.card ι ≤ k₀)
    {σ R : ℝ} (hσ : 0 < σ) (_hR : 0 ≤ R) (ζ : ι → Plane) (N : Finset (ι → ℤ × ℤ))
    (hN : ∀ a ∈ N, ∀ i, dist (gridPt σ (a i)) (ζ i) ≤ R) :
    N.card ≤ ((2 * ⌈R / σ⌉₊ + 1) ^ 2) ^ k₀ := by
  classical
  set m : ℕ := ⌈R / σ⌉₊
  let box : ∀ i : ι, Finset (ℤ × ℤ) := fun i => nearZ m ((ζ i).1 / σ) ×ˢ nearZ m ((ζ i).2 / σ)
  have hsub : N ⊆ Fintype.piFinset box := fun a ha => Fintype.mem_piFinset.2 fun i => by
    have hd := hN a ha i
    unfold gridPt at hd
    rw [Prod.dist_eq] at hd
    have h1 : |(ζ i).1 / σ - (a i).1| ≤ m := by
      have e1 : (ζ i).1 / σ - (a i).1 = ((ζ i).1 - σ * (a i).1) / σ := by field_simp
      rw [e1, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
      have d1 : |(ζ i).1 - σ * (a i).1| ≤ R := by rw [← Real.dist_eq, dist_comm]; exact (le_max_left _ _).trans hd
      exact d1.trans ((div_le_iff₀ hσ).1 (Nat.le_ceil _))
    have h2 : |(ζ i).2 / σ - (a i).2| ≤ m := by
      have e2 : (ζ i).2 / σ - (a i).2 = ((ζ i).2 - σ * (a i).2) / σ := by field_simp
      rw [e2, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
      have d2 : |(ζ i).2 - σ * (a i).2| ≤ R := by rw [← Real.dist_eq, dist_comm]; exact (le_max_right _ _).trans hd
      exact d2.trans ((div_le_iff₀ hσ).1 (Nat.le_ceil _))
    exact Finset.mem_product.2 ⟨mem_nearZ h1, mem_nearZ h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have hbox : ∀ i : ι, (box i).card ≤ (2 * m + 1) ^ 2 := fun i => by
    show (nearZ m _ ×ˢ nearZ m _).card ≤ _
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (card_nearZ m _) (card_nearZ m _)
  refine (Finset.prod_le_pow_card Finset.univ _ ((2 * m + 1) ^ 2) fun i _ => hbox i).trans ?_
  rw [Finset.card_univ]
  exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) hk

/-- Exponential bound on `((2 * ⌈R / σ⌉₊ + 1) ^ 2) ^ k₀` when `R / σ ≤ exp (L ^ (1 / 300)) + K`. -/
theorem card_box_le_exp (k₀ : ℕ) (K : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ m : ℕ, (m : ℝ) ≤ Real.exp (L ^ (1 / 300 : ℝ)) + K + 1 →
      ((((2 * m + 1) ^ 2) ^ k₀ : ℕ) : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  have h1 : Tendsto (fun L : ℝ => L ^ (1 / 40 : ℝ) - (2 * k₀ : ℝ) * L ^ (1 / 300 : ℝ)) atTop atTop := by
    have e : ∀ L : ℝ, 0 < L → L ^ (1 / 40 : ℝ) - (2 * k₀ : ℝ) * L ^ (1 / 300 : ℝ) =
        L ^ (1 / 300 : ℝ) * (L ^ (1 / 40 - 1 / 300 : ℝ) - 2 * k₀) := fun L hL => by
      rw [mul_sub, ← Real.rpow_add hL]; ring_nf
    refine Tendsto.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL using (e L hL).symm) ?_
    exact (tendsto_rpow_atTop (by norm_num)).atTop_mul_atTop₀ ((tendsto_rpow_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (h1.eventually_ge_atTop ((2 * k₀ : ℝ) * Real.log (5 + 2 * |K|)))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (y := (1 / 300 : ℝ)) (by norm_num)).eventually_ge_atTop 0)
  refine ⟨max 3 (max L₁ L₂), le_max_left _ _, fun L hL m hm => ?_⟩
  have b1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have b2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have ha0 : 0 ≤ L ^ (1 / 300 : ℝ) := hL₂ L b2
  have hexp1 : 1 ≤ Real.exp (L ^ (1 / 300 : ℝ)) := Real.one_le_exp ha0
  have hbase : (2 * (m : ℝ) + 1) ≤ (5 + 2 * |K|) * Real.exp (L ^ (1 / 300 : ℝ)) := by
    have hKe : |K| ≤ |K| * Real.exp (L ^ (1 / 300 : ℝ)) := le_mul_of_one_le_right (abs_nonneg K) hexp1
    have hK : K ≤ |K| := le_abs_self K
    linarith
  have hpos : 0 < 5 + 2 * |K| := by positivity
  have hexp_eq : ((5 + 2 * |K|) * Real.exp (L ^ (1 / 300 : ℝ))) ^ (2 * k₀) =
      Real.exp ((2 * k₀ : ℝ) * Real.log (5 + 2 * |K|) + (2 * k₀ : ℝ) * L ^ (1 / 300 : ℝ)) := by
    symm
    rw [Real.exp_add]
    have e1 : (2 * (k₀ : ℝ)) * Real.log (5 + 2 * |K|) = ((2 * k₀ : ℕ) : ℝ) * Real.log (5 + 2 * |K|) := by push_cast; ring
    have e2 : (2 * (k₀ : ℝ)) * L ^ (1 / 300 : ℝ) = ((2 * k₀ : ℕ) : ℝ) * L ^ (1 / 300 : ℝ) := by push_cast; ring
    rw [e1, e2, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hpos, ← mul_pow]
  push_cast
  calc ((2 * (m : ℝ) + 1) ^ 2) ^ k₀ = (2 * (m : ℝ) + 1) ^ (2 * k₀) := by rw [← pow_mul]
    _ ≤ ((5 + 2 * |K|) * Real.exp (L ^ (1 / 300 : ℝ))) ^ (2 * k₀) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((2 * k₀ : ℝ) * Real.log (5 + 2 * |K|) + (2 * k₀ : ℝ) * L ^ (1 / 300 : ℝ)) := hexp_eq
    _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.exp_le_exp.2 (by linarith [hL₁ L b1])

/-! ### Quadrant wrapper for `exists_glue_exp` -/

/-- `(oneS Z ρ I).adj` is tame on `adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ` whenever `IsCell ρ B`. -/
theorem tame_oneS_adj {Z : Cut} (𝒞 : Calculus Em P) (C₃ : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ {I : Idx} (B : Reg I), IsCell ρ B →
      Tame P 𝒞.r₀ ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj := by
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp (3 * |𝒞.r₀| + 1)
  have hr0 := 𝒞.r₀_pos
  refine ⟨Le, hLe1, fun ρ hρ I B hB => ?_⟩
  have hρ1 : 1 ≤ ρ := hLe1.trans hρ
  have hroom : 𝒞.r₀ * ρ + 2 * (𝒞.r₀ * ρ) + Real.exp (2 * ρ ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * ρ ^ (1 / 100 : ℝ)) := by
    have h2 := hLe ρ hρ
    rw [abs_of_pos hr0] at h2
    exact cell_room hρ1 h2
  choose ζ hζ using hB
  refine ⟨ζ, fun x w n t o l _ h0 hin i => ?_⟩
  have h1 : oneS Z ρ I w x n o t l ≠ 0 := fun e => h0 (by simp [Sym.adj, e])
  obtain ⟨heq, -⟩ := oneS_eq h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 heq
  obtain rfl := eq_of_heq h2
  obtain ⟨y, ⟨-, y', hy', hd'⟩, hd⟩ := hin i
  have h3 : dist y' (ζ x.1 (o i)) ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := hζ x.1 hy'
  exact (dist_triangle4 _ y y' _).trans ((add_le_add (add_le_add hd hd') h3).trans hroom)

/-- The four quadrant centers around `z : Plane` at offset `h`. -/
def quadCenter (z : Plane) (h : ℝ) (s : Fin 4) : Plane :=
  ((if s.1 < 2 then z.1 - h else z.1 + h), (if s.1 % 2 = 0 then z.2 - h else z.2 + h))

/-- Quadrant index for `p : Plane` relative to `z : Plane`. -/
noncomputable def quadIdx (z p : Plane) : Fin 4 :=
  if p.1 ≤ z.1 then (if p.2 ≤ z.2 then 0 else 1) else (if p.2 ≤ z.2 then 2 else 3)

theorem dist_quadCenter_le {z p : Plane} {h : ℝ} (_hh : 0 ≤ h) (hd : dist p z ≤ 2 * h) :
    dist p (quadCenter z h (quadIdx z p)) ≤ h := by
  rw [Prod.dist_eq] at hd ⊢
  obtain ⟨d1, d2⟩ := max_le_iff.1 hd
  rw [Real.dist_eq] at d1 d2 ⊢
  rw [Real.dist_eq]
  obtain ⟨a1, a2⟩ := abs_le.1 d1
  obtain ⟨b1, b2⟩ := abs_le.1 d2
  unfold quadIdx quadCenter
  by_cases h1 : p.1 ≤ z.1 <;> by_cases h2 : p.2 ≤ z.2
  · simp only [ite_eq_left h1, ite_eq_left h2]
    exact max_le (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩) (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  · simp only [ite_eq_left h1, ite_eq_right h2]
    exact max_le (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩) (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  · simp only [ite_eq_right h1, ite_eq_left h2]
    exact max_le (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩) (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  · simp only [ite_eq_right h1, ite_eq_right h2]
    exact max_le (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩) (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)

/-- Embedding of factors into `Fin k₀` when `Fintype.card (I.ι w) ≤ k₀`. -/
noncomputable def quadEmb {I : Idx} {k₀ : ℕ} (w : I.W) (hk : Fintype.card (I.ι w) ≤ k₀) : I.ι w ↪ Fin k₀ :=
  (Fintype.equivFin (I.ι w)).toEmbedding.trans (Fin.castLEEmb hk)

open Classical in
/-- Quadrant assignment for a lattice point `a : I.ι w → ℤ × ℤ`. -/
noncomputable def quadOf {I : Idx} (k₀ : ℕ) (ρ : ℝ) (ζ : ∀ w : I.W, I.ι w → Plane) (w : I.W) (a : I.ι w → ℤ × ℤ) (j : Fin k₀) : Fin 4 :=
  if hk : Fintype.card (I.ι w) ≤ k₀ then
    if hi : ∃ i : I.ι w, quadEmb w hk i = j then quadIdx (ζ w hi.choose) (gridPt ρ (a hi.choose)) else 0
  else 0

theorem quadOf_apply {I : Idx} (k₀ : ℕ) (ρ : ℝ) (ζ : ∀ w : I.W, I.ι w → Plane) (w : I.W) (hk : Fintype.card (I.ι w) ≤ k₀)
    (a : I.ι w → ℤ × ℤ) (i : I.ι w) :
    quadOf k₀ ρ ζ w a (quadEmb w hk i) = quadIdx (ζ w i) (gridPt ρ (a i)) := by
  have hi : ∃ i' : I.ι w, quadEmb w hk i' = quadEmb w hk i := ⟨i, rfl⟩
  have heq : hi.choose = i := (quadEmb w hk).injective hi.choose_spec
  unfold quadOf
  rw [dite_eq_left hk, dite_eq_left hi, heq]

/-- Quadrant ball region for quadrant choice `s : Fin k₀ → Fin 4`. -/
noncomputable def quadReg {I : Idx} (k₀ : ℕ) (ζ : ∀ w : I.W, I.ι w → Plane) (h_half R_quad : ℝ) (s : Fin k₀ → Fin 4) : Reg I := fun w =>
  if hk : Fintype.card (I.ι w) ≤ k₀ then
    balls (fun i => quadCenter (ζ w i) h_half (s (quadEmb w hk i))) (fun _ => R_quad)
  else ∅

set_option maxHeartbeats 400000 in
/-- **GLUE for exponentially many cells with wide margin `2 * C₃ * ρ`**: decomposes `N` into `4 ^ k₀` quadrants so each piece fits inside balls of radius `≤ exp (ρ ^ (1 / 300))` and satisfies `exists_glue_exp`. -/
theorem exists_glue_exp_wide (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 3 / 4 * P.Y) (K₂ : ℝ) (hK₂ : 1 ≤ K₂) (k₀ : ℕ) :
    ∃ (Cg L₀ : ℝ), 0 ≤ Cg ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (U : T.Fam (un I)) (Y' q η : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y → 0 ≤ η →
        IsState Em r ρ Y' q (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
        (∀ w a, a ∉ N w → U ⟨w, a⟩ = 0) →
        (∀ w, (N w).Nonempty → Fintype.card (I.ι w) ≤ k₀) →
        (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
        (∀ w, ∀ a ∈ N w, ∀ i, ∃ y, (i, y) ∈ B w ∧ dist (gridPt ρ (a i)) y ≤ 2 * C₃ * ρ) →
        (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
        ‖G‖ ≤ q →
        IsSum N (atomF Em hφ K₂ ρ I G) F →
        ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
          ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
            Cg * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := by
  classical
  have hr0 := 𝒞.r₀_pos
  obtain ⟨Cg₀, L₁, hCg₀, hL₁, hglue⟩ := exists_glue_exp 𝒞 hIn hω hm hZ hC₃ hr hφ hb K₂ hK₂
  obtain ⟨K_one, hK_one⟩ := exists_one_consts hZ
  obtain ⟨Cr₁, L₂, hreg⟩ := 𝒞.region K_one r hr 1
  obtain ⟨L₃, htdiag⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₄, hL₄, htone⟩ := tame_oneS_adj (Z := Z) 𝒞 C₃
  obtain ⟨L₅, hloc_op⟩ := op_local 𝒞 K_one
  obtain ⟨L₆, hL₆, hroom⟩ := exists_room 1
  have hquad_ev : ∀ᶠ ρ : ℝ in atTop, 4 * |C₃| * ρ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 300).comp (tendsto_rpow_atTop (y := (1 / 300 : ℝ)) (by norm_num))).const_mul (4 * |C₃|)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds one_pos), eventually_ge_atTop (0 : ℝ)] with ρ h2 hρ0
    simp only [Function.comp_apply] at h2
    have e : (ρ ^ (1 / 300 : ℝ)) ^ (300 : ℕ) = ρ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0]; norm_num
    rw [e, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_one (Real.exp_pos _)] at h2
    exact h2.le
  obtain ⟨L₇, hL₇⟩ := eventually_atTop.1 hquad_ev
  obtain ⟨A_bes, L₈, hA_bes, hL₈, hbes⟩ := exists_atoms_le Em hIn hω hφ (by linarith : (0 : ℝ) ≤ K₂)
  let M_q : ℝ := ((4 ^ k₀ : ℕ) : ℝ)
  let C_tot : ℝ := M_q * (Cg₀ * (1 + |Cr₁|) + |Cr₁| + 1)
  let L₀ : ℝ := max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) (max (max L₇ L₈) |C₃|))
  refine ⟨C_tot, L₀, by positivity, hL₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun ρ hρ I B X hB hX U Y' q η N G F hY'0 hY' hη0 hU hU0 hNk hNcard hNdist hG0 hGq hF hD => ?_⟩
  have a1 := (le_max_left _ _).trans hρ
  have a2 := (le_max_right _ _).trans hρ
  have b1 : L₁ ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans a1
  have b2 : L₂ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans a1
  have b3 : L₃ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans a1
  have b4 : L₄ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans a1
  have b5 : L₅ ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans a2
  have b6 : L₆ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans a2
  have b7 : L₇ ≤ ρ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans a2
  have b8 : L₈ ≤ ρ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans a2
  have bC₃ : |C₃| ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans a2
  have hρ1 : 1 ≤ ρ := by linarith [hL₁.trans b1]
  have hρ0 : 0 < ρ := by linarith
  have hC₃0 : 0 ≤ C₃ := by linarith [hZ.C_ge]
  have hq0 : 0 ≤ q := (norm_nonneg U).trans hU.norm
  obtain ⟨e1, e2, -⟩ := hroom ρ b6
  have hC₃e : C₃ * ρ ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) := by
    have e3 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    exact mul_le_mul (((le_abs_self _).trans bC₃).trans e1) e1 hρ0.le (Real.exp_pos _).le
  have hB_cell : IsCell ρ B := hB.isCell (hX.trans (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)]))
  set X₁ : ℝ := max X 0
  have hX₁0 : 0 ≤ X₁ := le_max_right _ _
  have hX₁e : X₁ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) := max_le hX (Real.exp_pos _).le
  choose ζ hζ using hB
  set h_half : ℝ := (X₁ + 2 * C₃ * ρ) / 2
  have hh0 : 0 ≤ h_half := by positivity
  set R_quad : ℝ := h_half + C₃ * ρ
  have hR_quad_e : R_quad ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) := by
    have h4 : 4 * C₃ * ρ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) := by
      have := hL₇ ρ b7; rwa [abs_of_nonneg hC₃0] at this
    have e_rq : R_quad = X₁ / 2 + 2 * C₃ * ρ := by simp only [R_quad, h_half]; ring
    rw [e_rq]; linarith
  -- opaque handles for the quadrant slices so `whnf` never unfolds them
  obtain ⟨q_of, hq_of⟩ : ∃ q_of, q_of = quadOf k₀ ρ ζ := ⟨_, rfl⟩
  obtain ⟨N_s, hNs_def⟩ : ∃ N_s : (Fin k₀ → Fin 4) → ∀ w : I.W, Finset (I.ι w → ℤ × ℤ),
      N_s = fun s w => (N w).filter fun a => q_of w a = s := ⟨_, rfl⟩
  obtain ⟨B_s, hBs_def⟩ : ∃ B_s : (Fin k₀ → Fin 4) → Reg I,
      B_s = quadReg k₀ ζ h_half R_quad := ⟨_, rfl⟩
  have hNs_mem : ∀ s w a, a ∈ N_s s w ↔ a ∈ N w ∧ q_of w a = s := fun s w a => by
    rw [hNs_def]; exact Finset.mem_filter
  have hNs_sub : ∀ s w, N_s s w ⊆ N w := fun s w a ha => ((hNs_mem s w a).1 ha).1
  have hB_s_balls : ∀ s, InBalls R_quad (B_s s) := fun s w => by
    rw [hBs_def]; unfold quadReg
    split_ifs with hk
    · exact ⟨fun i => quadCenter (ζ w i) h_half (s (quadEmb w hk i)), fun _ hx => hx⟩
    · exact ⟨fun _ => 0, Set.empty_subset _⟩
  have hBs_cell : ∀ s, IsCell ρ (B_s s) := fun s => (hB_s_balls s).isCell (hR_quad_e.trans (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)]))
  have hR1_cell : IsCell ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) := isCell_adjRegUn B _ C₃ ρ hC₃e
  have hR2_cell : ∀ s, IsCell ρ (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) := fun s => isCell_adjRegUn (B_s s) _ C₃ ρ hC₃e
  have hcell_sub : ∀ s w, ∀ a ∈ N_s s w, cellB C₃ ρ a ⊆ B_s s w := fun s w a ha => by
    obtain ⟨haN, has⟩ := (hNs_mem s w a).1 ha
    have hk : Fintype.card (I.ι w) ≤ k₀ := hNk w ⟨a, haN⟩
    rw [hBs_def]; unfold quadReg; rw [dite_eq_left hk]
    intro ⟨i, pt⟩ hpt
    obtain ⟨y, hyB, hdy⟩ := hNdist w a haN i
    have hyζ : dist y (ζ w i) ≤ X₁ := (show dist y (ζ w i) ≤ X from hζ w hyB).trans (le_max_left _ _)
    have haζ : dist (gridPt ρ (a i)) (ζ w i) ≤ 2 * h_half :=
      (dist_triangle _ y _).trans ((add_le_add hdy hyζ).trans_eq (by simp only [h_half]; ring))
    have hqa : dist (gridPt ρ (a i)) (quadCenter (ζ w i) h_half (s (quadEmb w hk i))) ≤ h_half := by
      rw [← has, hq_of, quadOf_apply k₀ ρ ζ w hk a i]
      exact dist_quadCenter_le hh0 haζ
    exact (dist_triangle pt (gridPt ρ (a i)) _).trans ((add_le_add (show dist pt (gridPt ρ (a i)) ≤ C₃ * ρ from hpt) hqa).trans_eq (by simp only [R_quad]; ring))
  -- sub-families for each `s`
  obtain ⟨U_s, hUs_def⟩ : ∃ U_s : (Fin k₀ → Fin 4) → T.Fam (un I),
      U_s = fun s => compP T (un I) (fun x => x.2 ∈ N_s s x.1) U := ⟨_, rfl⟩
  obtain ⟨G_s, hGs_def⟩ : ∃ G_s : (Fin k₀ → Fin 4) → KFam S ω (un I),
      G_s = fun s => lp.mapCLM 2 (fun x : (un I).W => if x.2 ∈ N_s s x.1 then ContinuousLinearMap.id ℂ (S.KK ω (I.ι x.1)) else 0)
        zero_le_one (fun x => by split_ifs <;> simp [ContinuousLinearMap.norm_id_le]) G := ⟨_, rfl⟩
  have hGs_apply : ∀ s (x : (un I).W), G_s s x = if x.2 ∈ N_s s x.1 then G x else 0 := fun s x => by
    rw [hGs_def]
    change (if x.2 ∈ N_s s x.1 then ContinuousLinearMap.id ℂ _ else 0) (G x) = _
    split_ifs <;> rfl
  have hGs_norm : ∀ s, ‖G_s s‖ ≤ q := fun s => by
    rw [hGs_def]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (lp.norm_mapCLM_le _ _ _ _) G).trans (by rw [one_mul]; exact hGq)
  choose F_s hFs _ using fun s => exists_sum Em hφ (by linarith : 0 ≤ A_bes) (fun ι _ => hbes ι ρ b8) (N_s s) (G_s s)
  -- sum decompositions `U = ∑ s, U_s s` and `F = ∑ s, F_s s`
  have hU_sum : U = ∑ s : Fin k₀ → Fin 4, U_s s := lp.ext (funext fun x => by
    obtain ⟨w, a⟩ := x
    have e : (∑ s : Fin k₀ → Fin 4, U_s s) ⟨w, a⟩ = ∑ s : Fin k₀ → Fin 4, U_s s ⟨w, a⟩ := map_sum (evalF (un I) ⟨w, a⟩) _ _
    rw [e]
    by_cases ha : a ∈ N w
    · rw [Finset.sum_eq_single (q_of w a)]
      · rw [hUs_def]
        exact (compP_pos (p := fun y : (un I).W => y.2 ∈ N_s (q_of w a) y.1) (j := ⟨w, a⟩) ((hNs_mem (q_of w a) w a).2 ⟨ha, rfl⟩) U).symm
      · intro s _ hs
        rw [hUs_def]
        exact compP_neg (p := fun y : (un I).W => y.2 ∈ N_s s y.1) (j := ⟨w, a⟩) (fun h => hs ((hNs_mem s w a).1 h).2.symm) U
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hU0 w a ha]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      rw [hUs_def]
      exact compP_neg (p := fun y : (un I).W => y.2 ∈ N_s s y.1) (j := ⟨w, a⟩) (fun h => ha ((hNs_mem s w a).1 h).1) U)
  have hF_sum : F = ∑ s : Fin k₀ → Fin 4, F_s s := lp.ext (funext fun w => by
    have e : (∑ s : Fin k₀ → Fin 4, F_s s) w = ∑ s : Fin k₀ → Fin 4, F_s s w := map_sum (evalF I w) _ _
    rw [e, hF w]
    change ∑ a ∈ N w, atom Em φ K₂ ρ a (G ⟨w, a⟩) = ∑ s : Fin k₀ → Fin 4, F_s s w
    have e2 : ∀ s : Fin k₀ → Fin 4, F_s s w = ∑ a ∈ N_s s w, atom Em φ K₂ ρ a (G ⟨w, a⟩) := fun s => by
      rw [hFs s w]
      change ∑ a ∈ N_s s w, atom Em φ K₂ ρ a (G_s s ⟨w, a⟩) = _
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hGs_apply]; simp only [ha, ↓reduceIte]
    simp_rw [e2, hNs_def]
    exact (Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (q_of w a)) _).symm)
  -- symbols & tameness
  obtain ⟨-, -, -, hone_adj, -, hfd_sym, -⟩ := hK_one ρ ρ I hρ1 le_rfl
  have htd1 := htdiag ρ b3 (un I) (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (fd Z ρ I) hR1_cell
  have hto1 := htone ρ b4 B hB_cell
  -- diagonal operator commutes with `compP` on `N_s s`
  have hop_diag_s : ∀ s, 𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s) =
      compP T (un I) (fun x => x.2 ∈ N_s s x.1) (𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U) := fun s => by
    refine lp.ext (funext fun x => ?_)
    by_cases hx : x.2 ∈ N_s s x.1
    · rw [compP_pos hx]
      refine hloc_op ρ b5 (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) 1 hfd_sym hR1_cell htd1 x (U_s s) U fun y => ?_
      by_cases hy : y = x
      · subst hy; left; rw [hUs_def]; exact compP_pos hx U
      · right; intro n o t l; unfold Sym.diag; exact dite_eq_right hy
    · rw [compP_neg hx]
      have h0 := hloc_op ρ b5 (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) 1 hfd_sym hR1_cell htd1 x (U_s s) 0 fun y => by
        by_cases hy : y = x
        · subst hy; left; rw [hUs_def]; exact compP_neg hx U
        · right; intro n o t l; unfold Sym.diag; exact dite_eq_right hy
      rw [h0, map_zero]; rfl
  -- estimate on each quadrant `s`
  have h_each : ∀ s : Fin k₀ → Fin 4,
      ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj (U_s s) - F_s s‖ ≤
      (Cg₀ * (1 + |Cr₁|) + |Cr₁| + 1) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := fun s => by
    have hUs_st1 : IsState Em r ρ Y' q (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (U_s s) := by
      rw [hUs_def]; exact IsState.compP hU _
    have hUs_st2 : IsState Em r ρ Y' q (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (U_s s) :=
      IsState.widen_on hUs_st1 fun x hne => by
        obtain ⟨w, a⟩ := x
        have ha : a ∈ N_s s w := by_contra fun ha => hne (by rw [hUs_def]; exact compP_neg (p := fun y : (un I).W => y.2 ∈ N_s s y.1) (j := ⟨w, a⟩) ha U)
        rintro y ⟨hy1, _⟩
        exact ⟨hy1, y.2, hcell_sub s w a ha hy1, by rw [dist_self]; positivity⟩
    have htd2 := htdiag ρ b3 (un I) (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (fd Z ρ I) (hR2_cell s)
    have hto2 := htone ρ b4 (B_s s) (hBs_cell s)
    -- region change on `Sym.diag (fd Z ρ I)`
    have hreg_d := hreg ρ b2 (un I) (un I) (Sym.diag (fd Z ρ I)) 1
      (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (U_s s) Y' q
      hfd_sym (hR2_cell s) hR1_cell htd2 htd1 (hY'.trans (by linarith [P.m_pos.trans_le P.Y_large])) hUs_st2 hUs_st1
    have hatom_s : atomF Em hφ K₂ ρ I (G_s s) = compP T (un I) (fun x => x.2 ∈ N_s s x.1) (atomF Em hφ K₂ ρ I G) :=
      lp.ext (funext fun x => by
        by_cases hx : x.2 ∈ N_s s x.1
        · rw [compP_pos hx, atomF_apply, atomF_apply, hGs_apply]; simp only [hx, ↓reduceIte]
        · rw [compP_neg hx, atomF_apply, hGs_apply]; simp only [hx, ↓reduceIte, map_zero])
    have hD_s1 : ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s) - atomF Em hφ K₂ ρ I (G_s s)‖ ≤ η * q := by
      rw [hop_diag_s s, hatom_s, ← map_sub]
      exact (norm_compP_le _).trans hD
    have hD_s2 : ‖𝒞.op ρ (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s) - atomF Em hφ K₂ ρ I (G_s s)‖ ≤
        (η + |Cr₁| * ρ ^ (-(1 : ℝ))) * q := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s)) _).trans ?_
      have hr' : Cr₁ * 1 * q * ρ ^ (-((1 : ℕ) : ℝ)) ≤ |Cr₁| * ρ ^ (-(1 : ℝ)) * q := by
        rw [Nat.cast_one]
        calc Cr₁ * 1 * q * ρ ^ (-(1 : ℝ)) = Cr₁ * ρ ^ (-(1 : ℝ)) * q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hρ0.le _)) hq0
      have h1_s := hreg_d.trans hr'
      calc ‖𝒞.op ρ (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s) -
              𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s)‖ +
            ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) (U_s s) - atomF Em hφ K₂ ρ I (G_s s)‖
          ≤ |Cr₁| * ρ ^ (-(1 : ℝ)) * q + η * q := add_le_add h1_s hD_s1
        _ = (η + |Cr₁| * ρ ^ (-(1 : ℝ))) * q := by ring
    have hnbhd_s : ∀ w, ∀ a ∈ N_s s w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B_s s w) := fun w a ha ⟨i, pt⟩ hpt => by
      have hgB : (i, gridPt ρ (a i)) ∈ B_s s w := hcell_sub s w a ha (show dist (gridPt ρ (a i)) (gridPt ρ (a i)) ≤ C₃ * ρ by rw [dist_self]; positivity)
      exact ⟨gridPt ρ (a i), hgB, (show dist pt (gridPt ρ (a i)) ≤ K₂ * ρ from hpt).trans (by linarith)⟩
    have hglue_s := hglue ρ b1 I (B_s s) R_quad (hB_s_balls s) hR_quad_e (U_s s) Y' q (η + |Cr₁| * ρ ^ (-(1 : ℝ)))
      (N_s s) (G_s s) (F_s s) hY'0 hY' (by positivity) hUs_st2
      (fun w => (Nat.cast_le.2 (Finset.card_le_card (hNs_sub s w))).trans (hNcard w))
      hnbhd_s (fun w a ha => by rw [hGs_apply]; simp only [ha, ↓reduceIte]) (hGs_norm s) (hFs s) hD_s2
    -- region change on `(oneS Z ρ I).adj`
    have hreg_o := hreg ρ b2 (un I) I (oneS Z ρ I).adj 1
      (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (U_s s) Y' q
      hone_adj hR1_cell (hR2_cell s) hto1 hto2 (hY'.trans (by linarith [P.m_pos.trans_le P.Y_large])) hUs_st1 hUs_st2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (𝒞.op ρ (adjRegUn (B_s s) (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj (U_s s)) _).trans ((add_le_add hreg_o hglue_s).trans ?_)
    -- power comparison: `ρ ^ (P.δ / 100 - 1) ≤ ρ ^ (-(P.δ / 16))` and `ρ ^ (-1) ≤ ρ ^ (-(P.δ / 16))`
    have hδ_pos := P.δ_pos
    have hδ1 : P.δ ≤ 1 := by
      have h8 := P.δ_small
      have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
        have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
        have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
        linarith only [h11]
      nlinarith only [h8, h9, hδ_pos]
    have hp1 : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 16)) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
    have hp2 : ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 16)) := by
      rw [← Real.rpow_add hρ0]
      exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
    have hp0 : 0 ≤ ρ ^ (-(P.δ / 16)) := Real.rpow_nonneg hρ0.le _
    have hp10 : 0 ≤ ρ ^ (-(1 : ℝ)) := Real.rpow_nonneg hρ0.le _
    have hp100 : 0 ≤ ρ ^ (P.δ / 100) := Real.rpow_nonneg hρ0.le _
    rw [Nat.cast_one]
    have t1 : Cr₁ * 1 * q * ρ ^ (-(1 : ℝ)) ≤ |Cr₁| * ρ ^ (-(P.δ / 16)) * q := by
      calc Cr₁ * 1 * q * ρ ^ (-(1 : ℝ)) = Cr₁ * ρ ^ (-(1 : ℝ)) * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hp1 hp10 (abs_nonneg _)) hq0
    have t2 : Cg₀ * (ρ ^ (P.δ / 100) * (η + |Cr₁| * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16))) * q ≤
        Cg₀ * (1 + |Cr₁|) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := by
      rw [mul_assoc Cg₀ (1 + |Cr₁|)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCg₀) hq0
      have m1 : |Cr₁| * (ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ))) ≤ |Cr₁| * ρ ^ (-(P.δ / 16)) :=
        mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)
      have m2 : 0 ≤ |Cr₁| * (ρ ^ (P.δ / 100) * η) := by positivity
      calc ρ ^ (P.δ / 100) * (η + |Cr₁| * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16))
          = ρ ^ (P.δ / 100) * η + |Cr₁| * (ρ ^ (P.δ / 100) * ρ ^ (-(1 : ℝ))) + ρ ^ (-(P.δ / 16)) + 0 := by ring
        _ ≤ ρ ^ (P.δ / 100) * η + |Cr₁| * ρ ^ (-(P.δ / 16)) + ρ ^ (-(P.δ / 16)) + |Cr₁| * (ρ ^ (P.δ / 100) * η) :=
            add_le_add (add_le_add (add_le_add le_rfl m1) le_rfl) m2
        _ = (1 + |Cr₁|) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) := by ring
    refine (add_le_add t1 t2).trans ?_
    have m2 : 0 ≤ |Cr₁| * (ρ ^ (P.δ / 100) * η) * q := by positivity
    have m3 : 0 ≤ (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := by positivity
    calc |Cr₁| * ρ ^ (-(P.δ / 16)) * q + Cg₀ * (1 + |Cr₁|) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q
        = Cg₀ * (1 + |Cr₁|) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q + |Cr₁| * ρ ^ (-(P.δ / 16)) * q + 0 + 0 := by ring
      _ ≤ Cg₀ * (1 + |Cr₁|) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q + |Cr₁| * ρ ^ (-(P.δ / 16)) * q +
            |Cr₁| * (ρ ^ (P.δ / 100) * η) * q + (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q :=
          add_le_add (add_le_add le_rfl m2) m3
      _ = (Cg₀ * (1 + |Cr₁|) + |Cr₁| + 1) * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q := by ring
  -- sum over all `4 ^ k₀` quadrants
  rw [hU_sum, hF_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => h_each s).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by simp only [C_tot, M_q]; ring)

end

end IsingCompleteness.Fin6
