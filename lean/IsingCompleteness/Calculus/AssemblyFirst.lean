-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyAdj

/-!
# The first step, and states as sums of states that are good for one grid
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-! ### The first step -/

section ap
variable {Λ d e : ℝ}

theorem first_eq (h : IsCut P.m P.Y Λ d e 𝒟.φ₁) {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : 𝒟.first Em B x = cutH T 𝒟.φ₁ ι (Em.back ι (S.KE ω B (Em.emb ι x))) :=
  ecut_occ P.m_pos h (Em.back ι (S.KE ω B (Em.emb ι x)))

theorem first_bd (h : IsCut P.m P.Y Λ d e 𝒟.φ₁) {I : Idx} (B : Reg I) (w : I.W) (x : T.HH (I.ι w)) : ‖𝒟.first Em (B w) x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, first_eq Em 𝒟 h]
  refine (cutH_norm_le h _).trans ((back_norm_le Em _).trans ((KE_apply_le _ _).trans ?_))
  exact ((Em.emb _).norm_map x).le

theorem first_ap (h : IsCut P.m P.Y Λ d e 𝒟.φ₁) {I : Idx} (B : Reg I) (v : T.Fam I) (w : I.W) :
    famMap T (fun w => 𝒟.first Em (B w)) v w = cutH T 𝒟.φ₁ (I.ι w) (Em.back _ (S.KE ω (B w) (Em.emb _ (v w)))) := by
  rw [famMap_ap _ zero_le_one (first_bd Em 𝒟 h B), first_eq Em 𝒟 h]

theorem first_norm_le (h : IsCut P.m P.Y Λ d e 𝒟.φ₁) {I : Idx} (B : Reg I) (v : T.Fam I) : ‖famMap T (fun w => 𝒟.first Em (B w)) v‖ ≤ ‖v‖ := by
  have := famMap_norm_le (T := T) (I := I) _ zero_le_one (first_bd Em 𝒟 h B) v
  rwa [one_mul] at this

end ap

theorem _root_.IsingCompleteness.IsCell.balls {I : Idx} {L : ℝ} {B : Reg I} (h : IsCell L B) (hL : 0 ≤ L) (w : I.W) : InBalls (Rb L) (B w) := by
  obtain ⟨z, hz⟩ := h w
  refine InBalls.mono (A := B w) ⟨z, hz⟩ subset_rfl (Real.exp_le_exp.2 ?_)
  have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
  linarith

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- **The first step** makes a state near the regions from every vector. -/
theorem first_at : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (v : T.Fam I), (∀ w, InBalls (R₃ L) (B w)) →
    IsState Em (1 / 2) L (101 / 100 * P.Y) ‖v‖ (B.nbhd (L ^ (1 / 4 : ℝ))) (famMap T (fun w => 𝒟.first Em (B w)) v) := by
  have hm := P.m_pos
  filter_upwards [good_φ₁ 𝒟, ql_at (ω := ω) T hIn.lattice hω P.m P.Y hm P.Y_large P.n₀, eventually_ge_atTop 1] with L hφ hQ hL1 I B v hB
  obtain ⟨Λ, hΛ, hψ, hd, hde, he⟩ := hφ
  have he0 : 0 ≤ 101 / 100 * P.Y := by linarith
  have hR3R : R₃ L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := by
    have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
    exact Real.exp_le_exp.2 (by linarith)
  have hs4 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hv3 := sqLe_norm v
  refine isState_mk Em (fun w => by rw [first_ap Em 𝒟 hψ]; exact cutH_occupied hψ hm _) (fun w => by rw [first_ap Em 𝒟 hψ]; exact cutH_energies hψ hm he0 _)
    (hv3.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl) ((hv3.smul (Real.exp_pos (-(L ^ (1 / 12 : ℝ)))).le).mono (fun w => ⟨out_nonneg _ _, ?_⟩) ?_)
  · rw [famMap_ap _ zero_le_one (first_bd Em 𝒟 hψ B)]
    exact (first_bd Em 𝒟 hψ B w _).trans_eq (one_mul _)
  · rw [first_ap Em 𝒟 hψ]
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · refine (out_mono (nbhd_mono hs4 subset_rfl) _).trans ((out_cutH_back hQ hw hψ ⟨Λ, _, _, hΛ, hψ⟩ Em hIn hω hm ((hB w).mono subset_rfl hR3R) _).trans ?_)
      rw [out_KE_self, add_zero]
      refine mul_le_mul_of_nonneg_left ((KE_apply_le _ _).trans_eq ((Em.emb _).norm_map _)) (Real.exp_pos _).le
    · rw [cutH_many hm hmT hψ (n₀_many P he hw) he0, map_zero]
      unfold out; rw [map_zero, sub_zero, norm_zero]; positivity
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
    have h1 : L ^ (1 / 20 : ℝ) ≤ L ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
    linarith

omit hIn hω in
/-- The first step changes states near the regions by an exponentially small part. -/
theorem first_sub {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), Y' ≤ 201 / 200 * P.Y → IsState Em c L Y' q B v →
    ‖famMap T (fun w => 𝒟.first Em (B w)) v - v‖ ≤ q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) := by
  have hm := P.m_pos
  filter_upwards [good_φ₁ 𝒟, exp_abs 3 hc] with L hφ habs I B v Y' q hY hv
  obtain ⟨Λ, hΛ, hψ, hd, hde, he⟩ := hφ
  obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hv
  refine norm_le_of_sqLe ((hv4.add (hvu.smul zero_le_two)).mono (fun w => ⟨norm_nonneg _, ?_⟩) ?_)
  · rw [lp.coeFn_sub, Pi.sub_apply, first_ap Em 𝒟 hψ]
    have e : cutH T 𝒟.φ₁ (I.ι w) (Em.back _ (S.KE ω (B w) (Em.emb _ (v w)))) - v w =
        cutH T 𝒟.φ₁ (I.ι w) (Em.back _ (S.KE ω (B w) (Em.emb _ (v w)) - Em.emb _ (v w))) + (cutH T 𝒟.φ₁ (I.ι w) (v w) - v w) := by
      rw [map_sub, map_sub, back_emb]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (cutH_sub_le hm hmT hψ hd hY (v w) (u w) (hv1 w) (hu w)))
    refine (cutH_norm_le hψ _).trans ((back_norm_le Em _).trans ?_)
    rw [norm_sub_rev]; exact le_rfl
  · have h1 : 0 ≤ q := hv3.1
    have h2 := Real.exp_pos (-(L ^ (1 / 12 : ℝ)))
    calc q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) + 2 * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ≤ q * (3 * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) + Real.exp (-(L ^ (1 / 12 : ℝ))))) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left habs h1

/-! ### Energies below the gap -/

section low
variable {ι : Type} [Fintype ι]

omit hIn hω hmT in
theorem stepH_of_empty [IsEmpty ι] : T.stepH ι = 1 := by
  unfold ScalingLimit.stepH
  have : (fun _ : ι => T.heat 1) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => isEmptyElim i
  rw [this, HT.map_id]; rfl

omit hIn hω hmT in
theorem energies_of_empty [IsEmpty ι] {e : ℝ} (he : 0 ≤ e) (x : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic e) x := by
  intro g hg h0
  have h2 : g 1 = 0 := by simpa using h0 0 he
  rw [stepH_of_empty, cfc_apply_one, h2, map_zero]; rfl

omit hIn hω hmT in
/-- Occupied vectors have no energies below the gap, and there are no negative energies. -/
theorem low_zero {Y' : ℝ} (hY : Y' < T.m) (h : Nonempty ι ∨ Y' < 0) (x : T.HH ι) (hx : EnergiesIn (T.stepH ι) (Set.Iic Y') x) : T.occ x = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hY0 : Y' < 0 := by
      rcases h with h | h
      · exact absurd h (not_nonempty_iff.2 hι)
      · exact h
    have h3 : 1 < Real.exp (-Y') := Real.one_lt_exp_iff.2 (by linarith)
    have h2 := hx (fun t => max 0 (Real.exp (-Y') - t)) (by fun_prop) (fun E hE => max_eq_left (by
      have : Real.exp (-Y') ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg hE)
      linarith))
    rw [stepH_of_empty, cfc_apply_one, max_eq_right (by linarith), Algebra.algebraMap_eq_smul_one] at h2
    have h4 : (Real.exp (-Y') - 1) • x = 0 := h2
    rcases smul_eq_zero.1 h4 with h5 | h5
    · linarith
    · rw [h5, map_zero]
  · set r := Real.exp (-T.m) with hr
    set r' := Real.exp (-Y') with hr'
    have hrr : 0 < r' - r := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
    set g : ℝ → ℝ := fun t => max 0 (min 1 ((r' - t) / (r' - r))) with hg
    have hgc : Continuous g := continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
    have hgc' : Continuous fun t => 1 - g t := continuous_const.sub hgc
    have h1 : cfc g (T.stepH ι) x = 0 := hx g hgc fun E hE => by
      have h4 : r' ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg hE)
      exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hrr.le))
    have h2 : cfc (fun t => 1 - g t) (T.stepH ι) (T.occ x) = 0 := occ_gap _ hgc' (fun t _ ht => by
      have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      have h4 : t ≤ r := ht.trans (Real.exp_le_exp.2 (by have := T.m_pos; nlinarith))
      have h5 : 1 ≤ (r' - t) / (r' - r) := by rw [le_div_iff₀ hrr]; linarith
      simp only [hg, min_eq_left h5, max_eq_right zero_le_one, sub_self]) x
    have h3 : cfc g (T.stepH ι) (T.occ x) = 0 := by rw [← occ_cfc g hgc x, h1, map_zero]
    have hsa := (stepH_pos (T := T) (ι := ι)).isSelfAdjoint
    have h4 := cfc_add (T.stepH ι) g (fun t => 1 - g t) hgc.continuousOn hgc'.continuousOn
    have h5 : (fun t => g t + (1 - g t)) = fun _ : ℝ => (1 : ℝ) := by funext t; ring
    rw [h5, cfc_const_one ℝ (T.stepH ι)] at h4
    calc T.occ x = (1 : T.HH ι →L[ℂ] T.HH ι) (T.occ x) := rfl
      _ = cfc g (T.stepH ι) (T.occ x) + cfc (fun t => 1 - g t) (T.stepH ι) (T.occ x) := by rw [h4]; rfl
      _ = 0 := by rw [h2, h3, add_zero]

end low

omit hIn hω hmT in
/-- A state with energies below the gap is a state in the components without factors, up to an exponentially small part. -/
theorem split_low {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (hY : Y' < T.m) (hv : IsState Em c L Y' q B v) :
    ∃ u : T.Fam I, ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ∀ (Y'' : ℝ) (X : Reg I), (0 ≤ Y' → 0 ≤ Y'') → IsState Em c L Y'' q X u := by
  classical
  obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (isState_iff Em).1 hv
  obtain ⟨u₀, hu₀⟩ := exists_fam (fun w => if IsEmpty (I.ι w) ∧ 0 ≤ Y' then v w else 0) (a := q) (hv3.mono (fun w => ⟨norm_nonneg _, by
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _⟩) le_rfl)
  refine ⟨u₀, norm_le_of_sqLe (hvu.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl), fun Y'' X hY'' => isState_mk Em (fun w => ?_) (fun w => ?_) (hv3.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)
    ((SqLe.zero (mul_nonneg hv3.1 (Real.exp_pos _).le)).mono (fun w => ⟨out_nonneg _ _, ?_⟩) le_rfl)⟩
  · rw [lp.coeFn_sub, Pi.sub_apply, hu₀]
    split_ifs with h
    · rw [sub_self, norm_zero]; exact norm_nonneg _
    · have h1 : T.occ (u w) = 0 := low_zero hY (by
        by_cases h2 : IsEmpty (I.ι w)
        · exact Or.inr (not_le.1 fun h3 => h ⟨h2, h3⟩)
        · exact Or.inl (not_isEmpty_iff.1 h2)) (u w) (hu w)
      have h2 : v w = T.occ (v w - u w) := by rw [map_sub, h1, sub_zero]; exact (hv1 w).symm
      rw [sub_zero]
      conv_lhs => rw [h2]
      exact occ_norm_le _
  · rw [hu₀]; split_ifs
    · exact hv1 w
    · exact map_zero _
  · rw [hu₀]; split_ifs with h
    · have := h.1; exact energies_of_empty (hY'' h.2) _
    · intro g _ _; exact map_zero _
  · rw [hu₀]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · rw [hu₀]; split_ifs with h
    · have := h.1; unfold out; rw [KE_of_empty, sub_self, norm_zero]
    · unfold out; rw [map_zero, map_zero, sub_zero, norm_zero]

/-- **Every state is a sum of states that are good for one grid each.** -/
theorem split_at_room {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q r : ℝ), (∀ w, InBalls (Rb L) (B w)) → r ≤ 2 * L ^ (1 / 4 : ℝ) → Y' ≤ 81 / 80 * P.Y → IsState Em c L Y' q (B.nbhd r) v →
    ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ))) ∧ ∀ j < P.grids, IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ))) (u j) ∧
      IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (B.nbhd (L ^ (1 / 4 : ℝ) + r)) (u j) ∧
        ∀ X : Reg I, IsState Em c L Y' q X v → IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (X.nbhd (L ^ (1 / 4 : ℝ))) (u j) := by
  have hm := P.m_pos
  have hYm := P.Y_large
  have hYp := P_Y_pos P
  have hcc : cc (cc c) ≤ cc c := cc_le (cc_pos hc)
  have hcc' : cc (cc c) ≤ c := hcc.trans (cc_le hc)
  obtain ⟨A₀, hA₀, hcut⟩ := exists_cut P.m P.Y hm hYm
  filter_upwards [parts_at Em 𝒟 hIn hω hmT hc, parts_good Em 𝒟 hIn hω hmT hc, rb_at, step_le, Real.tendsto_log_atTop.eventually_ge_atTop 100, ev_const A₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num),
    ev_log (A₀ * (8 / P.m)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)] with L hP hG hRb hst hlog e1 e2 I B v Y' q r hB hr hY hv
  obtain ⟨hL1, hs4, h43, h37, hs0⟩ := hst
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hq := ((isState_iff Em).1 hv).2.2.1.1
  have hlog0 : 0 < 8 * Real.log L := by linarith
  have h20 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have hexp : ∀ {a b : ℝ}, a ≤ b → q * Real.exp (-(b * L ^ (1 / 20 : ℝ))) ≤ q * Real.exp (-(a * L ^ (1 / 20 : ℝ))) := fun h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h h20))) hq
  set e := (1 + 1 / (8 * Real.log L)) * Y' with he
  have hw1 : 0 < 1 / (8 * Real.log L) := by positivity
  rcases lt_or_ge Y' P.m with hlow | hhigh
  · -- energies below the gap
    obtain ⟨u₀, hu, hu'⟩ := split_low Em (by rw [← hmT]; exact hlow) hv
    have hst : ∀ X : Reg I, IsState Em (cc (cc c)) L e (2 * q) X u₀ := fun X => (hu' e X (fun h0 => by positivity)).mono hL0 hcc' le_rfl (by linarith) fun _ => subset_rfl
    have hz : ∀ X : Reg I, IsState Em (cc (cc c)) L e (2 * q) X 0 := fun X => isState_zero Em (by positivity) X
    refine ⟨fun j => if j = 0 then u₀ else 0, ?_, fun j _ => ?_⟩
    · have : ∑ j ∈ Finset.range P.grids, (if j = 0 then u₀ else 0 : T.Fam I) = u₀ := by
        rw [Finset.sum_ite_eq' (Finset.range P.grids) 0 fun _ => u₀]
        exact ite_eq_left (Finset.mem_range.2 (by unfold CalcParam.grids; omega))
      rw [this]
      exact hu.trans (hexp hcc')
    · by_cases hj : j = 0
      · simp only [hj, ite_true]; exact ⟨hst _, hst _, fun _ _ => hst _⟩
      · simp only [ite_eq_right hj]; exact ⟨hz _, hz _, fun _ _ => hz _⟩
  · -- the parts with a cutoff just above the energies of the state
    set d := 1 / (8 * Real.log L) * Y' with hd
    have hY'0 : 0 < Y' := by linarith
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ P.Y / 100 := by
      have h1 : 1 / (8 * Real.log L) ≤ 1 / 800 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc d ≤ 1 / 800 * Y' := mul_le_mul_of_nonneg_right h1 hY'0.le
        _ ≤ _ := by linarith
    obtain ⟨ψ, hψ⟩ := hcut Y' d hhigh (by linarith) hd0 hd1
    have hed : Y' + d = e := by rw [he, hd]; ring
    rw [hed] at hψ
    have hgood : GoodCut P L ψ Y' e := by
      refine ⟨_, ?_, hψ, hhigh, by linarith, by linarith⟩
      have h1 : 1 / d ≤ 8 / P.m * Real.log L := by
        rw [hd, one_div, mul_inv, one_div, inv_inv, div_mul_eq_mul_div, le_div_iff₀ hm]
        have h2 : Y'⁻¹ * P.m ≤ 1 := by rw [inv_mul_le_iff₀ hY'0]; linarith
        calc 8 * Real.log L * Y'⁻¹ * P.m = 8 * Real.log L * (Y'⁻¹ * P.m) := by ring
          _ ≤ 8 * Real.log L * 1 := mul_le_mul_of_nonneg_left h2 hlog0.le
          _ = _ := mul_one _
      calc A₀ * (1 + 1 / d) ≤ A₀ * (1 + 8 / P.m * Real.log L) := by gcongr
        _ = A₀ + A₀ * (8 / P.m) * Real.log L := by ring
        _ ≤ _ := by linarith
    have hB3 : ∀ w, InBalls (R₃ L) (B.nbhd r w) := fun w => (InBalls.nbhd (s := r) (hB w)).mono subset_rfl (by linarith)
    have hv3 : IsState Em c L Y' q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) v := hv.mono hL0 le_rfl le_rfl le_rfl fun w => nbhd_mono (by linarith) subset_rfl
    refine ⟨fun j => gpF Em ψ (G₂ 𝒟 L) (G₂ 𝒟 L j) j v, (hP.sum I _ ψ _ _ (G₂ 𝒟 L) v Y' q (gridSets_two 𝒟 L) hgood hB3 le_rfl hv).trans (hexp hcc), fun j hj => ?_⟩
    have hgj := fun X : Reg I => hG L le_rfl I B X ψ Y' e 2 (1 / 10) (G₂ 𝒟 L) v j j Y' q hj.le hj.le hgood (by norm_num) (by norm_num) (by linarith) (fun w => (hB w).mono subset_rfl (by linarith)) le_rfl hv3
    refine ⟨(hgj B).1.mono hL0 le_rfl le_rfl (by linarith) fun w => Set.inter_subset_left, ((hgj _).2.2 hv).mono hL0 le_rfl le_rfl (by linarith) fun w => nbhd_nbhd _ _ _, fun X hX => ?_⟩
    exact ((hgj X).2.2 hX).mono hL0 le_rfl le_rfl (by linarith) fun _ => subset_rfl

/-- (with the standard region) **Every state is a sum of states that are good for one grid each.** -/
theorem split_at {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), (∀ w, InBalls (Rb L) (B w)) → Y' ≤ 81 / 80 * P.Y → IsState Em c L Y' q (B.nbhd (L ^ (1 / 4 : ℝ))) v →
    ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(cc (cc c) * L ^ (1 / 20 : ℝ))) ∧ ∀ j < P.grids, IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg (𝒟.grid L j) (fun w => 𝒟.near L j (B w)) (L ^ (1 / 3 : ℝ))) (u j) ∧
      IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (B.nbhd (2 * L ^ (1 / 4 : ℝ))) (u j) ∧
        ∀ X : Reg I, IsState Em c L Y' q X v → IsState Em (cc (cc c)) L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (X.nbhd (L ^ (1 / 4 : ℝ))) (u j) := by
  filter_upwards [split_at_room Em 𝒟 hIn hω hmT hc, eventually_ge_atTop 1] with L h hL1 I B v Y' q hB hY hv
  have hs : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  obtain ⟨u, hu, hu'⟩ := h I B v Y' q _ hB (by linarith) hY hv
  exact ⟨u, hu, fun j hj => ⟨(hu' j hj).1, by have h2 := (hu' j hj).2.1; rwa [← two_mul] at h2, (hu' j hj).2.2⟩⟩

end IsingCompleteness.Asm
