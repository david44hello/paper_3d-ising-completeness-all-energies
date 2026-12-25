-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridComm

/-!
# The steps of the proof of `one_grid`

Energies below the gap; the choice of one collar out of many; the square sum over the collars for one component; the cells of the cutting; the numbers.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Energies below the gap -/

section low
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem stepH_empty {ι : Type} [Fintype ι] [IsEmpty ι] : T.stepH ι = 1 := by
  unfold ScalingLimit.stepH
  have : (fun _ : ι => T.heat 1) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => isEmptyElim i
  rw [this, HT.map_id]; rfl

theorem energies_empty {ι : Type} [Fintype ι] [IsEmpty ι] {e : ℝ} (he : 0 ≤ e) (x : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic e) x := by
  intro g _ h0
  have h2 : g 1 = 0 := by simpa using h0 0 he
  rw [stepH_empty, cfc_apply_one, h2, map_zero]; rfl

/-- There are no negative energies. -/
theorem low_empty {ι : Type} [Fintype ι] [IsEmpty ι] {Y' : ℝ} (hY : Y' < 0) (x : T.HH ι) (hx : EnergiesIn (T.stepH ι) (Set.Iic Y') x) : x = 0 := by
  have h1 : 1 < Real.exp (-Y') := Real.one_lt_exp_iff.2 (by linarith)
  have h2 := hx (fun t => max 0 (Real.exp (-Y') - t)) (by fun_prop) fun E hE => by
    have : Real.exp (-Y') ≤ Real.exp (-E) := Real.exp_le_exp.2 (by linarith [Set.mem_Iic.1 hE])
    exact max_eq_left (by linarith)
  rw [stepH_empty, cfc_apply_one, max_eq_right (by linarith)] at h2
  have h3 : ((Real.exp (-Y') - 1 : ℝ)) • x = 0 := h2
  exact (smul_eq_zero.1 h3).resolve_left (by linarith)

/-- Occupied vectors have energies above the gap. -/
theorem low_occ {ι : Type} [Fintype ι] [Nonempty ι] {Y' : ℝ} (hY : Y' < T.m) (x : T.HH ι) (hx : EnergiesIn (T.stepH ι) (Set.Iic Y') x) : T.occ x = 0 := by
  have hTm := T.m_pos
  set b := Real.exp (-T.m) with hb
  set b' := Real.exp (-Y') with hb'
  have hbb : b < b' := Real.exp_lt_exp.2 (by linarith)
  have hbd : 0 < b' - b := by linarith
  set g₁ : ℝ → ℝ := fun t => min 1 (max 0 ((b' - t) / (b' - b))) with hg₁
  have hc₁ : Continuous g₁ := by fun_prop
  have hc₂ : Continuous fun t => 1 - g₁ t := by fun_prop
  have k₁ : cfc g₁ (T.stepH ι) (T.occ x) = 0 := by
    rw [← occ_cfc g₁ hc₁, hx g₁ hc₁ fun E hE => ?_, map_zero]
    have h1 : b' ≤ Real.exp (-E) := Real.exp_le_exp.2 (by linarith [Set.mem_Iic.1 hE])
    have h2 : (b' - Real.exp (-E)) / (b' - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hbd.le
    simp only [hg₁]
    rw [max_eq_left h2, min_eq_right zero_le_one]
  have k₂ : cfc (fun t => 1 - g₁ t) (T.stepH ι) (T.occ x) = 0 := by
    refine occ_gap _ hc₂ (fun t _ ht => ?_) x
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h1 : t ≤ b := ht.trans (Real.exp_le_exp.2 (by nlinarith))
    have h2 : 1 ≤ (b' - t) / (b' - b) := (one_le_div hbd).2 (by linarith)
    simp only [hg₁]
    rw [max_eq_right (zero_le_one.trans h2), min_eq_left h2, sub_self]
  have hsa := (stepH_pos (T := T) (ι := ι)).isSelfAdjoint
  have k₃ : cfc (fun t => g₁ t + (1 - g₁ t)) (T.stepH ι) (T.occ x) = 0 := by
    rw [cfc_add (T.stepH ι) g₁ (fun t => 1 - g₁ t) hc₁.continuousOn hc₂.continuousOn, add_apply, k₁, k₂, add_zero]
  have e : (fun t => g₁ t + (1 - g₁ t)) = fun _ => (1 : ℝ) := by funext t; ring
  rw [e, cfc_const_one ℝ (T.stepH ι)] at k₃
  exact k₃

/-- A state, from bounds for the components. -/
theorem isState_mk {I : Idx} {c L e q : ℝ} {B : Reg I} {x : T.Fam I} (h1 : ∀ w, T.Occupied (x w)) (h2 : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic e) (x w)) (h3 : SqLe (fun w => ‖x w‖) q)
    (h4 : SqLe (fun w => out (B w) (Em.emb _ (x w))) (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) : IsState Em c L e q B x :=
  (isState_iff Em).2 ⟨h1, ⟨x, h2, (SqLe.zero (mul_nonneg h3.1 (Real.exp_pos _).le)).mono (fun w => ⟨norm_nonneg _, by rw [sub_self, norm_zero]⟩) le_rfl⟩, h3, h4⟩

theorem out_zero {ι : Type} [Fintype ι] (Z : Set (ι × Plane)) : out Z (0 : S.KK ω ι) = 0 := by unfold out; rw [map_zero, sub_zero, norm_zero]

/-- **States with energies below the gap** are close to a state that lives on every region, because only the components without factors matter. -/
theorem low_state {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (hY : Y' < T.m) (h : IsState Em c L Y' q B v) :
    ∃ u : T.Fam I, (∀ (c' q' e : ℝ) (B' : Reg I), q ≤ q' → (0 ≤ Y' → 0 ≤ e) → IsState Em c' L e q' B' u) ∧ ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  classical
  obtain ⟨hv1, ⟨x, hx, hvx⟩, hv3, -⟩ := (isState_iff Em).1 h
  set y : ∀ w, T.HH (I.ι w) := fun w => if IsEmpty (I.ι w) ∧ 0 ≤ Y' then v w else 0 with hy
  have hyn : SqLe (fun w => ‖y w‖) q := hv3.mono (fun w => ⟨norm_nonneg _, by
    simp only [hy]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _⟩) le_rfl
  obtain ⟨u, hu⟩ := exists_fam y hyn
  refine ⟨u, fun c' q' e B' hq he => isState_mk Em (fun w => ?_) (fun w => ?_) (hyn.mono (fun w => ⟨norm_nonneg _, by rw [hu]⟩) hq)
    ((SqLe.zero (mul_nonneg (hv3.1.trans hq) (Real.exp_pos _).le)).mono (fun w => ⟨out_nonneg _ _, ?_⟩) le_rfl), norm_le_of_sqLe (hvx.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)⟩
  · rw [hu]; simp only [hy]; split_ifs
    · exact hv1 w
    · exact map_zero _
  · rw [hu]; simp only [hy]; split_ifs with hc
    · have := hc.1; exact energies_empty (he hc.2) _
    · intro g _ _; exact map_zero _
  · rw [hu]; simp only [hy]; split_ifs with hc
    · have := hc.1; unfold out; rw [KE_of_empty, sub_self, norm_zero]
    · rw [map_zero, out_zero]
  · rw [lp.coeFn_sub, Pi.sub_apply, hu]; simp only [hy]; split_ifs with hc
    · rw [sub_self, norm_zero]; exact norm_nonneg _
    · rw [sub_zero]
      rcases isEmpty_or_nonempty (I.ι w) with hw | hw
      · have h0 : Y' < 0 := by by_contra h1; exact hc ⟨hw, not_lt.1 h1⟩
        rw [low_empty h0 _ (hx w), sub_zero]
      · have h1 : v w = T.occ (v w - x w) := by rw [map_sub, low_occ hY _ (hx w), sub_zero]; exact (hv1 w).symm
        calc ‖v w‖ = ‖T.occ (v w - x w)‖ := congrArg norm h1
          _ ≤ _ := occ_norm_le _

end low

/-! ### The choice of one collar -/

/-- One of `M` families has a square sum that is at most the mean. -/
theorem pigeon {W : Type} (f : ℕ → W → ℝ) {M : ℕ} (hM : 0 < M) {C : ℝ} (h : ∀ s : Finset W, ∑ w ∈ s, ∑ k ∈ Finset.range M, f k w ^ 2 ≤ C) :
    ∃ k < M, ∀ s : Finset W, ∑ w ∈ s, f k w ^ 2 ≤ C / M := by
  classical
  by_contra hc
  push Not at hc
  choose! t ht using hc
  have h1 := h ((Finset.range M).biUnion t)
  rw [Finset.sum_comm] at h1
  have h2 : ∑ _k ∈ Finset.range M, C / M < ∑ k ∈ Finset.range M, ∑ w ∈ (Finset.range M).biUnion t, f k w ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hM⟩ fun k hk => (ht k (Finset.mem_range.1 hk)).trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem t hk) fun _ _ _ => sq_nonneg _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hM'.ne'] at h2
  linarith

/-! ### One component -/

theorem P_Y_pos (P : CalcParam) : 0 < P.Y := P.m_pos.trans_le P.Y_large

theorem n₀_ge (P : CalcParam) : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _

theorem n₀_many (P : CalcParam) {e : ℝ} (he : e ≤ 21 / 20 * P.Y) {n : ℕ} (hn : ¬n ≤ P.n₀) : e < P.m * n := by
  have h1 := n₀_ge P
  have h2 : (P.n₀ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.lt_of_not_le hn
  have hm := P.m_pos
  have hY := P_Y_pos P
  rw [div_le_iff₀ hm] at h1
  nlinarith

section comp
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

theorem cutH_many {m Y Λ d e : ℝ} {ψ : ℝ → ℝ} (hm : 0 < m) (hmT : m = T.m) (h : IsCut m Y Λ d e ψ) {ι : Type} [Fintype ι] (hc : e < m * Fintype.card ι) (he : 0 ≤ e) (x : T.HH ι) : cutH T ψ ι x = 0 := by
  have hne : Nonempty ι := by
    by_contra hc'
    rw [not_nonempty_iff] at hc'
    rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at hc
    linarith
  exact ecut_many hm hmT h hc hne x

/-- The good set of the collar number `k` of `M`, for lines at the distance `ℓ`. -/
def gk (pr : Plane → ℝ) (ℓ ϱ : ℝ) (M : ℕ) (Z : Set Plane) (k : ℕ) : Set Plane := strip pr ℓ ϱ (ℓ * k / M) Z

/-- **The square sum over the collars**, for one component of a state. -/
theorem strips_at (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (B : Set (ι × Plane))
    (pr : Plane → ℝ) (ℓ ϱ : ℝ) (M : ℕ) (Λ d e Y' : ℝ) (ψ : ℝ → ℝ) (v u : T.HH ι), Fintype.card ι ≤ P.n₀ → B ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (4 * L ^ (1 / 100 : ℝ))} →
      (∀ x y, |pr x - pr y| ≤ dist x y) → 0 < ℓ → 1 ≤ M → 2 * (L ^ (1 / 4 : ℝ) + ϱ) < ℓ / M → Λ ≤ L ^ (1 / 100 : ℝ) → IsCut P.m P.Y Λ d e ψ → P.m ≤ d → Y' ≤ d → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y') u →
        ∑ k ∈ Finset.range M, ‖cof S ω ι (gk pr ℓ ϱ M (zone z (Real.exp (4 * L ^ (1 / 100 : ℝ))))) k (Em.emb ι v)‖ ^ 2 ≤ 2 * (2 * P.n₀ + 1 : ℕ) * ‖v‖ ^ 2 +
          (2 * (M : ℝ) ^ 2) ^ (2 * P.n₀ + 2) * (((2 * C₀ + 2) * (out B (Em.emb ι v) + ‖v - u‖) + Real.exp (-(L ^ (1 / 12 : ℝ))) * ‖v‖) ^ 2 + Real.exp (-(L ^ (1 / 12 : ℝ))) * ‖v‖ ^ 2) := by
  have hm := P.m_pos
  obtain ⟨C₀, hcol⟩ := col_at (ω := ω) T hIn.lattice hω P.m P.Y hm hmT P.Y_large P.n₀ P.n₀ (2 * P.n₀ + 1) (n₀_ge P) (by omega)
  refine ⟨|C₀|, abs_nonneg _, ?_⟩
  filter_upwards [hcol, comm_at (ω := ω) T hIn.lattice hω P.n₀, eventually_ge_atTop 1] with L hC hcomm hL1 ι _ z B pr ℓ ϱ M Λ d e Y' ψ v u hι hB hpr hℓ hM hr hΛ hψ hd hY hv hu
  set Z := zone z (Real.exp (4 * L ^ (1 / 100 : ℝ))) with hZ
  set ε := Real.exp (-(L ^ (1 / 12 : ℝ))) with hε
  have hL45 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL4 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have hal : AlmostProj (cof S ω ι (gk pr ℓ ϱ M Z)) (Finset.range M) ε := by
    refine cof_almost fun j hj k hk hjk => hcomm ι z _ _ hι (fun x hx => (not_strip hℓ hx).1) fun x hx y hy _ => ?_
    have h1 := strip_apart hpr hℓ (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) hjk (x := x.2) (y := y.2) hx hy
    linarith
  have h := count_le (M := (M : ℝ)) (by exact_mod_cast hM) (Real.exp_pos _).le (2 * P.n₀ + 1) (Finset.range M) (Em.emb ι v) ((2 * |C₀| + 2) * (out B (Em.emb ι v) + ‖v - u‖) + ε * ‖v‖)
    (by rw [Finset.card_range]) hal fun l hn hl hmem => ?_
  · rw [(Em.emb ι).norm_map] at h
    exact h
  · rw [act_cof, hl]
    have hthin : ∀ z' : Plane, {j : Fin (2 * P.n₀ + 1) | ∃ x, x ∉ (fun i => gk pr ℓ ϱ M Z (l.getD i 0)) j ∧ dist x z' ≤ L ^ (1 / 4 : ℝ)}.ncard ≤ 2 := fun z' =>
      strip_thin hpr hℓ hn (fun k hk => Finset.mem_range.1 (hmem k hk)) hl hr z'
    refine (rem_state Em (hC _ hthin) hι hψ ⟨Λ, d, e, hΛ, hψ⟩ hm hmT hd hY ⟨z, hB⟩ v u hv hu).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl)
    · linarith [le_abs_self C₀]
    · exact add_nonneg (out_nonneg _ _) (norm_nonneg _)

variable {n₁ : ℕ} {ε s R : ℝ} {Ψ : Set (ℝ → ℝ)} {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

/-- The part that is good for the grid: localization. -/
theorem out_good (hQ : QlAt S ω n₁ ε s R Ψ) {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ n₁) (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m)
    {A : Set (ι × Plane)} (hA : InBalls (R - 2 * s) A) (X X' : Set Plane) (f : S.KK ω ι) :
    out (nbhd s (ov ι X ∩ nbhd s (ov ι X' ∩ nbhd s A))) (Em.emb ι (cutH T ψ ι (Em.back ι (S.KE ω (ov ι X) (S.KE ω (ov ι X') f))))) ≤ 4 * out A f + 7 * (ε * ‖f‖) := by
  have hs := hQ.s_nonneg
  have hε := hQ.ε_nonneg
  have hA₁ : InBalls R A := hA.mono subset_rfl (by linarith)
  have hA₂ : InBalls (R - s) (ov ι X' ∩ nbhd s A) := hA.nbhd.mono Set.inter_subset_right (by linarith)
  have hA₃ : InBalls R (ov ι X ∩ nbhd s (ov ι X' ∩ nbhd s A)) := hA₂.nbhd.mono Set.inter_subset_right (by linarith)
  have h1 := out_KE hQ hι hA₁ (ov ι X') f
  have h2 := out_KE hQ hι (hA₂.mono subset_rfl (by linarith)) (ov ι X) (S.KE ω (ov ι X') f)
  have h3 := out_cutH_back hQ hι hψ hΨ Em hIn hω hm hA₃ (S.KE ω (ov ι X) (S.KE ω (ov ι X') f))
  have h4 : ε * ‖S.KE ω (ov ι X') f‖ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left (KE_apply_le _ _) hε
  have h5 : ε * ‖S.KE ω (ov ι X) (S.KE ω (ov ι X') f)‖ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left ((KE_apply_le _ _).trans (KE_apply_le _ _)) hε
  linarith

/-- The part that is good for the grid: the distance. -/
theorem sub_good (hm : 0 < m) (hmT : m = T.m) (hψ : IsCut m Y Λ d e ψ) (hd : m ≤ d) {Y' : ℝ} (hY : Y' ≤ d) {ι : Type} [Fintype ι] (v u : T.HH ι) (hv : T.Occupied v) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y') u) (X X' : Set (ι × Plane)) :
    ‖v - cutH T ψ ι (Em.back ι (S.KE ω X (S.KE ω X' (Em.emb ι v))))‖ ≤ 2 * ‖v - u‖ + (‖Em.emb ι v - S.KE ω X (Em.emb ι v)‖ + ‖Em.emb ι v - S.KE ω X' (Em.emb ι v)‖) := by
  set f := Em.emb ι v with hf
  have h1 := cutH_sub_le hm hmT hψ hd hY v u hv hu
  have e1 : v - cutH T ψ ι (Em.back ι (S.KE ω X (S.KE ω X' f))) = -(cutH T ψ ι v - v) + cutH T ψ ι (Em.back ι (f - S.KE ω X (S.KE ω X' f))) := by
    rw [map_sub, map_sub, hf, back_emb]; abel
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact h1) ?_)
  refine ((cutH_norm_le hψ _).trans (back_norm_le Em _)).trans ?_
  have e2 : f - S.KE ω X (S.KE ω X' f) = (f - S.KE ω X f) + S.KE ω X (f - S.KE ω X' f) := by rw [map_sub]; abel
  rw [e2]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (KE_apply_le _ _))

theorem good_norm_le (hψ : IsCut m Y Λ d e ψ) {ι : Type} [Fintype ι] (v : T.HH ι) (X X' : Set (ι × Plane)) : ‖cutH T ψ ι (Em.back ι (S.KE ω X (S.KE ω X' (Em.emb ι v))))‖ ≤ ‖v‖ := by
  refine (cutH_norm_le hψ _).trans ((back_norm_le Em _).trans ((KE_apply_le _ _).trans ((KE_apply_le _ _).trans ?_)))
  rw [(Em.emb ι).norm_map]

end comp

/-! ### The cells -/

section cells
variable {ι : Type}

theorem fst_lip (x y : Plane) : |x.1 - y.1| ≤ dist x y := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

theorem snd_lip (x y : Plane) : |x.2 - y.2| ≤ dist x y := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _

/-- Points near both good sets lie in a cell, with a margin. -/
theorem in_cell {ℓ ϱ a₁ a₂ s r : ℝ} (hs : 0 ≤ s) (hr : 2 * s + r ≤ ϱ) {Z : Set Plane} {A : Set (ι × Plane)} (hZ : ∀ x ∈ nbhd (2 * s) A, x.2 ∈ Z) {x : ι × Plane}
    (hx : x ∈ nbhd s (ov ι (strip Prod.fst ℓ (2 * ϱ) a₁ Z) ∩ nbhd s (ov ι (strip Prod.snd ℓ (2 * ϱ) a₂ Z) ∩ nbhd s A))) :
    x ∈ nbhd (3 * s) A ∧ ∃ c : (gridCut ℓ ϱ (a₁, a₂)).Z, ∀ y, dist x.2 y ≤ r → y ∈ (gridCut ℓ ϱ (a₁, a₂)).D c := by
  obtain ⟨y, ⟨hyV, y', ⟨hyH, y₀, hy₀, h₃⟩, h₂⟩, h₁⟩ := hx
  simp only at h₁ h₂ h₃ hy₀
  have h₄ : dist y y₀ ≤ 2 * s := by linarith [dist_triangle y y' y₀]
  have hyZ : y ∈ Z := hZ (x.1, y) ⟨y₀, hy₀, h₄⟩
  have hyZ' : y' ∈ Z := hZ (x.1, y') ⟨y₀, hy₀, by change dist y' y₀ ≤ _; linarith⟩
  refine ⟨⟨y₀, hy₀, by linarith [dist_triangle x.2 y y₀]⟩, ?_⟩
  obtain ⟨k₁, hk₁⟩ := hyV hyZ
  obtain ⟨k₂, hk₂⟩ := hyH hyZ'
  refine ⟨((k₁, k₂) : ℤ × ℤ), fun p hp => ?_⟩
  change dist p (a₁ + ℓ * ((k₁ : ℝ) + 1 / 2), a₂ + ℓ * ((k₂ : ℝ) + 1 / 2)) ≤ ℓ / 2 - ϱ
  have e1 := abs_le.1 ((fst_lip x.2 p).trans hp)
  have e2 := abs_le.1 ((snd_lip x.2 p).trans hp)
  have e3 := abs_le.1 ((fst_lip x.2 y).trans h₁)
  have e4 := abs_le.1 ((snd_lip x.2 y').trans (show dist x.2 y' ≤ 2 * s by linarith [dist_triangle x.2 y y']))
  have e5 := abs_le.1 hk₁
  have e6 := abs_le.1 hk₂
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  simp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2]

end cells

/-! ### Numbers -/

/-- The new rate of the exponentially small errors. -/
noncomputable def cc (c : ℝ) : ℝ := min c 1 / 2

theorem cc_pos {c : ℝ} (hc : 0 < c) : 0 < cc c := by unfold cc; positivity

/-- Exponentially small errors absorb constants. -/
theorem exp_abs (K₀ : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, K₀ * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) + Real.exp (-(L ^ (1 / 12 : ℝ)))) ≤ Real.exp (-(cc c * L ^ (1 / 20 : ℝ))) := by
  filter_upwards [eventually_ge_atTop 1, ev_const (Real.log (2 * |K₀| + 1)) (cc_pos hc) (show (0 : ℝ) < 1 / 20 by norm_num)] with L hL h1
  have hL0 : 0 < L := by linarith
  have h2 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have h3 : Real.exp (-(L ^ (1 / 12 : ℝ))) ≤ Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc min c 1 * L ^ (1 / 20 : ℝ) ≤ 1 * L ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h4 : 2 * |K₀| + 1 ≤ Real.exp (cc c * L ^ (1 / 20 : ℝ)) := (Real.log_le_iff_le_exp (by positivity)).1 h1
  calc K₀ * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) + Real.exp (-(L ^ (1 / 12 : ℝ)))) ≤ |K₀| * (Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ))) + Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ)))) :=
        mul_le_mul (le_abs_self _) (add_le_add h2 h3) (by positivity) (abs_nonneg _)
    _ ≤ (2 * |K₀| + 1) * Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ))) := by nlinarith [Real.exp_pos (-(min c 1 * L ^ (1 / 20 : ℝ)))]
    _ ≤ Real.exp (cc c * L ^ (1 / 20 : ℝ)) * Real.exp (-(min c 1 * L ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold cc; ring

/-- The number of the collars. -/
noncomputable def num (L : ℝ) : ℕ := ⌈L ^ (1 / 4 : ℝ)⌉₊

theorem num_ge (L : ℝ) : L ^ (1 / 4 : ℝ) ≤ num L := Nat.le_ceil _

theorem num_le {L : ℝ} (hL : 1 ≤ L) : (num L : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
  have h1 : 1 ≤ L ^ (1 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 4 : ℝ) by linarith)).le
  unfold num; linarith

theorem num_pos {L : ℝ} (hL : 1 ≤ L) : 1 ≤ num L := by
  have h1 : 1 ≤ L ^ (1 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact_mod_cast h1.trans (num_ge L)

/-- Lengths. -/
theorem num_len {ε₁ : ℝ} (hε : 0 < ε₁) (n₀ : ℕ) : ∀ᶠ L : ℝ in atTop, 3 * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) ∧ Real.exp (2 * L ^ (1 / 100 : ℝ)) + L ^ (1 / 4 : ℝ) + 3 * L ^ (1 / 5 : ℝ) ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) ∧
    2 * L ^ (1 / 5 : ℝ) + L ^ (1 / 3 : ℝ) ≤ L ^ (7 / 20 : ℝ) ∧ 2 * (L ^ (1 / 4 : ℝ) + 2 * L ^ (7 / 20 : ℝ)) < ε₁ * L / num L ∧ 1 ≤ ε₁ * L ∧
      (n₀ : ℝ) * (2 * Real.exp (4 * L ^ (1 / 100 : ℝ)) / (ε₁ * L) + 3) ^ 2 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, ev_pow 3 one_pos (show (1 / 5 : ℝ) < 1 / 4 by norm_num), ev_log (1 / 4) one_pos (show (0 : ℝ) < 1 / 100 by norm_num), ev_const 1 one_pos (show (0 : ℝ) < 1 / 100 by norm_num),
    ev_pow 3 one_pos (show (1 / 3 : ℝ) < 7 / 20 by norm_num), ev_pow 7 (show 0 < ε₁ / 2 by positivity) (show (3 / 5 : ℝ) < 1 by norm_num), ev_const 1 hε (show (0 : ℝ) < 1 by norm_num),
    ev_const (Real.log (25 * n₀ + 1)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 40 by norm_num), ev_pow 8 (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 100 : ℝ) < 1 / 40 by norm_num)]
    with L hL h1 h2 h3 h4 h5 h6 h7 h8
  have hL0 : 0 < L := by linarith
  rw [one_mul] at h1 h2 h3 h4
  rw [Real.rpow_one] at h5 h6
  set u := L ^ (1 / 100 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hx0 : 0 < L ^ (1 / 5 : ℝ) := by positivity
  have hx1 : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hx3 : 0 < L ^ (7 / 20 : ℝ) := by positivity
  have h53 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h47 : L ^ (1 / 4 : ℝ) ≤ L ^ (7 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨h1, ?_, by linarith, ?_, h6, ?_⟩
  · have e1 : L ^ (1 / 4 : ℝ) ≤ Real.exp u := by rw [Real.rpow_def_of_pos hL0 (1 / 4 : ℝ)]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : 2 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
    have e3 : Real.exp (4 * u) = Real.exp (2 * u) * (Real.exp u * Real.exp u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
    have e5 : 4 ≤ Real.exp u * Real.exp u := by nlinarith
    have e6 : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.2 (by linarith)
    have e7 := Real.exp_pos (2 * u)
    rw [e3]
    nlinarith
  · have hM := num_le hL
    have hM0 : (0 : ℝ) < num L := by exact_mod_cast num_pos hL
    rw [lt_div_iff₀ hM0]
    have e1 : L ^ (7 / 20 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    have e2 : 0 < L ^ (3 / 5 : ℝ) := by positivity
    calc 2 * (L ^ (1 / 4 : ℝ) + 2 * L ^ (7 / 20 : ℝ)) * num L ≤ 2 * (L ^ (7 / 20 : ℝ) + 2 * L ^ (7 / 20 : ℝ)) * (2 * L ^ (1 / 4 : ℝ)) := by gcongr
      _ = 12 * (L ^ (7 / 20 : ℝ) * L ^ (1 / 4 : ℝ)) := by ring
      _ = 12 * L ^ (3 / 5 : ℝ) := by rw [e1]
      _ < 2 * (7 * L ^ (3 / 5 : ℝ)) := by linarith
      _ ≤ 2 * (ε₁ / 2 * L) := by linarith
      _ = _ := by ring
  · have e1 : 1 ≤ Real.exp (4 * u) := Real.one_le_exp (by positivity)
    have e0 : 2 * Real.exp (4 * u) / (ε₁ * L) ≤ 2 * Real.exp (4 * u) := div_le_self (by positivity) h6
    have e2 : (2 * Real.exp (4 * u) / (ε₁ * L) + 3) ^ 2 ≤ (5 * Real.exp (4 * u)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e3 : Real.exp (4 * u) ^ 2 = Real.exp (8 * u) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (n₀ : ℝ) * (2 * Real.exp (4 * u) / (ε₁ * L) + 3) ^ 2 ≤ n₀ * (5 * Real.exp (4 * u)) ^ 2 := by gcongr
      _ = 25 * n₀ * Real.exp (8 * u) := by rw [mul_pow, e3]; ring
      _ ≤ (25 * n₀ + 1) * Real.exp (8 * u) := by nlinarith [Real.exp_pos (8 * u)]
      _ = Real.exp (Real.log (25 * n₀ + 1) + 8 * u) := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The powers of the number of the collars are harmless. -/
theorem num_pow (q : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ L : ℝ in atTop, 2 * ((2 * (num L : ℝ) ^ 2) ^ q * Real.exp (-(κ * L ^ (1 / 20 : ℝ)))) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1, ev_const (Real.log (2 * 8 ^ q)) (show 0 < κ / 2 by positivity) (show (0 : ℝ) < 1 / 20 by norm_num), ev_log (1 / 2 * q) (show 0 < κ / 2 by positivity) (show (0 : ℝ) < 1 / 20 by norm_num)]
    with L hL h1 h2
  have hL0 : 0 < L := by linarith
  have e1 : (2 * (num L : ℝ) ^ 2) ≤ 8 * L ^ (1 / 2 : ℝ) := by
    calc (2 * (num L : ℝ) ^ 2) ≤ 2 * (2 * L ^ (1 / 4 : ℝ)) ^ 2 := by gcongr; exact num_le hL
      _ = 8 * (L ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have e2 : (8 * L ^ (1 / 2 : ℝ)) ^ q = 8 ^ q * Real.exp (1 / 2 * q * Real.log L) := by
    rw [mul_pow, Real.rpow_def_of_pos hL0, ← Real.exp_nat_mul]; congr 2; ring
  calc 2 * ((2 * (num L : ℝ) ^ 2) ^ q * Real.exp (-(κ * L ^ (1 / 20 : ℝ)))) ≤ 2 * ((8 * L ^ (1 / 2 : ℝ)) ^ q * Real.exp (-(κ * L ^ (1 / 20 : ℝ)))) := by gcongr
    _ = (2 * 8 ^ q) * Real.exp (1 / 2 * q * Real.log L) * Real.exp (-(κ * L ^ (1 / 20 : ℝ))) := by rw [e2]; ring
    _ = Real.exp (Real.log (2 * 8 ^ q) + 1 / 2 * q * Real.log L + -(κ * L ^ (1 / 20 : ℝ))) := by rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- Exponentially small errors are below the power `L^{-1/10}`. -/
theorem exp_pow {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 / 10) : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, ev_log (1 / 10) hc (show (0 : ℝ) < 1 / 20 by norm_num)] with L hL h1
  rw [Real.rpow_def_of_pos hL (-(1 / 10) : ℝ)]
  exact Real.exp_le_exp.2 (by linarith)

/-- The width of the cutoff. -/
theorem num_cut (A₀ m : ℝ) : ∀ᶠ L : ℝ in atTop, 13 ≤ Real.log L ∧ A₀ * (1 + 8 * Real.log L / m) ≤ L ^ (1 / 100 : ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 13, ev_const A₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_log (8 * A₀ / m) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)]
    with L h1 h2 h3
  refine ⟨h1, ?_⟩
  have : A₀ * (1 + 8 * Real.log L / m) = A₀ + 8 * A₀ / m * Real.log L := by ring
  rw [this]; linarith

end IsingCompleteness.OG
