-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyTgt

/-!
# The sum over the grids is the operator of every cutting for which the state is good

`opSum` in terms of the parts `gpF`, its norm, and the comparison with one cutting, for the same data `𝒟`. The operators may belong to a larger scale `L'` than the errors.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section defs
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The good sets of the operators. -/
def G₂ (L : ℝ) (j : ℕ) : Set Plane := gset 𝒟 2 L j

theorem gridSets_two (L : ℝ) : GridSets 𝒟 L (G₂ 𝒟 L) := ⟨fun _ => 2, fun _ => ⟨by norm_num, le_rfl⟩, fun _ => rfl⟩

theorem list_wK (ι : Type) [Fintype ι] (L : ℝ) (j : ℕ) :
    (((List.range j).map fun i => (1 - S.KE ω ((𝒟.gridW 2 L i).all ι) : S.KK ω ι →L[ℂ] S.KK ω ι)).reverse.prod) = wK S ω ι (G₂ 𝒟 L) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton, List.singleton_append, List.prod_cons, ih]
    rfl

theorem good_eq (L : ℝ) (j : ℕ) (ι : Type) [Fintype ι] : 𝒟.good Em L j ι =
    (cutH T 𝒟.φ ι).comp ((Em.back _).comp ((S.KE ω (ov ι (G₂ 𝒟 L j))).comp ((wK S ω ι (G₂ 𝒟 L) j).comp (Em.emb _).toContinuousLinearMap))) := by
  unfold OpData.good
  rw [list_wK]
  rfl

theorem good_fam (L : ℝ) (j : ℕ) {I : Idx} : (famMap T fun w : I.W => 𝒟.good Em L j (I.ι w)) = gpF Em 𝒟.φ (G₂ 𝒟 L) (G₂ 𝒟 L j) j := by
  unfold gpF
  congr 1
  funext w
  exact good_eq Em 𝒟 L j (I.ι w)

/-- The list of the new cells of the grid `j`. -/
noncomputable abbrev tl {I J : Idx} (L : ℝ) (j : ℕ) (B : Reg I) (Ψ : Sym I J) : Lists (𝒟.grid L j) J := reachL 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) Ψ

theorem opSum_ap {I J : Idx} (L : ℝ) (B : Reg I) (Ψ : Sym I J) (x : T.Fam I) : opSum Em 𝒟 L B Ψ x =
    ∑ j ∈ Finset.range P.grids, opCut Em 𝒟 (𝒟.grid L j) L (fun w => 𝒟.near L j (B w)) (tl 𝒟 L j B Ψ) Ψ (gpF Em 𝒟.φ (G₂ 𝒟 L) (G₂ 𝒟 L j) j x) := by
  unfold opSum
  simp only [good_fam]
  rw [ContinuousLinearMap.sum_apply]
  rfl

end defs

/-! ### Numbers -/

theorem exp_neg_pow (N : ℕ) {c : ℝ} (hc : 0 < c) (α : ℝ) : ∀ᶠ L : ℝ in atTop, L ^ α * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(N : ℝ)) := by
  filter_upwards [ev_log (α + N) hc (show (0 : ℝ) < 1 / 20 by norm_num), eventually_gt_atTop 0] with L h1 h2
  rw [Real.rpow_def_of_pos h2 α, Real.rpow_def_of_pos h2 (-(N : ℝ)), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The radius of the regions of the operators: cells, enlarged a few times, and the images of tame symbols. -/
noncomputable def Rb (L : ℝ) : ℝ := Real.exp (13 / 4 * L ^ (1 / 100 : ℝ))

theorem rb_at : ∀ᶠ L : ℝ in atTop, Rb L + 20 * L ^ (1 / 4 : ℝ) ≤ R₃ L := by
  filter_upwards [ev_log (1 / 4) (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_const (Real.log 21) (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), eventually_gt_atTop 0] with L h1 h2 h3
  have hu : 0 < L ^ (1 / 100 : ℝ) := by positivity
  have h4 : L ^ (1 / 4 : ℝ) ≤ Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) := by rw [Real.rpow_def_of_pos h3 (1 / 4 : ℝ)]; exact Real.exp_le_exp.2 (by linarith)
  have h5 : (21 : ℝ) ≤ Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp (by norm_num)).1 h2
  have h6 : R₃ L = Rb L * Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) := by
    unfold R₃ Rb; rw [← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (1 / 4 * L ^ (1 / 100 : ℝ)) ≤ Rb L := Real.exp_le_exp.2 (by linarith)
  have h8 : 0 < Rb L := Real.exp_pos _
  rw [h6]
  nlinarith

theorem third_at : ∀ᶠ L : ℝ in atTop, L ^ (1 / 4 : ℝ) ≤ 1 / 1000 * L ^ (1 / 3 : ℝ) := by
  filter_upwards [ev_pow 1 (show (0 : ℝ) < 1 / 1000 by norm_num) (show (1 / 4 : ℝ) < 1 / 3 by norm_num)] with L h; linarith

theorem small_pow (Λ : ℝ) : ∀ᶠ L : ℝ in atTop, Λ ≤ L ^ (1 / 100 : ℝ) := by
  filter_upwards [ev_const Λ one_pos (show (0 : ℝ) < 1 / 100 by norm_num)] with L h; linarith

section cuts
variable {P : CalcParam} (𝒟 : OpData P)

theorem gevrey_one_le {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {E : ℝ} (hE : F E = 1) : 1 ≤ Λ := by
  have h := hF.2.2 0 E
  simp only [iteratedDeriv_zero, hE, abs_one, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at h
  exact h

theorem good_φ : ∀ᶠ L : ℝ in atTop, GoodCut P L 𝒟.φ (41 / 40 * P.Y) (21 / 20 * P.Y) := by
  have hm := P.m_pos
  have hY := P.Y_large
  obtain ⟨Λ, hΛ⟩ := 𝒟.φ_gevrey
  have h1 : 𝒟.φ P.m = 1 := 𝒟.φ_one _ (by linarith) (by linarith)
  filter_upwards [small_pow Λ] with L hL
  refine ⟨Λ, hL, ⟨hΛ, gevrey_one_le hΛ h1, 𝒟.φ_range, 𝒟.φ_one, fun E hE => ?_⟩, by linarith, by linarith, le_rfl⟩
  by_contra hne
  exact absurd (hΛ.2.1 (subset_tsupport _ (Function.mem_support.2 hne))).2 (not_le.2 hE)

theorem good_φ₁ : ∀ᶠ L : ℝ in atTop, GoodCut P L 𝒟.φ₁ (201 / 200 * P.Y) (101 / 100 * P.Y) := by
  have hm := P.m_pos
  have hY := P.Y_large
  obtain ⟨Λ, hΛ⟩ := 𝒟.φ₁_gevrey
  have h1 : 𝒟.φ₁ P.m = 1 := 𝒟.φ₁_one _ (by linarith) (by linarith)
  filter_upwards [small_pow Λ] with L hL
  refine ⟨Λ, hL, ⟨⟨hΛ.1, hΛ.2.1.trans (Set.Icc_subset_Icc le_rfl (by linarith)), hΛ.2.2⟩, gevrey_one_le hΛ h1, 𝒟.φ₁_range, 𝒟.φ₁_one, fun E hE => ?_⟩, by linarith, by linarith, by linarith⟩
  by_contra hne
  exact absurd (hΛ.2.1 (subset_tsupport _ (Function.mem_support.2 hne))).2 (not_le.2 hE)

end cuts

section main
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The comparison of two cuttings for two given sets of data: the conclusion of `opCut_eq`. -/
def CutEq {P P' : CalcParam} (𝒟 : OpData P) (𝒟' : OpData P') : Prop := ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀,
    ∀ (L' : ℝ) (𝒯 𝒯' : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯' I) (ℳ : Lists 𝒯 J) (ℳ' : Lists 𝒯' J) (Ψ : Sym I J) (A q E : ℝ) (v : T.Fam I), L ≤ L' → L' ≤ 2 * L →
      CutFine 𝒯 𝒟.ε₁ L' L → CutFine 𝒯' 𝒟'.ε₁ L L → Short L 𝒩 → Short L ℳ → Short L 𝒩' → Short L ℳ' → IsSym P K L A Ψ → IsSym P K L' A Ψ → IsSym P' K L A Ψ → Reach 𝒟 𝒯 L' 𝒩 ℳ Ψ → Reach 𝒟' 𝒯' L 𝒩' ℳ' Ψ →
        (E ≤ 41 / 40 * min P.Y P'.Y ∨ 𝒟.φ = 𝒟'.φ ∧ E ≤ 21 / 20 * min P.Y P'.Y) →
          IsState Em c L E q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v → IsState Em c L E q (cellReg 𝒯' 𝒩' (L ^ (1 / 3 : ℝ) / 8)) v →
            ‖opCut Em 𝒟 𝒯 L' 𝒩 ℳ Ψ v - opCut Em 𝒟' 𝒯' L 𝒩' ℳ' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ))

variable {P : CalcParam} (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- The lists of the parts are short. -/
theorem tgt_short {L L' : ℝ} {I J : Idx} {B : Reg I} {Ψ : Sym I J} (hT : TgtOK 𝒟 L L' B Ψ) {j : ℕ} (hj : j < P.grids) : Short L (tl 𝒟 L' j B Ψ) := fun z => by
  refine ((hT j hj).2 z).trans ?_
  have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith

/-- **The norm of the operators of the grids** grows at most slowly. -/
theorem opSum_norm₀ (K : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (L' : ℝ) (I J : Idx) (B : Reg I) (Ψ : Sym I J) (A : ℝ), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) → IsSym P K L' A Ψ → (∀ w, InBalls (Rb L) (B w)) →
    TgtOK 𝒟 L L' B Ψ → ∀ x, ‖opSum Em 𝒟 L' B Ψ x‖ ≤ C * A * L' ^ (1 / 50 : ℝ) * ‖x‖ := by
  obtain ⟨C, L₀, h⟩ := opCut_apply Em 𝒟 hIn hω hmT K
  refine ⟨P.grids * |C|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, parts_at Em 𝒟 hIn hω hmT one_pos, good_φ 𝒟, rb_at, eventually_ge_atTop 1] with L hL hP hφ hRb hL1 L' I J B Ψ A hLL hL' hΨ hB hT x
  have hP := hP L' hLL
  obtain ⟨Λ, -, hψ, -⟩ := hφ
  have hq : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hB3 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith)
  have hA := hΨ.amp
  rw [opSum_ap]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ j ∈ Finset.range P.grids, ‖opCut Em 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) (tl 𝒟 L' j B Ψ) Ψ (gpF Em 𝒟.φ (G₂ 𝒟 L') (G₂ 𝒟 L' j) j x)‖ ≤ |C| * A * L' ^ (1 / 50 : ℝ) * ‖x‖ := by
    intro j hj
    have h1 := (h L hL L' _ I J (fun w => 𝒟.near L' j (B w)) (tl 𝒟 L' j B Ψ) Ψ A hLL hL' (hP.fine j) (fun w => (hP.short _ _ j (hB3 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith))
      (tgt_short 𝒟 hIn hω hmT hT (Finset.mem_range.1 hj)) hΨ).1
    refine (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans ?_
    have h2 : 0 ≤ L' ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h3 := gpF_norm_le Em hψ (G₂ 𝒟 L') (G₂ 𝒟 L' j) j x
    have h4 : C * A * L' ^ (1 / 50 : ℝ) ≤ |C| * A * L' ^ (1 / 50 : ℝ) := by gcongr; exact le_abs_self C
    exact mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The parts of a state that is good for a cutting are good for it, and they are good for their grid. -/
theorem parts_good {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ L', L ≤ L' → ∀ (I : Idx) (B X : Reg I) (ψ : ℝ → ℝ) (d e a η : ℝ) (G : ℕ → Set Plane) (x : T.Fam I) (j j' : ℕ) (Y' q : ℝ), j ≤ P.grids → j' ≤ P.grids → GoodCut P L ψ d e → 13 / 10 ≤ a → 0 ≤ η → L ^ (1 / 5 : ℝ) ≤ η * L' ^ (7 / 20 : ℝ) →
    (∀ w, InBalls (Rb L + 5 * L ^ (1 / 4 : ℝ)) (B w)) → Y' ≤ d → IsState Em c L Y' q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x →
      IsState Em (cc (cc c)) L e q ((cellReg (𝒟.grid L' j) (fun w => 𝒟.near L' j (B w)) (L ^ (1 / 3 : ℝ))).over (gset 𝒟 (a - η) L' j)) (gpF Em ψ G (gset 𝒟 a L' j) j' x) ∧
      IsState Em (cc (cc c)) L e q (B.nbhd (4 * L ^ (1 / 4 : ℝ))) (gpF Em ψ G (gset 𝒟 a L' j) j' x) ∧
      (IsState Em c L Y' q X x → IsState Em (cc (cc c)) L e q (X.nbhd (L ^ (1 / 4 : ℝ))) (gpF Em ψ G (gset 𝒟 a L' j) j' x)) := by
  filter_upwards [parts_at Em 𝒟 hIn hω hmT hc, parts_at Em 𝒟 hIn hω hmT (cc_pos hc), rb_at, third_at] with L h₁ h₂ hRb h3 L' hLL I B X ψ d e a η G x j j' Y' q hj hj' hψ ha hη0 hη hB hY hx
  have h₁ := h₁ L' hLL
  have h₂ := h₂ L' hLL
  have hL1 := h₁.one_le
  have hL0 : 0 ≤ L := by linarith
  have hq : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hs : 0 < L ^ (1 / 5 : ℝ) := by positivity
  have hst := h₁.steps
  have hjs : ((j' : ℝ) + 2) * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
    have h1 : (j' : ℝ) ≤ P.grids := by exact_mod_cast hj'
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hs.le) hst
  have hB3 : ∀ w, InBalls (R₃ L) (B.nbhd (3 * L ^ (1 / 4 : ℝ)) w) := fun w => (hB w).nbhd.mono subset_rfl (by linarith)
  have hB0 : ∀ w, InBalls (R₃ L) (B w) := fun w => (hB w).mono subset_rfl (by linarith)
  have hcc := cc_le (cc_pos hc)
  have hmany : ∀ w, ¬Fintype.card (I.ι w) ≤ P.n₀ → gpF Em ψ G (gset 𝒟 a L' j) j' x w = 0 := fun w hw => (h₁.many I ψ d e G _ j' x w hψ hw).1
  have k1 := h₁.loc I _ ψ d e G (gset 𝒟 a L' j) x j' Y' q hj' hψ hB3 hx
  refine ⟨k1.mono_few hmany hL0 hcc le_rfl le_rfl fun w hw => Set.subset_inter ?_ ?_, k1.mono hL0 hcc le_rfl le_rfl fun w => ?_, fun hX => ?_⟩
  · refine h₁.cells _ (B w) _ a j hw (by linarith) (hB0 w) ((nbhd_nbhd _ _ _).trans (nbhd_mono ?_ subset_rfl))
    linarith
  · rintro z ⟨y, ⟨hy, -⟩, hzy⟩
    exact gset_mono 𝒟 (by linarith) (hL0.trans hLL) j (by rw [sub_sub_cancel]; exact hη) hy hzy
  · refine (nbhd_mono le_rfl Set.inter_subset_right).trans ((nbhd_nbhd _ _ _).trans ((nbhd_nbhd _ _ _).trans (nbhd_mono ?_ subset_rfl)))
    linarith
  · have k2 := h₁.inter I X _ ψ d e x Y' q hψ hY hB3 hX hx
    have hA : ∀ w, InBalls (R₃ L) (X w ∩ nbhd (L ^ (1 / 5 : ℝ)) (B.nbhd (3 * L ^ (1 / 4 : ℝ)) w)) := fun w => ((hB w).nbhd.nbhd (s := L ^ (1 / 5 : ℝ))).mono Set.inter_subset_right (by
      have : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith)
    have k3 := h₂.loc I _ ψ d e G (gset 𝒟 a L' j) x j' Y' q hj' hψ hA k2
    refine k3.mono hL0 le_rfl le_rfl le_rfl fun w => ?_
    refine (nbhd_mono le_rfl Set.inter_subset_right).trans ((nbhd_nbhd _ _ _).trans (nbhd_mono ?_ Set.inter_subset_left))
    linarith

omit hIn hω hmT in
/-- The cells of a cutting with a smaller margin. -/
theorem cellReg_nbhd {𝒯 : Cutting} {I : Idx} (𝒩 : Lists 𝒯 I) {r r' s : ℝ} (h : r' + s ≤ r) (w : I.W) : nbhd s (cellReg 𝒯 𝒩 r w) ⊆ cellReg 𝒯 𝒩 r' w := by
  rintro x ⟨y, ⟨c, hc, hy⟩, hxy⟩
  refine ⟨c, hc, fun z hz => hy z ?_⟩
  have h1 := dist_triangle y x.2 z
  rw [dist_comm y x.2] at h1
  change dist y z ≤ r
  linarith

/-- **The sum over the grids is the operator of every cutting for which the state is good**, for the same data. -/
theorem sum_eq (hEq : CutEq Em 𝒟 𝒟) (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (L' : ℝ) (𝒯 : Cutting) (I J : Idx) (B : Reg I) (𝒩 : Lists 𝒯 I) (ℳ : Lists 𝒯 J) (Ψ : Sym I J) (A q E : ℝ) (x : T.Fam I),
    L ≤ L' → L' ≤ 2 * L → CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L ℳ → IsSym P K L A Ψ → IsSym P K L' A Ψ → (∀ w, InBalls (Rb L) (B w)) → TgtOK 𝒟 L L' B Ψ → Reach 𝒟 𝒯 L 𝒩 ℳ Ψ → E ≤ 41 / 40 * P.Y →
      IsState Em c L E q (B.nbhd (3 * L ^ (1 / 4 : ℝ))) x → IsState Em c L E q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) x →
        ‖opSum Em 𝒟 L' B Ψ x - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hc₂ : 0 < cc (cc c) := cc_pos (cc_pos hc)
  obtain ⟨C₁, L₁, h₁⟩ := hEq K (cc (cc c)) hc₂ N
  obtain ⟨C₂, L₂, h₂⟩ := opCut_apply Em 𝒟 hIn hω hmT K
  refine ⟨P.grids * |C₁| + |C₂|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, parts_at Em 𝒟 hIn hω hmT hc, parts_good Em 𝒟 hIn hω hmT hc, good_φ 𝒟, rb_at, third_at, exp_neg_pow N (cc_pos hc) (1 / 50), self_exp, eventually_ge_atTop 1]
    with L hL₁ hL₂ hP hG hφ hRb h3 hexp hself hL1 L' 𝒯 I J B 𝒩 ℳ Ψ A q E x hLL hL' h𝒯 h𝒩 hℳ hΨ hΨ' hB hT hR hE hx hx𝒯
  have hP := hP L' hLL
  have hq0 : 0 ≤ q := ((isState_iff Em).1 hx).2.2.1.1
  have hA := hΨ.amp
  have hq : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hB3 : ∀ w, InBalls (R₃ L) (B.nbhd (3 * L ^ (1 / 4 : ℝ)) w) := fun w => (hB w).nbhd.mono subset_rfl (by linarith)
  have hB4 : ∀ w, InBalls (R₃ L + 3 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith)
  have hB5 : ∀ w, InBalls (Rb L + 5 * L ^ (1 / 4 : ℝ)) (B w) := fun w => (hB w).mono subset_rfl (by linarith)
  have hη : L ^ (1 / 5 : ℝ) ≤ 1 / 10 * L' ^ (7 / 20 : ℝ) := by
    have h5 : L ^ (1 / 3 : ℝ) ≤ L ^ (7 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h6 : L ^ (7 / 20 : ℝ) ≤ L' ^ (7 / 20 : ℝ) := Real.rpow_le_rpow (by linarith) hLL (by norm_num)
    have h7 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h8 : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
    linarith
  set y : ℕ → T.Fam I := fun j => gpF Em 𝒟.φ (G₂ 𝒟 L') (G₂ 𝒟 L' j) j x with hy
  have hsum := hP.sum I _ 𝒟.φ _ _ (G₂ 𝒟 L') x E q (gridSets_two 𝒟 L') hφ hB3 hE hx
  have hLN : 0 < L ^ (-(N : ℝ)) := by positivity
  have hterm : ∀ j ∈ Finset.range P.grids, ‖opCut Em 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) (tl 𝒟 L' j B Ψ) Ψ (y j) - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ (y j)‖ ≤ |C₁| * A * q * L ^ (-(N : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨k1, -, k3⟩ := hG L' hLL I B (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 7)) 𝒟.φ _ _ 2 (1 / 10) (G₂ 𝒟 L') x j j E q hj'.le hj'.le hφ (by norm_num) (by norm_num) hη hB5 hE hx
    have k3 := (k3 hx𝒯).mono (by linarith) le_rfl le_rfl le_rfl (cellReg_nbhd 𝒩 (r' := L ^ (1 / 3 : ℝ) / 8) (by linarith))
    have k1 := k1.mono (by linarith) le_rfl le_rfl le_rfl fun w => (Set.inter_subset_left.trans (Clus.subset_nbhd (le_refl (0 : ℝ)) _)).trans (cellReg_nbhd (𝒯 := 𝒟.grid L' j) (fun w => 𝒟.near L' j (B w)) (r' := L ^ (1 / 3 : ℝ) / 8) (by
      have : 0 ≤ L ^ (1 / 3 : ℝ) := by positivity
      linarith) w)
    refine (h₁ L hL₁ L' (𝒟.grid L' j) 𝒯 I J _ 𝒩 (tl 𝒟 L' j B Ψ) ℳ Ψ A q (21 / 20 * P.Y) (y j) hLL hL' (hP.fine j) h𝒯 (fun w => (hP.short _ _ j (hB4 w)).trans (by have := Real.exp_pos (L ^ (1 / 40 : ℝ)); linarith))
      (tgt_short 𝒟 hIn hω hmT hT hj') h𝒩 hℳ hΨ hΨ' hΨ (hT j hj').1 hR (Or.inr ⟨rfl, by rw [min_self]⟩) k1 k3).trans ?_
    gcongr; exact le_abs_self C₁
  have e1 : opSum Em 𝒟 L' B Ψ x - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ x =
      ∑ j ∈ Finset.range P.grids, (opCut Em 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) (tl 𝒟 L' j B Ψ) Ψ (y j) - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ (y j)) - opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ (x - ∑ j ∈ Finset.range P.grids, y j) := by
    rw [opSum_ap, Finset.sum_sub_distrib, map_sub, map_sum]; abel
  rw [e1]
  have h4 := (h₂ L hL₂ L 𝒯 I J 𝒩 ℳ Ψ A le_rfl hself h𝒯 h𝒩 hℳ hΨ).1
  have h5 : ‖opCut Em 𝒟 𝒯 L 𝒩 ℳ Ψ (x - ∑ j ∈ Finset.range P.grids, y j)‖ ≤ |C₂| * A * q * L ^ (-(N : ℝ)) := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ h4 _).trans ?_
    have h6 : 0 ≤ L ^ (1 / 50 : ℝ) := by positivity
    calc C₂ * A * L ^ (1 / 50 : ℝ) * ‖x - ∑ j ∈ Finset.range P.grids, y j‖ ≤ |C₂| * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))) := by
          refine mul_le_mul ?_ hsum (norm_nonneg _) (by positivity)
          gcongr; exact le_abs_self C₂
      _ = |C₂| * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(cc c * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) h5).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end main

end IsingCompleteness.Asm
