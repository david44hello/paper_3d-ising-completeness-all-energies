-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostChain
public import IsingCompleteness.Calculus.Grids

/-!
# Splitting a state for cuttings with small cells

The cells of the operators have sides of the order of the scale `L`. The commutator with a boost needs smaller cells, of side `L^{2/5}`. The splitting of a state into parts that are good for one grid each works for all families of good sets with thin complements (`thin_split`), in particular
for the grids of side `L^{2/5}` (`fine_split`).
-/

@[expose] public section

namespace IsingCompleteness.Bst
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

/-! ### Good sets with thin complements -/

section thin
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- A small ball meets the complements of at most two of the sets. -/
def Thin (P : CalcParam) (L : ℝ) (G : ℕ → Set Plane) : Prop := ∀ z : Plane, {j : Fin P.grids | ∃ x, x ∉ G j ∧ dist x z ≤ L ^ (1 / 4 : ℝ)}.ncard ≤ 2

set_option maxHeartbeats 800000 in
/-- **The sum of the parts** for good sets with thin complements. -/
theorem thin_sum (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m) {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (G : ℕ → Set Plane), Thin P L G → ∀ (I : Idx) (A : Reg I) (ψ : ℝ → ℝ) (d e : ℝ) (x : T.Fam I) (Y' q : ℝ), Asm.GoodCut P L ψ d e →
    (∀ w, Asm.InBalls (Asm.R₃ L) (A w)) → Y' ≤ d → IsState Em c L Y' q A x → ‖x - ∑ j ∈ Finset.range P.grids, Asm.gpF Em ψ G (G j) j x‖ ≤ q * Real.exp (-(Asm.cc c * L ^ (1 / 20 : ℝ))) := by
  have hm := P.m_pos
  have hYm := P.Y_large
  obtain ⟨C₀, hcol⟩ := Asm.col_at (ω := ω) T hIn.lattice hω P.m P.Y hm hmT hYm P.n₀ P.n₀ P.grids (Asm.n₀_ge P) (by unfold CalcParam.grids; omega)
  set K₀ : ℝ := 2 * (2 * |C₀| + 4) + 1 with hK₀
  filter_upwards [hcol, Asm.exp_abs K₀ hc, eventually_ge_atTop 1] with L hcolL habs hL1 G hG I A ψ d e x Y' q hψ' hA hY hx
  obtain ⟨Λ, hΛ, hψ, hd, hde, he⟩ := hψ'
  have hL0 : 0 < L := by linarith
  have hC := hcolL G hG
  have hC0 : 0 ≤ C₀ := hC.C_nonneg
  have habsC : |C₀| = C₀ := abs_of_nonneg hC0
  set ε := Real.exp (-(L ^ (1 / 12 : ℝ))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set E := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hR3R : Asm.R₃ L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := by
    have : 0 ≤ L ^ (1 / 100 : ℝ) := by positivity
    exact Real.exp_le_exp.2 (by linarith)
  have he0 : 0 ≤ e := by linarith
  obtain ⟨hv1, ⟨u, hu, hvu⟩, hv3, hv4⟩ := (Asm.isState_iff Em).1 hx
  have hq := hv3.1
  refine Asm.norm_le_of_sqLe ((((hv4.add hvu).smul (show 0 ≤ 2 * C₀ + 4 by linarith)).add (hv3.smul hε0.le)).mono (fun w => ⟨norm_nonneg _, ?_⟩) ?_)
  · rw [lp.coeFn_sub, Pi.sub_apply, Asm.sum_ap]
    simp only [Asm.gpF_ap Em hψ]
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · exact Asm.dec_state Em hC hw hψ ⟨Λ, d, e, hΛ, hψ⟩ hm hmT hd hY ((hA w).mono subset_rfl hR3R) (x w) (u w) (hv1 w) (hu w)
    · have h1 : ∀ x, Asm.cutH T ψ (I.ι w) x = 0 := Asm.cutH_many hm hmT hψ (Asm.n₀_many P he hw) he0
      simp only [h1, Finset.sum_const_zero, sub_zero]
      have h2 := Asm.cutH_sub_le hm hmT hψ hd hY (x w) (u w) (hv1 w) (hu w)
      rw [h1, zero_sub, norm_neg] at h2
      have h3 := Asm.out_nonneg (A w) (Em.emb _ (x w))
      have h4 := norm_nonneg (x w - u w)
      have h5 : 0 ≤ ε * ‖x w‖ := by positivity
      nlinarith
  · calc (2 * C₀ + 4) * (q * E + q * E) + ε * q ≤ q * (K₀ * (E + ε)) := by
          have h2 : (2 * C₀ + 4) * (E + E) + ε ≤ K₀ * (E + ε) := by rw [hK₀, habsC]; nlinarith
          calc _ = q * ((2 * C₀ + 4) * (E + E) + ε) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 hq
      _ ≤ _ := mul_le_mul_of_nonneg_left habs hq

set_option maxHeartbeats 800000 in
/-- **Every state is a sum of parts that are good for one set each**, for good sets with thin complements. The regions of components with too many factors do not matter. -/
theorem thin_split (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m) (𝒟 : OpData P) {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (G : ℕ → Set Plane), Thin P L G → ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), (∀ w, Asm.InBalls (Asm.R₃ L) (B w)) → Y' ≤ 81 / 80 * P.Y →
    IsState Em c L Y' q B v → ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(Asm.cc c * L ^ (1 / 20 : ℝ))) ∧ ∀ j < P.grids, ∀ X : Reg I,
      (∀ w, Fintype.card (I.ι w) ≤ P.n₀ → IsingCompleteness.nbhd (L ^ (1 / 5 : ℝ)) (Asm.ov _ (G j) ∩ IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) (B w)) ⊆ X w) → IsState Em (Asm.cc c) L ((1 + 1 / (8 * Real.log L)) * Y') q X (u j) := by
  have hm := P.m_pos
  have hYm := P.Y_large
  have hYp := Asm.P_Y_pos P
  have hcc : Asm.cc c ≤ c := Asm.cc_le hc
  obtain ⟨A₀, hA₀, hcut⟩ := Asm.exists_cut P.m P.Y hm hYm
  filter_upwards [Asm.parts_at Em 𝒟 hIn hω hmT hc, thin_sum Em hIn hω hmT hc, eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 100, Asm.ev_const A₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num),
    Asm.ev_log (A₀ * (8 / P.m)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)] with L hP hsum hL1 hlog e1 e2 G hG I B v Y' q hB hY hv
  have hL0 : 0 ≤ L := by linarith
  have hP := hP L le_rfl
  have hq := ((Asm.isState_iff Em).1 hv).2.2.1.1
  have hlog0 : 0 < 8 * Real.log L := by linarith
  have h20 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  set e := (1 + 1 / (8 * Real.log L)) * Y' with he
  have hw1 : 0 < 1 / (8 * Real.log L) := by positivity
  rcases lt_or_ge Y' P.m with hlow | hhigh
  · -- energies below the gap
    obtain ⟨u₀, hu, hu'⟩ := Asm.split_low Em (by rw [← hmT]; exact hlow) hv
    have hst : ∀ X : Reg I, IsState Em (Asm.cc c) L e q X u₀ := fun X => (hu' e X (fun h0 => by positivity)).mono hL0 hcc le_rfl le_rfl fun _ => subset_rfl
    have hz : ∀ X : Reg I, IsState Em (Asm.cc c) L e q X 0 := fun X => Asm.isState_zero Em hq X
    refine ⟨fun j => if j = 0 then u₀ else 0, ?_, fun j _ X _ => ?_⟩
    · have : ∑ j ∈ Finset.range P.grids, (if j = 0 then u₀ else 0 : T.Fam I) = u₀ := by
        rw [Finset.sum_ite_eq' (Finset.range P.grids) 0 fun _ => u₀]
        exact ite_eq_left (Finset.mem_range.2 (by unfold CalcParam.grids; omega))
      rw [this]
      exact hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hcc h20))) hq)
    · by_cases hj : j = 0
      · simp only [hj, ite_true]; exact hst _
      · simp only [ite_eq_right hj]; exact hz _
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
    have hgood : Asm.GoodCut P L ψ Y' e := by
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
    refine ⟨fun j => Asm.gpF Em ψ G (G j) j v, hsum G hG I B ψ _ _ v Y' q hgood hB le_rfl hv, fun j hj X hX => ?_⟩
    have hs : 0 < L ^ (1 / 5 : ℝ) := by positivity
    have hjs : ((j : ℝ) + 1) * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have h1 : (j : ℝ) ≤ P.grids := by exact_mod_cast hj.le
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hs.le) hP.steps
    refine (hP.loc I B ψ _ _ G (G j) v j Y' q hj.le hgood hB hv).mono_few (fun w hw => (hP.many I ψ _ _ G _ j v w hgood hw).1) hL0 le_rfl le_rfl le_rfl fun w hw => ?_
    exact (Asm.nbhd_mono le_rfl (Set.inter_subset_inter_right _ (Asm.nbhd_mono hjs subset_rfl))).trans (hX w hw)

end thin

/-! ### The grids with small cells -/

section grids

/-- The grid of side `L^{2/5}` number `j`. -/
noncomputable def fG (P : CalcParam) (L : ℝ) (j : ℕ) : Cutting := gridCut (cel L) (1 * L ^ (7 / 20 : ℝ)) (cel L * j / P.grids, cel L * j / P.grids)

/-- Its good set, with a wider collar. -/
noncomputable def fS (P : CalcParam) (L : ℝ) (j : ℕ) : Set Plane := Asm.gd (gridCut (cel L) (2 * L ^ (7 / 20 : ℝ)) (cel L * j / P.grids, cel L * j / P.grids))

/-- The cells near the origin, for every factor. -/
noncomputable def fN (P : CalcParam) (L : ℝ) (j : ℕ) (I : Idx) : Lists (fG P L j) I := fun w => Asm.nr P.n₀ (fG P L j) {x : I.ι w × Plane | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 2}

theorem two_rpow_split {L : ℝ} (hL : 1 ≤ L) (P : CalcParam) : L ≤ L ^ (1 + 2 * P.δ) ∧ L ^ (1 + 2 * P.δ) ≤ L ^ (2 : ℝ) := by
  have h1 := P.δ_pos
  have h2 : P.δ ≤ 1 / 2 := by
    have h3 := P.δ_small
    have h4 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have h5 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hL (by linarith)⟩
  calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)

theorem nr_finite {P : CalcParam} {L : ℝ} (hL : 0 < L) (j : ℕ) (ι : Type) [Fintype ι] : ({p : ι × (fG P L j).Z | ∃ x ∈ (fG P L j).D p.2, (p.1, x) ∈ {x : ι × Plane | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 2}}).Finite := by
  have hℓ : 0 < cel L := by unfold cel; positivity
  obtain ⟨F, hF, -⟩ := Asm.near_fin (ϱ := 1 * L ^ (7 / 20 : ℝ)) (a := (cel L * j / P.grids, cel L * j / P.grids)) hℓ (by positivity) (show 0 ≤ L ^ (1 + 2 * P.δ) / 2 by positivity) (A := {x : ι × Plane | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 2}) ⟨fun _ => 0, fun x hx => hx⟩
  exact (Finset.finite_toSet F).subset hF

/-- **The facts of the grids with small cells.** -/
structure FineAt (P : CalcParam) (ε : ℝ) (L : ℝ) : Prop where
  one : 1 ≤ L
  fits : ∀ j, (fG P L j).Fits (cel L) (L ^ (1 / 3 : ℝ))
  cut : cel L ≤ ε * L
  thin : Thin P L (fS P L)
  short : ∀ j I, Short L (fN P L j I)
  ball : ∀ j I w, ∀ p ∈ fN P L j I w, (fG P L j).D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}
  cells : ∀ j I (B : Reg I) (w : I.W), (B w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4}) → Fintype.card (I.ι w) ≤ P.n₀ →
    IsingCompleteness.nbhd (L ^ (1 / 5 : ℝ)) (Asm.ov _ (fS P L j) ∩ IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) (B w)) ⊆ cellReg (fG P L j) (fN P L j I) (L ^ (1 / 3 : ℝ)) w
  near : ∀ I (B : Reg I) (w : I.W) (j : ℕ), IsingCompleteness.nbhd (L ^ (1 / 5 : ℝ)) (Asm.ov _ (fS P L j) ∩ IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) (B w)) ⊆ IsingCompleteness.nbhd (2 * L ^ (1 / 4 : ℝ)) (B w)
  rad : L ^ (1 + 2 * P.δ) / 4 ≤ Asm.R₃ L

set_option maxHeartbeats 800000 in
theorem fine_at (P : CalcParam) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, FineAt P ε L := by
  have hg : (0 : ℝ) < P.grids := by unfold CalcParam.grids; positivity
  have hY := Asm.P_Y_pos P
  filter_upwards [eventually_ge_atTop 1, Asm.ev_pow 1 hε (show (2 / 5 : ℝ) < 1 by norm_num), Asm.ev_pow 7 (show 0 < 1 / (P.grids : ℝ) by positivity) (show (7 / 20 : ℝ) < 2 / 5 by norm_num),
    Asm.ev_pow 4 one_pos (show (2 / 5 : ℝ) < 1 by norm_num), Asm.ev_pow 8 one_pos (show (1 / 4 : ℝ) < 1 by norm_num), Asm.ev_pow 2 (show (0 : ℝ) < 1 by norm_num) (show (1 / 3 : ℝ) < 7 / 20 by norm_num),
    Asm.ev_log 4 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 40 by norm_num), Asm.ev_const (Real.log (25 * P.n₀ + 1)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 40 by norm_num),
    Asm.ev_log 2 (show (0 : ℝ) < 7 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)] with L hL h1 h2 h3 h4 h5 h6 h7 h8
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at h1 h3 h4
  have hc : cel L = L ^ (2 / 5 : ℝ) := rfl
  have hc1 : 1 ≤ cel L := Real.one_le_rpow hL (by norm_num)
  have hℓ : 0 < cel L := by linarith
  have h7p : 0 < L ^ (7 / 20 : ℝ) := by positivity
  have h720 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h54 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h47 : L ^ (1 / 4 : ℝ) ≤ L ^ (7 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h3p : 0 < L ^ (1 / 3 : ℝ) := by positivity
  obtain ⟨hr1, hr2⟩ := two_rpow_split hL P
  have hfit : ∀ j, (fG P L j).Fits (cel L) (2 * (1 * L ^ (7 / 20 : ℝ))) := fun j => gridCut_fits (cel L) (1 * L ^ (7 / 20 : ℝ)) (cel L * j / P.grids, cel L * j / P.grids) (by positivity) hℓ
  refine ⟨hL, fun j => ⟨(hfit j).small, fun c c' hcc x hx y hy => (by linarith : L ^ (1 / 3 : ℝ) ≤ 2 * (1 * L ^ (7 / 20 : ℝ))).trans ((hfit j).apart c c' hcc x hx y hy)⟩, by rw [hc]; linarith, fun z => ?_, fun j I w => ?_, fun j I w p hp x hx => ?_,
    fun j I B w hB hw => ?_, fun I B w j => ?_, ?_⟩
  · refine Asm.thin (r := L ^ (1 / 4 : ℝ)) (ϱ := 2 * L ^ (7 / 20 : ℝ)) (ℓ := cel L) (M := P.grids) hℓ le_rfl ?_ z
    calc 2 * (L ^ (1 / 4 : ℝ) + 2 * L ^ (7 / 20 : ℝ)) < 7 * L ^ (7 / 20 : ℝ) := by linarith
      _ ≤ 1 / P.grids * L ^ (2 / 5 : ℝ) := h2
      _ = _ := by rw [hc]; ring
  · refine Asm.nr_card (Real.exp_pos _).le fun hw => ?_
    obtain ⟨F, hF, hFc⟩ := Asm.near_fin (ϱ := 1 * L ^ (7 / 20 : ℝ)) (a := (cel L * j / P.grids, cel L * j / P.grids)) hℓ (by positivity) (show 0 ≤ L ^ (1 + 2 * P.δ) / 2 by positivity) (A := {x : I.ι w × Plane | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 2}) ⟨fun _ => 0, fun x hx => hx⟩
    refine ⟨F, hF, hFc.trans ?_⟩
    have g1 : (Fintype.card (I.ι w) : ℝ) ≤ P.n₀ := by exact_mod_cast hw
    have hL2 : 1 ≤ L ^ (2 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have g2 : 2 * (L ^ (1 + 2 * P.δ) / 2) / cel L + 3 ≤ 5 * L ^ (2 : ℝ) := by
      have g3 : 2 * (L ^ (1 + 2 * P.δ) / 2) / cel L ≤ L ^ (1 + 2 * P.δ) := by
        rw [show 2 * (L ^ (1 + 2 * P.δ) / 2) = L ^ (1 + 2 * P.δ) by ring]; exact div_le_self (by positivity) hc1
      linarith
    have g4 : (L ^ (2 : ℝ)) ^ 2 = Real.exp (4 * Real.log L) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]; congr 1; push_cast; ring
    calc (Fintype.card (I.ι w) : ℝ) * (2 * (L ^ (1 + 2 * P.δ) / 2) / cel L + 3) ^ 2 ≤ P.n₀ * (5 * L ^ (2 : ℝ)) ^ 2 := by gcongr
      _ = 25 * P.n₀ * Real.exp (4 * Real.log L) := by rw [mul_pow, g4]; ring
      _ ≤ (25 * P.n₀ + 1) * Real.exp (4 * Real.log L) := by nlinarith [Real.exp_pos (4 * Real.log L)]
      _ = Real.exp (Real.log (25 * P.n₀ + 1) + 4 * Real.log L) := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · obtain ⟨y, hy, hyb⟩ := Asm.mem_nr hp
    have g1 : dist y 0 ≤ L ^ (1 + 2 * P.δ) / 2 := hyb
    have g2 : dist x ((fG P L j).z p.2) ≤ cel L / 2 - 1 * L ^ (7 / 20 : ℝ) := hx
    have g3 : dist y ((fG P L j).z p.2) ≤ cel L / 2 - 1 * L ^ (7 / 20 : ℝ) := hy
    have g4 := dist_triangle4 x ((fG P L j).z p.2) y 0
    rw [dist_comm ((fG P L j).z p.2) y] at g4
    change dist x 0 ≤ _
    rw [hc] at g2 g3
    linarith
  · rintro x ⟨y, ⟨⟨c, hcy⟩, z, hz, hyz⟩, hxy⟩
    have g1 : dist z 0 ≤ L ^ (1 + 2 * P.δ) / 4 := hB hz
    have g2 : dist y ((fG P L j).z c) ≤ cel L / 2 - 2 * L ^ (7 / 20 : ℝ) := hcy
    have key : ∀ y', dist x.2 y' ≤ L ^ (1 / 3 : ℝ) → y' ∈ (fG P L j).D c := fun y' hy' => by
      change dist y' ((fG P L j).z c) ≤ cel L / 2 - 1 * L ^ (7 / 20 : ℝ)
      have g3 := dist_triangle4 y' x.2 y ((fG P L j).z c)
      rw [dist_comm y' x.2] at g3
      linarith
    refine ⟨c, (Asm.mem_nr_iff hw (nr_finite hL0 j _)).2 ⟨x.2, key x.2 (by rw [dist_self]; exact h3p.le), ?_⟩, key⟩
    change dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 2
    have g4 := dist_triangle4 x.2 y z 0
    simp only at hyz
    linarith
  · exact (Asm.nbhd_mono le_rfl Set.inter_subset_right).trans ((Asm.nbhd_nbhd _ _ _).trans (Asm.nbhd_mono (by linarith) subset_rfl))
  · have g1 : L ^ (2 : ℝ) ≤ Asm.R₃ L := by
      unfold Asm.R₃
      rw [Real.rpow_def_of_pos hL0]
      exact Real.exp_le_exp.2 (by linarith)
    have g2 : 0 < L ^ (1 + 2 * P.δ) := by positivity
    linarith

/-- The number of the clusters of a configuration in the domain. -/
theorem room_card (P : CalcParam) {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) : n ≤ P.n₀ := by
  by_contra hn
  have hm := P.m_pos
  have hY := Asm.P_Y_pos P
  have h1 := Asm.n₀_ge P
  have h2 : (P.n₀ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.lt_of_not_le hn
  rw [div_le_iff₀ hm] at h1
  have h3 : ∑ _c : Fin n, (1 - 1 / 6) * P.m ≤ ∑ c, (l c).1 := Finset.sum_le_sum fun c _ => (h.1 c).1.le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 := h.2
  nlinarith

/-- **The cells near the origin are reached only from the cells near the origin.** -/
theorem fine_reach {P : CalcParam} (𝒟 : OpData P) {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) (j : ℕ) : Reach 𝒟 (fG P L j) L (fN P L j I) (fN P L j J) Ψ := by
  intro w z n o c t l h1 h2 i
  have hL0 := hΨ.scale_pos
  have h3 := Steps.blk_ne 𝒟 n h2
  have hr := Steps.room_of_cutf 𝒟 n h3.1
  have h4 := (hΨ.occupied w z n o t _ h3.2).2
  have h5 : Fintype.card (J.ι z) ≤ P.n₀ := by
    have h6 := Fintype.card_le_of_surjective _ h4
    rw [Fintype.card_fin] at h6
    exact h6.trans (room_card P hr)
  obtain ⟨x, hx1, hx2⟩ := Asm.mem_nr (h1 i)
  exact (Asm.mem_nr_iff h5 (nr_finite hL0 j _)).2 ⟨x, hx1, hx2⟩

end grids

section split
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **Every state near the origin is a sum of states that are good for one grid of small cells each.** -/
theorem fine_split (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m) (𝒟 : OpData P) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), (∀ w, B w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ) / 4}) → Y' ≤ 81 / 80 * P.Y →
    IsState Em c L Y' q B v → ∃ u : ℕ → T.Fam I, ‖v - ∑ j ∈ Finset.range P.grids, u j‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧ ∀ j < P.grids, IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') q (cellReg (fG P L j) (fN P L j I) (L ^ (1 / 3 : ℝ))) (u j) ∧
      IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') q (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) (u j) := by
  intro c hc
  obtain ⟨L₀, h⟩ := eventually_atTop.1 ((thin_split Em hIn hω hmT 𝒟 hc).and (fine_at P one_pos))
  refine ⟨Asm.cc c, Asm.cc_pos hc, L₀, fun L hL I B v Y' q hB hY hv => ?_⟩
  obtain ⟨h1, h2⟩ := h L hL
  obtain ⟨u, hu, hu'⟩ := h1 (fS P L) h2.thin I B v Y' q (fun w => ⟨fun _ => 0, (hB w).trans fun x hx => le_trans hx h2.rad⟩) hY hv
  exact ⟨u, hu, fun j hj => ⟨hu' j hj _ fun w hw => h2.cells j I B w (hB w) hw, hu' j hj _ fun w _ => h2.near I B w j⟩⟩

end split

end IsingCompleteness.Bst
