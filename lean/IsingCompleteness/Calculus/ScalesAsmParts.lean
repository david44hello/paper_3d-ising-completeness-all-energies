-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.ScalesAsmCut

/-!
# The parts of a state at a large scale

`ptF ψ L' B j` is the part number `j` of a family for the grids of the scale `L'`, with the cutoff `ψ` of the energy and the regions `B`. The errors are exponentially small at the scale `L ≤ L'`.
-/

@[expose] public section

namespace IsingCompleteness.ScA
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section defs
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The good set of the grid `j` with the collar of width `a L^{7/20}`: the points of the tiles at distance at least `a L^{7/20}` from the lines. -/
def gset (a L : ℝ) (j : ℕ) : Set Plane := gd (𝒟.gridW a L j)

/-- Good sets of the grids, with any collars of width between `6/5` and `2` in units of `L^{7/20}`. -/
def GridSets (L : ℝ) (G : ℕ → Set Plane) : Prop := ∃ a : ℕ → ℝ, (∀ i, 6 / 5 ≤ a i ∧ a i ≤ 2) ∧ ∀ i, G i = gset 𝒟 (a i) L i

/-- The part of a family: `F E_X (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0})` in every component, for a set `X` of the plane. -/
noncomputable def gpF {I : Idx} (ψ : ℝ → ℝ) (G : ℕ → Set Plane) (X : Set Plane) (j : ℕ) : T.Fam I →L[ℂ] T.Fam I :=
  famMap T fun w => (cutH T ψ (I.ι w)).comp ((Em.back _).comp ((S.KE ω (ov (I.ι w) X)).comp ((wK S ω (I.ι w) G j).comp (Em.emb _).toContinuousLinearMap)))

/-- The cutoffs that may be used at the scale `L`. -/
def GoodCut (P : CalcParam) (L : ℝ) (ψ : ℝ → ℝ) (d e : ℝ) : Prop := ∃ Λ ≤ L ^ (1 / 100 : ℝ), IsCut P.m P.Y Λ d e ψ ∧ P.m ≤ d ∧ d ≤ e ∧ e ≤ 21 / 20 * P.Y

/-- The new rate of the exponentially small errors. -/
noncomputable def cc (c : ℝ) : ℝ := min c 1 / 2

theorem cc_pos {c : ℝ} (hc : 0 < c) : 0 < cc c := by unfold cc; positivity

theorem cc_le {c : ℝ} (hc : 0 < c) : cc c ≤ c := by unfold cc; have h1 := min_le_left c 1; have h2 : 0 < min c 1 := lt_min hc one_pos; linarith

theorem n₀_ge (P : CalcParam) : 2 * P.Y / P.m ≤ P.n₀ := Nat.le_ceil _

theorem n₀_many (P : CalcParam) {e : ℝ} (he : e ≤ 21 / 20 * P.Y) {n : ℕ} (hn : ¬n ≤ P.n₀) : e < P.m * n := by
  have h1 := n₀_ge P
  have h2 : (P.n₀ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.lt_of_not_le hn
  have hm := P.m_pos
  have hY := P_Y_pos P
  rw [div_le_iff₀ hm] at h1
  nlinarith

end defs

/-! ### Numbers -/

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

/-- The numbers that the parts need. -/
theorem num_at (q : ℕ) {ε₁ : ℝ} (hε : 0 < ε₁) (n₀ : ℕ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ (q + 4) * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) ∧ Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) + (q + 4) * L ^ (1 / 5 : ℝ) ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) ∧
    L ^ (1 / 3 : ℝ) + L ^ (1 / 5 : ℝ) ≤ 1 / 5 * L ^ (7 / 20 : ℝ) ∧ (∀ L' ≥ L, 2 * (L ^ (1 / 4 : ℝ) + 2 * L' ^ (7 / 20 : ℝ)) < ε₁ * L' / (q + 1)) ∧ (∀ L' ≥ L, 5 * L' ^ (1 / 4 : ℝ) ≤ ε₁ * L') ∧ (∀ L' ≥ L, 1 ≤ ε₁ * L') ∧
      (n₀ : ℝ) * (2 * (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) + 3) ^ 2 ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := by
  have hall : ∀ᶠ L' : ℝ in atTop, (6 * L' ^ (7 / 20 : ℝ) < ε₁ * L' / (q + 1)) ∧ 5 * L' ^ (1 / 4 : ℝ) ≤ ε₁ * L' ∧ 1 ≤ ε₁ * L' := by
    have hq : (0 : ℝ) < q + 1 := by positivity
    filter_upwards [ev_pow 7 (show 0 < ε₁ / (q + 1) by positivity) (show (7 / 20 : ℝ) < 1 by norm_num), ev_pow 5 hε (show (1 / 4 : ℝ) < 1 by norm_num), ev_const 1 hε (show (0 : ℝ) < 1 by norm_num),
      eventually_ge_atTop 1] with L' h1 h2 h3 h4
    rw [Real.rpow_one] at h1 h2 h3
    refine ⟨?_, by linarith, h3⟩
    have : 0 < L' ^ (7 / 20 : ℝ) := by positivity
    calc 6 * L' ^ (7 / 20 : ℝ) < 7 * L' ^ (7 / 20 : ℝ) := by linarith
      _ ≤ ε₁ / (q + 1) * L' := h1
      _ = _ := by ring
  filter_upwards [eventually_ge_atTop 1, ev_pow (q + 4) one_pos (show (1 / 5 : ℝ) < 1 / 4 by norm_num), ev_log (1 / 5) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num),
    ev_const (Real.log (q + 5)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_pow 2 (show (0 : ℝ) < 1 / 5 by norm_num) (show (1 / 3 : ℝ) < 7 / 20 by norm_num), eventually_forall_ge_atTop.2 hall,
    ev_const (Real.log (2 * (49 * n₀ + 1))) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 40 by norm_num), ev_pow 8 (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 100 : ℝ) < 1 / 40 by norm_num)]
    with L hL h1 h2 h3 h4 h5 h6 h7
  have hL0 : 0 < L := by linarith
  have hu : 0 < L ^ (1 / 100 : ℝ) := by positivity
  refine ⟨hL, by linarith, ?_, ?_, fun L' hL' => ?_, fun L' hL' => (h5 L' hL').2.1, fun L' hL' => (h5 L' hL').2.2, ?_⟩
  · have e1 : L ^ (1 / 5 : ℝ) ≤ Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := by rw [Real.rpow_def_of_pos hL0 (1 / 5 : ℝ)]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : (q : ℝ) + 5 ≤ Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp (by positivity)).1 h3
    have e3 : Real.exp (4 * L ^ (1 / 100 : ℝ)) = Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) * Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (1 / 2 * L ^ (1 / 100 : ℝ)) ≤ Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    have e5 := Real.exp_pos (7 / 2 * L ^ (1 / 100 : ℝ))
    rw [e3]
    calc Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) + (q + 4) * L ^ (1 / 5 : ℝ) ≤ Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) + (q + 4) * Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (e1.trans e4) (by positivity))
      _ = Real.exp (7 / 2 * L ^ (1 / 100 : ℝ)) * (q + 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 e5.le
  · have : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith
  · have hL'0 : 0 < L' := by linarith
    have e1 : L ^ (1 / 4 : ℝ) ≤ L' ^ (7 / 20 : ℝ) := (Real.rpow_le_rpow hL0.le hL' (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have := (h5 L' hL').1
    linarith
  · have e1 : 1 ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := Real.one_le_exp (by positivity)
    have e2 : (2 * (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) + 3) ^ 2 ≤ (7 * Real.exp (4 * L ^ (1 / 100 : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e3 : Real.exp (4 * L ^ (1 / 100 : ℝ)) ^ 2 = Real.exp (8 * L ^ (1 / 100 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (n₀ : ℝ) * (2 * (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) + 3) ^ 2 ≤ n₀ * (7 * Real.exp (4 * L ^ (1 / 100 : ℝ))) ^ 2 := by gcongr
      _ = 49 * n₀ * Real.exp (8 * L ^ (1 / 100 : ℝ)) := by rw [mul_pow, e3]; ring
      _ ≤ (49 * n₀ + 1) * Real.exp (8 * L ^ (1 / 100 : ℝ)) := by nlinarith [Real.exp_pos (8 * L ^ (1 / 100 : ℝ))]
      _ = 1 / 2 * Real.exp (Real.log (2 * (49 * n₀ + 1)) + 8 * L ^ (1 / 100 : ℝ)) := by rw [Real.exp_add, Real.exp_log (by positivity)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

/-! ### The cells near a region -/

section cells
variable {P : CalcParam} (𝒟 : OpData P)

/-- The cells of a grid near regions in balls: the grid fits, and there are not too many cells. -/
theorem fine_grid {L L' : ℝ} (hL : 1 ≤ L) (hLL : L ≤ L') (h1 : 1 ≤ 𝒟.ε₁ * L') (j : ℕ) : CutFine (𝒟.grid L' j) 𝒟.ε₁ L' L := by
  have hL'1 : 1 ≤ L' := hL.trans hLL
  have hL'0 : 0 < L' := by linarith
  have hL0 : 0 < L := by linarith
  have hfit := gridCut_fits (𝒟.ε₁ * L') (1 * L' ^ (7 / 20 : ℝ)) (𝒟.ε₁ * L' * j / P.grids, 𝒟.ε₁ * L' * j / P.grids) (by positivity) (by linarith)
  have hd : L ^ (1 / 3 : ℝ) ≤ 2 * (1 * L' ^ (7 / 20 : ℝ)) := by
    have e1 : L ^ (1 / 3 : ℝ) ≤ L' ^ (7 / 20 : ℝ) := (Real.rpow_le_rpow hL0.le hLL (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hL'1 (by norm_num))
    have : 0 ≤ L' ^ (7 / 20 : ℝ) := by positivity
    linarith
  exact ⟨hfit.small, fun c c' hc x hx y hy => hd.trans (hfit.apart c c' hc x hx y hy)⟩

/-- The pairs of a factor and a cell that meet a region in balls are finitely many, and not too many. -/
theorem short_near {L L' R : ℝ} (hL' : 0 < L') (h1 : 1 ≤ 𝒟.ε₁ * L') (hR : 0 ≤ R) (hR' : R ≤ (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) * (𝒟.ε₁ * L'))
    (hn : (P.n₀ : ℝ) * (2 * (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) + 3) ^ 2 ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))) (j : ℕ) {ι : Type} [Fintype ι] {A : Set (ι × Plane)} (hA : InBalls R A) (hw : Fintype.card ι ≤ P.n₀) :
    ∃ F : Finset (ι × (𝒟.grid L' j).Z), {p : ι × (𝒟.grid L' j).Z | ∃ x ∈ (𝒟.grid L' j).D p.2, (p.1, x) ∈ A} ⊆ F ∧ (F.card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := by
  have hℓ : 0 < 𝒟.ε₁ * L' := by linarith
  obtain ⟨F, hF, hFc⟩ := near_fin (ϱ := 1 * L' ^ (7 / 20 : ℝ)) (a := (𝒟.ε₁ * L' * j / P.grids, 𝒟.ε₁ * L' * j / P.grids)) hℓ (by positivity) hR hA
  refine ⟨F, hF, hFc.trans (le_trans ?_ hn)⟩
  have h2 : (Fintype.card ι : ℝ) ≤ P.n₀ := by exact_mod_cast hw
  have h3 : R / (𝒟.ε₁ * L') ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1 := (div_le_iff₀ hℓ).2 hR'
  have h4 : 2 * R / (𝒟.ε₁ * L') = 2 * (R / (𝒟.ε₁ * L')) := by ring
  have h5 : 0 ≤ R / (𝒟.ε₁ * L') := by positivity
  rw [h4]
  gcongr

theorem mem_near {L : ℝ} {j : ℕ} {ι : Type} [Fintype ι] {B : Set (ι × Plane)} {p : ι × (𝒟.grid L j).Z} (h : p ∈ 𝒟.near L j B) : Fintype.card ι ≤ P.n₀ ∧ ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B := by
  classical
  unfold OpData.near at h
  split_ifs at h with hc
  · exact (Set.Finite.mem_toFinset hc).1 h
  · exact absurd h (Finset.notMem_empty _)

theorem mem_near_of {L : ℝ} {j : ℕ} {ι : Type} [Fintype ι] {B : Set (ι × Plane)} {p : ι × (𝒟.grid L j).Z} (hf : {p : ι × (𝒟.grid L j).Z | ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B}.Finite)
    (hι : Fintype.card ι ≤ P.n₀) (h : ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B) : p ∈ 𝒟.near L j B := by
  classical
  have hf' : {c : ι × (𝒟.grid L j).Z | Fintype.card ι ≤ P.n₀ ∧ ∃ x : Plane, x ∈ (𝒟.grid L j).D c.2 ∧ (c.1, x) ∈ nbhd (𝒟.ε₁ * L) B}.Finite := hf.subset fun p hp => hp.2
  unfold OpData.near
  rw [dite_eq_left hf']
  exact (Set.Finite.mem_toFinset hf').2 ⟨hι, h⟩

theorem near_card {L b : ℝ} (hb : 0 ≤ b) {j : ℕ} {ι : Type} [Fintype ι] {B : Set (ι × Plane)}
    (h : Fintype.card ι ≤ P.n₀ → ∃ F : Finset (ι × (𝒟.grid L j).Z), {p : ι × (𝒟.grid L j).Z | ∃ x ∈ (𝒟.grid L j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) B} ⊆ F ∧ (F.card : ℝ) ≤ b) :
    ((𝒟.near L j B).card : ℝ) ≤ b := by
  by_cases hι : Fintype.card ι ≤ P.n₀
  · obtain ⟨F, hF, hFc⟩ := h hι
    refine le_trans ?_ hFc
    exact_mod_cast Finset.card_le_card fun p hp => hF (mem_near 𝒟 hp).2
  · have : 𝒟.near L j B = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => hι (mem_near 𝒟 hp).1
    rw [this]; simpa using hb

/-- Points near the good set and near the region lie in the cells near the region, with a margin. -/
theorem sub_cells {L' s r a : ℝ} (hr : 0 ≤ r) (ha : 6 / 5 ≤ a) (hrs : r + s ≤ 1 / 5 * L' ^ (7 / 20 : ℝ)) (hL' : 0 ≤ L') (j : ℕ) {ι : Type} [Fintype ι] {A B : Set (ι × Plane)} (hA : nbhd s A ⊆ nbhd (𝒟.ε₁ * L') B)
    (hι : Fintype.card ι ≤ P.n₀) (hf : {p : ι × (𝒟.grid L' j).Z | ∃ x ∈ (𝒟.grid L' j).D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L') B}.Finite) :
    nbhd s (ov ι (gset 𝒟 a L' j) ∩ A) ⊆ {x | ∃ c, (x.1, c) ∈ 𝒟.near L' j B ∧ ∀ y, dist x.2 y ≤ r → y ∈ (𝒟.grid L' j).D c} := by
  rintro x ⟨y, ⟨⟨c, hc⟩, hyA⟩, hxy⟩
  have h7 : 0 ≤ L' ^ (7 / 20 : ℝ) := by positivity
  have key : ∀ y', dist x.2 y' ≤ r → y' ∈ (𝒟.grid L' j).D c := fun y' hy' => by
    change dist y (𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.2 : ℝ) + 1 / 2)) ≤ 𝒟.ε₁ * L' / 2 - a * L' ^ (7 / 20 : ℝ) at hc
    change dist y' (𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.2 : ℝ) + 1 / 2)) ≤ 𝒟.ε₁ * L' / 2 - 1 * L' ^ (7 / 20 : ℝ)
    have h1 := dist_triangle4 y' x.2 y (𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L' * j / P.grids + 𝒟.ε₁ * L' * ((c.2 : ℝ) + 1 / 2))
    rw [dist_comm y' x.2] at h1
    have h2 : 6 / 5 * L' ^ (7 / 20 : ℝ) ≤ a * L' ^ (7 / 20 : ℝ) := mul_le_mul_of_nonneg_right ha h7
    linarith
  exact ⟨c, mem_near_of 𝒟 hf hι ⟨x.2, key x.2 (by simpa using hr), hA ⟨y, hyA, hxy⟩⟩, key⟩

/-- Larger collars, smaller good sets. -/
theorem gset_mono {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (j : ℕ) {t : ℝ} (ht : t ≤ (b - a) * L ^ (7 / 20 : ℝ)) {x y : Plane} (hy : y ∈ gset 𝒟 b L j) (hxy : dist x y ≤ t) : x ∈ gset 𝒟 a L j := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨c, ?_⟩
  change dist y (𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.2 : ℝ) + 1 / 2)) ≤ 𝒟.ε₁ * L / 2 - b * L ^ (7 / 20 : ℝ) at hc
  change dist x (𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.2 : ℝ) + 1 / 2)) ≤ 𝒟.ε₁ * L / 2 - a * L ^ (7 / 20 : ℝ)
  have h1 := dist_triangle x y (𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.1 : ℝ) + 1 / 2), 𝒟.ε₁ * L * j / P.grids + 𝒟.ε₁ * L * ((c.2 : ℝ) + 1 / 2))
  linarith

end cells

end IsingCompleteness.ScA
