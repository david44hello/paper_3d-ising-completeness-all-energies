-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyCollar

/-!
# The decomposition of a vector into parts that are good for one grid each

For one component. `gp j x = F E_{G_j} (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0}) x` is the part number `j`, with a cutoff `F` of the energy. The parts are localized near the good set of the grid `j` and near every region on which `x` lives, and their sum is `x` up to a small error.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section adjoint
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem wK_congr {G G' : ℕ → Set Plane} (q : ℕ) (h : ∀ j < q, G j = G' j) : wK S ω ι G q = wK S ω ι G' q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : ∀ G : ℕ → Set Plane, wK S ω ι G (q + 1) = (ContinuousLinearMap.id ℂ _ - S.KE ω (ov ι (G q))).comp (wK S ω ι G q) := fun _ => rfl
    rw [h1, h1, ih fun j hj => h j (by omega), h q (by omega)]

theorem wK_succ' (G : ℕ → Set Plane) (q : ℕ) (f : S.KK ω ι) : wK S ω ι G (q + 1) f = wK S ω ι (fun j => G (j + 1)) q (f - S.KE ω (ov ι (G 0)) f) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [wK_succ, ih, wK_succ]

theorem wK_adjoint (G : ℕ → Set Plane) (q : ℕ) (f g : S.KK ω ι) : ⟪wK S ω ι G q f, g⟫_ℂ = ⟪f, wK S ω ι (fun j => G (q - 1 - j)) q g⟫_ℂ := by
  induction q generalizing g with
  | zero => rfl
  | succ q ih =>
    rw [wK_succ, inner_sub_left, KE_inner, ← inner_sub_right, ih, wK_succ']
    have : wK S ω ι (fun j => G (q - 1 - j)) q = wK S ω ι (fun j => G (q + 1 - 1 - (j + 1))) q := wK_congr q fun j _ => by congr 1; omega
    rw [this]; rfl

end adjoint

/-! ### The cutoff -/

section cut
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]
variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

theorem cutH_occupied (hψ : IsCut m Y Λ d e ψ) (hm : 0 < m) (x : T.HH ι) : T.Occupied (cutH T ψ ι x) := by
  change T.occ (T.ecut ψ ι (T.occ x)) = T.ecut ψ ι (T.occ x)
  rw [ecut_occ hm hψ, occ_idem]

theorem cutH_energies (hψ : IsCut m Y Λ d e ψ) (hm : 0 < m) (he : 0 ≤ e) (x : T.HH ι) : EnergiesIn (T.stepH ι) (Set.Iic e) (cutH T ψ ι x) := ecut_energies hm hψ he _

/-- A cutoff that is one on the energies of an occupied vector changes little. -/
theorem cutH_sub_le (hm : 0 < m) (hmT : m = T.m) (hψ : IsCut m Y Λ d e ψ) (hd : m ≤ d) {Y' : ℝ} (hY : Y' ≤ d) (v u : T.HH ι) (hv : T.Occupied v) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y') u) :
    ‖cutH T ψ ι v - v‖ ≤ 2 * ‖v - u‖ := by
  have h1 : cutH T ψ ι u = T.occ u := ecut_fix hm hmT hψ hY hd u hu
  have e1 : cutH T ψ ι v - v = cutH T ψ ι (v - u) - T.occ (v - u) := by
    rw [map_sub, map_sub, h1, show T.occ v = v from hv]; abel
  rw [e1, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (cutH_norm_le hψ _) (occ_norm_le _))

theorem occ_inner (a b : T.HH ι) : ⟪T.occ a, b⟫_ℂ = ⟪a, T.occ b⟫_ℂ := by
  have : ContinuousLinearMap.adjoint (T.occ : T.HH ι →L[ℂ] T.HH ι) = T.occ := by
    rw [occ_eq, HT.adjoint_map]
    congr 1; funext i
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, offVac_ap, offVac_ap, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  conv_lhs => rw [← this]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem cutH_inner (hm : 0 < m) (hψ : IsCut m Y Λ d e ψ) (x y : T.HH ι) : ⟪cutH T ψ ι x, y⟫_ℂ = ⟪x, cutH T ψ ι y⟫_ℂ := by
  rw [cutH_ap, cutH_ap, ecut_inner, occ_inner, ecut_occ hm hψ]

end cut

/-! ### The parts -/

section dec
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]
variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}
variable {n₁ : ℕ} {ε s R : ℝ} {Ψ : Set (ℝ → ℝ)}

/-- `E_X (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0})` maps functions over `A` to functions over `X` near `A`. -/
theorem out_KE_wK (hQ : QlAt S ω n₁ ε s R Ψ) (hι : Fintype.card ι ≤ n₁) (G : ℕ → Set Plane) (X : Set (ι × Plane)) (j : ℕ) {A : Set (ι × Plane)} (hA : InBalls (R - (j + 1) * s) A) (h₀ : S.KK ω ι) :
    out (X ∩ nbhd ((j + 1) * s) A) (S.KE ω X (wK S ω ι G j h₀)) ≤ 2 * (3 ^ j * (out A h₀ + ε * ‖h₀‖)) := by
  have hs := hQ.s_nonneg
  have hjs : 0 ≤ (j : ℝ) * s := by positivity
  have hA₁ : InBalls (R - j * s) A := hA.mono subset_rfl (by linarith)
  have h1 := out_wK hQ hι G j hA₁ h₀
  have hA₂ : InBalls R (nbhd (j * s) A) := hA.nbhd.mono subset_rfl (by linarith)
  have h2 := out_KE hQ hι hA₂ X (wK S ω ι G j h₀)
  have hsub : X ∩ nbhd s (nbhd (j * s) A) ⊆ X ∩ nbhd ((j + 1) * s) A :=
    Set.inter_subset_inter_right _ ((nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl))
  have h6 : ε * ‖wK S ω ι G j h₀‖ ≤ ε * ‖h₀‖ := mul_le_mul_of_nonneg_left (wK_norm_le _ _ _) hQ.ε_nonneg
  refine ((out_mono hsub _).trans h2).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  linarith

variable (hQ : QlAt S ω n₁ ε s R Ψ) (hι : Fintype.card ι ≤ n₁) (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ)
  (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m)
include hQ hι hψ hΨ hIn hω hm

/-- **The parts of a localized vector are localized** near the good set and near the region. -/
theorem out_gp (G : ℕ → Set Plane) (X : Set (ι × Plane)) (j : ℕ) {A : Set (ι × Plane)} (hA : InBalls (R - (j + 1) * s) A) (h₀ : S.KK ω ι) :
    out (nbhd s (X ∩ nbhd ((j + 1) * s) A)) (Em.emb ι (cutH T ψ ι (Em.back ι (S.KE ω X (wK S ω ι G j h₀))))) ≤ 3 ^ (j + 1) * (out A h₀ + ε * ‖h₀‖) := by
  have h3 := out_KE_wK hQ hι G X j hA h₀
  have hA₃ : InBalls R (X ∩ nbhd ((j + 1) * s) A) := by
    have h4 := hA.nbhd (s := (j + 1) * s)
    rw [sub_add_cancel] at h4
    exact h4.mono Set.inter_subset_right le_rfl
  have h4 := out_cutH_back hQ hι hψ hΨ Em hIn hω hm hA₃ (S.KE ω X (wK S ω ι G j h₀))
  have h5 : ε * ‖S.KE ω X (wK S ω ι G j h₀)‖ ≤ ε * ‖h₀‖ := mul_le_mul_of_nonneg_left ((KE_apply_le _ _).trans (wK_norm_le _ _ _)) hQ.ε_nonneg
  have h7 : 0 ≤ ε * ‖h₀‖ := mul_nonneg hQ.ε_nonneg (norm_nonneg _)
  have h8 := out_nonneg A h₀
  have h9 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have h10 : ε * ‖h₀‖ ≤ 3 ^ j * (out A h₀ + ε * ‖h₀‖) := by nlinarith
  rw [pow_succ]
  linarith

/-- What is left after `j` parts is localized near the region. -/
theorem out_gw (G : ℕ → Set Plane) (j : ℕ) {A : Set (ι × Plane)} (hA : InBalls (R - (j + 1) * s) A) (h₀ : S.KK ω ι) :
    out (nbhd ((j + 1) * s) A) (Em.emb ι (cutH T ψ ι (Em.back ι (wK S ω ι G j h₀)))) ≤ 3 ^ (j + 1) * (out A h₀ + ε * ‖h₀‖) := by
  have hs := hQ.s_nonneg
  have hjs : 0 ≤ (j : ℝ) * s := by positivity
  have hA₂ : InBalls R (nbhd (j * s) A) := hA.nbhd.mono subset_rfl (by linarith)
  have h2 := out_cutH_back hQ hι hψ hΨ Em hIn hω hm hA₂ (wK S ω ι G j h₀)
  have h3 := out_wK hQ hι G j (hA.mono subset_rfl (by linarith) : InBalls (R - j * s) A) h₀
  have h4 : ε * ‖wK S ω ι G j h₀‖ ≤ ε * ‖h₀‖ := mul_le_mul_of_nonneg_left (wK_norm_le _ _ _) hQ.ε_nonneg
  have h7 : 0 ≤ ε * ‖h₀‖ := mul_nonneg hQ.ε_nonneg (norm_nonneg _)
  have h8 := out_nonneg A h₀
  have h9 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have hsub : nbhd s (nbhd (j * s) A) ⊆ nbhd ((j + 1) * s) A := (nbhd_nbhd _ _ _).trans (nbhd_mono (by linarith) subset_rfl)
  refine (out_mono hsub _).trans (h2.trans ?_)
  rw [pow_succ]
  nlinarith

end dec

/-! ### The sum of the parts -/

section sum
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ι : Type} [Fintype ι]
variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ}

variable (S ω) in
/-- The product of the `1 - E_{G_j}` is small on localized vectors with a cutoff in the energy. -/
structure ColAt (n₁ q : ℕ) (C₀ η R : ℝ) (G : ℕ → Set Plane) (Ψ : Set (ℝ → ℝ)) : Prop where
  C_nonneg : 0 ≤ C₀
  η_nonneg : 0 ≤ η
  fwd : ∀ (ι : Type) [Fintype ι] (B : Set (ι × Plane)), Fintype.card ι ≤ n₁ → InBalls R B → ∀ ψ ∈ Ψ, ∀ g : S.KK ω ι, ‖wK S ω ι G q (cutK S ω ψ ι g)‖ ≤ C₀ * out B (cutK S ω ψ ι g) + η * ‖g‖

variable {n₁ q : ℕ} {ε s R C₀ η : ℝ} {Ψ : Set (ℝ → ℝ)} {G : ℕ → Set Plane}

/-- What is left of a state after all parts is small. -/
theorem rem_state (hC : ColAt S ω n₁ q C₀ η R G Ψ) (hι : Fintype.card ι ≤ n₁) (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ) (hm : 0 < m) (hmT : m = T.m) (hd : m ≤ d) {Y' : ℝ} (hY : Y' ≤ d)
    {B : Set (ι × Plane)} (hB : InBalls R B) (v u : T.HH ι) (hv : T.Occupied v) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y') u) :
    ‖wK S ω ι G q (Em.emb ι v)‖ ≤ (2 * C₀ + 2) * (out B (Em.emb ι v) + ‖v - u‖) + η * ‖v‖ := by
  set a := cutH T ψ ι v with ha
  set f := Em.emb ι a with hf
  have h1 : ‖a - v‖ ≤ 2 * ‖v - u‖ := cutH_sub_le hm hmT hψ hd hY v u hv hu
  have h2 : out B f ≤ out B (Em.emb ι v) + 2 * ‖v - u‖ := by
    have h3 := out_add B (Em.emb ι v) (Em.emb ι (a - v))
    rw [← map_add, add_sub_cancel] at h3
    refine h3.trans (add_le_add_right ((out_le _ _).trans ?_) _)
    rw [(Em.emb ι).norm_map]; exact h1
  have h5 : f = cutK S ω ψ ι (Em.emb ι (T.occ v)) := by rw [hf, ha, cutH_ap, emb_ecut Em hm hψ]
  have h6 := hC.fwd ι B hι hB ψ hΨ (Em.emb ι (T.occ v))
  rw [← h5, (Em.emb ι).norm_map] at h6
  have h7 := mul_le_mul_of_nonneg_left (occ_norm_le v) hC.η_nonneg
  have e1 : Em.emb ι v = f - Em.emb ι (a - v) := by rw [hf, ← map_sub, sub_sub_cancel]
  have h8 : ‖wK S ω ι G q (Em.emb ι (a - v))‖ ≤ 2 * ‖v - u‖ := (wK_norm_le _ _ _).trans (by rw [(Em.emb ι).norm_map]; exact h1)
  have h9 : ‖wK S ω ι G q (Em.emb ι v)‖ ≤ ‖wK S ω ι G q f‖ + ‖wK S ω ι G q (Em.emb ι (a - v))‖ := by
    conv_lhs => rw [e1, map_sub]
    exact norm_sub_le _ _
  have h12 := norm_nonneg (v - u)
  have h13 := out_nonneg B (Em.emb ι v)
  have h14 := mul_le_mul_of_nonneg_left h2 hC.C_nonneg
  nlinarith [hC.C_nonneg]

/-- The sum of the parts, exactly. -/
theorem sum_gp (ψ : ℝ → ℝ) (G : ℕ → Set Plane) (q : ℕ) (v : T.HH ι) :
    ∑ j ∈ Finset.range q, cutH T ψ ι (Em.back ι (S.KE ω (ov ι (G j)) (wK S ω ι G j (Em.emb ι v)))) = cutH T ψ ι v - cutH T ψ ι (Em.back ι (wK S ω ι G q (Em.emb ι v))) := by
  rw [← map_sum, ← map_sum, sum_wK, map_sub, map_sub, back_emb]

/-- **A state is the sum of its parts.** -/
theorem dec_state (hC : ColAt S ω n₁ q C₀ η R G Ψ) (hι : Fintype.card ι ≤ n₁) (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ) (hm : 0 < m) (hmT : m = T.m) (hd : m ≤ d) {Y' : ℝ} (hY : Y' ≤ d)
    {B : Set (ι × Plane)} (hB : InBalls R B) (v u : T.HH ι) (hv : T.Occupied v) (hu : EnergiesIn (T.stepH ι) (Set.Iic Y') u) :
    ‖v - ∑ j ∈ Finset.range q, cutH T ψ ι (Em.back ι (S.KE ω (ov ι (G j)) (wK S ω ι G j (Em.emb ι v))))‖ ≤ (2 * C₀ + 4) * (out B (Em.emb ι v) + ‖v - u‖) + η * ‖v‖ := by
  rw [sum_gp]
  have h1 := cutH_sub_le hm hmT hψ hd hY v u hv hu
  have h2 := rem_state Em hC hι hψ hΨ hm hmT hd hY hB v u hv hu
  have e1 : v - (cutH T ψ ι v - cutH T ψ ι (Em.back ι (wK S ω ι G q (Em.emb ι v)))) = -(cutH T ψ ι v - v) + cutH T ψ ι (Em.back ι (wK S ω ι G q (Em.emb ι v))) := by abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h3 : ‖cutH T ψ ι (Em.back ι (wK S ω ι G q (Em.emb ι v)))‖ ≤ _ := ((cutH_norm_le hψ _).trans (back_norm_le Em _)).trans h2
  have h4 := out_nonneg B (Em.emb ι v)
  have h5 := norm_nonneg (v - u)
  linarith

end sum

end IsingCompleteness.Asm
