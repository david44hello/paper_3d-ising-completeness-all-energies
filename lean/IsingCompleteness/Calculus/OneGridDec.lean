-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridCollar

/-!
# The decomposition of a vector into parts that are good for one grid each

For one component. `gp j x = F E_{G_j} (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0}) x` is the part number `j`, with a cutoff `F` of the energy. The parts are localized near the good set of the grid `j` and near every region on which `x` lives, and their sum is `x` up to a small error.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section adjoint
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem wK_succ' (G : ℕ → Set Plane) (q : ℕ) (f : S.KK ω ι) : wK S ω ι G (q + 1) f = wK S ω ι (fun j => G (j + 1)) q (f - S.KE ω (ov ι (G 0)) f) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [wK_succ, ih, wK_succ]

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

end cut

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

end sum

end IsingCompleteness.OG
