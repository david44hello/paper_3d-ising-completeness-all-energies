-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneAna

/-!
# The synthesis of a state of the blocks is a state

Only names with all factors matter, since the symbols vanish if a factor is empty.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

/-! ### The synthesis of a state -/

section syn
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- Plain square summable families of vectors of `n` clusters. -/
abbrev Pl (T : ScalingLimit S) (W : Type) (n : ℕ) : Type := lp (fun _ : W => T.HH (Fin n)) 2

open Classical in
/-- The components of the projection to the names that use every factor. -/
noncomputable def fullL {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (x : NIx 𝒯 𝒩 n) : Pl T (NIx 𝒯 𝒩 n) n →ₗ[ℂ] T.HH (Fin n) :=
  if Function.Surjective x.2.fac then (lp.evalCLM ℂ (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 x).toLinearMap else 0

open Classical in
theorem fullL_apply {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (x : NIx 𝒯 𝒩 n) (y : Pl T (NIx 𝒯 𝒩 n) n) : fullL 𝒩 n x y = if Function.Surjective x.2.fac then y x else 0 := by
  unfold fullL; split_ifs <;> rfl

theorem fullL_bound {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) (s : Finset (NIx 𝒯 𝒩 n)) : ∑ x ∈ s, ‖fullL 𝒩 n x y‖ ^ 2 ≤ (1 * ‖y‖) ^ 2 := by
  classical
  rw [one_mul]
  refine (Finset.sum_le_sum fun x _ => ?_).trans (fam_sum_sq_le y s)
  rw [fullL_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- The projection to the names that use every factor. -/
noncomputable def full {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] Pl T (NIx 𝒯 𝒩 n) n := famOp (fullL 𝒩 n) 1 (fullL_bound 𝒩 n) zero_le_one

open Classical in
theorem full_apply {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) (x : NIx 𝒯 𝒩 n) : (full 𝒩 n y) x = if Function.Surjective x.2.fac then y x else 0 :=
  fullL_apply 𝒩 n x y

theorem full_norm {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) : ‖full 𝒩 n y‖ ≤ ‖y‖ := by
  simpa using (full 𝒩 n).le_of_opNorm_le (famOp_norm (fullL 𝒩 n) 1 (fullL_bound 𝒩 n) zero_le_one) y

/-- The synthesis of plain families. -/
noncomputable def synP {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] T.Fam J := syn Em 𝒟 hm h hn

theorem synP_apply {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : Pl T (NIx 𝒯 𝒩 n) n) (z : J.W) :
    (synP Em 𝒟 hm h hn y) z = ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (𝒩 z) n, Em.readH q.fac q.cell (T.occ (y ⟨z, q⟩))) := rfl

theorem synP_norm {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : Pl T (NIx 𝒯 𝒩 n) n) : ‖synP Em 𝒟 hm h hn y‖ ≤ Real.sqrt 2 * ‖y‖ :=
  (syn Em 𝒟 hm h hn).le_of_opNorm_le (syn_norm Em 𝒟 hm h hn) y

/-- What a state of the blocks gives for plain families. -/
theorem pts_low {W : Type} {n : ℕ} {c L Y q : ℝ} {B : W → Set (Fin n × Plane)} {y : Pl T W n} (h : IsState Em c L Y q (I := Idx.pts W n) B y) : ∃ u : Pl T W n, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧
    ‖y - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖y‖ ≤ q ∧ ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (y w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := by
  obtain ⟨u, hu, hyu⟩ := state_low Em h
  exact ⟨u, hu, hyu, h.norm, state_tail Em h⟩

end syn

end StepsOne
end IsingCompleteness
