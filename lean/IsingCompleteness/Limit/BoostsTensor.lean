-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsHeat
public import IsingCompleteness.Limit.BoostsInst

/-!
# The operators `e^{-ζH}` on the tensor product
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section tensor
variable {S : ScalingSequence} (T : ScalingLimit S) {ι : Type} [Fintype ι]

/-- `e^{-ζH}` with the total energy. -/
noncomputable def DN (ζ : ℂ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun _ => D T ζ

theorem differentiableAt_DN {ζ : ℂ} (hζ : 0 < ζ.re) : DifferentiableAt ℂ (DN T (ι := ι)) ζ := by
  classical
  let M : ContinuousMultilinearMap ℂ (fun _ : ι => T.H →L[ℂ] T.H) (T.HH ι →L[ℂ] T.HH ι) :=
    (HT.mapMulti (fun _ : ι => T.H) (fun _ : ι => T.H)).mkContinuous 1 fun A => by rw [one_mul]; exact HT.norm_map_le A
  have h1 : DifferentiableAt ℂ (fun ζ => fun _ : ι => D T ζ) ζ := differentiableAt_pi.2 fun _ => differentiableAt_D T hζ
  exact (M.hasFDerivAt _).differentiableAt.comp ζ h1

lemma norm_DN_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖DN T (ι := ι) ζ‖ ≤ 1 :=
  (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_D_le T hζ)

lemma DN_comp {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) : (DN T (ι := ι) ζ).comp (DN T ζ') = DN T (ζ + ζ') := by
  rw [DN, DN, HT.map_comp]
  simp only [D_comp T hζ hζ']
  rfl

lemma DN_ofReal (t : ℝ) : DN T (ι := ι) t = T.heatH fun _ => t := by
  rw [DN, ScalingLimit.heatH]
  simp only [D_ofReal]

lemma evol_heatH (t x : ℝ) : (T.evol t).comp (T.heatH fun _ : ι => x) = DN T (x + t * Complex.I) := by
  rw [ScalingLimit.evol, ScalingLimit.heatH, HT.map_comp, DN]
  simp [D]

lemma heatH_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (T.heatH fun _ : ι => x).comp (T.heatH fun _ => y) = T.heatH fun _ => x + y := by
  rw [← DN_ofReal, ← DN_ofReal, ← DN_ofReal, DN_comp T (by simpa) (by simpa)]
  simp

end tensor

end IsingCompleteness.LimB
