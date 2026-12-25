-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import IsingCompleteness.HaagRuelle.OneParticle

/-!
# Boosts of packets

1. Boosts preserve the volume, the forward cone and the spacelike vectors, and act injectively on velocities.
2. The velocity of the phase `h ∘ Λ⁻¹` at `k` is `Λ` applied to the velocity of `h` at `Λ⁻¹ k`.
3. The boosted letter has the test `g ∘ Λ⁻¹`, the cutoff `fh ∘ Λ⁻¹` and the phase `h ∘ Λ⁻¹`; a boosted string is the string of the boosted letters.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter Topology

/-! ### Volume -/

/-- Coordinates. -/
noncomputable def fin3Equiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Vec3 where
  toFun v := (v 0, v 1, v 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

lemma det_boostLE (i : Fin 2) (η : ℝ) : LinearMap.det (boostLE i η : Vec3 →ₗ[ℝ] Vec3) = 1 := by
  let b : Module.Basis (Fin 3) ℝ Vec3 := (Pi.basisFun ℝ (Fin 3)).map fin3Equiv
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    if i = 0 then !![Real.cosh η, 0, Real.sinh η; 0, 1, 0; Real.sinh η, 0, Real.cosh η]
    else !![1, 0, 0; 0, Real.cosh η, Real.sinh η; 0, Real.sinh η, Real.cosh η]
  have hmat : LinearMap.toMatrix b b (boostLE i η : Vec3 →ₗ[ℝ] Vec3) = M := by
    ext i' j
    rw [LinearMap.toMatrix_apply]
    have hbj : b j = ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0,
        (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2) := by
      simp [b]; rfl
    have hrepr : ∀ x : Vec3, b.repr x i' = (![x.1, x.2.1, x.2.2] : Fin 3 → ℝ) i' := fun x => by
      simp [b]; rfl
    rw [hbj, hrepr]
    change (![(boostMap i η _).1, (boostMap i η _).2.1, (boostMap i η _).2.2] : Fin 3 → ℝ) i' = _
    unfold boostMap
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp [M]
  rw [← LinearMap.det_toMatrix b, hmat]
  have hcs := Real.cosh_sq_sub_sinh_sq η
  fin_cases i
  · simp only [M, Fin.zero_eta, ite_true, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    nlinarith
  · simp only [M, Fin.mk_one, one_ne_zero, ite_false, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    nlinarith

lemma measurePreserving_boost (i : Fin 2) (η : ℝ) : MeasurePreserving (boostMap i η) volume volume := by
  have hmeas : Measurable (boostMap i η) := (continuous_boostMap i η).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure Vec3)) (boostLE i η) s
  change volume ((boostLE i η) ⁻¹' s) = volume s
  have hsymm : ((boostLE i η).symm : Vec3 →ₗ[ℝ] Vec3) = (boostLE i (-η) : Vec3 →ₗ[ℝ] Vec3) := rfl
  rw [hpre, hsymm, det_boostLE i (-η)]
  simp

end IsingCompleteness.HR
