-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Chebyshev
public import IsingCompleteness.Calculus.QuantRep
public import IsingCompleteness.Hilbert.Tensor

/-!
# Representations on tensor products and on finite families of vectors
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter
open scoped ContDiff Topology BigOperators

section
variable {ι E V V' : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- An isometry has norm at most one. -/
theorem opNorm_iso {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →L[ℂ] X} (h : ∀ x, ‖A x‖ = ‖x‖) : ‖A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [h, one_mul]

/-- The tensor product of representations. -/
noncomputable def LocRep.tensor {𝔾 : LocGroup E V} {h : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Γ : ι → LocRep 𝔾 h H) (π : V' →L[ℝ] (ι → V)) (hπ : ∀ v i, ‖π v i‖ ≤ ‖v‖) :
    LocRep (𝔾.pi π hπ) h (HT fun _ : ι => H) where
  R ξ := HT.map fun i => (Γ i).R (ξ i)
  G v := HT.map fun i => (Γ i).G (π v i)
  norm_R ξ x := HT.norm_map_of_isometry _ (fun i => (Γ i).norm_R _) x
  norm_G v x := HT.norm_map_of_isometry _ (fun i => (Γ i).norm_G _) x
  cont_R x := by
    have h1 : ∀ i (ξ : ι → E), ‖(Γ i).R (ξ i)‖ ≤ 1 := fun i ξ => opNorm_iso ((Γ i).norm_R _)
    have h2 : ∀ i (x : H), Continuous fun ξ : ι → E => (Γ i).R (ξ i) x := fun i x => ((Γ i).cont_R x).comp (continuous_apply i)
    exact HT.continuous_map_apply (E := fun _ : ι => H) (F := fun _ : ι => H) (fun i (ξ : ι → E) => (Γ i).R (ξ i)) 1 h1 h2 x
  cont_G x := by
    have h1 : ∀ i (v : V'), ‖(Γ i).G (π v i)‖ ≤ 1 := fun i v => opNorm_iso ((Γ i).norm_G _)
    have h2 : ∀ i (x : H), Continuous fun v : V' => (Γ i).G (π v i) x := fun i x => ((Γ i).cont_G x).comp ((continuous_apply i).comp π.continuous)
    exact HT.continuous_map_apply (E := fun _ : ι => H) (F := fun _ : ι => H) (fun i (v : V') => (Γ i).G (π v i)) 1 h1 h2 x
  R_zero := by
    have : (fun i => (Γ i).R ((0 : ι → E) i)) = fun _ => ContinuousLinearMap.id ℂ H := funext fun i => (Γ i).R_zero
    rw [this]; exact HT.map_id
  R_mul ξ hξ ζ hζ := by
    rw [ContinuousLinearMap.mul_def, HT.map_comp]
    congr 1
    funext i
    exact (Γ i).R_mul _ (mem_ball_zero_iff.2 ((norm_le_pi_norm ξ i).trans_lt (mem_ball_zero_iff.1 hξ))) _ (mem_ball_zero_iff.2 ((norm_le_pi_norm ζ i).trans_lt (mem_ball_zero_iff.1 hζ)))
  G_eq a ha := by
    congr 1
    funext i
    have h1 : h • π a i = π (h • a) i := by rw [map_smul]; rfl
    rw [(Γ i).G_eq _ (by rw [h1, mem_ball_zero_iff]; exact (hπ _ i).trans_lt (mem_ball_zero_iff.1 ha)), h1]
    rfl
  G_neg a := by
    rw [ContinuousLinearMap.mul_def, HT.map_comp]
    have : (fun i => ((Γ i).G (π (-a) i)).comp ((Γ i).G (π a i))) = fun _ => ContinuousLinearMap.id ℂ H := funext fun i => by
      rw [map_neg]; exact (Γ i).G_neg _
    rw [this]; exact HT.map_id

end

section
variable {W X : Type} [Fintype W] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Finite families of vectors with the square norm. -/
abbrev Fml (W X : Type) [Fintype W] [NormedAddCommGroup X] : Type := PiLp 2 fun _ : W => X

/-- An operator that acts on every member of the family. -/
noncomputable def dgL (A : Bd X) : Bd (Fml W X) :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : W => X).symm : (W → X) →L[ℂ] Fml W X).comp
    ((ContinuousLinearMap.pi fun w => A.comp (ContinuousLinearMap.proj w)).comp ((PiLp.continuousLinearEquiv 2 ℂ fun _ : W => X) : Fml W X →L[ℂ] (W → X)))

theorem dgL_apply (A : Bd X) (x : Fml W X) (w : W) : dgL A x w = A (x w) := rfl

theorem norm_dgL {A : Bd X} (hA : ∀ x, ‖A x‖ = ‖x‖) (x : Fml W X) : ‖dgL A x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [dgL_apply, hA]

variable (W)

/-- The representation on families: the same motion for every member. -/
noncomputable def LocRep.diag {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔾 : LocGroup E V} {h : ℝ} (Γ : LocRep 𝔾 h X) : LocRep 𝔾 h (Fml W X) where
  R ξ := dgL (Γ.R ξ)
  G v := dgL (Γ.G v)
  norm_R ξ x := norm_dgL (Γ.norm_R ξ) x
  norm_G v x := norm_dgL (Γ.norm_G v) x
  cont_R x := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => Γ.cont_R (x w))
  cont_G x := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => Γ.cont_G (x w))
  R_zero := by rw [Γ.R_zero]; rfl
  R_mul ξ hξ ζ hζ := by rw [Γ.R_mul ξ hξ ζ hζ]; rfl
  G_eq v hv := by rw [Γ.G_eq v hv]
  G_neg v := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun w => ?_
    exact DFunLike.congr_fun (Γ.G_neg v) (x w)

variable {W}

/-- The matrix `m`, with the source as the first index, acting on families. -/
noncomputable def mtL (m : W → W → ℂ) : Bd (Fml W X) :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : W => X).symm : (W → X) →L[ℂ] Fml W X).comp
    ((ContinuousLinearMap.pi fun z => ∑ w, m w z • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : W => X) w).comp ((PiLp.continuousLinearEquiv 2 ℂ fun _ : W => X) : Fml W X →L[ℂ] (W → X)))

theorem mtL_apply (m : W → W → ℂ) (x : Fml W X) (z : W) : mtL m x z = ∑ w, m w z • x w := by
  change (∑ w, m w z • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : W => X) w) (fun w => x w) = _
  simp [ContinuousLinearMap.sum_apply]

theorem mtL_dgL (m : W → W → ℂ) (A : Bd X) (x : Fml W X) : mtL m (dgL A x) = dgL A (mtL m x) := by
  refine PiLp.ext fun z => ?_
  rw [mtL_apply, dgL_apply, mtL_apply, map_sum]
  simp only [dgL_apply, map_smul]

/-- **Schur's test**: bounds for the sums over the rows and over the columns give a bound for the operator, for any number of members. -/
theorem norm_mtL_le {m : W → W → ℂ} {s : ℝ} (hs : 0 ≤ s) (h1 : ∀ w, ∑ z, ‖m w z‖ ≤ s) (h2 : ∀ z, ∑ w, ‖m w z‖ ≤ s) : ‖(mtL m : Bd (Fml W X))‖ ≤ s := by
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  have key : ∀ z, ‖mtL m x z‖ ^ 2 ≤ s * ∑ w, ‖m w z‖ * ‖x w‖ ^ 2 := fun z => by
    have a1 : ‖mtL m x z‖ ≤ ∑ w, √‖m w z‖ * (√‖m w z‖ * ‖x w‖) := by
      rw [mtL_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
      rw [norm_smul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    calc ‖mtL m x z‖ ^ 2 ≤ (∑ w, √‖m w z‖ * (√‖m w z‖ * ‖x w‖)) ^ 2 := by gcongr
      _ ≤ (∑ w, √‖m w z‖ ^ 2) * ∑ w, (√‖m w z‖ * ‖x w‖) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ w, ‖m w z‖) * ∑ w, ‖m w z‖ * ‖x w‖ ^ 2 := by simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ ≤ _ := by gcongr; exact h2 z
  calc ∑ z, ‖mtL m x z‖ ^ 2 ≤ ∑ z, s * ∑ w, ‖m w z‖ * ‖x w‖ ^ 2 := Finset.sum_le_sum fun z _ => key z
    _ = s * ∑ w, (∑ z, ‖m w z‖) * ‖x w‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ s * ∑ w, s * ‖x w‖ ^ 2 := by gcongr with w _; exact h1 w
    _ = s ^ 2 * ∑ w, ‖x w‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The matrix operator as a linear function of the entries. -/
noncomputable def mtLL : (W → W → ℂ) →L[ℝ] Bd (Fml W X) := LinearMap.toContinuousLinearMap
  { toFun := fun m => mtL m
    map_add' := fun m m' => ContinuousLinearMap.ext fun x => PiLp.ext fun z => by
      change _ = mtL m x z + mtL m' x z
      simp only [mtL_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c m => ContinuousLinearMap.ext fun x => PiLp.ext fun z => by
      change _ = c • mtL m x z
      simp only [mtL_apply, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_assoc] }

theorem mtLL_apply (m : W → W → ℂ) : mtLL (W := W) (X := X) m = mtL m := rfl

end

end IsingCompleteness.Quant
