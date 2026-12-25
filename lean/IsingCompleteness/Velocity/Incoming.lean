-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainSlow
public import IsingCompleteness.Velocity.IncomingBoost

/-!
# The time reflection and the incoming scattering map

`IncomingConj.lean` has the conjugate Fock space, `IncomingTheta.lean` the time reflection `Θ` with the translations and the spectral measure, `IncomingBoost.lean` the boosts.
Here localized approximations are reflected, and `W₋ = Θ W₊ Θ`, where `W₊` is the outgoing map for the conjugate Fock space.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

namespace Incoming

/-! ### The reflected approximations -/

/-- The conjugate functional. -/
noncomputable def cjF (A : LocalFunctional) : LocalFunctional where
  d := A.d
  f := A.f
  F x := star (A.F x)
  test := A.test
  continuous := A.continuous.star
  bounded := by
    obtain ⟨C, hC⟩ := A.bounded
    exact ⟨C, fun x => by rw [norm_star]; exact hC x⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S}

lemma growth_local (A : LocalFunctional) : PolyGrowth A.F := by
  obtain ⟨C, hC⟩ := A.bounded
  exact LimB.polyGrowth_bdd A.continuous C hC

lemma Theta_vecOf (A : LocalFunctional) : Theta T (T.vecOf A) = T.vecOf (cjF A) := Theta_locVec T A.test (growth_local A)

lemma Theta_vecOf_product {n : ℕ} (A : Fin n → LocalFunctional) :
    Theta T (T.vecOf (LocalFunctional.product fun i => cjF (A i))) = T.vecOf (LocalFunctional.product A) := by
  rw [Theta_vecOf]
  change T.locVec _ _ _ = T.locVec _ _ _
  congr 1
  funext x
  change star (∏ i, star ((A i).F _)) = ∏ i, (A i).F _
  rw [star_prod]
  simp only [star_star]
  rfl

lemma momentLE_cjF {A : LocalFunctional} {C : ℝ} (h : A.MomentLE S C) : (cjF A).MomentLE S C := by
  refine h.mono fun k hk => ?_
  have e : ∀ x, ‖(cjF A).F x‖ = ‖A.F x‖ := fun x => norm_star _
  refine le_trans (le_of_eq ?_) hk
  exact integral_congr_ae (Eventually.of_forall fun σ => congrArg (· ^ 2) (e _))

open Pointwise in
/-- **Reflected approximations.** If `A t` approximates the states `x i` over the sets `D i`, then `\bar A (-t)` approximates the states `Θ x i` over the sets `-D i`. -/
theorem localizes_reflect {l l' : Filter ℝ} (hl : Tendsto Neg.neg l' l) {n : ℕ} {D : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional}
    (h : T.Localizes l D x A) : T.Localizes l' (fun i => -D i) (fun i => Theta T (x i)) fun t i => cjF (A (-t) i) := by
  obtain ⟨⟨r, hr⟩, ⟨C, hC⟩, h3⟩ := h
  refine ⟨⟨r, (hl.eventually hr).mono fun t ht i => ⟨fun j y hy => ?_, (ht i).2⟩⟩, ⟨C, (hl.eventually hC).mono fun t ht i => momentLE_cjF (ht i)⟩, fun i => ?_⟩
  · have h1 : (y.1, y.2.1) ∈ (-t) • D i := (ht i).1 j y hy
    rwa [Set.smul_set_neg, ← Set.neg_smul_set]
  · refine ((h3 i).comp hl).congr fun t => ?_
    change ‖T.vecOf (A (-t) i) - T.U (0, 0, - -t) (x i)‖ = ‖T.vecOf (cjF (A (-t) i)) - T.U (0, 0, -t) (Theta T (x i))‖
    rw [← Theta_vecOf, neg_neg, ← Theta_time, ← map_sub, LinearIsometry.norm_map]

lemma regions_reflect {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)} (h : ∀ i, IsOpen (D i) ∧ Bornology.IsBounded (D i) ∧ K i ⊆ D i) :
    ∀ i, IsOpen (-D i) ∧ Bornology.IsBounded (-D i) ∧ -K i ⊆ -D i := fun i =>
  ⟨(h i).1.neg, (h i).2.1.neg, Set.neg_subset_neg.2 (h i).2.2⟩

lemma disjoint_reflect {n : ℕ} {D : Fin n → Set (ℝ × ℝ)} (h : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) :
    ∀ i j, i ≠ j → Disjoint (closure (-D i)) (closure (-D j)) := fun i j hij => by
  have e : ∀ s : Set (ℝ × ℝ), closure (-s) = -closure s := fun s => ((Homeomorph.neg (ℝ × ℝ)).preimage_closure s).symm
  rw [e, e, Set.disjoint_left]
  exact fun x hx hy => Set.disjoint_left.1 (h i j hij) hx hy

end

/-! ### The incoming scattering map -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The incoming map `Θ W₊ Θ`. -/
noncomputable def reflW (F : BosonFock T.particles) (W : (conjFock F (thetaP T) (thetaP_thetaP T)).space →ₗᵢ[ℂ] T.H) : F.space →ₗᵢ[ℂ] T.H :=
  antiComp (Theta T) W

lemma reflW_prod (F : BosonFock T.particles) (W : (conjFock F (thetaP T) (thetaP_thetaP T)).space →ₗᵢ[ℂ] T.H) (n : ℕ) (x : Fin n → T.particles) :
    reflW F W (F.prod n x) = Theta T (W ((conjFock F (thetaP T) (thetaP_thetaP T)).prod n fun i => thetaP T (x i))) := by
  rw [conjFock_prod]
  rfl

/-- The incoming map has all properties of `IsScattering` for `t → -∞`. -/
theorem isScattering_reflW (hIn : LimitInputs T) (F : BosonFock T.particles) {W : (conjFock F (thetaP T) (thetaP_thetaP T)).space →ₗᵢ[ℂ] T.H}
    (hW : ScalingLimit.IsScattering (conjFock F (thetaP T) (thetaP_thetaP T)) atTop W) : ScalingLimit.IsScattering F atBot (reflW F W) where
  vacuum x := by rw [reflW_prod, hW.vacuum, Theta_vac]
  one x := by rw [reflW_prod, hW.one, coe_thetaP, Theta_Theta]
  translation a n x x' h := by
    have hr : reflectTime (reflectTime a) = a := by simp [reflectTime]
    rw [reflW_prod, reflW_prod, ← hW.translation (reflectTime a) n (fun i => thetaP T (x i)) (fun i => thetaP T (x' i)) fun i => by
      rw [coe_thetaP, coe_thetaP, h i, Theta_U], Theta_U, hr]
  boosts j η n x x' h := by
    rw [reflW_prod, reflW_prod, ← hW.boosts j (-η) n (fun i => thetaP T (x i)) (fun i => thetaP T (x' i)) fun i => by
      rw [coe_thetaP, coe_thetaP, h i, Theta_boost hIn], Theta_boost hIn, neg_neg]
  exists_local n D K x hD hd hv := by
    obtain ⟨A, hA⟩ := hW.exists_local n (fun i => -D i) (fun i => -K i) (fun i => thetaP T (x i)) (regions_reflect hD) (disjoint_reflect hd) fun i => Theta_velocity T (hv i)
    have h1 := localizes_reflect tendsto_neg_atBot_atTop hA
    refine ⟨fun t i => cjF (A (-t) i), ?_⟩
    simpa only [neg_neg, coe_thetaP, Theta_Theta] using h1
  limit n D K x hD hd hv A hA := by
    have h1 := localizes_reflect tendsto_neg_atTop_atBot hA
    have h2 := hW.limit n (fun i => -D i) (fun i => -K i) (fun i => thetaP T (x i)) (regions_reflect hD) (disjoint_reflect hd) (fun i => Theta_velocity T (hv i)) _ h1
    have h3 := (((Theta T).continuous.tendsto _).comp h2).comp tendsto_neg_atBot_atTop
    rw [reflW_prod]
    refine h3.congr fun t => ?_
    change Theta T (T.U (0, 0, -t) (T.vecOf (LocalFunctional.product fun i => cjF (A (- -t) i)))) = _
    rw [Theta_time, Theta_vecOf_product, neg_neg]

end

end Incoming

open Incoming

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- **Time reflection.** The complex conjugation of functions of the row is an antiunitary operator that commutes with `H` and `K` and changes the sign of `P`; it turns the outgoing map into the incoming one. -/
theorem exists_incoming (hIn : LimitInputs T) (h : ∀ F : BosonFock T.particles, ∃ W : F.space →ₗᵢ[ℂ] T.H, ScalingLimit.IsScattering F atTop W ∧ Function.Surjective W)
    (F : BosonFock T.particles) : ∃ W : F.space →ₗᵢ[ℂ] T.H, ScalingLimit.IsScattering F atBot W ∧ Function.Surjective W := by
  obtain ⟨W, h1, h2⟩ := h (conjFock F (thetaP T) (thetaP_thetaP T))
  refine ⟨reflW F W, isScattering_reflW hIn F h1, fun y => ?_⟩
  obtain ⟨z, hz⟩ := h2 (Theta T y)
  refine ⟨Cj.out z, ?_⟩
  change Theta T (W z) = y
  rw [hz, Theta_Theta]

end

end IsingCompleteness.VelMain
