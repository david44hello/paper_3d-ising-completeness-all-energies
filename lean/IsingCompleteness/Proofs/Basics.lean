-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Theory

/-!
# Simple facts about the spectrum: the vacuum has energy zero, and every odd mass is at least `m`
-/

@[expose] public section

namespace IsingCompleteness.Basics
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S}

theorem heat_vac (t : ℝ) (ht : 0 ≤ t) : T.heat t T.vac = T.vac := by
  let f₀ : Fin 0 → Vec3 → ℝ := Fin.elim0
  let F₀ : (Fin 0 → ℝ) → ℂ := fun _ => 1
  have hf₀ : ∀ i, IsPosTest (f₀ i) := fun i => i.elim0
  have hF₀ : PolyGrowth F₀ := ⟨continuous_const, 1, 0, fun _ => by simp [F₀]⟩
  have h := T.heat_locVec t 0 f₀ F₀ ht hf₀ hF₀
  have e : T.locVec 0 f₀ F₀ = T.vac := T.locVec_one f₀
  have e' : T.locVec 0 (fun i => translate (0, 0, t) (f₀ i)) F₀ = T.vac := T.locVec_one _
  rwa [e, e'] at h

theorem spec_vac_energy_eq_zero :
    ∀ᵐ k : Vec3 ∂(T.spec T.vac), k.2.2 = 0 := by
  haveI : IsFiniteMeasure (T.spec T.vac) := T.spec_finite T.vac
  have h0 := T.spec_heat T.vac 0 le_rfl
  have h1 := T.spec_heat T.vac 1 zero_le_one
  rw [heat_vac (T := T) 0 le_rfl] at h0
  rw [heat_vac (T := T) 1 zero_le_one] at h1
  have hint_eq : (∫ _k : Vec3, (1 : ℝ) ∂(T.spec T.vac)) =
      ∫ k : Vec3, Real.exp (-k.2.2) ∂(T.spec T.vac) := by
    have hc : ((∫ _k : Vec3, (1 : ℝ) ∂(T.spec T.vac) : ℝ) : ℂ) =
        ((∫ k : Vec3, Real.exp (-k.2.2) ∂(T.spec T.vac) : ℝ) : ℂ) := by
      have h0' : ⟪T.vac, T.vac⟫_ℂ = ((∫ _k : Vec3, (1 : ℝ) ∂(T.spec T.vac) : ℝ) : ℂ) := by
        simpa using h0
      have h1' : ⟪T.vac, T.vac⟫_ℂ =
          ((∫ k : Vec3, Real.exp (-k.2.2) ∂(T.spec T.vac) : ℝ) : ℂ) := by
        simpa using h1
      exact h0'.symm.trans h1'
    exact Complex.ofReal_injective hc
  have hcone : ∀ᵐ k : Vec3 ∂(T.spec T.vac),
      0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by
    rw [ae_iff]
    exact T.spec_cone T.vac
  have hcont_exp : Continuous (fun k : Vec3 => Real.exp (-k.2.2)) :=
    Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg
  have hint_exp : Integrable (fun k : Vec3 => Real.exp (-k.2.2)) (T.spec T.vac) := by
    refine (integrable_const (1 : ℝ)).mono' hcont_exp.aestronglyMeasurable ?_
    filter_upwards [hcone] with k hk
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hk.1])
  have hint_sub : Integrable (fun k : Vec3 => (1 : ℝ) - Real.exp (-k.2.2)) (T.spec T.vac) :=
    (integrable_const (1 : ℝ)).sub hint_exp
  have hnn : 0 ≤ᵐ[T.spec T.vac] fun k : Vec3 => (1 : ℝ) - Real.exp (-k.2.2) := by
    filter_upwards [hcone] with k hk
    have : Real.exp (-k.2.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hk.1])
    exact sub_nonneg.mpr this
  have hzero_int : ∫ k : Vec3, ((1 : ℝ) - Real.exp (-k.2.2)) ∂(T.spec T.vac) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_exp, hint_eq, sub_self]
  have hae_zero : (fun k : Vec3 => (1 : ℝ) - Real.exp (-k.2.2)) =ᵐ[T.spec T.vac] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp hzero_int
  filter_upwards [hae_zero] with k hk
  have hexp : Real.exp (-k.2.2) = 1 := by
    have : (1 : ℝ) - Real.exp (-k.2.2) = 0 := hk
    linarith
  have hneg : -k.2.2 = 0 := (Real.exp_eq_one_iff _).mp hexp
  linarith

end IsingCompleteness.Basics
