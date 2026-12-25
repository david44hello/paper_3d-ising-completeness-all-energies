-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Steps
public import IsingCompleteness.Slow.FibersSpec
public import IsingCompleteness.Velocity.Limits
public import IsingCompleteness.Slow.VirialTime

/-!
# What the step of the kinetic energy needs from the calculus and from the spectra

1. Occupied vectors with bounded energies are regular (`regular_of_state`), and a state is near a regular vector (`near_regular`).
2. An operator acts on every component by itself, if its symbol vanishes between different components (`op_local`).

-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

/-- For energies at most `Y` the form of `e^{-H}` is at least `e^{-Y}`. -/
theorem energy_form {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hA : A.IsPositive) {Y : ℝ} {v : X} (hv : EnergiesIn A (Set.Iic Y) v) :
    Real.exp (-Y) * ‖v‖ ^ 2 ≤ qf A v := by
  have hs : IsSelfAdjoint A := hA.isSelfAdjoint
  let g : ℝ → ℝ := fun x => max 0 (Real.exp (-Y) - x)
  let f : ℝ → ℝ := fun x => Real.exp (-Y) - x
  have hg : Continuous g := continuous_const.max (continuous_const.sub continuous_id)
  have hf : Continuous f := continuous_const.sub continuous_id
  have h0 : cfc g A v = 0 := hv g hg fun E hE => max_eq_left (by have := Real.exp_le_exp.2 (neg_le_neg (Set.mem_Iic.1 hE)); linarith)
  have h1 : cfc f A ≤ cfc g A := cfc_mono (fun x _ => le_max_right _ _) hf.continuousOn hg.continuousOn
  have h2 : cfc f A = ((Real.exp (-Y) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X - A := by
    have e1 : cfc f A = cfc (fun _ : ℝ => Real.exp (-Y)) A - cfc (fun x : ℝ => x) A := cfc_sub (fun _ => Real.exp (-Y)) (fun x => x) A continuous_const.continuousOn continuous_id.continuousOn
    rw [e1, cfc_const (Real.exp (-Y)) A hs, cfc_id' ℝ A hs]
    congr 1
  have h3 := qf_nonneg (ContinuousLinearMap.le_def.1 h1) v
  rw [qf_sub, h2, qf_sub, qf_smul, qf_id] at h3
  have h4 : qf (cfc g A) v = 0 := by rw [qf, h0, inner_zero_right, Complex.zero_re]
  rw [h4] at h3
  linarith

/-- The energies of the image under an operator that commutes. -/
theorem energiesIn_comm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A Q : X →L[ℂ] X} (hA : IsSelfAdjoint A) (hQ : Commute A Q) {s : Set ℝ} {v : X} (hv : EnergiesIn A s v) : EnergiesIn A s (Q v) := by
  intro g hg h0
  have h1 : Commute (cfc g A) Q := Commute.cfc hQ (by rw [hA.star_eq]; exact hQ) g
  have h2 : cfc g A (Q v) = Q (cfc g A v) := congrArg (fun L : X →L[ℂ] X => L v) h1.eq
  rw [h2, hv g hg h0, map_zero]

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-! ### One factor -/

theorem heat_pos : (T.heat 1).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun ψ => ?_
  have h : ⟪T.heat 1 ψ, ψ⟫_ℂ = ((∫ k, Real.exp (-(1 * k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, T.spec_heat ψ 1 zero_le_one, Complex.conj_ofReal]
  rw [h]; exact ⟨by simp, by simpa using integral_nonneg fun _ => (Real.exp_pos _).le⟩

/-- The projection to the complement of the vacuum in one factor. -/
noncomputable def occ₁ (T : ScalingLimit S) : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

theorem occ₁_apply (ψ : T.H) : occ₁ T ψ = noVac ψ := rfl

theorem occ_eq {ι : Type} [Fintype ι] : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map fun _ => occ₁ T := rfl

theorem spec_vac_dirac : T.spec T.vac = Measure.dirac 0 := by
  haveI := T.spec_finite T.vac
  refine HR.measure_ext_mink fun a => ?_
  rw [← HR.spec_ph, HR.U_vac, vac_self, integral_dirac]
  simp [mink, HR.ph]

open Classical in
theorem E_vac {A : Set Vec3} (hA : MeasurableSet A) : T.E A T.vac = (if (0 : Vec3) ∈ A then (1 : ℂ) else 0) • T.vac := by
  by_cases h0 : (0 : Vec3) ∈ A
  · rw [if_pos h0, one_smul, HR.E_fix T hA]
    rw [spec_vac_dirac, Measure.dirac_apply' _ hA.compl]; simp [h0]
  · rw [if_neg h0, zero_smul, HR.E_eq_zero T hA]
    rw [spec_vac_dirac, Measure.dirac_apply' _ hA]; simp [h0]

theorem occ₁_E {A : Set Vec3} (hA : MeasurableSet A) : (occ₁ T).comp (T.E A) = (T.E A).comp (occ₁ T) := by
  classical
  ext ψ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, occ₁_apply, occ₁_apply, noVac, noVac, map_sub, map_smul, E_vac hA, ← T.E_symm A hA, E_vac hA, inner_smul_left]
  split_ifs <;> simp

theorem occ₁_idem : (occ₁ T).comp (occ₁ T) = occ₁ T := by
  ext ψ
  rw [ContinuousLinearMap.comp_apply, occ₁_apply, occ₁_apply]
  conv_lhs => rw [noVac]
  rw [noVac_vac, zero_smul, sub_zero]

theorem norm_occ₁_le : ‖occ₁ T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul, occ₁_apply]; exact norm_noVac_le ψ

/-- `e^{-H}` commutes with the projections of energy and momentum. -/
theorem heat_E {A : Set Vec3} (hA : MeasurableSet A) : (T.heat 1).comp (T.E A) = (T.E A).comp (T.heat 1) := by
  have hsp : ∀ ψ : T.H, ∀ B : Set Vec3, MeasurableSet B → T.spec (T.E B ψ) = (T.spec ψ).restrict B := fun ψ B hB => by
    refine Measure.ext fun C hC => ?_
    rw [HR.spec_E_apply T hB hC, Measure.restrict_apply hC]
  -- the block decomposition
  have h1 : T.heat 1 = (T.E A).comp ((T.heat 1).comp (T.E A)) + (T.E Aᶜ).comp ((T.heat 1).comp (T.E Aᶜ)) := form_ext fun ψ => by
    haveI := T.spec_finite ψ
    have hm : AEStronglyMeasurable (fun k : Vec3 => Real.exp (-(1 * k.2.2))) (T.spec ψ) := (by fun_prop : Continuous fun k : Vec3 => Real.exp (-(1 * k.2.2))).aestronglyMeasurable
    have hi : Integrable (fun k : Vec3 => Real.exp (-(1 * k.2.2))) (T.spec ψ) := (integrable_const (1 : ℝ)).mono' hm (by
      have : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by rw [ae_iff]; exact T.spec_cone ψ
      filter_upwards [this] with k hk
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [hk.1]))
    have e1 : ∀ B, MeasurableSet B → ⟪ψ, (T.E B).comp ((T.heat 1).comp (T.E B)) ψ⟫_ℂ = ((∫ k in B, Real.exp (-(1 * k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := fun B hB => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← T.E_symm B hB, T.spec_heat _ 1 zero_le_one, hsp ψ B hB]
    rw [ContinuousLinearMap.add_apply, inner_add_right, e1 A hA, e1 Aᶜ hA.compl, T.spec_heat ψ 1 zero_le_one, ← Complex.ofReal_add, integral_add_compl hA hi]
  have hAA : (T.E A).comp (T.E A) = T.E A := by rw [E_comp hA hA, Set.inter_self]
  have hz : ∀ (B C : Set Vec3), MeasurableSet B → MeasurableSet C → B ∩ C = ∅ → (T.E B).comp (T.E C) = 0 := fun B C hB hC h => by
    rw [E_comp hB hC, h]; ext ψ; exact HR.E_empty T ψ
  have h2 : (T.heat 1).comp (T.E A) = (T.E A).comp ((T.heat 1).comp (T.E A)) := by
    conv_lhs => rw [h1]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hAA, hz Aᶜ A hA.compl hA (Set.compl_inter_self A)]
    simp
  have h3 : (T.E A).comp (T.heat 1) = (T.E A).comp ((T.heat 1).comp (T.E A)) := by
    conv_lhs => rw [h1]
    rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (T.E A) (T.E Aᶜ), hAA, hz A Aᶜ hA hA.compl (Set.inter_compl_self A)]
    simp
  rw [h2, h3]

theorem heat_vac_one : T.heat 1 T.vac = T.vac := by
  have h : ‖T.heat 1 T.vac - T.vac‖ ^ 2 = 0 := by
    have h1 := Fib.norm_cfc_sq (T := T) (g := fun x => x - 1) (by fun_prop) T.vac
    have h2 : cfc (fun x : ℝ => x - 1) (T.heat 1) = T.heat 1 - ContinuousLinearMap.id ℂ T.H := by
      have hs : IsSelfAdjoint (T.heat 1) := heat_pos.isSelfAdjoint
      rw [cfc_sub (fun x : ℝ => x) (fun _ => 1) (T.heat 1) continuous_id.continuousOn continuous_const.continuousOn, cfc_id' ℝ (T.heat 1) hs, cfc_const 1 (T.heat 1) hs, map_one]; rfl
    rw [h2, spec_vac_dirac, integral_dirac] at h1
    simpa using h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))

theorem heat_occ₁ : (T.heat 1).comp (occ₁ T) = (occ₁ T).comp (T.heat 1) := by
  ext ψ
  have hs : ⟪T.vac, T.heat 1 ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 (heat_pos (T := T)).isSelfAdjoint, heat_vac_one]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, occ₁_apply, occ₁_apply, noVac, noVac, map_sub, map_smul, heat_vac_one, hs]

/-- On vectors orthogonal to the vacuum with energies above `b` the norm of `e^{-H}` is at most `e^{-b}`. -/
theorem norm_heat_high {A : Set Vec3} (hA : MeasurableSet A) {b : ℝ} (h : ∀ k ∈ A, T.m ≤ mass k → 0 ≤ k.2.2 → k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 → b ≤ k.2.2) :
    ‖(T.heat 1).comp ((T.E A).comp (occ₁ T))‖ ≤ Real.exp (-b) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun ψ => ?_
  set φ := T.E A (occ₁ T ψ) with hφ
  haveI := T.spec_finite φ
  have hv : ⟪T.vac, φ⟫_ℂ = 0 := by
    have h1 : φ = occ₁ T (T.E A ψ) := (congrArg (fun L : T.H →L[ℂ] T.H => L ψ) (occ₁_E hA)).symm
    rw [h1, occ₁_apply]; exact noVac_vac _
  have hs : IsSelfAdjoint (T.heat 1) := heat_pos.isSelfAdjoint
  have h1 := Fib.norm_cfc_sq (T := T) (g := fun x => x) continuous_id φ
  rw [cfc_id' ℝ (T.heat 1) hs] at h1
  have hsupp : ∀ᵐ k ∂(T.spec φ), k ∈ A := by
    rw [ae_iff]
    have : {k | ¬ k ∈ A} = Aᶜ := rfl
    rw [this, hφ, HR.spec_E_apply T hA hA.compl, Set.compl_inter_self, measure_empty]
  have h2 : ‖T.heat 1 φ‖ ^ 2 ≤ (Real.exp (-b) * ‖φ‖) ^ 2 := by
    rw [h1, mul_pow, ← HR.spec_univ T φ, mul_comm]
    have h3 := integral_mono_of_nonneg (μ := T.spec φ) (f := fun k : Vec3 => Real.exp (-k.2.2) ^ 2) (g := fun _ => Real.exp (-b) ^ 2) (Eventually.of_forall fun _ => by positivity) (integrable_const _) (by
      filter_upwards [hsupp, Fib.energy_ge hv] with k h4 h5
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg (h k h4 h5.1 h5.2.2.2 h5.2.2.1))) 2)
    rw [integral_const, smul_eq_mul] at h3
    exact h3
  have h4 : ‖T.heat 1 φ‖ ≤ Real.exp (-b) * ‖φ‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  refine h4.trans ?_
  gcongr
  exact (HR.norm_E_le T hA _).trans (by rw [occ₁_apply]; exact norm_noVac_le ψ)

/-! ### Several factors -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem stepH_pos : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => heat_pos

theorem stepH_atF (i : ι) {A : Set Vec3} (hA : MeasurableSet A) : Commute (T.stepH ι) (atF i (T.E A)) := by
  change (T.stepH ι).comp (atF i (T.E A)) = (atF i (T.E A)).comp (T.stepH ι)
  have h1 : T.stepH ι = HT.map (Function.update (fun _ : ι => T.heat 1) i (T.heat 1)) := by rw [Function.update_eq_self]; rfl
  rw [h1, atF, HT.map_comp, HT.map_comp, update_comp, update_comp, heat_E hA]
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

omit [DecidableEq ι] in
theorem stepH_occ : Commute (T.stepH ι) T.occ := by
  change (HT.map fun _ : ι => T.heat 1).comp (HT.map fun _ => occ₁ T) = (HT.map fun _ => occ₁ T).comp (HT.map fun _ => T.heat 1)
  rw [HT.map_comp, HT.map_comp, heat_occ₁]

theorem occ_atF (i : ι) {A : Set Vec3} (hA : MeasurableSet A) (v : T.HH ι) : T.occ (atF i (T.E A) v) = atF i (T.E A) (T.occ v) := by
  have h : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (atF i (T.E A)) = (atF i (T.E A)).comp T.occ := by
    have h1 : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map (Function.update (fun _ : ι => occ₁ T) i (occ₁ T)) := by rw [Function.update_eq_self]; rfl
    rw [h1, atF, HT.map_comp, HT.map_comp, update_comp, update_comp, occ₁_E hA]
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h

omit [DecidableEq ι] in
theorem occ_idem (v : T.HH ι) : T.occ (T.occ v) = T.occ v := by
  have h : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp T.occ = T.occ := by rw [occ_eq, HT.map_comp, occ₁_idem]
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h

omit [DecidableEq ι] in
theorem norm_occ_le (v : T.HH ι) : ‖T.occ v‖ ≤ ‖v‖ := by
  have h : ‖(T.occ : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 := by
    rw [occ_eq]
    exact (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_occ₁_le)
  calc _ ≤ ‖(T.occ : T.HH ι →L[ℂ] T.HH ι)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by gcongr
    _ = _ := one_mul _

theorem norm_heat_one_le : ‖(T.heat 1).comp (occ₁ T)‖ ≤ Real.exp (-T.m) := by
  have h := norm_heat_high (T := T) MeasurableSet.univ (b := T.m) fun k _ h1 h2 _ => h1.trans ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1])).trans (Real.sqrt_sq h2).le)
  have h1 : (T.E Set.univ).comp (occ₁ T) = occ₁ T := by ext ψ; exact HR.E_univ T _
  rwa [h1] at h

/-- **Occupied vectors with bounded energies are regular.** -/
theorem regular_of_state {Y₁ Y : ℝ} (hY : Y₁ < Y) {v : T.HH ι} (hocc : T.Occupied v) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y₁) v) : Regular Y v := by
  intro i
  have hG : MeasurableSet (goodSet T.m Y)ᶜ := (goodSet_closed T.m Y).measurableSet.compl
  set x := atF i (T.E (goodSet T.m Y)ᶜ) v with hx
  have hxocc : T.occ x = x := by rw [hx, occ_atF i hG, hocc]
  have hxE : EnergiesIn (T.stepH ι) (Set.Iic Y₁) x := energiesIn_comm stepH_pos.isSelfAdjoint (stepH_atF i hG) hE
  have hxi : atF i (T.E (goodSet T.m Y)ᶜ) x = x := by
    rw [hx, ← ContinuousLinearMap.comp_apply, atF_comp, E_comp hG hG, Set.inter_self]
  have h1 := energy_form stepH_pos hxE
  have h2 : ‖T.stepH ι x‖ ≤ Real.exp (-Y) * ‖x‖ := by
    have h3 : T.stepH ι x = HT.map (Function.update (fun _ : ι => (T.heat 1).comp (occ₁ T)) i ((T.heat 1).comp ((T.E (goodSet T.m Y)ᶜ).comp (occ₁ T)))) x := by
      have e1 : (T.occ : T.HH ι →L[ℂ] T.HH ι) = HT.map (Function.update (fun _ : ι => occ₁ T) i (occ₁ T)) := by rw [Function.update_eq_self]; rfl
      have e2 : T.stepH ι = HT.map (Function.update (fun _ : ι => T.heat 1) i (T.heat 1)) := by rw [Function.update_eq_self]; rfl
      conv_lhs => rw [← hxi, ← hxocc]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, e1, e2, atF, HT.map_comp, update_comp, HT.map_comp, update_comp]
      simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc]
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((HT.norm_map_le _).trans ?_) (norm_nonneg _))
    calc ∏ j, ‖Function.update (fun _ : ι => (T.heat 1).comp (occ₁ T)) i ((T.heat 1).comp ((T.E (goodSet T.m Y)ᶜ).comp (occ₁ T))) j‖ ≤ ∏ j, (if j = i then Real.exp (-Y) else 1) := by
          gcongr with j _
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, if_pos rfl]
            refine norm_heat_high hG fun k hk h4 h5 h6 => ?_
            by_contra h7
            exact hk ⟨h4, h5, (not_le.1 h7).le, h6⟩
          · rw [Function.update_of_ne hj, if_neg hj]
            exact norm_heat_one_le.trans (Real.exp_le_one_iff.2 (by linarith [T.m_pos]))
      _ = Real.exp (-Y) := by rw [Finset.prod_ite_eq' Finset.univ i fun _ => Real.exp (-Y)]; simp
  have h4 : qf (T.stepH ι) x ≤ Real.exp (-Y) * ‖x‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ ‖x‖ * (Real.exp (-Y) * ‖x‖) := by gcongr
      _ = _ := by ring
  have h5 : Real.exp (-Y) < Real.exp (-Y₁) := Real.exp_lt_exp.2 (by linarith)
  by_contra hne
  have h6 : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith

end

/-! ### States are near regular vectors -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- The projection to occupied vectors in a family. -/
noncomputable def occF (T : ScalingLimit S) (J : Idx) : T.Fam J →L[ℂ] T.Fam J :=
  lp.mapCLM 2 (fun j => (T.occ : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j))) zero_le_one fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_occ_le v

/-- **A state is near a vector whose components are regular.** -/
theorem near_regular {J : Idx} {M Y₁ q : ℝ} {B : Reg J} {w : T.Fam J} (hw : IsState Em 1 M Y₁ q B w) (hY : Y₁ < P.Y) : ∃ w', ‖w - w'‖ ≤ q * Real.exp (-(M ^ (1 / 20 : ℝ))) ∧ ∀ j, Regular P.Y (w' j) := by
  obtain ⟨u, hu, hu'⟩ := hw.energy
  rw [one_mul] at hu'
  refine ⟨occF T J u, ?_, fun j => ?_⟩
  · have h1 : occF T J w = w := lp.ext (funext fun j => hw.occupied j)
    have h2 : w - occF T J u = occF T J (w - u) := by rw [map_sub, h1]
    rw [h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hu')
    exact lp.norm_mapCLM_le _ _ _ _
  · exact regular_of_state hY (occ_idem (u j)) (energiesIn_comm stepH_pos.isSelfAdjoint stepH_occ (hu j))

theorem ballReg_ball (X : ℝ) : Virial.Ball X (ballReg X) := fun _ => ⟨fun _ => 0, fun _ hx => hx⟩

/-! ### Operators of symbols that vanish between two components -/

theorem isSym_zero (P : CalcParam) (K : ℕ → ℝ) {L : ℝ} (hL : 0 < L) (I J : Idx) : IsSym P K L 0 (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) := by
  have h0 : ∀ (N n : ℕ) (l : Fin n → Pt), symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := fun N n l =>
    symDeriv_eq_zero L N (Eventually.of_forall fun _ => rfl)
  exact ⟨hL, le_rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => contDiffOn_const, fun N w n o l _ s => by simp [h0], fun N z n t l _ s => by simp [h0],
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h⟩

theorem op_zero (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (B : Reg I), IsCell L B → 𝒞.op L B (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) = 0 := by
  obtain ⟨L₀, h⟩ := 𝒞.smul K
  refine ⟨max L₀ 1, fun L hL I J B hB => ?_⟩
  have h1 := h L ((le_max_left _ _).trans hL) (I := I) (J := J) B 0 (fun _ _ _ _ _ _ => 0) 0 (isSym_zero P K (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hL)) I J) hB ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ h => absurd rfl h⟩
  simp only [mul_zero] at h1
  refine h1.trans (ContinuousLinearMap.ext fun v => ?_)
  exact zero_smul ℂ (𝒞.op L B (fun (_ : I.W) (_ : J.W) _ _ _ _ => 0) v)

/-- The evaluation at a component. -/
noncomputable def evalF (J : Idx) (z : J.W) : T.Fam J →L[ℂ] T.HH (J.ι z) :=
  LinearMap.mkContinuous { toFun := fun v => v z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun v => by
    rw [one_mul]; exact lp.norm_apply_le_norm (E := fun w : J.W => T.HH (J.ι w)) (by norm_num) v z

theorem famSingle_hasSum {I : Idx} (v : T.Fam I) : HasSum (fun w => T.famSingle I w (v w)) v := by
  classical
  exact lp.hasSum_single (E := fun w : I.W => T.HH (I.ι w)) (p := 2) (by norm_num) v

/-- The component `z` of the image depends only on the components `w` between which the symbol does not vanish. -/
theorem op_local (𝒞 : Calculus Em P) (K : ℕ → ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ {I J : Idx} (B : Reg I) (Ψ : Sym I J) (A : ℝ), IsSym P K L A Ψ → IsCell L B → Tame P 𝒞.r₀ L B Ψ →
    ∀ (z : J.W) (v v' : T.Fam I), (∀ w, v w = v' w ∨ ∀ n o t l, Ψ w z n o t l = 0) → 𝒞.op L B Ψ v z = 𝒞.op L B Ψ v' z := by
  obtain ⟨L₁, h1⟩ := 𝒞.component K
  obtain ⟨L₂, h2⟩ := op_zero 𝒞 K
  refine ⟨max L₁ L₂, fun L hL I J B Ψ A hΨ hB ht z v v' h => ?_⟩
  have hz : ∀ w, evalF J z (𝒞.op L B Ψ (T.famSingle I w ((v - v') w))) = 0 := fun w => by
    rcases h w with h3 | h3
    · have : (v - v') w = 0 := by change v w - v' w = 0; rw [h3, sub_self]
      rw [this, map_zero, map_zero, map_zero]
    · change 𝒞.op L B Ψ (T.famSingle I w ((v - v') w)) z = 0
      rw [h1 L ((le_max_left _ _).trans hL) B Ψ A w z _ hΨ hB ht]
      have h4 : Ψ.component w z = fun _ _ _ _ _ _ => 0 := by
        funext _ _ n o t l; exact h3 n o t l
      have h5 : IsCell (I := Idx.single (I.ι w)) L (fun _ => B w) := fun _ => hB w
      rw [h4, h2 L ((le_max_right _ _).trans hL) (Idx.single (I.ι w)) (Idx.single (J.ι z)) (fun _ => B w) h5]
      rfl
  have h3 := ((famSingle_hasSum (v - v')).mapL (𝒞.op L B Ψ)).mapL (evalF J z)
  simp only [hz] at h3
  have h4 := h3.unique hasSum_zero
  rw [map_sub, map_sub, sub_eq_zero] at h4
  exact h4

end

end Kin

end IsingCompleteness.Fin6
