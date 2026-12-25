-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainSlow
public import IsingCompleteness.Velocity.LocalizesWave

/-!
# A particle with velocities in `K` is over a neighborhood of `t K` at the time `t`

`tailOp B` is the part of a vector outside of the region `B` of the row. For a particle state `x` with bounded energies and velocities in the compact set `K` this part of `e^{-itH} x` tends to zero for the
neighborhoods `cone K (3 δ) t` of `t K`: on one mass shell `e^{-itH}` is a superposition of translations by vectors close to `t K` (`exists_wave_in`), and the translates of a strongly localized vector
live on balls of radius `t^{1/2}` (`strong_states`).
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The neighborhood of `t K` of the size `r t`. -/
def cone (K : Set (ℝ × ℝ)) (r t : ℝ) : Set (Unit × Plane) := {x | ∃ v ∈ K, dist x.2 (t • v) ≤ r * t}

/-- The part of a vector outside of the region `B` of the row. -/
noncomputable def tailOp (B : Set (Unit × Plane)) : T.H →L[ℂ] S.KK ω Unit :=
  (ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω B).comp ((Em.emb Unit).toContinuousLinearMap.comp (up T).toLinearIsometry.toContinuousLinearMap)

lemma tailOp_apply (B : Set (Unit × Plane)) (x : T.H) : tailOp Em B x = Em.emb Unit (up T x) - S.KE ω B (Em.emb Unit (up T x)) := rfl

lemma norm_tailOp_le (B : Set (Unit × Plane)) (x : T.H) : ‖tailOp Em B x‖ ≤ ‖x‖ := by
  rw [tailOp_apply]
  refine (norm_sub_KE_le _ _).trans (le_of_eq ?_)
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

/-- **The superposition.** The superposition of the translates of a strongly localized vector lives over a neighborhood of `t K` if the wave function is small outside of `t K`. -/
lemma tail_wave (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ) {y : ℝ} {x : T.H} (hx : Strong Em y x)
    {G : ℝ → Graf.V2 → ℂ} (hGi : ∀ t, Integrable (G t)) (hG : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n)
    (hfar : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, (¬ ∃ v ∈ K, dist ((b 0, b 1) : ℝ × ℝ) (t • v) ≤ 2 * δ * t) → ‖G t b‖ ≤ C / (1 + t + ‖b‖) ^ 4) :
    Tendsto (fun t : ℝ => ‖tailOp Em (cone K (3 * δ) t) (∫ b, G t b • T.U (sp b) x)‖) atTop (nhds 0) := by
  obtain ⟨q, hq0, hst⟩ := strong_states Em hIn hω hx
  obtain ⟨D₀, hD₀, h0⟩ := wave_weight hG 0
  obtain ⟨C, hC0, hC⟩ := hfar
  have hJ : Integrable (fun b : Graf.V2 => (1 + ‖b‖) ^ (-(3 : ℝ))) := integrable_one_add_norm (by simp; norm_num)
  have hexp : ∀ᶠ t : ℝ in atTop, Real.exp (-(1 * t ^ (1 / 20 : ℝ))) ≤ t ^ (-(5 : ℝ)) := by
    have e1 := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-100)).comp_tendsto (tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num))
    filter_upwards [e1.bound one_pos, eventually_ge_atTop 0] with t ht h0
    simp only [Function.comp] at ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), one_mul, ← Real.rpow_mul h0, neg_mul] at ht
    refine ht.trans (le_of_eq ?_)
    norm_num
  set Λ : ℝ := D₀ * q + C * ‖x‖ with hΛ
  have hΛ1 : 0 ≤ D₀ * q := by positivity
  have hΛ2 : 0 ≤ C * ‖x‖ := by positivity
  have hlim : Tendsto (fun t : ℝ => Λ * (∫ b : Graf.V2, (1 + ‖b‖) ^ (-(3 : ℝ))) * t ^ (-(1 : ℝ))) atTop (nhds (Λ * (∫ b : Graf.V2, (1 + ‖b‖) ^ (-(3 : ℝ))) * 0)) := (tendsto_rpow_neg_atTop one_pos).const_mul _
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [hst, hexp, eventually_ge_atTop 1, (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).eventually_ge_atTop (1 / δ)] with t a3 a2 a4 a5
  have ht0 : 0 < t := one_pos.trans_le a4
  have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
  have hhalf : t ^ (1 / 2 : ℝ) ≤ δ * t := by
    rw [div_le_iff₀ hδ] at a5
    have b0 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
    calc t ^ (1 / 2 : ℝ) ≤ (t ^ (1 / 2 : ℝ) * δ) * t ^ (1 / 2 : ℝ) := le_mul_of_one_le_left b0 a5
      _ = δ * t := by rw [mul_right_comm, hsq, mul_comm]
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_sup T (hGi t) x)]
  have key : ∀ b, ‖tailOp Em (cone K (3 * δ) t) (G t b • T.U (sp b) x)‖ ≤ Λ * t ^ (-(1 : ℝ)) * (1 + ‖b‖) ^ (-(3 : ℝ)) := by
    intro b
    have hb := norm_nonneg b
    have hb1 : 0 < (1 + ‖b‖) ^ 3 := by positivity
    have hg := norm_nonneg (G t b)
    have ht1 : 0 ≤ t ^ (-(1 : ℝ)) := by positivity
    rw [map_smul, norm_smul]
    have e0 : (1 + ‖b‖) ^ (-(3 : ℝ)) = ((1 + ‖b‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [e0, ← div_eq_mul_inv, le_div_iff₀ hb1]
    by_cases hnear : ∃ v ∈ K, dist ((b 0, b 1) : ℝ × ℝ) (t • v) ≤ 2 * δ * t
    · obtain ⟨v, hv, hbv⟩ := hnear
      have hsub : discAt (b 0, b 1) (t ^ (1 / 2 : ℝ)) ⊆ cone K (3 * δ) t := fun z hz => by
        have b1 : dist z.2 ((b 0, b 1) : Plane) ≤ t ^ (1 / 2 : ℝ) := hz
        refine ⟨v, hv, (dist_triangle _ ((b 0, b 1) : Plane) _).trans ?_⟩
        linarith
      have b2 := (tailSq_toFam Em (fun _ => discAt (b 0, b 1) (t ^ (1 / 2 : ℝ))) (T.U (sp b) x)).ge.trans (a3 b).tail
      have b3 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 b2
      have b4 : ‖tailOp Em (cone K (3 * δ) t) (T.U (sp b) x)‖ ≤ q * t ^ (-(5 : ℝ)) :=
        (norm_sub_KE_mono (ω := ω) (S := S) hsub _).trans (b3.trans (mul_le_mul_of_nonneg_left a2 hq0))
      have b5 := h0 t a4 b
      rw [pow_zero, one_mul, zero_add] at b5
      have b6 : t ^ 3 * t ^ (-(5 : ℝ)) ≤ t ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_le a4 (by norm_num)
      calc ‖G t b‖ * ‖tailOp Em (cone K (3 * δ) t) (T.U (sp b) x)‖ * (1 + ‖b‖) ^ 3 = ((1 + ‖b‖) ^ 3 * ‖G t b‖) * ‖tailOp Em (cone K (3 * δ) t) (T.U (sp b) x)‖ := by ring
        _ ≤ (D₀ * t ^ 3) * (q * t ^ (-(5 : ℝ))) := mul_le_mul b5 b4 (norm_nonneg _) (by positivity)
        _ = D₀ * q * (t ^ 3 * t ^ (-(5 : ℝ))) := by ring
        _ ≤ D₀ * q * t ^ (-(1 : ℝ)) := by gcongr
        _ ≤ Λ * t ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right (by rw [hΛ]; linarith) ht1
    · have b1 := norm_tailOp_le Em (cone K (3 * δ) t) (T.U (sp b) x)
      rw [T.U_norm] at b1
      have b2 := hC t a4 b hnear
      have b3 : (1 + ‖b‖) ^ 3 * ‖G t b‖ ≤ C * t ^ (-(1 : ℝ)) := by
        have c1 : t * (1 + ‖b‖) ^ 3 ≤ (1 + t + ‖b‖) ^ 4 := by
          have c2 : (1 + ‖b‖) ^ 3 ≤ (1 + t + ‖b‖) ^ 3 := by gcongr; linarith
          calc t * (1 + ‖b‖) ^ 3 ≤ (1 + t + ‖b‖) * (1 + t + ‖b‖) ^ 3 := mul_le_mul (by linarith) c2 hb1.le (by positivity)
            _ = _ := by ring
        rw [Real.rpow_neg ht0.le, Real.rpow_one]
        calc (1 + ‖b‖) ^ 3 * ‖G t b‖ ≤ (1 + ‖b‖) ^ 3 * (C / (1 + t + ‖b‖) ^ 4) := by gcongr
          _ ≤ (1 + ‖b‖) ^ 3 * (C / (t * (1 + ‖b‖) ^ 3)) := by gcongr
          _ = C * t⁻¹ := by field_simp
      calc ‖G t b‖ * ‖tailOp Em (cone K (3 * δ) t) (T.U (sp b) x)‖ * (1 + ‖b‖) ^ 3 = ((1 + ‖b‖) ^ 3 * ‖G t b‖) * ‖tailOp Em (cone K (3 * δ) t) (T.U (sp b) x)‖ := by ring
        _ ≤ (C * t ^ (-(1 : ℝ))) * ‖x‖ := mul_le_mul b3 b1 (norm_nonneg _) (by positivity)
        _ = C * ‖x‖ * t ^ (-(1 : ℝ)) := by ring
        _ ≤ Λ * t ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right (by rw [hΛ]; linarith) ht1
  refine (norm_integral_le_of_norm_le (hJ.const_mul _) (Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **Eigenvectors of the mass operator.** -/
lemma tail_shell (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) {y μ : ℝ} (hμ : 0 < μ) {u : T.H}
    (hu : T.E {k | mass k ∈ ({μ} : Set ℝ)} u = u) (hE : T.spec u {k | y < k.2.2} = 0) (hV : T.spec u {k | velocityOf k ∉ K} = 0) :
    Tendsto (fun t : ℝ => ‖tailOp Em (cone K (3 * δ) t) (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by
  have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
  have hvac : ⟪T.vac, u⟫_ℂ = 0 := by
    have h1 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine HR.E_eq_zero T hmeas ?_
      rw [spec_vac, Measure.dirac_apply' _ hmeas]
      have h2 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h3 => hμ.ne (HR.mass_zero.symm.trans h3)
      exact Set.indicator_of_notMem h2 _
    rw [← hu, ← T.E_symm _ hmeas, h1, inner_zero_left]
  have hEae : ∀ᵐ k ∂(T.spec u), ¬ y < k.2.2 := measure_eq_zero_iff_ae_notMem.1 hE
  have hVae : ∀ᵐ k ∂(T.spec u), ¬ velocityOf k ∉ K := measure_eq_zero_iff_ae_notMem.1 hV
  by_cases hu0 : u = 0
  · simp [hu0]
  have hym : T.m ≤ y := by
    by_contra hlt
    have h1 : ∀ᵐ k ∂(T.spec u), False := by
      filter_upwards [hEae, ae_gap hvac] with k a1 a2
      exact hlt (a2.trans (not_lt.1 a1))
    have h2 : T.spec u Set.univ = 0 := by
      have := ae_iff.1 h1
      simpa using this
    have h3 := HR.spec_univ T u
    rw [measureReal_def, h2, ENNReal.toReal_zero] at h3
    exact hu0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.symm))
  obtain ⟨G, hGi, hGd, hG1, hG2, hG3⟩ := exists_wave_in hμ y hK hδ
  have hshell : ∀ᵐ k ∂(T.spec u), mass k = μ := by
    have h1 : T.spec u {k | mass k ∈ ({μ} : Set ℝ)}ᶜ = 0 := HR.spec_null_of_fix T hmeas hu disjoint_compl_right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with k hk
    exact not_not.1 hk
  have hevol : ∀ t, ∫ b, G t b • T.U (sp b) u = T.U (0, 0, -t) u := fun t => by
    refine sup_eq T (hGi t) t u ?_
    filter_upwards [hEae, hVae, hshell, TraceclassAux.energy_nonneg T u] with k a1 a4 a2 a3
    have b1 : 0 < k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
      by_contra hle
      have : mass k = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hle)
      exact hμ.ne' (a2.symm.trans this)
    have b2 : μ ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by rw [← a2]; exact Real.sq_sqrt b1.le
    have b3 : omega μ (k.1, k.2.1) = k.2.2 := by
      unfold omega
      rw [b2]
      have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) + (k.1, k.2.1).1 ^ 2 + (k.1, k.2.1).2 ^ 2 = k.2.2 ^ 2 := by simp only; ring
      rw [this, Real.sqrt_sq a3]
    have b5 : velocity μ k ∈ K := by
      have : velocity μ k = velocityOf k := by unfold velocity velocityOf; rw [b3]
      rw [this]; exact not_not.1 a4
    have b4 := not_lt.1 a1
    rw [hG2 t k (by nlinarith) b5, b3]
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨x, hx, hux⟩ := exists_strong Em hIn.lattice hω (fun B hB => by
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := Unit) 1 one_pos B hB
    exact ⟨Q, hQ⟩) hvac hym hE (half_pos he)
  have hw := tail_wave Em hIn.lattice hω hδ hx hGi hGd hG3
  filter_upwards [hw.eventually_lt_const (half_pos he)] with t a2
  rw [dist_zero_right, norm_norm, ← hevol t]
  have h1 : ∫ b, G t b • T.U (sp b) u = (∫ b, G t b • T.U (sp b) (u - x)) + ∫ b, G t b • T.U (sp b) x := by
    rw [← integral_add (integrable_sup T (hGi t) _) (integrable_sup T (hGi t) _)]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [map_sub, smul_sub, sub_add_cancel]
  rw [h1, map_add]
  have h2 := (norm_tailOp_le Em (cone K (3 * δ) t) (∫ b, G t b • T.U (sp b) (u - x))).trans ((norm_sup_le T (hGi t) (hG1 t) (u - x)).trans hux)
  linarith [norm_add_le (tailOp Em (cone K (3 * δ) t) (∫ b, G t b • T.U (sp b) (u - x))) (tailOp Em (cone K (3 * δ) t) (∫ b, G t b • T.U (sp b) x))]

/-- The vectors whose evolution stays over the regions `B t` form a closed subspace. -/
lemma tail_closed (B : ℝ → Set (Unit × Plane)) : ∃ D : Submodule ℂ T.H, IsClosed (D : Set T.H) ∧
    ∀ u, u ∈ D ↔ Tendsto (fun t : ℝ => ‖tailOp Em (B t) (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by
  let D : Submodule ℂ T.H :=
    { carrier := {u | Tendsto (fun t : ℝ => ‖tailOp Em (B t) (T.U (0, 0, -t) u)‖) atTop (nhds 0)}
      add_mem' := fun {u v} hu hv => by
        have h1 : Tendsto (fun t : ℝ => ‖tailOp Em (B t) (T.U (0, 0, -t) u)‖ + ‖tailOp Em (B t) (T.U (0, 0, -t) v)‖) atTop (nhds 0) := by simpa using Tendsto.add hu hv
        exact squeeze_zero (fun t => norm_nonneg _) (fun t => by rw [map_add, map_add]; exact norm_add_le _ _) h1
      zero_mem' := by simp
      smul_mem' := fun a u hu => by
        have h1 : Tendsto (fun t : ℝ => ‖a‖ * ‖tailOp Em (B t) (T.U (0, 0, -t) u)‖) atTop (nhds 0) := by simpa using Tendsto.const_mul ‖a‖ hu
        exact h1.congr fun t => by rw [map_smul, map_smul, norm_smul] }
  refine ⟨D, isClosed_of_closure_subset fun u hu => ?_, fun u => Iff.rfl⟩
  change Tendsto (fun t : ℝ => ‖tailOp Em (B t) (T.U (0, 0, -t) u)‖) atTop (nhds 0)
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu _ (half_pos he)
  have hv' : Tendsto (fun t : ℝ => ‖tailOp Em (B t) (T.U (0, 0, -t) v)‖) atTop (nhds 0) := hv
  filter_upwards [hv'.eventually_lt_const (half_pos he)] with t a2
  rw [dist_zero_right, norm_norm]
  have h1 : T.U (0, 0, -t) u = T.U (0, 0, -t) (u - v) + T.U (0, 0, -t) v := by rw [← map_add, sub_add_cancel]
  rw [h1, map_add]
  have h2 := norm_tailOp_le Em (B t) (T.U (0, 0, -t) (u - v))
  rw [T.U_norm, ← dist_eq_norm] at h2
  linarith [norm_add_le (tailOp Em (B t) (T.U (0, 0, -t) (u - v))) (tailOp Em (B t) (T.U (0, 0, -t) v))]

lemma measurable_velocityOf : Measurable velocityOf := HR.measurable_vv

/-- **A particle with velocities in `K` is over a neighborhood of `t K` at the time `t`.** -/
theorem tail_particle (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ) {x : T.H} (hx : x ∈ T.particles) (hv : T.VelocityIn x K) :
    Tendsto (fun t : ℝ => ‖tailOp Em (cone K (3 * δ) t) (T.U (0, 0, -t) x)‖) atTop (nhds 0) := by
  obtain ⟨hK, hV, y, hy⟩ := hv
  obtain ⟨D, hD, hmem⟩ := tail_closed (T := T) Em (cone K (3 * δ))
  set A : Set Vec3 := {k | k.2.2 ≤ y} ∩ velocityOf ⁻¹' K with hAdef
  have hA : MeasurableSet A := (measurableSet_le (by fun_prop) measurable_const).inter (measurable_velocityOf hK.measurableSet)
  have h1 : T.particles ≤ D.comap (T.E A).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (hD.preimage (T.E A).continuous)
    have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
    refine (hmem _).2 (tail_shell Em hIn hω hK hδ (y := y) (μ := μ) hμ ?_ ?_ ?_)
    · change T.E {k | mass k ∈ ({μ} : Set ℝ)} (T.E A u) = T.E A u
      rw [HR.E_comm T (HR.measurable_shell μ) hA, hu']
    · change T.spec (T.E A u) {k | y < k.2.2} = 0
      rw [HR.spec_E_apply T hA (measurableSet_lt measurable_const (by fun_prop))]
      have h2 : {k : Vec3 | y < k.2.2} ∩ A = ∅ := Set.eq_empty_of_forall_notMem fun k hk => lt_irrefl _ (lt_of_lt_of_le (show y < k.2.2 from hk.1) (show k.2.2 ≤ y from hk.2.1))
      rw [h2, measure_empty]
    · change T.spec (T.E A u) {k | velocityOf k ∉ K} = 0
      have hVm : MeasurableSet {k : Vec3 | velocityOf k ∉ K} := (measurable_velocityOf hK.measurableSet).compl
      rw [HR.spec_E_apply T hA hVm]
      have h2 : {k : Vec3 | velocityOf k ∉ K} ∩ A = ∅ := Set.eq_empty_of_forall_notMem fun k hk => hk.1 hk.2.2
      rw [h2, measure_empty]
  have h3 : T.E A x = x := by
    refine HR.E_fix T hA (measure_mono_null (fun k hk => ?_) (measure_union_null hy hV))
    by_cases h4 : k.2.2 ≤ y
    · exact Or.inr fun h5 => hk ⟨h4, h5⟩
    · exact Or.inl (not_le.1 h4)
  have h4 : T.E A x ∈ D := h1 hx
  rw [h3] at h4
  exact (hmem x).1 h4

end IsingCompleteness.VelMain
