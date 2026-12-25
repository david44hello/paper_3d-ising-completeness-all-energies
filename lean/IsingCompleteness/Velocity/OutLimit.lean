-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutWave
public import IsingCompleteness.Velocity.OutEnergy
public import IsingCompleteness.Velocity.OutRead

/-!
# Superpositions of translations in every factor (Lemma 5.19 for several factors)

Let `L_t` be bounded operators that are small on the translates `⊗ U(b_i) x_i` of strongly localized vectors with `b_i ∈ t W_i`. Then `L_t e^{-itH} (⊗ x_i) → 0` for all particle states `x_i` with velocities in compact subsets of the open sets `W_i`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter HR

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-! ### Tensor products of superpositions -/

section tensor
variable {ι : Type} [Fintype ι]

lemma eq_of_inner_tp {v w : T.HH ι} (h : ∀ y : ι → T.H, ⟪(HT.tp y : T.HH ι), v⟫_ℂ = ⟪(HT.tp y : T.HH ι), w⟫_ℂ) : v = w := by
  have h1 := (Submodule.topologicalClosure_eq_top_iff).1 (HT.dense_tp (E := fun _ : ι => T.H))
  have h2 : v - w ∈ (Submodule.span ℂ (Set.range (HT.tp : (ι → T.H) → T.HH ι)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨y, rfl⟩ := hu; rw [inner_sub_right, h, sub_self]
    | zero => rw [inner_zero_left]
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [h1, Submodule.mem_bot] at h2
  exact sub_eq_zero.1 h2

variable {G : ι → Graf.V2 → ℂ} (hG : ∀ i, Integrable (G i))
include hG

lemma integrable_tp (x : ι → T.H) : Integrable fun b : ι → Graf.V2 => (∏ i, G i (b i)) • (HT.tp fun i => T.U (sp (b i)) (x i) : T.HH ι) := by
  have h1 : Integrable fun b : ι → Graf.V2 => ∏ i, G i (b i) := Integrable.fintype_prod hG
  refine (h1.norm.mul_const (∏ i, ‖x i‖)).mono' (h1.1.smul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun b => ?_)
  · exact HT.continuous_tp.comp (continuous_pi fun i => (T.U_cont (x i)).comp (continuous_sp.comp (continuous_apply i)))
  · rw [norm_smul, HT.norm_tp]
    simp only [T.U_norm, le_refl]

/-- The tensor product of superpositions of translations is a superposition of translations in every factor. -/
lemma tp_integral (x : ι → T.H) : (HT.tp (fun i => ∫ b, G i b • T.U (sp b) (x i)) : T.HH ι) = ∫ b : ι → Graf.V2, (∏ i, G i (b i)) • (HT.tp fun i => T.U (sp (b i)) (x i) : T.HH ι) := by
  refine eq_of_inner_tp fun y => ?_
  rw [HT.inner_tp, ← integral_inner (integrable_tp hG x)]
  have h1 : ∀ i, ⟪y i, ∫ b, G i b • T.U (sp b) (x i)⟫_ℂ = ∫ b, G i b * ⟪y i, T.U (sp b) (x i)⟫_ℂ := fun i => by
    rw [← integral_inner (integrable_sup T (hG i) (x i))]
    simp only [inner_smul_right]
  simp only [h1, inner_smul_right, HT.inner_tp, ← Finset.prod_mul_distrib]
  exact (integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : ι => Graf.V2) fun i b => G i b * ⟪y i, T.U (sp b) (x i)⟫_ℂ).symm

end tensor

/-! ### One mass shell -/

/-- A vector on the mass shell `μ` with velocities in `K` and energies at most `y`. -/
structure ShellIn (T : ScalingLimit S) (K : Set (ℝ × ℝ)) (y μ : ℝ) (u : T.H) : Prop where
  shell : T.E {k | mass k ∈ ({μ} : Set ℝ)} u = u
  vel : T.spec u {k | velocityOf k ∉ K} = 0
  energy : T.spec u {k | y < k.2.2} = 0

lemma ShellIn.vac {K : Set (ℝ × ℝ)} {y μ : ℝ} (hμ : 0 < μ) {u : T.H} (h : ShellIn T K y μ u) : ⟪T.vac, u⟫_ℂ = 0 := by
  have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
  have h1 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
    refine HR.E_eq_zero T hmeas ?_
    rw [spec_vac, Measure.dirac_apply' _ hmeas]
    have h2 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h3 => hμ.ne (HR.mass_zero.symm.trans h3)
    exact Set.indicator_of_notMem h2 _
  rw [← h.shell, ← T.E_symm _ hmeas, h1, inner_zero_left]

/-- The wave packet for the shell `μ`, the velocities in `K` and the energies at most `y`. -/
lemma exists_shell_wave {μ : ℝ} (hμ : 0 < μ) {K W : Set (ℝ × ℝ)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (y : ℝ) :
    ∃ G : ℝ → Graf.V2 → ℂ, (∀ t, Integrable (G t)) ∧ (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ n * ‖G t b‖ ≤ C * t ^ n) ∧ (∀ t k, ‖hat (G t) k‖ ≤ 1) ∧
      (∀ u : T.H, ShellIn T K y μ u → ∀ t, ∫ b, G t b • T.U (sp b) u = T.U (0, 0, -t) u) ∧
        ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, ((b 0, b 1) : ℝ × ℝ) ∉ t • W → (1 + ‖b‖) ^ 3 * ‖G t b‖ ≤ C * (t ^ N)⁻¹ := by
  have hom : Continuous (omega μ) := by unfold omega; fun_prop
  have hvc : Continuous fun p : ℝ × ℝ => velocity μ (p.1, p.2, 0) := by
    unfold velocity
    exact (continuous_fst.div (hom.comp (by fun_prop)) fun p => (omega_pos hμ _).ne').prodMk (continuous_snd.div (hom.comp (by fun_prop)) fun p => (omega_pos hμ _).ne')
  let Mo : Set (ℝ × ℝ) := {p | omega μ p ≤ y} ∩ {p | velocity μ (p.1, p.2, 0) ∈ K}
  have hMo : IsCompact Mo := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) y).of_isClosed_subset ((isClosed_le hom continuous_const).inter (hK.isClosed.preimage hvc)) fun p hp => ?_
    have h1 : omega μ p ≤ y := hp.1
    have h2 : ∀ a : ℝ, a ^ 2 ≤ μ ^ 2 + p.1 ^ 2 + p.2 ^ 2 → |a| ≤ omega μ p := fun a ha => Real.abs_le_sqrt ha
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le ((h2 p.1 (by nlinarith [sq_nonneg μ, sq_nonneg p.2])).trans h1) ((h2 p.2 (by nlinarith [sq_nonneg μ, sq_nonneg p.1])).trans h1)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_wave_loc hμ hMo hW fun p hp => hKW hp.2
  refine ⟨G, g1, g2, g3, fun u hu t => ?_, g5⟩
  have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
  have hshell : ∀ᵐ k ∂(T.spec u), mass k = μ := by
    have h1 : T.spec u {k | mass k ∈ ({μ} : Set ℝ)}ᶜ = 0 := HR.spec_null_of_fix T hmeas hu.shell disjoint_compl_right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with k hk
    exact not_not.1 hk
  refine sup_eq T (g1 t) t u ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hu.energy, measure_eq_zero_iff_ae_notMem.1 hu.vel, hshell, TraceclassAux.energy_nonneg T u] with k a1 a4 a2 a3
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
  have b4 : velocity μ (k.1, k.2.1, 0) = velocityOf k := by
    unfold velocity velocityOf
    simp only [b3]
  rw [g4 t k ⟨by change omega μ (k.1, k.2.1) ≤ y; rw [b3]; exact not_lt.1 a1, by change velocity μ (k.1, k.2.1, 0) ∈ K; rw [b4]; exact not_not.1 a4⟩, b3]

/-! ### The estimate of the superposition -/

section small
variable {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- A weight on the plane that can be integrated. -/
noncomputable def wgt (b : Graf.V2) : ℝ := ((1 + ‖b‖) ^ 3)⁻¹

lemma wgt_integrable : Integrable wgt := by
  have h1 : Integrable (fun b : Graf.V2 => (1 + ‖b‖) ^ (-(3 : ℝ))) := integrable_one_add_norm (by simp; norm_num)
  refine h1.congr (Eventually.of_forall fun b => ?_)
  simp only [wgt]
  rw [Real.rpow_neg (by positivity)]
  norm_cast

lemma wgt_pos (b : Graf.V2) : 0 < wgt b := by unfold wgt; positivity

/-- The operators are small on a superposition of translates that are localized in `t W i`. -/
lemma small_wave {W : Fin n → Set (ℝ × ℝ)} (L : ℝ → T.HH (Fin n) →L[ℂ] Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᶠ t : ℝ in atTop, ∀ v, ‖L t v‖ ≤ M * ‖v‖) (x : Fin n → T.H) {D : ℝ} (hD0 : 0 ≤ D)
    (hst : ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) → ‖L t (HT.tp fun i => T.U (sp (b i)) (x i))‖ ≤ D * (t ^ (3 * n + 1))⁻¹)
    {G : Fin n → ℝ → Graf.V2 → ℂ} (hGi : ∀ i t, Integrable (G i t)) (hG : ∀ i, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b, ‖b‖ ^ N * ‖G i t b‖ ≤ C * t ^ N)
    (hfar : ∀ i, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ b : Graf.V2, ((b 0, b 1) : ℝ × ℝ) ∉ t • W i → (1 + ‖b‖) ^ 3 * ‖G i t b‖ ≤ C * (t ^ N)⁻¹) :
    Tendsto (fun t : ℝ => ‖L t (HT.tp fun i => ∫ b, G i t b • T.U (sp b) (x i))‖) atTop (nhds 0) := by
  classical
  choose A hA0 hA using fun i => wave_weight (hG i) 0
  choose B hB0 hB using fun i => hfar i (3 * n + 1)
  set A' := ∑ i, A i + 1 with hA'
  set B' := ∑ i, B i with hB'
  have hA1 : 1 ≤ A' := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hA0 i; linarith
  have hAi : ∀ i, A i ≤ A' := fun i => by
    have := Finset.single_le_sum (f := A) (fun i _ => hA0 i) (Finset.mem_univ i); linarith
  have hBi : ∀ i, B i ≤ B' := fun i => Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_univ i)
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun i _ => hB0 i
  set X := ∏ i, ‖x i‖ with hX
  have hX0 : 0 ≤ X := Finset.prod_nonneg fun _ _ => norm_nonneg _
  set Λ := A' ^ n * D + B' * A' ^ n * (M * X) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set J : ℝ := ∫ b : Fin n → Graf.V2, ∏ i, wgt (b i) with hJ
  have hint : Integrable fun b : Fin n → Graf.V2 => ∏ i, wgt (b i) := Integrable.fintype_prod fun _ => wgt_integrable
  have hlim : Tendsto (fun t : ℝ => Λ * t⁻¹ * J) atTop (nhds (Λ * 0 * J)) := (tendsto_inv_atTop_zero.const_mul Λ).mul_const J
  rw [mul_zero, zero_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [hM, hst, eventually_ge_atTop 1] with t a1 a2 a3
  have ht0 : 0 < t := one_pos.trans_le a3
  rw [tp_integral fun i => hGi i t, ← ContinuousLinearMap.integral_comp_comm _ (integrable_tp (fun i => hGi i t) x)]
  have key : ∀ b : Fin n → Graf.V2, ‖L t ((∏ i, G i t (b i)) • (HT.tp fun i => T.U (sp (b i)) (x i) : T.HH (Fin n)))‖ ≤ Λ * t⁻¹ * ∏ i, wgt (b i) := by
    intro b
    let g : Fin n → ℝ := fun i => (1 + ‖b i‖) ^ 3 * ‖G i t (b i)‖
    have hg0 : ∀ i, 0 ≤ g i := fun i => by positivity
    have hg1 : ∀ i, g i ≤ A' * t ^ 3 := fun i => by
      have h1 := hA i t a3 (b i)
      rw [pow_zero, one_mul, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hAi i) (by positivity))
    have hone : 1 ≤ A' * t ^ 3 := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ a3)
    have hprod : ∏ i, ‖G i t (b i)‖ = (∏ i, g i) * ∏ i, wgt (b i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g, wgt]
      field_simp
    have hw0 : 0 ≤ ∏ i, wgt (b i) := Finset.prod_nonneg fun i _ => (wgt_pos _).le
    rw [map_smul, norm_smul, norm_prod, hprod]
    set V := ‖L t (HT.tp fun i => T.U (sp (b i)) (x i))‖ with hV
    have hV0 : 0 ≤ V := norm_nonneg _
    have hG0 : 0 ≤ ∏ i, g i := Finset.prod_nonneg fun i _ => hg0 i
    have hmain : (∏ i, g i) * V ≤ Λ * t⁻¹ := by
      have hpow : (A' * t ^ 3) ^ n * (t ^ (3 * n + 1))⁻¹ = A' ^ n * t⁻¹ := by
        rw [mul_pow, ← pow_mul, pow_succ]; field_simp
      by_cases hb : ∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i
      · have h1 : ∏ i, g i ≤ (A' * t ^ 3) ^ n := by
          refine (Finset.prod_le_prod₀ (fun i _ => hg0 i) fun i _ => hg1 i).trans (le_of_eq ?_)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc (∏ i, g i) * V ≤ (A' * t ^ 3) ^ n * (D * (t ^ (3 * n + 1))⁻¹) := mul_le_mul h1 (a2 b hb) hV0 (by positivity)
          _ = A' ^ n * D * t⁻¹ := by rw [mul_left_comm, hpow]; ring
          _ ≤ Λ * t⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hΛ]
              have : 0 ≤ B' * A' ^ n * (M * X) := by positivity
              linarith
      · push Not at hb
        obtain ⟨j, hj⟩ := hb
        have h1 : g j ≤ B' * (t ^ (3 * n + 1))⁻¹ := (hB j t a3 (b j) hj).trans (mul_le_mul_of_nonneg_right (hBi j) (by positivity))
        have h2 : ∏ i ∈ Finset.univ.erase j, g i ≤ (A' * t ^ 3) ^ n := by
          refine (Finset.prod_le_prod₀ (fun i _ => hg0 i) fun i _ => hg1 i).trans ?_
          rw [Finset.prod_const]
          refine pow_le_pow_right₀ hone ?_
          exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
        have h3 : V ≤ M * X := by
          have h4 := a1 (HT.tp fun i => T.U (sp (b i)) (x i))
          rw [HT.norm_tp] at h4
          simpa only [T.U_norm] using h4
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        calc g j * (∏ i ∈ Finset.univ.erase j, g i) * V ≤ (B' * (t ^ (3 * n + 1))⁻¹ * (A' * t ^ 3) ^ n) * (M * X) := by
              refine mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hg0 i) (by positivity)) h3 hV0 (by positivity)
          _ = B' * A' ^ n * (M * X) * t⁻¹ := by rw [mul_assoc B', mul_comm (t ^ (3 * n + 1))⁻¹, hpow]; ring
          _ ≤ Λ * t⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hΛ]
              have : 0 ≤ A' ^ n * D := by positivity
              linarith
    calc (∏ i, g i) * (∏ i, wgt (b i)) * V = ((∏ i, g i) * V) * ∏ i, wgt (b i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain hw0
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_const_mul]

/-- The operators are small on the evolution of products of vectors on mass shells. -/
lemma small_shell (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K W : Fin n → Set (ℝ × ℝ)} (hK : ∀ i, IsCompact (K i)) (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i) {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i)
    (L : ℝ → T.HH (Fin n) →L[ℂ] Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᶠ t : ℝ in atTop, ∀ v, ‖L t v‖ ≤ M * ‖v‖)
    (hst : ∀ x : Fin n → T.H, (∀ i, Strong Em (2 * y i) (x i)) → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) →
      ‖L t (HT.tp fun i => T.U (sp (b i)) (x i))‖ ≤ D * (t ^ (3 * n + 1))⁻¹)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {u : Fin n → T.H} (hu : ∀ i, ShellIn T (K i) (y i) (μ i) (u i)) :
    Tendsto (fun t : ℝ => ‖L t (T.evol t (HT.tp u))‖) atTop (nhds 0) := by
  choose G g1 g2 g3 g4 g5 using fun i => exists_shell_wave (T := T) (hμ i) (hK i) (hW i) (hKW i) (y i)
  set R := ∑ i, ‖u i‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hRi : ∀ i, ‖u i‖ + 1 ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i); linarith
  set Q := M * (Fintype.card (Fin n) * R ^ (Fintype.card (Fin n) - 1)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine Metric.tendsto_nhds.2 fun e he => ?_
  set η := min 1 (e / (2 * (Q + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  choose x hx hux using fun i => exists_strong Em hIn.lattice hω (fun B hB => by
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := Unit) 1 one_pos B hB
    exact ⟨Q, hQ⟩) ((hu i).vac (hμ i)) (hy i) (hu i).energy hη0
  obtain ⟨D, hD0, hD⟩ := hst x hx
  have hw := small_wave L hM0 hM x hD0 hD g1 g2 g5
  filter_upwards [hM, hw.eventually_lt_const (half_pos he)] with t a1 a2
  rw [dist_zero_right, norm_norm]
  have h1 : T.evol t (HT.tp u) = HT.tp fun i => ∫ b, G i t b • T.U (sp b) (u i) := by
    rw [ScalingLimit.evol, HT.map_tp]
    exact congrArg HT.tp (funext fun i => (g4 i (u i) (hu i) t).symm)
  have h2 : ‖(HT.tp fun i => ∫ b, G i t b • T.U (sp b) (u i) : T.HH (Fin n)) - HT.tp fun i => ∫ b, G i t b • T.U (sp b) (x i)‖ ≤ Fintype.card (Fin n) * R ^ (Fintype.card (Fin n) - 1) * η := by
    refine tp_sub_le hR0 hη0.le _ _ (fun i => ?_) (fun i => ?_) fun i => ?_
    · exact (norm_sup_le T (g1 i t) (g3 i t) (u i)).trans (by linarith [hRi i])
    · refine (norm_sup_le T (g1 i t) (g3 i t) (x i)).trans ?_
      have h3 := norm_le_norm_add_norm_sub' (x i) (u i)
      rw [norm_sub_rev] at h3
      linarith [hRi i, hux i]
    · rw [← integral_sub (integrable_sup T (g1 i t) _) (integrable_sup T (g1 i t) _)]
      have h3 : ∀ b, G i t b • T.U (sp b) (u i) - G i t b • T.U (sp b) (x i) = G i t b • T.U (sp b) (u i - x i) := fun b => by rw [map_sub, smul_sub]
      simp only [h3]
      exact (norm_sup_le T (g1 i t) (g3 i t) (u i - x i)).trans (hux i)
  have h4 : ‖L t (T.evol t (HT.tp u))‖ ≤ ‖L t (HT.tp fun i => ∫ b, G i t b • T.U (sp b) (x i))‖ + Q * η := by
    rw [h1]
    refine (norm_le_norm_add_norm_sub' _ (L t (HT.tp fun i => ∫ b, G i t b • T.U (sp b) (x i)))).trans (add_le_add le_rfl ?_)
    rw [← map_sub]
    refine (a1 _).trans ((mul_le_mul_of_nonneg_left h2 hM0).trans (le_of_eq ?_))
    rw [hQ]; ring
  have h5 : Q * η ≤ e / 2 := by
    have h6 : η ≤ e / (2 * (Q + 1)) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h6 hQ0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **Lemma 5.19 for several factors**: the operators are small on the evolution of products of particle states. -/
theorem small_particles (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {K W : Fin n → Set (ℝ × ℝ)} (hK : ∀ i, IsCompact (K i)) (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i) {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i)
    (L : ℝ → T.HH (Fin n) →L[ℂ] Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᶠ t : ℝ in atTop, ∀ v, ‖L t v‖ ≤ M * ‖v‖)
    (hst : ∀ x : Fin n → T.H, (∀ i, Strong Em (2 * y i) (x i)) → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Fin n → Graf.V2, (∀ i, ((b i 0, b i 1) : ℝ × ℝ) ∈ t • W i) →
      ‖L t (HT.tp fun i => T.U (sp (b i)) (x i))‖ ≤ D * (t ^ (3 * n + 1))⁻¹)
    {x : Fin n → T.H} (hx : ∀ i, x i ∈ T.particles) (hv : ∀ i, T.spec (x i) {k | velocityOf k ∉ K i} = 0) (hE : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) :
    Tendsto (fun t : ℝ => ‖L t (T.evol t (HT.tp x))‖) atTop (nhds 0) := by
  -- the closed subspace of the vectors for which this holds
  let D : Submodule ℂ (T.HH (Fin n)) :=
    { carrier := {v | Tendsto (fun t : ℝ => ‖L t (T.evol t v)‖) atTop (nhds 0)}
      add_mem' := fun {u v} hu hv => by
        have h1 : Tendsto (fun t : ℝ => ‖L t (T.evol t u)‖ + ‖L t (T.evol t v)‖) atTop (nhds 0) := by simpa using Tendsto.add hu hv
        exact squeeze_zero (fun t => norm_nonneg _) (fun t => by rw [map_add, map_add]; exact norm_add_le _ _) h1
      zero_mem' := by simp
      smul_mem' := fun a u hu => by
        have h1 : Tendsto (fun t : ℝ => ‖a‖ * ‖L t (T.evol t u)‖) atTop (nhds 0) := by simpa using Tendsto.const_mul ‖a‖ hu
        exact h1.congr fun t => by rw [map_smul, map_smul, norm_smul] }
  have hDc : IsClosed (D : Set (T.HH (Fin n))) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    change Tendsto (fun t : ℝ => ‖L t (T.evol t u)‖) atTop (nhds 0)
    refine Metric.tendsto_nhds.2 fun e he => ?_
    have hη : 0 < e / (2 * (M + 1)) := by positivity
    obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu _ hη
    have hv' : Tendsto (fun t : ℝ => ‖L t (T.evol t v)‖) atTop (nhds 0) := hv
    filter_upwards [hM, hv'.eventually_lt_const (half_pos he)] with t a1 a2
    rw [dist_zero_right, norm_norm]
    have h1 : T.evol t u = T.evol t (u - v) + T.evol t v := by rw [← map_add, sub_add_cancel]
    rw [h1, map_add]
    have h2 := a1 (T.evol t (u - v))
    rw [norm_evol] at h2
    rw [dist_eq_norm] at huv
    have h3 : M * ‖u - v‖ ≤ e / 2 := by
      refine (mul_le_mul_of_nonneg_left huv.le hM0).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith [norm_add_le (L t (T.evol t (u - v))) (L t (T.evol t v))]
  -- the projections to the velocities and energies that occur
  have hvm : Measurable velocityOf := by unfold velocityOf; fun_prop
  have hP : ∀ i, MeasurableSet {k : Vec3 | k.2.2 ≤ y i ∧ velocityOf k ∈ K i} := fun i =>
    (measurableSet_le (f := fun k : Vec3 => k.2.2) (g := fun _ => y i) (by fun_prop) measurable_const).inter (hvm (hK i).measurableSet)
  have hPc : ∀ i, MeasurableSet {k : Vec3 | velocityOf k ∉ K i} := fun i => (hvm (hK i).measurableSet).compl
  set P : Fin n → T.H →L[ℂ] T.H := fun i => T.E {k | k.2.2 ≤ y i ∧ velocityOf k ∈ K i} with hPdef
  have hPx : ∀ i, P i (x i) = x i := fun i => by
    refine HR.E_fix T (hP i) (measure_mono_null (fun k (hk : ¬ (k.2.2 ≤ y i ∧ velocityOf k ∈ K i)) => ?_) (measure_union_null (hE i) (hv i)))
    rcases not_and_or.1 hk with h1 | h1
    · exact Or.inl (not_le.1 h1)
    · exact Or.inr h1
  let A : Fin n → Set T.H := fun i => {v | ∃ μ > 0, ∃ u ∈ T.massSpace {μ}, v = P i u}
  have hA : ∀ i, x i ∈ closure (Submodule.span ℂ (A i) : Set T.H) := fun i => by
    have h1 : T.particles ≤ (Submodule.span ℂ (A i)).topologicalClosure.comap (P i).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) ((Submodule.isClosed_topologicalClosure _).preimage (P i).continuous)
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨μ, hμ, u, hu, rfl⟩)
    have h2 : P i (x i) ∈ (Submodule.span ℂ (A i)).topologicalClosure := h1 (hx i)
    rw [hPx] at h2
    exact h2
  have hmem : ∀ v : Fin n → T.H, (∀ i, v i ∈ Submodule.span ℂ (A i)) → HT.tp v ∈ D := fun v hv' => by
    refine HTCore.multilinear_mem (HT.tpL fun _ : Fin n => T.H).toMultilinearMap A D (fun w hw => ?_) v hv'
    choose μ hμ u hu hwu using hw
    change Tendsto (fun t : ℝ => ‖L t (T.evol t (HT.tp w))‖) atTop (nhds 0)
    refine small_shell hIn hω hK hW hKW hy L hM0 hM hst hμ fun i => ?_
    have hsm := HR.measurable_shell (μ i)
    have hu' := (HR.mem_massSpace T (measurableSet_singleton (μ i)) (u i)).1 (hu i)
    rw [hwu i]
    refine ⟨?_, ?_, ?_⟩
    · change T.E {k | mass k ∈ ({μ i} : Set ℝ)} (T.E _ (u i)) = T.E _ (u i)
      rw [HR.E_comm T hsm (hP i), hu']
    · change T.spec (T.E _ (u i)) {k | velocityOf k ∉ K i} = 0
      rw [HR.spec_E_apply T (hP i) (hPc i)]
      refine measure_mono_null (t := ∅) (fun k hk => hk.1 hk.2.2) measure_empty
    · change T.spec (T.E _ (u i)) {k | y i < k.2.2} = 0
      rw [HR.spec_E_apply T (hP i) (measurableSet_lt measurable_const (by fun_prop))]
      exact measure_mono_null (t := ∅) (fun k hk => absurd (show y i < k.2.2 from hk.1) (not_lt.2 hk.2.1)) measure_empty
  have hcl : x ∈ closure (Set.univ.pi fun i => (Submodule.span ℂ (A i) : Set T.H)) := by
    rw [closure_pi_set]
    exact fun i _ => hA i
  have hsub : (Set.univ.pi fun i => (Submodule.span ℂ (A i) : Set T.H)) ⊆ (HT.tp : (Fin n → T.H) → T.HH (Fin n)) ⁻¹' (D : Set (T.HH (Fin n))) := fun v hv' => hmem v fun i => hv' i trivial
  exact closure_minimal hsub (hDc.preimage HT.continuous_tp) hcl

end small

end IsingCompleteness.VelMain
