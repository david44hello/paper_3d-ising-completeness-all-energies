-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPairBessel
public import IsingCompleteness.Slow.FibersEnd
public import IsingCompleteness.Velocity.OutBoostTail

/-!
# The sum over the lattice points in the selected factor

`fibers_int` is Lemma 6.2  with the additional statement that the integral over the translations exists. The proof is the same; the square integral of the Fourier transform is finite.
`fiber_sum`: the sum over the balls about the points `σ z` is bounded by the integral over all balls, because the unit squares at the points `σ z` are disjoint.
-/

@[expose] public section

namespace IsingCompleteness.FPair
open scoped BigOperators InnerProductSpace ENNReal FourierTransform
open MeasureTheory Filter VelMain
open Fin6 hiding vec

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### The integral over the translations -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform in the plane is square integrable. -/
theorem integrable_plane {w : ℝ × ℝ → F} (hw : MemLp w 2 (volume : Measure (ℝ × ℝ))) (hi : Integrable w) :
    Integrable fun x : ℝ × ℝ => ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p‖ ^ 2 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let e : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have he : MeasurePreserving e volume volume := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  have hef : ∀ v, e v = (v.fst, v.snd) := fun v => rfl
  set W : ℝ × ℝ → F := fun x => ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p with hW
  have hm := hw.comp_measurePreserving he
  have h0 := Fib.fourier_toLp hm ((he.integrable_comp_emb e.measurableEmbedding).2 hi)
  have h1 : Integrable fun ξ => ‖𝓕 (w ∘ e) ξ‖ ^ 2 := by
    have := (Lp.memLp (𝓕 (hm.toLp (w ∘ e)) : Lp F 2 (volume : Measure (WithLp 2 (ℝ × ℝ))))).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine this.congr ?_
    filter_upwards [h0] with ξ hξ
    rw [hξ]
  have h2 : ∀ ξ, 𝓕 (w ∘ e) ξ = W (-(2 * Real.pi) • e ξ) := by
    intro ξ
    rw [Real.fourier_eq', hW]
    simp only
    rw [← he.integral_comp e.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply]
    congr 2
    rw [WithLp.prod_inner_apply]
    simp only [hef, Prod.smul_mk, smul_eq_mul]
    simp
    ring
  simp only [h2] at h1
  have h3 := (he.integrable_comp_emb e.measurableEmbedding (g := fun x => ‖W (-(2 * Real.pi) • x)‖ ^ 2)).1 h1
  exact (integrable_comp_smul_iff volume (fun x => ‖W x‖ ^ 2) (neg_ne_zero.2 hpi)).1 h3

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} (X : Wigner T) {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Lemma 6.2** with the existence of the integral. -/
theorem fibers_int (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (φ : ℝ → ℝ) (Λ a b ρ : ℝ) (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) :
    ∃ t : ℝ × ℝ → X.h →L[ℂ] X.h, Continuous t ∧ (∃ C, ∀ p, ‖t p‖ ≤ C) ∧ (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
      ∀ v : T.HH Unit, Integrable (fun x : ℝ × ℝ => ‖S.KE ω (Fib.dsk ρ) (Em.emb Unit (funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) v)))‖ ^ 2) ∧
        ∫ x : ℝ × ℝ, ‖S.KE ω (Fib.dsk ρ) (Em.emb Unit (funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) v)))‖ ^ 2 = ∫ p, (⟪X.toFun (Fib.un T v) p, t p (X.toFun (Fib.un T v) p)⟫_ℂ).re := by
  obtain ⟨A, hAc, hA, hAg, hAb⟩ := Fib.exists_cluster Em hIn hω ha hφ ρ
  set B := max b (T.m + 1) with hB
  have hbB : b ≤ B := le_max_left _ _
  obtain ⟨Φ, hΦc, hΦs, hΦk, hΦ⟩ := Fib.exists_fiber (X := X) (Fib.good_smooth Em hIn hω) hAg hAc T.m_pos (show T.m < B from lt_of_lt_of_le (by linarith) (le_max_right _ _))
    (fun f => Fib.mass_bound X hbB (hAb f)) (fun f => by
      filter_upwards [Fib.momentum_bound X (hAb f)] with p hp h using hp (hbB.trans_lt h))
  have hadj : Continuous fun p => ContinuousLinearMap.adjoint (Φ p) := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := S.KK ω Unit) (F := X.h)).continuous.comp hΦc
  obtain ⟨C₀, hC₀⟩ := hΦs.exists_bound_of_continuous hΦc
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hadjn : ∀ p, ‖ContinuousLinearMap.adjoint (Φ p)‖ ≤ C₀ := fun p => (LinearIsometryEquiv.norm_map _ _).le.trans (hC₀ p)
  refine ⟨fun p => ((2 * Real.pi) ^ 2 : ℝ) • (Φ p).comp (ContinuousLinearMap.adjoint (Φ p)), (hΦc.clm_comp hadj).const_smul ((2 * Real.pi) ^ 2 : ℝ), ⟨(2 * Real.pi) ^ 2 * (C₀ * C₀), fun p => ?_⟩, fun p => ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₀ p) (hadjn p) (norm_nonneg _) hC₀0)) (by positivity)
  · exact ((hΦk p).comp_clm _).smul ((2 * Real.pi) ^ 2 : ℝ)
  · have h1 : ((Φ p).comp (ContinuousLinearMap.adjoint (Φ p))).IsPositive := ContinuousLinearMap.isPositive_self_comp_adjoint (Φ p)
    have h2 := h1.smul_of_nonneg (c := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) (by exact_mod_cast (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2))
    exact h2
  · let V : ℝ × ℝ → X.h := fun p => X.toFun (Fib.un T v) p
    have hVm : MemLp V 2 (volume : Measure (ℝ × ℝ)) := Lp.memLp (X.toFun (Fib.un T v))
    let w : ℝ × ℝ → S.KK ω Unit := fun p => ContinuousLinearMap.adjoint (Φ p) (V p)
    have hwm : AEStronglyMeasurable w (volume : Measure (ℝ × ℝ)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := X.h) (F := S.KK ω Unit)).continuous.comp_aestronglyMeasurable (hadj.aestronglyMeasurable.prodMk hVm.aestronglyMeasurable)
    have hw2 : MemLp w 2 (volume : Measure (ℝ × ℝ)) := MemLp.of_le_mul hVm hwm (c := C₀) (Eventually.of_forall fun p => (ContinuousLinearMap.adjoint (Φ p)).le_of_opNorm_le (hadjn p) _)
    have hws : Function.support w ⊆ tsupport Φ := fun p hp => by
      by_contra h
      have h1 : Φ p = 0 := image_eq_zero_of_notMem_tsupport h
      exact hp (by simp [w, h1])
    have hw1 : Integrable w := by
      rw [← integrableOn_iff_integrable_of_support_subset hws]
      have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (tsupport Φ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hΦs.isCompact.measure_lt_top⟩
      exact (hw2.restrict (tsupport Φ)).integrable (by norm_num)
    have hy : ∀ x : ℝ × ℝ, S.KE ω (Fib.dsk ρ) (Em.emb Unit (funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) v))) =
        ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p := by
      intro x
      refine ext_inner_left ℂ fun f => ?_
      have hec : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) := by fun_prop
      have hen : ∀ p : ℝ × ℝ, ‖Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ))‖ ≤ 1 := fun p => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hi : Integrable fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) • w p :=
        hw1.bdd_smul 1 hec.aestronglyMeasurable (Eventually.of_forall hen)
      rw [Fib.cluster_pair Em ha hφ ρ hA x v f, ← integral_inner hi, ← Fib.inner_toFun X (hAb f).1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ f, Fib.toFun_U X (-x.1, -x.2) (Fib.un T v)] with p h1 h2
      rw [h1, h2, inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
      congr 3
      congr 1; ring
    simp only [hy]
    refine ⟨integrable_plane hw2 hw1, ?_⟩
    rw [Fib.plancherel_plane hw2 hw1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (2 * Real.pi) ^ 2 * ‖ContinuousLinearMap.adjoint (Φ p) (V p)‖ ^ 2 = (⟪V p, ((2 * Real.pi) ^ 2 : ℝ) • Φ p (ContinuousLinearMap.adjoint (Φ p) (V p))⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, Fib.inner_self_c, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Translations -/

/-- A translation carries a ball about `x` into a slightly larger ball about zero. -/
theorem move_ball (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (x : Plane) (r : ℝ) (u : S.KK ω Unit) :
    ‖S.KE ω (discAt x r) u‖ ≤ ‖S.KE ω (Fib.dsk (r + 1)) (S.Kmove ω (fun _ => -x) u)‖ := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  have hcl : IsClosed {u : S.KK ω Unit | ‖S.KE ω (discAt x r) u‖ ≤ ‖S.KE ω (Fib.dsk (r + 1)) (S.Kmove ω (fun _ => -x) u)‖} :=
    isClosed_le (S.KE ω (discAt x r)).continuous.norm ((S.KE ω (Fib.dsk (r + 1))).continuous.comp (S.Kmove ω fun _ : Unit => -x).continuous).norm
  refine Ultra.induction_mk hcl (fun y hy => ?_) u
  have hoM := VelMain.opBdd_move (S := S) fun _ => -x
  have hoA := VelMain.opBdd_EB (S := S) (ι := Unit) (discAt x r)
  have hoB := VelMain.opBdd_EB (S := S) (ι := Unit) (Fib.dsk (r + 1))
  unfold ScalingSequence.KE ScalingSequence.Kmove
  rw [Ultra.map_mk _ hoA _ hy, Ultra.map_mk _ hoM _ hy, Ultra.map_mk _ hoB _ (hoM.apply hy)]
  refine le_of_tendsto_of_tendsto (Ultra.norm_mk _ (hoA.apply hy)) (Ultra.norm_mk _ (hoB.apply (hoM.apply hy))) (hω ?_)
  filter_upwards [eventually_ge_atTop k₀, TraceclassAux.eventually_R T] with k hk hR
  have hf := hk₀ k hk Unit
  have hR' : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < S.R k := one_pos.trans_le hR'
  set b : Unit → ℤ × ℤ := fun i => (⌊((fun _ : Unit => -x) i).1 * S.R k⌋, ⌊((fun _ : Unit => -x) i).2 * S.R k⌋) with hb
  set B' : Set (Unit × Plane) := {z | (z.1, z.2 - (((b z.1).1 : ℝ) / S.R k, ((b z.1).2 : ℝ) / S.R k)) ∈ discAt x r} with hB'
  have hsub : B' ⊆ Fib.dsk (r + 1) := by
    intro z hz
    have h2 : dist (z.2 - ((⌊(-x).1 * S.R k⌋ : ℝ) / S.R k, (⌊(-x).2 * S.R k⌋ : ℝ) / S.R k)) x ≤ r := hz
    have h3 : ∀ s : ℝ, |(⌊s * S.R k⌋ : ℝ) / S.R k - s| ≤ 1 := fun s => by
      have e : (⌊s * S.R k⌋ : ℝ) / S.R k - s = -((s * S.R k - ⌊s * S.R k⌋) / S.R k) := by field_simp; ring
      have a1 := Int.floor_le (s * S.R k)
      have a2 := Int.lt_floor_add_one (s * S.R k)
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hR0.le), div_le_one hR0]
      linarith
    have h4 : dist ((⌊(-x).1 * S.R k⌋ : ℝ) / S.R k, (⌊(-x).2 * S.R k⌋ : ℝ) / S.R k) (-x) ≤ 1 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (h3 _) (h3 _)
    change dist z.2 0 ≤ r + 1
    set c : ℝ × ℝ := ((⌊(-x).1 * S.R k⌋ : ℝ) / S.R k, (⌊(-x).2 * S.R k⌋ : ℝ) / S.R k) with hc
    rw [dist_eq_norm] at h2 h4
    rw [dist_zero_right]
    have e : z.2 = (z.2 - c - x) + (c - -x) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h2 h4)
  have h5 : ‖S.moveN k b (S.EB k (discAt x r) (y k))‖ = ‖S.EB k (discAt x r) (y k)‖ := RowsAux.compL2_norm (hf.move b) _
  have h6 : S.moveN k b (S.EB k (discAt x r) (y k)) = S.EB k B' (S.moveN k b (y k)) := congrArg (fun L : S.L2 Unit k →L[ℂ] S.L2 Unit k => L (y k)) (hf.move_EB b (discAt x r))
  have h7 : S.EB k B' (S.EB k (Fib.dsk (r + 1)) (S.moveN k b (y k))) = S.EB k B' (S.moveN k b (y k)) :=
    congrArg (fun L : S.L2 Unit k →L[ℂ] S.L2 Unit k => L (S.moveN k b (y k))) (EB_comp_of_subset S k _ _ hsub).1
  rw [← h5, h6, ← h7]
  have h8 := (S.EB k B').le_of_opNorm_le (norm_EB_le S k B') (S.EB k (Fib.dsk (r + 1)) (S.moveN k b (y k)))
  rwa [one_mul] at h8

/-- The unit square at the point `σ z`. -/
def sqr (σ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) := Set.Ico (σ * z.1) (σ * z.1 + 1) ×ˢ Set.Ico (σ * z.2) (σ * z.2 + 1)

theorem sqr_measurable (σ : ℝ) (z : ℤ × ℤ) : MeasurableSet (sqr σ z) := measurableSet_Ico.prod measurableSet_Ico

theorem sqr_volume (σ : ℝ) (z : ℤ × ℤ) : (volume : Measure (ℝ × ℝ)).real (sqr σ z) = 1 := by
  rw [measureReal_def, sqr, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

theorem sqr_disjoint {σ : ℝ} (hσ : 1 ≤ σ) {z w : ℤ × ℤ} (h : z ≠ w) : Disjoint (sqr σ z) (sqr σ w) := by
  have key : ∀ a b : ℤ, ∀ y : ℝ, y ∈ Set.Ico (σ * a) (σ * a + 1) → y ∈ Set.Ico (σ * b) (σ * b + 1) → a ≤ b := fun a b y h1 h2 => by
    by_contra hab
    have h3 : (b : ℝ) + 1 ≤ a := by exact_mod_cast not_le.1 hab
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hσ)
    linarith [h1.1, h2.2]
  refine Set.disjoint_left.2 fun x hx hy => h (Prod.ext ?_ ?_)
  · exact le_antisymm (key _ _ _ hx.1 hy.1) (key _ _ _ hy.1 hx.1)
  · exact le_antisymm (key _ _ _ hx.2 hy.2) (key _ _ _ hy.2 hx.2)

/-- **The sum over the lattice points in the selected factor** is bounded by one operator with compact fibers. -/
theorem fiber_sum (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {φ : ℝ → ℝ} {Λ a b : ℝ} (ρ : ℝ) (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) :
    ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
      ∀ σ r : ℝ, 1 ≤ σ → r ≤ ρ → ∀ (G : Finset (ℤ × ℤ)) (v : T.H), ∑ z ∈ G, ‖look Em (bal σ z r) (funOf φ (T.heat 1) v)‖ ^ 2 ≤ qf (fibOp X ht hb) v := by
  classical
  obtain ⟨t, ht, hb, hp, h⟩ := fibers_int X Em hIn hω φ Λ a b (ρ + 2) ha hφ
  refine ⟨t, ht, hb, hp, fun σ r hσ hr G v => ?_⟩
  obtain ⟨hi, hint⟩ := h (up T v)
  set g : ℝ × ℝ → ℝ := fun x => ‖S.KE ω (Fib.dsk (ρ + 2)) (Em.emb Unit (funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) (up T v))))‖ ^ 2 with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hun : Fib.un T (up T v) = v := LinearIsometryEquiv.apply_symm_apply _ _
  -- the integral is the form of the operator
  have h1 : ∫ x, g x = qf (fibOp X ht hb) v := by
    rw [hint, hun, qf, inner_fibOp]
    exact (Complex.reCLM.integral_comp_comm (integrable_fibOp X ht hb v v))
  -- the integrand on the squares
  have h2 : ∀ z, ∀ x ∈ sqr σ z, ‖look Em (bal σ z r) (funOf φ (T.heat 1) v)‖ ^ 2 ≤ g x := by
    intro z x hx
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    set y := funOf φ (T.heat 1) v with hy
    have e1 : funOf φ (T.stepH Unit) (T.moveH (fun _ => -x) (up T v)) = T.moveH (fun _ => -x) (up T y) := by
      have a1 : ∀ w : T.H, T.moveH (fun _ : Unit => -x) (up T w) = up T (T.U ((-x).1, (-x).2, 0) w) := fun w => map_up _ _
      have a2 : ∀ w : T.H, funOf φ (T.stepH Unit) (up T w) = up T (funOf φ (T.heat 1) w) := fun w => by
        refine (Fib.un T).injective ?_
        rw [Fib.un_funOf (Fib.gevrey_ofEnergy hφ)]
        have a3 : ∀ w : T.H, Fib.un T (up T w) = w := fun w => LinearIsometryEquiv.apply_symm_apply _ _
        rw [a3, a3]
      rw [a1, a1, a2, OutBoost.funOf_U]
    rw [e1, Em.emb_move]
    have hsub : (prodReg fun _ : Unit => bal σ z r) ⊆ discAt x (r + 1) := fun q hq => by
      have b1 : dist q.2 (σ * z.1, σ * z.2) ≤ r := hq
      have b2 : dist ((σ * z.1, σ * z.2) : ℝ × ℝ) x ≤ 1 := by
        obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hx
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      exact (dist_triangle _ _ _).trans (add_le_add b1 b2)
    have b3 : ‖S.KE ω (prodReg fun _ : Unit => bal σ z r) (Em.emb Unit (up T y))‖ ≤ ‖S.KE ω (discAt x (r + 1)) (Em.emb Unit (up T y))‖ := by
      exact KE_mono hsub _
    have b4 := move_ball (T := T) hIn.lattice hω x (r + 1) (Em.emb Unit (up T y))
    have b5 : ‖S.KE ω (Fib.dsk (r + 1 + 1)) (S.Kmove ω (fun _ => -x) (Em.emb Unit (up T y)))‖ ≤ ‖S.KE ω (Fib.dsk (ρ + 2)) (S.Kmove ω (fun _ => -x) (Em.emb Unit (up T y)))‖ := by
      exact KE_mono (Fib.dsk_mono (show r + 1 + 1 ≤ ρ + 2 by linarith)) _
    exact b3.trans (b4.trans b5)
  -- the sum of the integrals over the squares
  have h3 : ∀ z, ‖look Em (bal σ z r) (funOf φ (T.heat 1) v)‖ ^ 2 ≤ ∫ x in sqr σ z, g x := fun z => by
    have hfin : (volume : Measure (ℝ × ℝ)) (sqr σ z) ≠ ∞ := fun h => by
      have := sqr_volume σ z
      rw [measureReal_def, h] at this; simp at this
    have := setIntegral_mono_on (integrableOn_const (C := ‖look Em (bal σ z r) (funOf φ (T.heat 1) v)‖ ^ 2) hfin) hi.integrableOn (sqr_measurable σ z) (h2 z)
    rwa [setIntegral_const, sqr_volume, one_smul] at this
  calc _ ≤ ∑ z ∈ G, ∫ x in sqr σ z, g x := Finset.sum_le_sum fun z _ => h3 z
    _ = ∫ x in ⋃ z ∈ G, sqr σ z, g x := (integral_biUnion_finset G (fun z _ => sqr_measurable σ z) (fun z _ w _ hzw => sqr_disjoint hσ hzw) fun z _ => hi.integrableOn).symm
    _ ≤ ∫ x, g x := setIntegral_le_integral hi (Eventually.of_forall hg0)
    _ = _ := h1

end

end IsingCompleteness.FPair
