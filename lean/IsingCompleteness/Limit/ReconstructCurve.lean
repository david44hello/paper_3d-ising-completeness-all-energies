-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.HaagRuelle.BoostGeometry
public import IsingCompleteness.Limit.ReconstructSlope
public import IsingCompleteness.Limit.ReconstructFourier

/-!
# Boosted test functions are differentiable in the rapidity

With the parameter `t = sinh η` the map `(t, x) ↦ (t, Λ_{-η} x)` grows at most polynomially. So `φ(t) g(Λ_{-η} x)` is a Schwartz function
of `(t, x)`, and the derivative in the rapidity is a derivative of its translates.
-/

@[expose] public section

namespace IsingCompleteness.Rec
open scoped BigOperators SchwartzMap ContDiff
open MeasureTheory Filter Topology IsingCompleteness.Span

variable {n : ℕ}

/-- The boost of all points. -/
noncomputable def boE (i : Fin 2) (η : ℝ) : EE n ≃L[ℝ] EE n := ContinuousLinearEquiv.piCongrRight fun _ => HR.boostCLE i η

lemma boE_apply (i : Fin 2) (η : ℝ) (x : EE n) (l : Fin n) : boE i η x l = boostMap i η (x l) := rfl

/-- The boosted test function. -/
noncomputable def bS (i : Fin 2) (η : ℝ) (g : 𝓢(EE n, ℂ)) : 𝓢(EE n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boE i (-η)) g

lemma bS_apply (i : Fin 2) (η : ℝ) (g : 𝓢(EE n, ℂ)) (x : EE n) : bS i η g x = g (boE i (-η) x) := rfl

/-! ### The curve -/

/-- The part of a vector that a boost does not move. -/
noncomputable def pC (i : Fin 2) : Vec3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
  { toFun := fun x => if i = 0 then (0, x.2.1, 0) else (x.1, 0, 0)
    map_add' := by intro x y; split_ifs <;> simp
    map_smul' := by intro c x; split_ifs <;> simp }

/-- The other part. -/
noncomputable def pA (i : Fin 2) : Vec3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
  { toFun := fun x => if i = 0 then (x.1, 0, x.2.2) else (0, x.2.1, x.2.2)
    map_add' := by intro x y; split_ifs <;> ext <;> simp
    map_smul' := by intro c x; split_ifs <;> ext <;> simp }

/-- The generator. -/
noncomputable def pB (i : Fin 2) : Vec3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
  { toFun := fun x => if i = 0 then (-x.2.2, 0, -x.1) else (0, -x.2.2, -x.2.1)
    map_add' := by intro x y; split_ifs <;> simp [add_comm]
    map_smul' := by intro c x; split_ifs <;> simp }

lemma pC_apply (i : Fin 2) (x : Vec3) : pC i x = if i = 0 then (0, x.2.1, 0) else (x.1, 0, 0) := rfl
lemma pA_apply (i : Fin 2) (x : Vec3) : pA i x = if i = 0 then (x.1, 0, x.2.2) else (0, x.2.1, x.2.2) := rfl
lemma pB_apply (i : Fin 2) (x : Vec3) : pB i x = if i = 0 then (-x.2.2, 0, -x.1) else (0, -x.2.2, -x.2.1) := rfl

lemma boost_arsinh (i : Fin 2) (t : ℝ) (x : Vec3) :
    boostMap i (-Real.arsinh t) x = pC i x + ((1 + ‖t‖ ^ 2) ^ (1 / 2 : ℝ) • pA i x + t • pB i x) := by
  rw [Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, ← Real.cosh_arsinh, pC_apply, pA_apply, pB_apply]
  unfold boostMap
  rw [Real.cosh_neg, Real.sinh_neg, Real.sinh_arsinh]
  split_ifs <;> ext <;> simp <;> ring

/-- The linear map that applies `A` to all points. -/
noncomputable def allP (A : Vec3 →L[ℝ] Vec3) : ℝ × EE n →L[ℝ] ℝ × EE n :=
  (ContinuousLinearMap.inr ℝ ℝ (EE n)).comp ((ContinuousLinearMap.piMap fun _ => A).comp (ContinuousLinearMap.snd ℝ ℝ (EE n)))

/-- The part that does not depend on the parameter. -/
noncomputable def con (i : Fin 2) : ℝ × EE n →L[ℝ] ℝ × EE n :=
  (ContinuousLinearMap.inl ℝ ℝ (EE n)).comp (ContinuousLinearMap.fst ℝ ℝ (EE n)) + allP (pC i)

/-- The curve of boosts, as a map of `(t, x)`. -/
noncomputable def cu (i : Fin 2) (p : ℝ × EE n) : ℝ × EE n := (p.1, boE i (-Real.arsinh p.1) p.2)

lemma cu_eq (i : Fin 2) : (cu i : ℝ × EE n → ℝ × EE n) = fun p =>
    con i p + ((fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ (EE n) p) • allP (pA i) p +
        ContinuousLinearMap.fst ℝ ℝ (EE n) p • allP (pB i) p) := by
  funext p
  refine Prod.ext ?_ ?_
  · simp [cu, con, allP]
  · funext l
    change boostMap i (-Real.arsinh p.1) (p.2 l) = ((0 : EE n) l + pC i (p.2 l)) + ((1 + ‖p.1‖ ^ 2) ^ (1 / 2 : ℝ) • pA i (p.2 l) + p.1 • pB i (p.2 l))
    rw [boost_arsinh, Pi.zero_apply, zero_add]

lemma temperate_cu (i : Fin 2) : (cu i : ℝ × EE n → ℝ × EE n).HasTemperateGrowth := by
  rw [cu_eq]
  have h1 : Function.HasTemperateGrowth fun p : ℝ × EE n => (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ (EE n) p) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (1 / 2)).comp (ContinuousLinearMap.fst ℝ ℝ (EE n)).hasTemperateGrowth
  exact (con i).hasTemperateGrowth.add ((h1.smul (allP (pA i)).hasTemperateGrowth).add
    ((ContinuousLinearMap.fst ℝ ℝ (EE n)).hasTemperateGrowth.smul (allP (pB i)).hasTemperateGrowth))

lemma norm_boost_arsinh_le (i : Fin 2) (t : ℝ) (y : Vec3) : ‖boostMap i (Real.arsinh t) y‖ ≤ (1 + 2 * |t|) * ‖y‖ := by
  have hc : Real.cosh (Real.arsinh t) ≤ 1 + |t| := by
    rw [Real.cosh_arsinh]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg t, sq_abs t]
  have hc0 : 0 < Real.cosh (Real.arsinh t) := Real.cosh_pos _
  have h1 : |y.1| ≤ ‖y‖ := norm_fst_le y
  have h2 : |y.2.1| ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have h3 : |y.2.2| ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  have key : ∀ a b : ℝ, |a| ≤ ‖y‖ → |b| ≤ ‖y‖ → |Real.cosh (Real.arsinh t) * a + t * b| ≤ (1 + 2 * |t|) * ‖y‖ := by
    intro a b ha hb
    calc |Real.cosh (Real.arsinh t) * a + t * b| ≤ |Real.cosh (Real.arsinh t) * a| + |t * b| := abs_add_le _ _
      _ = Real.cosh (Real.arsinh t) * |a| + |t| * |b| := by rw [abs_mul, abs_mul, abs_of_pos hc0]
      _ ≤ (1 + |t|) * ‖y‖ + |t| * ‖y‖ := by gcongr
      _ = _ := by ring
  have key' : ∀ a b : ℝ, |a| ≤ ‖y‖ → |b| ≤ ‖y‖ → |t * a + Real.cosh (Real.arsinh t) * b| ≤ (1 + 2 * |t|) * ‖y‖ := by
    intro a b ha hb
    rw [add_comm]
    exact key b a hb ha
  have h0 : ∀ a : ℝ, |a| ≤ ‖y‖ → |a| ≤ (1 + 2 * |t|) * ‖y‖ := by
    intro a ha
    nlinarith [abs_nonneg t, norm_nonneg y]
  unfold boostMap
  rw [Real.sinh_arsinh]
  split_ifs
  · exact max_le (key _ _ h1 h3) (max_le (h0 _ h2) (key' _ _ h1 h3))
  · exact max_le (h0 _ h1) (max_le (key _ _ h2 h3) (key' _ _ h2 h3))

lemma cu_upper (i : Fin 2) : ∃ (k : ℕ) (C : ℝ), ∀ p : ℝ × EE n, ‖p‖ ≤ C * (1 + ‖cu i p‖) ^ k := by
  refine ⟨2, 2, fun p => ?_⟩
  have h1 : |p.1| ≤ ‖cu i p‖ := norm_fst_le (cu i p)
  have h2 : ‖boE i (-Real.arsinh p.1) p.2‖ ≤ ‖cu i p‖ := norm_snd_le (cu i p)
  have h0 : 0 ≤ ‖cu i p‖ := norm_nonneg _
  have h3 : ‖p.2‖ ≤ (1 + 2 * |p.1|) * ‖cu i p‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    have h4 := norm_boost_arsinh_le i p.1 (boostMap i (-Real.arsinh p.1) (p.2 l))
    rw [HR.boostMap_neg_cancel] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h2) (by positivity))
    exact norm_le_pi_norm (boE i (-Real.arsinh p.1) p.2) l
  refine max_le ?_ (h3.trans ?_)
  · change |p.1| ≤ _
    nlinarith
  · nlinarith [abs_nonneg p.1]

/-- The restriction to `t = 0`. -/
noncomputable def res0 (n : ℕ) : 𝓢(ℝ × EE n, ℂ) →L[ℂ] 𝓢(EE n, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (ContinuousLinearMap.inr ℝ ℝ (EE n)).hasTemperateGrowth
    (AntilipschitzWith.of_le_mul_dist fun x y => by simp [Prod.dist_eq])

lemma res0_apply (G : 𝓢(ℝ × EE n, ℂ)) (x : EE n) : res0 n G x = G (0, x) := rfl

/-- **The boosted test functions are differentiable in the rapidity under every continuous linear map.** -/
theorem exists_derivative (i : Fin 2) (g : 𝓢(EE n, ℂ)) : ∃ Dg : 𝓢(EE n, ℂ), ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : 𝓢(EE n, ℂ) →L[ℂ] X), HasDerivAt (fun η : ℝ => L (bS i η g)) (L Dg) 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ (⊤ : ℕ∞) fun k => (β k : ℂ) := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hβc : HasCompactSupport fun k => (β k : ℂ) := β.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let φ : 𝓢(ℝ, ℂ) := hβc.toSchwartzMap hβ
  have hφ : ∀ t : ℝ, |t| ≤ 1 → φ t = 1 := by
    intro t ht
    change (β t : ℂ) = 1
    rw [β.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using ht), Complex.ofReal_one]
  let G : 𝓢(ℝ × EE n, ℂ) := SchwartzMap.compCLM ℂ (temperate_cu i) (cu_upper i) (tens φ g)
  have hG : ∀ t x, G (t, x) = φ t * g (boE i (-Real.arsinh t) x) := fun t x => rfl
  refine ⟨res0 n (dS (1, 0) G), fun X _ _ L => ?_⟩
  have h1 := hasDerivAt_translate (L.comp (res0 n)) G ((1 : ℝ), (0 : EE n))
  have h2 : HasDerivAt (fun t : ℝ => L (bS i (Real.arsinh t) g)) (L (res0 n (dS (1, 0) G))) 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |t| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact ht.le
    rw [ContinuousLinearMap.comp_apply]
    congr 1
    ext x
    rw [res0_apply, SchwartzMap.compSubConstCLM_apply, bS_apply]
    have h3 : ((0 : ℝ), x) - -(t • ((1 : ℝ), (0 : EE n))) = (t, x) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [h3, hG, hφ t ht', one_mul]
  have h3 : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have h4 := h2.scomp_of_eq (x := (0 : ℝ)) (h := Real.sinh) h3 Real.sinh_zero.symm
  rw [one_smul] at h4
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_)
  rw [Function.comp_apply, Real.arsinh_sinh]

/-! ### The transform -/

/-- The pairing with `k` as a linear function. -/
noncomputable def prL (k : EE n) : EE n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := pr k
    map_add' := by
      intro x y
      unfold pr mink
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
    map_smul' := by
      intro c x
      unfold pr mink
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }

/-- The value of the transform at `k` is a continuous linear functional. -/
lemma exists_TrL (k : EE n) : ∃ L : 𝓢(EE n, ℂ) →L[ℂ] ℂ, ∀ g : 𝓢(EE n, ℂ), L g = Tr g k := by
  have h1 : Function.HasTemperateGrowth fun x : EE n => Complex.exp ((prL k x : ℝ) * Complex.I) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (prL k).hasTemperateGrowth
  refine ⟨(SchwartzMap.integralCLM ℂ (volume : Measure (EE n))).comp (SchwartzMap.smulLeftCLM ℂ fun x : EE n => Complex.exp ((prL k x : ℝ) * Complex.I)),
    fun g => ?_⟩
  rw [ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply h1, smul_eq_mul]
  rw [mul_comm, mul_comm (Complex.I)]
  rfl

lemma Tr_boost (i : Fin 2) (η : ℝ) (g : 𝓢(EE n, ℂ)) (k : EE n) : Tr (bS i η g) k = Tr g (boE i (-η) k) := by
  have h1 : MeasurePreserving (fun (x : EE n) l => boostMap i (-η) (x l)) :=
    volume_preserving_pi fun _ => HR.measurePreserving_boost i (-η)
  have h2 := h1.integral_comp (boE (n := n) i (-η)).toHomeomorph.measurableEmbedding
    fun y => g y * Complex.exp (Complex.I * (pr (boE i (-η) k) y : ℂ))
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h2
  have h3 : pr (boE i (-η) k) (fun l => boostMap i (-η) (x l)) = pr k x :=
    Finset.sum_congr rfl fun l _ => HR.mink_boost_both i (-η) (k l) (x l)
  simp only [h3]
  rfl

end IsingCompleteness.Rec
