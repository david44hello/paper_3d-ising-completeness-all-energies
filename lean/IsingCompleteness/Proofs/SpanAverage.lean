-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Averages of translates under a continuous functional on Schwartz functions

A continuous linear functional `S` on the Schwartz functions is bounded by finitely many seminorms. So it extends to a Banach space
of functions with weights, and `S` can be exchanged with integrals of translates.
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators Topology SchwartzMap BoundedContinuousFunction ContDiff
open MeasureTheory Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The translate of a Schwartz function. -/
noncomputable abbrev tr (c : V) (g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := g.compSubConstCLM ℂ c

lemma exists_weight_bound (g : 𝓢(V, ℂ)) (N b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b g x‖ ≤ K := by
  refine ⟨_, ?_, fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, b)) le_rfl le_rfl g x⟩
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

lemma iteratedFDeriv_tr (g : 𝓢(V, ℂ)) (c : V) (b : ℕ) (x : V) :
    iteratedFDeriv ℝ b (tr c g) x = iteratedFDeriv ℝ b g (x - c) := by
  change iteratedFDeriv ℝ b (fun x => g (x - c)) x = _
  exact iteratedFDeriv_comp_sub b c x

/-- The weighted derivative as a bounded continuous function. -/
noncomputable def wd (N b : ℕ) (g : 𝓢(V, ℂ)) : V →ᵇ (V [×b]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((1 + ‖x‖) ^ N : ℝ) • iteratedFDeriv ℝ b g x)
    (((continuous_const.add continuous_norm).pow N).smul
      ((g.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)))
    (exists_weight_bound g N b).choose fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (exists_weight_bound g N b).choose_spec.2 x

lemma wd_apply (N b : ℕ) (g : 𝓢(V, ℂ)) (x : V) : wd N b g x = ((1 + ‖x‖) ^ N : ℝ) • iteratedFDeriv ℝ b g x := rfl

lemma norm_wd_apply (N b : ℕ) (g : 𝓢(V, ℂ)) (x : V) : ‖wd N b g x‖ = (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b g x‖ := by
  rw [wd_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The Banach space of the weighted derivatives up to the order `N`. -/
def BB (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ) : Type _ := ∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ)

noncomputable instance (N : ℕ) : NormedAddCommGroup (BB V N) :=
  inferInstanceAs (NormedAddCommGroup (∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ)))
noncomputable instance (N : ℕ) : NormedSpace ℂ (BB V N) :=
  inferInstanceAs (NormedSpace ℂ (∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ)))
instance (N : ℕ) : CompleteSpace (BB V N) :=
  inferInstanceAs (CompleteSpace (∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ)))

lemma BB.norm_le {N : ℕ} (f : BB V N) {C : ℝ} (hC : 0 ≤ C) (h : ∀ (b : Fin (N + 1)) (x : V), ‖f b x‖ ≤ C) : ‖f‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg (x := (f : ∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ))) hC).mpr fun b =>
    (BoundedContinuousFunction.norm_le hC).mpr (h b)

lemma BB.le_norm {N : ℕ} (f : BB V N) (b : Fin (N + 1)) (x : V) : ‖f b x‖ ≤ ‖f‖ :=
  ((f b).norm_coe_le_norm x).trans (norm_le_pi_norm (f : ∀ b : Fin (N + 1), V →ᵇ (V [×b.1]→L[ℝ] ℂ)) b)

/-- The value of a component, applied to vectors. -/
noncomputable def BB.ev (N : ℕ) (b : Fin (N + 1)) (x : V) (m : Fin b.1 → V) : BB V N →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f b x m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ i, ‖m i‖) fun f => by
    refine ((f b x).le_opNorm m).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (BB.le_norm f b x) (Finset.prod_nonneg fun i _ => norm_nonneg _)

lemma BB.ev_apply (N : ℕ) (b : Fin (N + 1)) (x : V) (m : Fin b.1 → V) (f : BB V N) : BB.ev N b x m f = f b x m := rfl

lemma BB.ext {N : ℕ} {f g : BB V N} (h : ∀ b x m, BB.ev N b x m f = BB.ev N b x m g) : f = g := by
  funext b
  refine BoundedContinuousFunction.ext fun x => ?_
  exact ContinuousMultilinearMap.ext fun m => h b x m

/-- The embedding of the Schwartz functions. -/
noncomputable def emb (N : ℕ) : 𝓢(V, ℂ) →ₗ[ℂ] BB V N where
  toFun g := fun b => wd N b g
  map_add' := by
    intro f g
    funext b
    refine BoundedContinuousFunction.ext fun x => ?_
    change wd N b (f + g) x = wd N b f x + wd N b g x
    have h : iteratedFDeriv ℝ b.1 (⇑(f + g)) x = iteratedFDeriv ℝ b.1 f x + iteratedFDeriv ℝ b.1 g x :=
      iteratedFDeriv_add_apply ((f.smooth b.1).contDiffAt) ((g.smooth b.1).contDiffAt)
    rw [wd_apply, wd_apply, wd_apply, h, smul_add]
  map_smul' := by
    intro c f
    funext b
    refine BoundedContinuousFunction.ext fun x => ?_
    change wd N b (c • f) x = c • wd N b f x
    have h : iteratedFDeriv ℝ b.1 (⇑(c • f)) x = c • iteratedFDeriv ℝ b.1 f x :=
      iteratedFDeriv_const_smul_apply ((f.smooth b.1).contDiffAt)
    rw [wd_apply, wd_apply, h, smul_comm]

lemma emb_apply (N : ℕ) (g : 𝓢(V, ℂ)) (b : Fin (N + 1)) (x : V) :
    emb N g b x = ((1 + ‖x‖) ^ N : ℝ) • iteratedFDeriv ℝ b.1 g x := rfl

lemma norm_emb_apply (N : ℕ) (g : 𝓢(V, ℂ)) (b : Fin (N + 1)) (x : V) :
    ‖emb N g b x‖ = (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b.1 g x‖ := norm_wd_apply N b g x

lemma weight_le_emb {N b : ℕ} (hb : b ≤ N) (g : 𝓢(V, ℂ)) (x : V) : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b g x‖ ≤ ‖emb N g‖ := by
  have h := BB.le_norm (emb N g) ⟨b, by omega⟩ x
  rwa [norm_emb_apply] at h

lemma emb_injective (N : ℕ) : Function.Injective (emb (V := V) N) := by
  refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
  ext x
  have h2 := weight_le_emb (N := N) (Nat.zero_le N) g x
  rw [hg, norm_zero, norm_iteratedFDeriv_zero] at h2
  have h3 : (0 : ℝ) < (1 + ‖x‖) ^ N := by positivity
  have h4 : ‖g x‖ ≤ 0 := by
    by_contra h
    push Not at h
    exact absurd h2 (not_le.mpr (mul_pos h3 h))
  simpa using norm_le_zero_iff.mp h4

lemma seminorm_le_emb {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (g : 𝓢(V, ℂ)) : SchwartzMap.seminorm ℂ a b g ≤ ‖emb N g‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ a b g (norm_nonneg _) fun x => ?_
  refine le_trans ?_ (weight_le_emb hb g x)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖x‖ ^ a ≤ (1 + ‖x‖) ^ a := by gcongr; linarith
    _ ≤ (1 + ‖x‖) ^ N := pow_le_pow_right₀ (by linarith [norm_nonneg x]) ha

/-- A continuous functional is bounded by one of the weighted norms. -/
lemma exists_emb_bound (S : 𝓢(V, ℂ) →L[ℂ] ℂ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, ‖S g‖ ≤ C * ‖emb N g‖ := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ)
    ((normSeminorm ℂ ℂ).comp S.toLinearMap) (continuous_norm.comp S.continuous)
  refine ⟨s.sup fun m => max m.1 m.2, C, C.2, fun g => ?_⟩
  have h1 := hC g
  refine h1.trans ?_
  change (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ V ℂ)) g ≤ _
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun m hm => ?_
  have h2 : max m.1 m.2 ≤ s.sup fun m => max m.1 m.2 := Finset.le_sup (f := fun m : ℕ × ℕ => max m.1 m.2) hm
  exact seminorm_le_emb ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) g

lemma emb_tr_bound (N : ℕ) (g : 𝓢(V, ℂ)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, ‖emb N (tr c g)‖ ≤ K * (1 + ‖c‖) ^ N := by
  choose K hK h using fun b => exists_weight_bound g N b
  have hS : 0 ≤ ∑ b : Fin (N + 1), K b := Finset.sum_nonneg fun b _ => hK b
  refine ⟨∑ b : Fin (N + 1), K b, hS, fun c => BB.norm_le _ (mul_nonneg hS (by positivity)) fun b x => ?_⟩
  rw [norm_emb_apply, iteratedFDeriv_tr]
  have h1 : 1 + ‖x‖ ≤ (1 + ‖x - c‖) * (1 + ‖c‖) := by
    have := norm_add_le (x - c) c
    rw [sub_add_cancel] at this
    nlinarith [mul_nonneg (norm_nonneg (x - c)) (norm_nonneg c)]
  calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b.1 g (x - c)‖
      ≤ ((1 + ‖x - c‖) * (1 + ‖c‖)) ^ N * ‖iteratedFDeriv ℝ b.1 g (x - c)‖ := by gcongr
    _ = ((1 + ‖x - c‖) ^ N * ‖iteratedFDeriv ℝ b.1 g (x - c)‖) * (1 + ‖c‖) ^ N := by rw [mul_pow]; ring
    _ ≤ K b * (1 + ‖c‖) ^ N := mul_le_mul_of_nonneg_right (h b (x - c)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun b : Fin (N + 1) => K b) (fun b _ => hK b) (Finset.mem_univ b)) (by positivity)

lemma differentiable_iter (g : 𝓢(V, ℂ)) (b : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ b g) :=
  (g.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top b)

lemma norm_smul_sub_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 ≤ r) (u v : F) :
    ‖r • u - r • v‖ = r * ‖u - v‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

lemma continuous_emb_tr (N : ℕ) (g : 𝓢(V, ℂ)) : Continuous fun c => emb N (tr c g) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  choose K hK h using fun b => exists_weight_bound g N (b + 1)
  have hS : 0 ≤ ∑ b : Fin (N + 1), K b := Finset.sum_nonneg fun b _ => hK b
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set D := (∑ b : Fin (N + 1), K b) * (2 + ‖c₀‖) ^ N with hDdef
  have hD : 0 ≤ D := mul_nonneg hS (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun c => norm_nonneg _) (g := fun c => D * ‖c - c₀‖) ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds c₀ one_pos] with c hc
    rw [Metric.mem_closedBall, dist_eq_norm] at hc
    refine BB.norm_le _ (by positivity) fun b x => ?_
    change ‖emb N (tr c g) b x - emb N (tr c₀ g) b x‖ ≤ _
    rw [emb_apply, emb_apply]
    refine le_trans (le_of_eq (norm_smul_sub_eq (by positivity) _ _)) ?_
    rw [iteratedFDeriv_tr, iteratedFDeriv_tr]
    have hp : 0 < (1 + ‖x‖) ^ N := by positivity
    have hmv := (convex_closedBall x (‖c₀‖ + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ b.1 g) (C := D / (1 + ‖x‖) ^ N) (x := x - c₀) (y := x - c)
      (fun y _ => differentiable_iter g b.1 y) (fun y hy => ?_) ?_ ?_
    · calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ b.1 g (x - c) - iteratedFDeriv ℝ b.1 g (x - c₀)‖
          ≤ (1 + ‖x‖) ^ N * (D / (1 + ‖x‖) ^ N * ‖x - c - (x - c₀)‖) := by gcongr
        _ = D * ‖c - c₀‖ := by
            rw [show x - c - (x - c₀) = -(c - c₀) by abel, norm_neg]
            field_simp
    · rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hp]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have h1 : 1 + ‖x‖ ≤ (1 + ‖y‖) * (2 + ‖c₀‖) := by
        have h2 : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
          have := norm_sub_le y (y - x)
          rwa [sub_sub_cancel] at this
        nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg c₀), norm_nonneg y]
      have h3 : K b ≤ ∑ b : Fin (N + 1), K b :=
        Finset.single_le_sum (f := fun b : Fin (N + 1) => K b) (fun b _ => hK b) (Finset.mem_univ b)
      calc ‖iteratedFDeriv ℝ (b.1 + 1) g y‖ * (1 + ‖x‖) ^ N
          ≤ ‖iteratedFDeriv ℝ (b.1 + 1) g y‖ * ((1 + ‖y‖) * (2 + ‖c₀‖)) ^ N := by gcongr
        _ = ((1 + ‖y‖) ^ N * ‖iteratedFDeriv ℝ (b.1 + 1) g y‖) * (2 + ‖c₀‖) ^ N := by rw [mul_pow]; ring
        _ ≤ D := mul_le_mul_of_nonneg_right ((h b y).trans h3) (by positivity)
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have := norm_add_le (c - c₀) c₀
      rw [sub_add_cancel] at this
      linarith
  · have : Tendsto (fun c => D * ‖c - c₀‖) (𝓝 c₀) (𝓝 (D * ‖c₀ - c₀‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto c₀
    simpa using this

/-- The extension of a functional to the Banach space. -/
lemma exists_extension {S : 𝓢(V, ℂ) →L[ℂ] ℂ} {N : ℕ} {C : ℝ} (hS : ∀ g, ‖S g‖ ≤ C * ‖emb N g‖) :
    ∃ ℓ : BB V N →L[ℂ] ℂ, ∀ g, ℓ (emb N g) = S g := by
  let e := LinearEquiv.ofInjective (emb (V := V) N) (emb_injective N)
  let ℓ₀ : LinearMap.range (emb (V := V) N) →L[ℂ] ℂ := (S.toLinearMap ∘ₗ e.symm.toLinearMap).mkContinuous C fun y => by
    have h := hS (e.symm y)
    have h2 : emb N (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [h2] at h
    exact h
  obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq _ ℓ₀
  refine ⟨ℓ, fun g => ?_⟩
  have h := hℓ (e g)
  have h2 : ℓ₀ (e g) = S g := by
    change S (e.symm (e g)) = S g
    rw [e.symm_apply_apply]
  rw [h2] at h
  exact h

/-- Evaluation of a multilinear map. -/
noncomputable def evm {b : ℕ} (m : Fin b → V) : (V [×b]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ i, ‖m i‖) fun f => by rw [mul_comm]; exact f.le_opNorm m

lemma continuous_iter (g : 𝓢(V, ℂ)) (b : ℕ) (m : Fin b → V) : Continuous fun y => iteratedFDeriv ℝ b g y m :=
  (evm m).continuous.comp (differentiable_iter g b).continuous

/-- The derivative of an iterated derivative along a line. -/
lemma hasDerivAt_iter (g : 𝓢(V, ℂ)) (b : ℕ) (m : Fin (b + 1) → V) (y : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ b g (y + t • m 0) (Fin.tail m)) (iteratedFDeriv ℝ (b + 1) g (y + t • m 0) m) t := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • m 0) (m 0) t := by
    simpa using ((hasDerivAt_id t).smul_const (m 0)).const_add y
  have h2 := (differentiable_iter g b (y + t • m 0)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (evm (Fin.tail m)).hasFDerivAt.comp_hasDerivAt t h2
  rw [iteratedFDeriv_succ_apply_left]
  exact h3

section average
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] {ν : Measure P}

/-- Derivatives of an average of translates. -/
lemma iteratedFDeriv_average (g G : 𝓢(V, ℂ)) (L : P →L[ℝ] V) {h : P → ℂ} (hc : Continuous h) (hi : Integrable h ν)
    (hG : ∀ x, G x = ∫ u, h u * g (x - L u) ∂ν) (b : ℕ) (m : Fin b → V) (x : V) :
    iteratedFDeriv ℝ b G x m = ∫ u, h u * iteratedFDeriv ℝ b g (x - L u) m ∂ν := by
  induction b generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact hG x
  | succ b ih =>
    have hbd : ∀ (b : ℕ) (m : Fin b → V), ∃ K : ℝ, ∀ y, ‖iteratedFDeriv ℝ b g y m‖ ≤ K := by
      intro b m
      obtain ⟨K, -, hK⟩ := exists_weight_bound g 0 b
      refine ⟨K * ∏ i, ‖m i‖, fun y => ((iteratedFDeriv ℝ b g y).le_opNorm m).trans ?_⟩
      have := hK y
      rw [pow_zero, one_mul] at this
      exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun i _ => norm_nonneg _)
    obtain ⟨K₀, hK₀⟩ := hbd b (Fin.tail m)
    obtain ⟨K, hK⟩ := hbd (b + 1) m
    have hsub : ∀ x : V, Continuous fun u : P => x - L u := fun x => continuous_const.sub L.continuous
    have hF : ∀ x : V, Continuous fun u => h u * iteratedFDeriv ℝ b g (x - L u) (Fin.tail m) := fun x =>
      hc.mul ((continuous_iter g b _).comp (hsub x))
    have hF' : ∀ x : V, Continuous fun u => h u * iteratedFDeriv ℝ (b + 1) g (x - L u) m := fun x =>
      hc.mul ((continuous_iter g (b + 1) _).comp (hsub x))
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Set.univ) (x₀ := (0 : ℝ))
      (F := fun t u => h u * iteratedFDeriv ℝ b g (x + t • m 0 - L u) (Fin.tail m))
      (F' := fun t u => h u * iteratedFDeriv ℝ (b + 1) g (x + t • m 0 - L u) m) (bound := fun u => ‖h u‖ * K) univ_mem
      (Eventually.of_forall fun t => (hF _).aestronglyMeasurable)
      ((hi.norm.mul_const K₀).mono' (hF _).aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK₀ _) (norm_nonneg _)))
      (hF' _).aestronglyMeasurable
      (Eventually.of_forall fun u t _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _))
      (hi.norm.mul_const K)
      (Eventually.of_forall fun u t _ => by
        have h1 := hasDerivAt_iter g b m (x - L u) t
        have e : ∀ t : ℝ, x - L u + t • m 0 = x + t • m 0 - L u := fun t => by abel
        simp only [e] at h1
        exact h1.const_mul (h u))
    have h2 := hasDerivAt_iter G b m x 0
    simp only [ih] at h2
    have h3 := h2.unique key.2
    simpa using h3

/-- **Averages of translates.** The number `N` depends on the functional only. -/
theorem average (S : 𝓢(V, ℂ) →L[ℂ] ℂ) : ∃ N : ℕ,
    (∀ g, Continuous fun c => S (tr c g)) ∧ (∀ g, ∃ K : ℝ, 0 ≤ K ∧ ∀ c, ‖S (tr c g)‖ ≤ K * (1 + ‖c‖) ^ N) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
      (ν : Measure P) (L : P →L[ℝ] V) (h : P → ℂ) (g G : 𝓢(V, ℂ)), Continuous h →
      Integrable (fun u => ‖h u‖ * (1 + ‖L u‖) ^ N) ν → (∀ x, G x = ∫ u, h u * g (x - L u) ∂ν) →
      S G = ∫ u, h u * S (tr (L u) g) ∂ν := by
  obtain ⟨N, C, hC, hS⟩ := exists_emb_bound S
  obtain ⟨ℓ, hℓ⟩ := exists_extension hS
  refine ⟨N, fun g => ?_, fun g => ?_, ?_⟩
  · have := ℓ.continuous.comp (continuous_emb_tr N g)
    simpa only [Function.comp_def, hℓ] using this
  · obtain ⟨K, hK, h⟩ := emb_tr_bound N g
    refine ⟨C * K, mul_nonneg hC hK, fun c => (hS _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h c) hC
  · intro P _ _ _ _ _ ν L h g G hc hi hG
    obtain ⟨K, hK, hb⟩ := emb_tr_bound N g
    have hi0 : Integrable h ν := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun u =>
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (L u)])))
    have hcont : Continuous fun u => h u • emb N (tr (L u) g) := hc.smul ((continuous_emb_tr N g).comp L.continuous)
    have hint : Integrable (fun u => h u • emb N (tr (L u) g)) ν := by
      refine (hi.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [norm_smul]
      calc ‖h u‖ * ‖emb N (tr (L u) g)‖ ≤ ‖h u‖ * (K * (1 + ‖L u‖) ^ N) := mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
        _ = _ := by ring
    have key : ∫ u, h u • emb N (tr (L u) g) ∂ν = emb N G := by
      refine BB.ext fun b x m => ?_
      rw [← (BB.ev N b x m).integral_comp_comm hint, BB.ev_apply, emb_apply]
      change _ = ((1 + ‖x‖) ^ N : ℝ) • iteratedFDeriv ℝ b.1 G x m
      rw [iteratedFDeriv_average g G L hc hi0 hG, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      change h u • ((1 + ‖x‖) ^ N : ℝ) • iteratedFDeriv ℝ b.1 (tr (L u) g) x m = _
      rw [iteratedFDeriv_tr, smul_comm, smul_eq_mul]
    rw [← hℓ, ← key, ← ℓ.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [map_smul, hℓ, smul_eq_mul]

end average

end IsingCompleteness.Span
