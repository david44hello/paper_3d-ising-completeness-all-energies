-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import IsingCompleteness.Defs.Theory

/-!
# Schwartz functions: translates and tensor products

1. A continuous linear map on Schwartz space, applied to the translates `F(· - a)` of one function, is
 continuous in `a` and grows at most polynomially.
2. The tensor product `(f ⊗ g)(x, y) = f(x) g(y)` of two Schwartz functions of finitely many points.
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators SchwartzMap
open Filter Topology

section Translation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted derivative constant: controls `(1 + ‖x‖)^i ‖D^j f x‖`. -/
noncomputable def weightConst (i j : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  2 ^ i * ((Finset.Iic (i, j)).sup
    (fun m : ℕ × ℕ => (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ (SchwartzMap E ℂ)))) f

lemma weightConst_nonneg (i j : ℕ) (f : SchwartzMap E ℂ) : 0 ≤ weightConst i j f :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

lemma weighted_deriv_le (i j : ℕ) (f : SchwartzMap E ℂ) (x : E) :
    (1 + ‖x‖) ^ i * ‖iteratedFDeriv ℝ j f x‖ ≤ weightConst i j f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (i, j)) le_rfl le_rfl f x

/-- A point of the segment between two translates of `x` has comparable weight. -/
lemma weight_on_segment (x a b z : E) (hz : z ∈ segment ℝ (x - a) (x - b)) :
    1 + ‖x‖ ≤ (1 + ‖z‖) * (1 + ‖a‖ + ‖b‖) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hx : x = (s • (x - a) + t • (x - b)) + (s • a + t • b) := by
    have h1 : (s + t) • x = x := by rw [hst, one_smul]
    calc x = (s + t) • x := h1.symm
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  have hc : ‖s • a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : ‖x‖ ≤ ‖s • (x - a) + t • (x - b)‖ + ‖s • a + t • b‖ := by
    conv_lhs => rw [hx]
    exact norm_add_le _ _
  nlinarith [norm_nonneg (s • (x - a) + t • (x - b)), norm_nonneg a, norm_nonneg b]

/-- Mean-value (Lipschitz) bound for one seminorm of a difference of translates. -/
lemma seminorm_translate_sub_le (i j : ℕ) (f ga gb : SchwartzMap E ℂ) (a b : E)
    (hga : ∀ x, ga x = f (x - a)) (hgb : ∀ x, gb x = f (x - b)) :
    SchwartzMap.seminorm ℂ i j (gb - ga) ≤
      weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i * ‖b - a‖ := by
  have hfa : (ga : E → ℂ) = fun x => f (x - a) := funext hga
  have hfb : (gb : E → ℂ) = fun x => f (x - b) := funext hgb
  have hK := weightConst_nonneg i (j + 1) f
  refine SchwartzMap.seminorm_le_bound ℂ i j (gb - ga) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ j (gb - ga : SchwartzMap E ℂ) x =
      iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a) := by
    have h0 : ((gb - ga : SchwartzMap E ℂ) : E → ℂ) = (gb : E → ℂ) - (ga : E → ℂ) := rfl
    rw [h0, iteratedFDeriv_sub_apply (gb.smooth j).contDiffAt (ga.smooth j).contDiffAt,
      hfa, hfb, iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  have hw : 0 < (1 + ‖x‖) ^ i := by positivity
  have hmv : ‖iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a)‖ ≤
      weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i / (1 + ‖x‖) ^ i * ‖(x - b) - (x - a)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := segment ℝ (x - a) (x - b)) (fun z _ => ?_) (fun z hz => ?_)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    · exact ((f.smooth (j + 1)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)).differentiableAt
    · rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hw]
      calc ‖iteratedFDeriv ℝ (j + 1) f z‖ * (1 + ‖x‖) ^ i
          ≤ ‖iteratedFDeriv ℝ (j + 1) f z‖ * ((1 + ‖z‖) * (1 + ‖a‖ + ‖b‖)) ^ i := by
            gcongr; exact weight_on_segment x a b z hz
        _ = ((1 + ‖z‖) ^ i * ‖iteratedFDeriv ℝ (j + 1) f z‖) * (1 + ‖a‖ + ‖b‖) ^ i := by
            rw [mul_pow]; ring
        _ ≤ weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i := by
            gcongr; exact weighted_deriv_le i (j + 1) f z
  have hab : ‖(x - b) - (x - a)‖ = ‖b - a‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  rw [hsub]
  rw [hab] at hmv
  calc ‖x‖ ^ i * ‖iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a)‖
      ≤ (1 + ‖x‖) ^ i * (weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i / (1 + ‖x‖) ^ i *
          ‖b - a‖) := by
        gcongr
        linarith
    _ = weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i * ‖b - a‖ := by
        field_simp

end Translation

section Tensor

variable {n k : ℕ}

/-- The first group of points. -/
noncomputable def prL (n k : ℕ) : (Fin (n + k) → Vec3) →L[ℝ] (Fin n → Vec3) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)

/-- The second group of points. -/
noncomputable def prR (n k : ℕ) : (Fin (n + k) → Vec3) →L[ℝ] (Fin k → Vec3) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)

lemma prL_apply (x : Fin (n + k) → Vec3) : prL n k x = fun i => x (Fin.castAdd k i) := rfl

lemma prR_apply (x : Fin (n + k) → Vec3) : prR n k x = fun i => x (Fin.natAdd n i) := rfl

lemma norm_prL_le : ‖prL n k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, prL_apply]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x _

lemma norm_prR_le : ‖prR n k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, prR_apply]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x _

lemma norm_le_prL_prR (x : Fin (n + k) → Vec3) :
    ‖x‖ ≤ (1 + ‖prL n k x‖) * (1 + ‖prR n k x‖) := by
  have h1 : ‖x‖ ≤ ‖prL n k x‖ + ‖prR n k x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (norm_le_pi_norm (prL n k x) i).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact (norm_le_pi_norm (prR n k x) i).trans (le_add_of_nonneg_left (norm_nonneg _))
  nlinarith [norm_nonneg (prL n k x), norm_nonneg (prR n k x)]

/-- Derivatives after composition with a contraction. -/
lemma norm_iteratedFDeriv_comp_le {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : V →L[ℝ] W) (hp : ‖p‖ ≤ 1) (f : 𝓢(W, ℂ)) (i : ℕ)
    (x : V) : ‖iteratedFDeriv ℝ i (f ∘ p) x‖ ≤ ‖iteratedFDeriv ℝ i f (p x)‖ := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right p (f.smooth i) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _j : Fin i, ‖p‖ ≤ 1 := by
    simpa using pow_le_one₀ (n := i) (norm_nonneg p) hp
  exact mul_le_of_le_one_right (norm_nonneg _) this

/-- The tensor product of two Schwartz functions. -/
noncomputable def tensorS (f : 𝓢(Fin n → Vec3, ℂ)) (g : 𝓢(Fin k → Vec3, ℂ)) :
    𝓢(Fin (n + k) → Vec3, ℂ) where
  toFun x := (f ∘ prL n k) x * (g ∘ prR n k) x
  smooth' := ((f.smooth ⊤).comp (prL n k).contDiff).mul ((g.smooth ⊤).comp (prR n k).contDiff)
  decay' K N := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * weightConst K i f *
      weightConst K (N - i) g, fun x => ?_⟩
    have hf : ContDiff ℝ N (f ∘ prL n k) := (f.smooth N).comp (prL n k).contDiff
    have hg : ContDiff ℝ N (g ∘ prR n k) := (g.smooth N).comp (prR n k).contDiff
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg x le_rfl)
      (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_iteratedFDeriv_comp_le (prL n k) norm_prL_le f i x
    have h2 := norm_iteratedFDeriv_comp_le (prR n k) norm_prR_le g (N - i) x
    have h3 := weighted_deriv_le K i f (prL n k x)
    have h4 := weighted_deriv_le K (N - i) g (prR n k x)
    have h5 : ‖x‖ ^ K ≤ (1 + ‖prL n k x‖) ^ K * (1 + ‖prR n k x‖) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg x) (norm_le_prL_prR x) K
    calc ‖x‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ prL n k) x‖ *
          ‖iteratedFDeriv ℝ (N - i) (g ∘ prR n k) x‖)
        ≤ ((1 + ‖prL n k x‖) ^ K * (1 + ‖prR n k x‖) ^ K) * ((N.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f (prL n k x)‖ * ‖iteratedFDeriv ℝ (N - i) g (prR n k x)‖) := by
          gcongr
      _ = (N.choose i : ℝ) * ((1 + ‖prL n k x‖) ^ K * ‖iteratedFDeriv ℝ i f (prL n k x)‖) *
          ((1 + ‖prR n k x‖) ^ K * ‖iteratedFDeriv ℝ (N - i) g (prR n k x)‖) := by ring
      _ ≤ (N.choose i : ℝ) * weightConst K i f * weightConst K (N - i) g := by
          have := weightConst_nonneg K i f
          gcongr

end Tensor

end IsingCompleteness.HR
