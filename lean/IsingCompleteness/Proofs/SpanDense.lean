-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Reconstruct
public import IsingCompleteness.Proofs.SpanTail

/-!
# The ordered products of an odd number of fields are total in the odd states
-/

@[expose] public section

namespace IsingCompleteness.Span
open scoped BigOperators InnerProductSpace Topology SchwartzMap
open MeasureTheory Filter

/-! ### Tests whose transforms do not vanish at given momenta -/

lemma Lf_ne_zero {f : Vec3 → ℝ} (hf : IsTest f) (h0 : ∀ x, 0 ≤ f x) {x₀ : Vec3} (hx₀ : f x₀ ≠ 0) {k : Vec3}
    (hk : ∀ x ∈ tsupport f, |k.1 * x.1 + k.2.1 * x.2.1| ≤ 1) : Lf f k ≠ 0 := by
  let F : Vec3 → ℝ := fun x => f x * (Real.exp (-(x.2.2 * k.2.2)) * Real.cos (k.1 * x.1 + k.2.1 * x.2.1))
  have hre : (Lf f k).re = ∫ x, F x := by
    have h1 := Complex.reCLM.integral_comp_comm (integrable_test_Lk hf k)
    rw [Lf]
    refine Eq.trans h1.symm (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change ((f x : ℂ) * Lk k x).re = F x
    rw [Lk, show -(Complex.I * ((k.1 * x.1 + k.2.1 * x.2.1 : ℝ) : ℂ)) = ((-(k.1 * x.1 + k.2.1 * x.2.1) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hcos : ∀ x ∈ tsupport f, 0 < Real.cos (k.1 * x.1 + k.2.1 * x.2.1) := by
    intro x hx
    have h1 := abs_le.mp (hk x hx)
    have h2 := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hFc : Continuous F := by
    refine hf.1.continuous.mul ?_
    fun_prop
  have hpos : 0 < ∫ x, F x := by
    refine hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero hf.2.mul_right (fun x => ?_) (x := x₀) ?_
    · change 0 ≤ f x * _
      by_cases hx : x ∈ tsupport f
      · exact mul_nonneg (h0 x) (mul_nonneg (Real.exp_pos _).le (hcos x hx).le)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · exact mul_ne_zero hx₀ (mul_ne_zero (Real.exp_pos _).ne' (hcos x₀ (subset_tsupport _ hx₀)).ne')
  intro h
  rw [h, Complex.zero_re] at hre
  exact hpos.ne hre

lemma exists_ord {n : ℕ} (k₀ : EE n) : ∃ f : Fin n → Vec3 → ℝ, Ord f ∧ ∀ l, Lf (f l) (k₀ l) ≠ 0 := by
  let r : ℝ := 1 / (4 * (‖k₀‖ + 1))
  have hk : 0 ≤ ‖k₀‖ := norm_nonneg _
  have hr : 0 < r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith
  have hrk : 2 * (‖k₀‖ * r) ≤ 1 := by
    have : (‖k₀‖ + 1) * r = 1 / 4 := by simp only [r]; field_simp
    nlinarith
  let β : ∀ l : Fin n, ContDiffBump ((0, 0, 2 * (l.1 : ℝ) + 2) : Vec3) := fun l => ⟨r / 2, r, by linarith, by linarith⟩
  have hsupp : ∀ l, ∀ x ∈ tsupport (β l), |x.1| ≤ r ∧ |x.2.1| ≤ r ∧ |x.2.2 - (2 * (l.1 : ℝ) + 2)| ≤ r := by
    intro l x hx
    rw [(β l).tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
    change ‖_‖ ≤ r at hx
    simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff, Prod.fst_sub, Prod.snd_sub, sub_zero] at hx
    exact hx
  have hT : ∀ l, IsTest (β l) := fun l => ⟨(β l).contDiff, (β l).hasCompactSupport⟩
  refine ⟨fun l => β l, ⟨fun l => ⟨hT l, fun x hx => ?_⟩, fun i j hij x hx y hy => ?_⟩, fun l => ?_⟩
  · have h1 := (abs_le.mp (hsupp l x hx).2.2).1
    have h2 : (0 : ℝ) ≤ l.1 := Nat.cast_nonneg _
    change 0 < x.2.2
    linarith
  · have h1 := (abs_le.mp (hsupp i x hx).2.2).2
    have h2 := (abs_le.mp (hsupp j y hy).2.2).1
    have h3 : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith
  · refine Lf_ne_zero (hT l) (fun x => (β l).nonneg) (x₀ := (0, 0, 2 * (l.1 : ℝ) + 2)) ?_ fun x hx => ?_
    · have : β l (0, 0, 2 * (l.1 : ℝ) + 2) = 1 := (β l).one_of_mem_closedBall (Metric.mem_closedBall_self (β l).rIn_pos.le)
      rw [this]
      exact one_ne_zero
    · obtain ⟨h1, h2, -⟩ := hsupp l x hx
      have h3 : ‖k₀ l‖ ≤ ‖k₀‖ := norm_le_pi_norm k₀ l
      simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff] at h3
      calc |(k₀ l).1 * x.1 + (k₀ l).2.1 * x.2.1| ≤ |(k₀ l).1| * |x.1| + |(k₀ l).2.1| * |x.2.1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖k₀‖ * r + ‖k₀‖ * r :=
            add_le_add (mul_le_mul h3.1 h1 (abs_nonneg _) hk) (mul_le_mul h3.2.1 h2 (abs_nonneg _) hk)
        _ ≤ 1 := by linarith

section density
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma tail_good' {n : ℕ} {k₀ : EE n} {l : Fin n} (hl : sm l k₀ < 0) :
    ∃ (g : 𝓢(EE n, ℂ)) (M : EE n → ℂ), Integrable M ∧ Continuous M ∧ M k₀ ≠ 0 ∧ (∀ x, g x = ∫ k, M k * ch k x) ∧
      ∀ c, T.field n (tr c g) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = l.1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  subst hb
  refine tail_good T ?_
  have h1 : pr (fun i => k₀ (Fin.natAdd a i)) (eall b) = sm l k₀ := by
    have h2 : sm l k₀ = ∑ i, if l ≤ i then (k₀ i).2.2 else 0 := by
      rw [sm, ← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [h2, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add]
    · unfold pr
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (by rw [Fin.le_def]; simp; omega)]
      simp [mink, eall]
    · intro i _
      rw [ite_eq_right]
      rw [Fin.le_def]
      simp
      omega
  rw [h1]
  exact hl

/-- **The ordered products of all orders are total.** -/
theorem dense_all {χ : T.H} (h : ∀ (n : ℕ) (f : Fin n → Vec3 → ℝ), Ord f → ⟪χ, vec T n f⟫_ℂ = 0) : χ = 0 := by
  have hfield : ∀ (n : ℕ) (g : 𝓢(EE n, ℂ)), ⟪χ, T.field n g⟫_ℂ = 0 := by
    intro n
    let S' : 𝓢(EE n, ℂ) →L[ℂ] ℂ := (innerSL ℂ χ).comp (T.field n)
    obtain ⟨N, hN⟩ := exists_avN S'
    have h0 : ∀ f : Fin n → Vec3 → ℝ, Ord f → ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, Mf f k * ch k x) ∧ S' g = 0 := by
      intro f hf
      obtain ⟨g, hg, hv⟩ := T.field_euclidean n f thc hf.pos hf.ord thc_smooth thc_one thc_zero
      refine ⟨g, hg, ?_⟩
      change ⟪χ, T.field n g⟫_ℂ = 0
      rw [← hv]
      exact h n f hf
    refine tauber_mink S' fun k₀ => ?_
    by_cases hk : ∀ l, 0 ≤ sm l k₀
    · obtain ⟨f, hf, hfk⟩ := exists_ord k₀
      exact euclid_good hN h0 hk hf hfk
    · push Not at hk
      obtain ⟨l, hl⟩ := hk
      obtain ⟨g, M, h1, h2, h3, h4, h5⟩ := tail_good' T hl
      refine ⟨g, M, h1, h2, h3, h4, fun c => ?_⟩
      change ⟪χ, T.field n (tr c g)⟫_ℂ = 0
      rw [h5, inner_zero_right]
  have h1 : (⨆ n, LinearMap.range (T.field n).toLinearMap).topologicalClosure ≤ (ℂ ∙ χ)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_) (Submodule.isClosed_orthogonal _)
    rintro _ ⟨g, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hfield n g)
  rw [T.field_dense] at h1
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (Submodule.mem_top (x := χ))))

end density

end IsingCompleteness.Span
