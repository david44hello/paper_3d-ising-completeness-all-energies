-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Decay of wave packets away from their velocities

1. Integration by parts of any order in an oscillatory integral over an interval, with constants that depend only on the bounds of the
 phase and of the amplitude.
2. A packet `∫ f(k) exp (i (t h(k) - k · x)) dk` with `f` supported in a box is `O((1 + |t| + |x|)^{-N})` for every `N`, unless `x / t`
 is close to a velocity of `h` in the box. The integral is sliced along one coordinate direction.
-/

@[expose] public section

namespace IsingCompleteness.HR
open MeasureTheory
open scoped BigOperators

private lemma nonstationary_ibp_step (a b t : ℝ) (ht : t ≠ 0)
    (φ φ' : ℝ → ℝ) (g g1 : ℝ → ℂ)
    (hφ : ∀ k ∈ Set.uIcc a b, HasDerivAt φ (φ' k) k)
    (hφ'_ne : ∀ k ∈ Set.uIcc a b, φ' k ≠ 0)
    (hg : ∀ k ∈ Set.uIcc a b, HasDerivAt (fun x => g x / (Complex.I * (φ' x : ℂ))) (g1 k) k)
    (hg_cont : ContinuousOn g (Set.uIcc a b))
    (hg1_cont : ContinuousOn g1 (Set.uIcc a b))
    (hφ_cont : ContinuousOn φ (Set.uIcc a b))
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      -((1 : ℂ) / (t : ℂ)) *
        (∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) := by
  let F : ℝ → ℂ := fun k =>
    ((1 : ℂ) / (t : ℂ)) * (g k / (Complex.I * (φ' k : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdF : ∀ k ∈ Set.uIcc a b,
      HasDerivAt F
        (((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) +
          g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) k := by
    intro k hk
    have hd1 : HasDerivAt (fun x => ((1 : ℂ) / (t : ℂ)) * (g x / (Complex.I * (φ' x : ℂ))))
        (((1 : ℂ) / (t : ℂ)) * g1 k) k := (hg k hk).const_mul ((1 : ℂ) / (t : ℂ))
    have hdφ : HasDerivAt (fun x : ℝ => Complex.I * (t : ℂ) * (φ x : ℂ))
        (Complex.I * (t : ℂ) * (φ' k : ℂ)) k := by
      have h1 : HasDerivAt (fun x : ℝ => (φ x : ℂ)) (φ' k : ℂ) k := (hφ k hk).ofReal_comp
      exact h1.const_mul (Complex.I * (t : ℂ))
    have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) * (Complex.I * (t : ℂ) * (φ' k : ℂ))) k :=
      hdφ.cexp
    have hprod := hd1.mul hd2
    convert hprod using 1
    have hφ'_c : (φ' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne k hk)
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [ht_ne, hφ'_c, hI_ne]
  have hexp_cont : ContinuousOn (fun k : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      (Set.uIcc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
  have hint1 : IntervalIntegrable
      (fun k => ((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      MeasureTheory.volume a b :=
    ((continuousOn_const.mul hg1_cont).mul hexp_cont).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun k => g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      MeasureTheory.volume a b :=
    (hg_cont.mul hexp_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hint1.add hint2)
  have hFa : F a = 0 := by simp [F, hga]
  have hFb : F b = 0 := by simp [F, hgb]
  rw [hFa, hFb, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : (∫ k in a..b, ((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      ((1 : ℂ) / (t : ℂ)) * ∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ => by ring
  rw [hpull] at hftc
  have hsolve : (∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      -(((1 : ℂ) / (t : ℂ)) * ∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) :=
    eq_neg_of_add_eq_zero_right hftc
  simpa [neg_mul] using hsolve

/-- `N`-fold integration by parts in an oscillatory integral. -/
private lemma nonstationary_ibp_iter :
    ∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ φ' : ℝ → ℝ) (h : Fin (N + 1) → ℝ → ℂ),
       (∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k) →
       (∀ k ∈ Set.Icc a b, φ' k ≠ 0) →
       ContinuousOn φ (Set.Icc a b) →
       (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) →
       (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
         HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) →
       (∀ m : Fin N, h m.castSucc a = 0 ∧ h m.castSucc b = 0) →
       ∀ t : ℝ, t ≠ 0 →
         ‖∫ k in a..b, h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
           (∫ k in a..b, ‖h ⟨N, Nat.lt_succ_self N⟩ k‖) / |t| ^ N := by
  intro a b hab N φ φ'
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  induction N with
  | zero =>
    intro h _ _ _ hh_cont _ _ t _
    simp only [pow_zero, div_one]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hab
      (f := fun k => h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
    have hnorm_eq : ∀ k : ℝ,
        ‖h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ = ‖h 0 k‖ := by
      intro k
      rw [norm_mul]
      have he : ‖Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ = 1 := by
        have hrew : Complex.I * (t : ℂ) * (φ k : ℂ) = (((t * φ k : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [he, mul_one]
    have h0eq : (⟨0, Nat.lt_succ_self 0⟩ : Fin (0 + 1)) = 0 := rfl
    rw [h0eq]
    simpa only [hnorm_eq] using h1
  | succ n ih =>
    intro h hφ hφ'_ne hφ_cont hh_cont hh_step hh_bd t ht
    have hstep0 := nonstationary_ibp_step a b t ht φ φ' (h 0) (h ⟨1, by omega⟩)
      (by rw [huIcc]; exact hφ) (by rw [huIcc]; exact hφ'_ne)
      (by rw [huIcc]; exact hh_step ⟨0, by omega⟩)
      (by rw [huIcc]; exact hh_cont 0) (by rw [huIcc]; exact hh_cont ⟨1, by omega⟩)
      (by rw [huIcc]; exact hφ_cont)
      (hh_bd ⟨0, by omega⟩).1 (hh_bd ⟨0, by omega⟩).2
    have htail := ih (fun m => h m.succ) hφ hφ'_ne hφ_cont
      (fun m => hh_cont m.succ)
      (fun m k hk => hh_step m.succ k hk)
      (fun m => hh_bd m.succ) t ht
    rw [hstep0, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 / |t| * ‖∫ k in a..b, h ⟨1, by omega⟩ k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
        1 / |t| * ((∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ n) :=
      mul_le_mul_of_nonneg_left (by simpa using htail) (div_nonneg zero_le_one (abs_nonneg t))
    calc 1 / |t| * ‖∫ k in a..b, h ⟨1, by omega⟩ k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
        ≤ 1 / |t| * ((∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ n) := h1
      _ = (∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ (n + 1) := by
          rw [pow_succ']; ring

/-- One integration by parts sends the amplitude `h` to `(h / (i φ'))'`. -/
private noncomputable def ibpStep (φ : ℝ → ℝ) (h : ℝ → ℂ) : ℝ → ℂ :=
  deriv (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))

private lemma natCast_le_smoothness {m n : ℕ} (hmn : m ≤ n) :
    ((m : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast hmn

/-- Leibniz bound at a point for the first `n` derivatives of a product. -/
private lemma iteratedDeriv_mul_bound (n : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) f x)
    (hg : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) g x)
    (hfA : ∀ r ≤ n, ‖iteratedDeriv r f x‖ ≤ A)
    (hgB : ∀ r ≤ n, ‖iteratedDeriv r g x‖ ≤ B) :
    ∀ r ≤ n, ‖iteratedDeriv r (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B := by
  intro r hr
  have hrn := natCast_le_smoothness hr
  rw [iteratedDeriv_fun_mul (hf.of_le hrn) (hg.of_le hrn)]
  calc ‖∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (r - i) g x‖
      ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A * B) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hfA i (hir.trans hr)) (hgB (r - i) ((Nat.sub_le r i).trans hr))
            (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ r * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
    _ ≤ 2 ^ n * A * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr) (mul_nonneg hA hB)

/-- Bound at a point for the first `n` derivatives of a reciprocal, with a constant that
depends only on `n`, the lower bound `c` and the derivative bound `P`. -/
private lemma iteratedDeriv_inv_bound (c P : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (n : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (ψ : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ψ x → c ≤ ‖ψ x‖ →
      (∀ r ≤ n, ‖iteratedDeriv r ψ x‖ ≤ P) →
      ∀ r ≤ n, ‖iteratedDeriv r (fun y => (ψ y)⁻¹) x‖ ≤ R := by
  induction n with
  | zero =>
    refine ⟨1 / c, by positivity, fun ψ x _ hcx _ r hr => ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    rw [iteratedDeriv_zero, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hc hcx
  | succ n ih =>
    obtain ⟨R, hR, hRb⟩ := ih
    refine ⟨1 / c + 2 ^ n * P * (2 ^ n * R * R), by positivity, fun ψ x hψ hcx hPx r hr => ?_⟩
    have hne : ψ x ≠ 0 := norm_pos_iff.mp (hc.trans_le hcx)
    have hψn : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ψ x :=
      hψ.of_le (natCast_le_smoothness n.le_succ)
    have hψd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv ψ) x :=
      hψ.derivWithin (by exact_mod_cast le_rfl)
    rcases r with _ | s
    · rw [iteratedDeriv_zero, norm_inv, ← one_div]
      exact (one_div_le_one_div_of_le hc hcx).trans (le_add_of_nonneg_right (by positivity))
    · have hs : s ≤ n := Nat.succ_le_succ_iff.mp hr
      have hev : deriv (fun y => (ψ y)⁻¹) =ᶠ[nhds x]
          fun y => -(deriv ψ y * ((ψ y)⁻¹ * (ψ y)⁻¹)) := by
        filter_upwards [hψ.eventually (by exact_mod_cast ENat.natCast_ne_top (n + 1)),
          hψ.continuousAt.eventually_ne hne] with y hy hyne
        have hdiff : DifferentiableAt ℝ ψ y :=
          hy.differentiableAt (by exact_mod_cast n.succ_ne_zero)
        rw [(hdiff.hasDerivAt.fun_inv hyne).deriv]
        field_simp
      have hinv := hψn.fun_inv hne
      have hRx := hRb ψ x hψn hcx fun i hi => hPx i (hi.trans n.le_succ)
      have hsq := iteratedDeriv_mul_bound n R R hR hR _ _ x hinv hinv hRx hRx
      have hdψ : ∀ i ≤ n, ‖iteratedDeriv i (deriv ψ) x‖ ≤ P := fun i hi => by
        rw [← iteratedDeriv_succ']
        exact hPx (i + 1) (Nat.succ_le_succ hi)
      have hmain := iteratedDeriv_mul_bound n P (2 ^ n * R * R) hP (by positivity) _ _ x
        hψd (hinv.mul hinv) hdψ hsq s hs
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq s, iteratedDeriv_fun_neg, norm_neg]
      exact hmain.trans (le_add_of_nonneg_left (by positivity))

private lemma ofReal_deriv_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x := by
  have hd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv φ) x :=
    hφ.derivWithin (by exact_mod_cast le_rfl)
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hd)

private lemma norm_iteratedDeriv_I_mul_deriv (n : ℕ) (φ : ℝ → ℝ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) (r : ℕ) (hr : r ≤ n) :
    ‖iteratedDeriv r (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x‖ =
      |iteratedDeriv (r + 1) φ x| := by
  have hrn := natCast_le_smoothness hr
  have hd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv φ) x :=
    hφ.derivWithin (by exact_mod_cast le_rfl)
  have hdC : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (fun y : ℝ => ((deriv φ y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hd
  have hiso : ‖iteratedFDeriv ℝ r (fun y : ℝ => ((deriv φ y : ℝ) : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ r (deriv φ) x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hd hrn
  rw [iteratedDeriv_const_mul _ (hdC.of_le hrn), norm_mul, Complex.norm_I, one_mul,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiso,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ', Real.norm_eq_abs]

private lemma I_mul_deriv_ne_zero {φ : ℝ → ℝ} {x : ℝ} (hne : deriv φ x ≠ 0) :
    Complex.I * ((deriv φ x : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)

private lemma ibpQuotient_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) (hne : deriv φ x ≠ 0)
    (hh : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) h x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ))) x := by
  simp only [div_eq_mul_inv]
  exact hh.mul ((ofReal_deriv_contDiffAt n φ x hφ).fun_inv (I_mul_deriv_ne_zero hne))

private lemma ibpStep_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ x) (hne : deriv φ x ≠ 0)
    (hh : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (ibpStep φ h) x :=
  (ibpQuotient_contDiffAt (n + 1) φ h x hφ hne hh).derivWithin (by exact_mod_cast le_rfl)

private lemma ibpIter_contDiffAt (φ : ℝ → ℝ) (x : ℝ) (hne : deriv φ x ≠ 0) (m : ℕ) :
    ∀ (n : ℕ) (h : ℝ → ℂ), ContDiffAt ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((m + n : ℕ) : WithTop ℕ∞) h x →
      ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ((ibpStep φ)^[m] h) x := by
  induction m with
  | zero => intro n h _ hh; exact hh.of_le (natCast_le_smoothness (by omega))
  | succ m ih =>
    intro n h hφ hh
    rw [Function.iterate_succ_apply]
    exact ih n (ibpStep φ h) (hφ.of_le (natCast_le_smoothness (by omega)))
      (ibpStep_contDiffAt (m + n) φ h x (hφ.of_le (natCast_le_smoothness (by omega))) hne
        (hh.of_le (natCast_le_smoothness (by omega))))

private lemma ibpStep_support (φ : ℝ → ℝ) (a b δ : ℝ) (h : ℝ → ℂ)
    (hh : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h k = 0) :
    ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → ibpStep φ h k = 0 := by
  intro k hk
  have hopen : IsOpen {y : ℝ | y < a + δ ∨ b - δ < y} := isOpen_Iio.union isOpen_Ioi
  have hev : (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ))) =ᶠ[nhds k]
      fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hk] with y hy
    rw [hh y hy, zero_div]
  rw [ibpStep, hev.deriv_eq, deriv_const]

private lemma ibpIter_support (φ : ℝ → ℝ) (a b δ : ℝ) (h : ℝ → ℂ)
    (hh : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h k = 0) (m : ℕ) :
    ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → (ibpStep φ)^[m] h k = 0 := by
  induction m with
  | zero => exact hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ibpStep_support φ a b δ _ ih

/-- Bound at a point for the first `n` derivatives of one integration-by-parts step. -/
private lemma ibpStep_bound (c P A : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h x →
      c ≤ |deriv φ x| →
      (∀ r : ℕ, 1 ≤ r → r ≤ n + 2 → |iteratedDeriv r φ x| ≤ P) →
      (∀ r ≤ n + 1, ‖iteratedDeriv r h x‖ ≤ A) →
      ∀ r ≤ n, ‖iteratedDeriv r (ibpStep φ h) x‖ ≤ B := by
  obtain ⟨R, hR, hRb⟩ := iteratedDeriv_inv_bound c P hc hP (n + 1)
  refine ⟨2 ^ (n + 1) * A * R, by positivity, fun φ h x hφ hh hcx hPx hAx r hr => ?_⟩
  have hψ := ofReal_deriv_contDiffAt (n + 1) φ x hφ
  have hψ_lb : c ≤ ‖Complex.I * ((deriv φ x : ℝ) : ℂ)‖ := by
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hψ_ne : Complex.I * ((deriv φ x : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (hc.trans_le hψ_lb)
  have hψ_ub : ∀ i ≤ n + 1,
      ‖iteratedDeriv i (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x‖ ≤ P := fun i hi => by
    rw [norm_iteratedDeriv_I_mul_deriv (n + 1) φ x hφ i hi]
    exact hPx (i + 1) (Nat.le_add_left 1 i) (Nat.succ_le_succ hi)
  have hmain := iteratedDeriv_mul_bound (n + 1) A R hA hR _ _ x hh (hψ.fun_inv hψ_ne) hAx
    (hRb _ x hψ hψ_lb hψ_ub) (r + 1) (Nat.succ_le_succ hr)
  rw [ibpStep, ← iteratedDeriv_succ']
  simpa only [div_eq_mul_inv] using hmain

/-- Bound at a point for the `N`-th integration-by-parts amplitude, with a constant that depends
only on `N`, `c`, `P` and `A`. -/
private lemma ibpIter_bound (c P : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (N : ℕ) :
    ∀ A : ℝ, 0 ≤ A → ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h x →
      c ≤ |deriv φ x| →
      (∀ r : ℕ, 1 ≤ r → r ≤ N + 1 → |iteratedDeriv r φ x| ≤ P) →
      (∀ r ≤ N, ‖iteratedDeriv r h x‖ ≤ A) →
      ‖(ibpStep φ)^[N] h x‖ ≤ B := by
  induction N with
  | zero =>
    intro A hA
    refine ⟨A, hA, fun φ h x _ _ _ _ hAx => ?_⟩
    simpa using hAx 0 le_rfl
  | succ N ih =>
    intro A hA
    obtain ⟨A1, hA1, hstep⟩ := ibpStep_bound c P A hc hP hA N
    obtain ⟨B, hB, hiter⟩ := ih A1 hA1
    refine ⟨B, hB, fun φ h x hφ hh hcx hPx hAx => ?_⟩
    have hne : deriv φ x ≠ 0 := abs_pos.mp (hc.trans_le hcx)
    rw [Function.iterate_succ_apply]
    exact hiter φ (ibpStep φ h) x (hφ.of_le (natCast_le_smoothness (Nat.le_succ _)))
      (ibpStep_contDiffAt N φ h x hφ hne hh) hcx
      (fun r h1 hr => hPx r h1 (hr.trans (Nat.le_succ _)))
      (hstep φ h x hφ hh hcx hPx hAx)

private lemma continuousOn_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) f x) :
    ContinuousOn f (Set.Icc a b) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

private lemma ibpIter_continuousOn (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) (m : ℕ) (hm : m ≤ N) :
    ContinuousOn ((ibpStep φ)^[m] h0) (Set.Icc a b) :=
  continuousOn_of_contDiffAt (n := 0) fun x hx =>
    ibpIter_contDiffAt φ x (hne x hx) m 0 h0
      ((hφ x hx).of_le (natCast_le_smoothness (by omega)))
      ((hh0 x hx).of_le (natCast_le_smoothness (by omega)))

private lemma ibpIter_hasDerivAt (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) (m : ℕ) (hm : m < N)
    (x : ℝ) (hx : x ∈ Set.Icc a b) :
    HasDerivAt (fun y : ℝ => (ibpStep φ)^[m] h0 y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))
      ((ibpStep φ)^[m + 1] h0 x) x := by
  have hsmooth := ibpIter_contDiffAt φ x (hne x hx) m 1 h0
    ((hφ x hx).of_le (natCast_le_smoothness (by omega)))
    ((hh0 x hx).of_le (natCast_le_smoothness (by omega)))
  have hquot := ibpQuotient_contDiffAt 1 φ _ x
    ((hφ x hx).of_le (natCast_le_smoothness (by omega))) (hne x hx) hsmooth
  rw [Function.iterate_succ_apply']
  exact (hquot.differentiableAt (by simp)).hasDerivAt

/-- Order-`N` decay with the explicit constant `∫ ‖h_N‖`, through the general-`N` clause. -/
private lemma ibpIter_decay (a b : ℝ) (hab : a ≤ b) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x)
    (δ : ℝ) (hδ : 0 < δ) (hsupp : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h0 k = 0)
    (t : ℝ) (ht : t ≠ 0) :
    ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      (∫ k in a..b, ‖(ibpStep φ)^[N] h0 k‖) / |t| ^ N := by
  have hφ_deriv : ∀ k ∈ Set.Icc a b, HasDerivAt φ (deriv φ k) k := fun k hk =>
    ((hφ k hk).differentiableAt (by exact_mod_cast N.succ_ne_zero)).hasDerivAt
  exact nonstationary_ibp_iter a b hab N φ (deriv φ)
    (fun m => (ibpStep φ)^[m.1] h0) hφ_deriv hne (continuousOn_of_contDiffAt hφ)
    (fun m => ibpIter_continuousOn a b N φ h0 hφ hne hh0 m.1 (Nat.lt_succ_iff.mp m.2))
    (fun m k hk => ibpIter_hasDerivAt a b N φ h0 hφ hne hh0 m.1 m.2 k hk)
    (fun m => ⟨ibpIter_support φ a b δ h0 hsupp m.1 a (Or.inl (by linarith)),
      ibpIter_support φ a b δ h0 hsupp m.1 b (Or.inr (by linarith))⟩) t ht

private lemma norm_oscillatory_factor (t y : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
  have harg : Complex.I * (t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma oscillatory_continuousOn (a b t : ℝ) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    ContinuousOn (fun k : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) (Set.Icc a b) :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ))

private lemma norm_oscillatory_integral_le (a b : ℝ) (hab : a ≤ b) (φ : ℝ → ℝ) (f : ℝ → ℂ)
    (t : ℝ) :
    ‖∫ k in a..b, f k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      ∫ k in a..b, ‖f k‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
  simp only [norm_mul, norm_oscillatory_factor, mul_one]

/-- The triangle inequality for a polynomial-in-`t` amplitude. -/
private lemma norm_poly_integral_le_sum (a b : ℝ) (hab : a ≤ b) (q : ℕ) (φ : ℝ → ℝ)
    (a_coeff : Fin (q + 1) → ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc a b))
    (ha : ∀ j : Fin (q + 1), ContinuousOn (a_coeff j) (Set.Icc a b)) (t : ℝ) :
    ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      ∑ j : Fin (q + 1), |t| ^ j.1 *
        ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ := by
  have hsplit : (∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      ∑ j : Fin (q + 1), (t : ℂ) ^ j.1 *
        ∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (q + 1))), IntervalIntegrable
        (fun k : ℝ => (t : ℂ) ^ j.1 *
          (a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))))
        MeasureTheory.volume a b := fun j _ =>
      (continuousOn_const.mul ((ha j).mul
        (oscillatory_continuousOn a b t φ hφ))).intervalIntegrable_of_Icc hab
    simp only [Finset.sum_mul, mul_assoc ((t : ℂ) ^ _)]
    rw [intervalIntegral.integral_finsetSum hterm]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  rw [hsplit]
  refine norm_sum_le_of_le _ fun j _ => le_of_eq ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Termwise decay `S j / |t| ^ (j + 2)` and termwise size `D j` give the two bounds with
`C = 2 ∑ (S j + D j)`. -/
private lemma poly_decay_of_termwise (a b : ℝ) (hab : a ≤ b) (q : ℕ) (φ : ℝ → ℝ)
    (a_coeff : Fin (q + 1) → ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc a b))
    (ha : ∀ j : Fin (q + 1), ContinuousOn (a_coeff j) (Set.Icc a b))
    (S D : Fin (q + 1) → ℝ) (hS : ∀ j, 0 ≤ S j) (hD : ∀ j, 0 ≤ D j)
    (hSb : ∀ (j : Fin (q + 1)) (t : ℝ), t ≠ 0 →
      ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
        S j / |t| ^ (j.1 + 2))
    (hDb : ∀ j : Fin (q + 1), (∫ k in a..b, ‖a_coeff j k‖) ≤ D j) :
    (∀ t : ℝ, 1 ≤ |t| →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ (2 * ∑ j, (S j + D j)) / t ^ 2) ∧
    (∀ t : ℝ,
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
        (2 * ∑ j, (S j + D j)) / (1 + t ^ 2)) := by
  have hSnn : 0 ≤ ∑ j, S j := Finset.sum_nonneg fun j _ => hS j
  have hDnn : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hD j
  have hlarge : ∀ t : ℝ, 1 ≤ |t| →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ (∑ j, S j) / t ^ 2 := by
    intro t ht
    have htpos : 0 < |t| := zero_lt_one.trans_le ht
    refine (norm_poly_integral_le_sum a b hab q φ a_coeff hφ ha t).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    calc |t| ^ j.1 * ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
        ≤ |t| ^ j.1 * (S j / |t| ^ (j.1 + 2)) :=
          mul_le_mul_of_nonneg_left (hSb j t (abs_pos.mp htpos)) (by positivity)
      _ = S j / t ^ 2 := by
          rw [← sq_abs t, pow_add]
          field_simp
  have hsmall : ∀ t : ℝ, |t| ≤ 1 →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ ∑ j, D j := by
    intro t ht
    refine (norm_poly_integral_le_sum a b hab q φ a_coeff hφ ha t).trans
      (Finset.sum_le_sum fun j _ => ?_)
    calc |t| ^ j.1 * ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
        ≤ 1 * D j :=
          mul_le_mul (pow_le_one₀ (abs_nonneg t) ht)
            ((norm_oscillatory_integral_le a b hab φ (a_coeff j) t).trans (hDb j))
            (norm_nonneg _) zero_le_one
      _ = D j := one_mul _
  rw [Finset.sum_add_distrib]
  refine ⟨fun t ht => (hlarge t ht).trans ?_, fun t => ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  · rcases le_total |t| 1 with ht | ht
    · refine (hsmall t ht).trans ?_
      have hsq : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · refine (hlarge t ht).trans ?_
      have hsq : 1 ≤ t ^ 2 := (one_le_sq_iff_one_le_abs t).mpr ht
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hSnn (sub_nonneg.mpr hsq), mul_nonneg hDnn (sq_nonneg t)]

private lemma integral_norm_le_of_bound (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) (M : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hM : ∀ k ∈ Set.Icc a b, ‖f k‖ ≤ M) :
    (∫ k in a..b, ‖f k‖) ≤ (b - a) * M := by
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hf.norm.intervalIntegrable_of_Icc hab) intervalIntegrable_const hM
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

/-- Arbitrary-order non-stationary-phase integration by
parts for amplitudes that are polynomial in `t` of any degree, with a constant uniform over
parameter families. -/
theorem poly_nonstationary_ibp :
    -- Clause 1: arbitrary-order IBP chain from finite smoothness and interior support
    (∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) →
       ∀ δ : ℝ, 0 < δ → (∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h0 k = 0) →
       ∃ (h : Fin (N + 1) → ℝ → ℂ) (C_N : ℝ),
         h 0 = h0 ∧
         (∀ m : Fin N,
           h m.succ = deriv (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))) ∧
         (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
           HasDerivAt (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))
             (h m.succ k) k) ∧
         (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) ∧
         (∀ m : Fin (N + 1), ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h m k = 0) ∧
         C_N = (∫ k in a..b, ‖h (Fin.last N) k‖) ∧
         0 ≤ C_N ∧
         ∀ t : ℝ, t ≠ 0 →
           ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
             C_N / |t| ^ N) ∧
    -- Clause 2: arbitrary-degree polynomial-in-`t` amplitude, `C / t²` and `C / (1 + t²)`
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (φ : ℝ → ℝ) (a_coeff : Fin (q + 1) → ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
         ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff j) x) →
       (∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
         ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff j k = 0) →
       ∃ C : ℝ, 0 ≤ C ∧
         (∀ t : ℝ, 1 ≤ |t| →
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / t ^ 2) ∧
         (∀ t : ℝ,
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / (1 + t ^ 2))) ∧
    -- Clause 3: one constant, chosen from `(a, b, q, c_φ, P, A)` alone, for every parameter family
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (c_φ P A : ℝ), 0 < c_φ → 0 ≤ P → 0 ≤ A →
       ∃ C : ℝ, 0 ≤ C ∧
         ∀ (Λ : Type) (φ : Λ → ℝ → ℝ) (a_coeff : Λ → Fin (q + 1) → ℝ → ℂ),
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) (φ lam) x) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, c_φ ≤ |deriv (φ lam) x|) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ q + 3 →
           |iteratedDeriv r (φ lam) x| ≤ P) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff lam j) x) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
           ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff lam j k = 0) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b, ∀ r : ℕ, r ≤ j.1 + 2 →
           ‖iteratedDeriv r (a_coeff lam j) x‖ ≤ A) →
         ∀ lam : Λ,
           (∀ t : ℝ, 1 ≤ |t| →
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / t ^ 2) ∧
           (∀ t : ℝ,
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / (1 + t ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab N φ h0 hφ hne hh0 δ hδ hsupp
    exact ⟨fun m => (ibpStep φ)^[m.1] h0, ∫ k in a..b, ‖(ibpStep φ)^[N] h0 k‖, rfl,
      fun m => Function.iterate_succ_apply' (ibpStep φ) m.1 h0,
      fun m k hk => ibpIter_hasDerivAt a b N φ h0 hφ hne hh0 m.1 m.2 k hk,
      fun m => ibpIter_continuousOn a b N φ h0 hφ hne hh0 m.1 (Nat.lt_succ_iff.mp m.2),
      fun m => ibpIter_support φ a b δ h0 hsupp m.1, rfl,
      intervalIntegral.integral_nonneg hab fun k _ => norm_nonneg _,
      ibpIter_decay a b hab N φ h0 hφ hne hh0 δ hδ hsupp⟩
  · intro a b hab q φ a_coeff hφ hne ha hsupp
    have hint_nn : ∀ f : ℝ → ℂ, 0 ≤ ∫ k in a..b, ‖f k‖ := fun f =>
      intervalIntegral.integral_nonneg hab fun k _ => norm_nonneg _
    refine ⟨2 * ∑ j : Fin (q + 1), ((∫ k in a..b, ‖(ibpStep φ)^[j.1 + 2] (a_coeff j) k‖) +
        ∫ k in a..b, ‖a_coeff j k‖),
      mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => add_nonneg (hint_nn _) (hint_nn _)),
      poly_decay_of_termwise a b hab q φ a_coeff (continuousOn_of_contDiffAt hφ)
        (fun j => continuousOn_of_contDiffAt (ha j)) _ _ (fun j => hint_nn _) (fun j => hint_nn _)
        (fun j t ht => ?_) (fun j => le_rfl)⟩
    obtain ⟨δ, hδ, hδsupp⟩ := hsupp j
    exact ibpIter_decay a b hab (j.1 + 2) φ (a_coeff j)
      (fun x hx => (hφ x hx).of_le (natCast_le_smoothness (by omega))) hne (ha j) δ hδ hδsupp t ht
  · intro a b hab q c_φ P A hc hP hA
    choose B hB hBb using fun N : ℕ => ibpIter_bound c_φ P hc hP N A hA
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    refine ⟨2 * ∑ j : Fin (q + 1), ((b - a) * B (j.1 + 2) + (b - a) * A),
      mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ =>
        add_nonneg (mul_nonneg hba (hB _)) (mul_nonneg hba hA)), ?_⟩
    intro Λ φ a_coeff hφ hφ_lb hφ_ub ha hsupp ha_ub lam
    have hne : ∀ x ∈ Set.Icc a b, deriv (φ lam) x ≠ 0 := fun x hx =>
      abs_pos.mp (hc.trans_le (hφ_lb lam x hx))
    refine poly_decay_of_termwise a b hab q (φ lam) (a_coeff lam)
      (continuousOn_of_contDiffAt (hφ lam)) (fun j => continuousOn_of_contDiffAt (ha lam j)) _ _
      (fun j => mul_nonneg hba (hB _)) (fun j => mul_nonneg hba hA) (fun j t ht => ?_)
      (fun j => integral_norm_le_of_bound a b hab _ A (continuousOn_of_contDiffAt (ha lam j))
        fun k hk => by simpa using ha_ub lam j k hk 0 (Nat.zero_le _))
    have hφj : ∀ x ∈ Set.Icc a b,
        ContDiffAt ℝ ((j.1 + 2 + 1 : ℕ) : WithTop ℕ∞) (φ lam) x := fun x hx =>
      (hφ lam x hx).of_le (natCast_le_smoothness (by omega))
    obtain ⟨δ, hδ, hδsupp⟩ := hsupp lam j
    refine (ibpIter_decay a b hab (j.1 + 2) (φ lam) (a_coeff lam j) hφj hne (ha lam j) δ hδ
      hδsupp t ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact integral_norm_le_of_bound a b hab _ _
      (ibpIter_continuousOn a b (j.1 + 2) (φ lam) (a_coeff lam j) hφj hne (ha lam j) _ le_rfl)
      fun k hk => hBb (j.1 + 2) (φ lam) (a_coeff lam j) k (hφj k hk) (ha lam j k hk)
        (hφ_lb lam k hk) (fun r h1 hr => hφ_ub lam k hk r h1 (by omega)) (ha_ub lam j k hk)

/-- A finite order of smoothness is below the smooth order. -/
private lemma pd_natCast_le (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)

/-- Compact support inside `(a, b)` leaves a positive margin at both endpoints. -/
private lemma pd_margin (g : ℝ → ℂ) (a b : ℝ) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Set.Ioo a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → g k = 0 := by
  obtain ⟨δ, hδ, hth⟩ := IsCompact.exists_thickening_subset_open hc isOpen_Ioo hs
  refine ⟨δ, hδ, fun k hk => ?_⟩
  by_contra hne
  have hkt : k ∈ tsupport g := subset_tsupport g hne
  have hkI := hs hkt
  rcases hk with hk | hk
  · have hmem : a ∈ Metric.thickening δ (tsupport g) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨k, hkt, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hkI.1]
    exact lt_irrefl a (hth hmem).1
  · have hmem : b ∈ Metric.thickening δ (tsupport g) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨k, hkt, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hkI.2]
    exact lt_irrefl b (hth hmem).2

/-- One-dimensional decay of order `N`, with a constant that depends only on the bounds. -/
private lemma pd_line_decay (a b : ℝ) (hab : a ≤ b) (N : ℕ) (c P A : ℝ) (hc : 0 < c)
    (hP : 0 ≤ P) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ) (g : ℝ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo a b →
      (∀ x ∈ Set.Icc a b, c ≤ |deriv φ x|) →
      (∀ x ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ N + 3 → |iteratedDeriv r φ x| ≤ P) →
      (∀ x ∈ Set.Icc a b, ∀ r : ℕ, r ≤ N + 2 → ‖iteratedDeriv r g x‖ ≤ A) →
      ∀ t : ℝ, 1 ≤ t →
        ‖∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / t ^ N := by
  obtain ⟨C, hC, H⟩ :=
    poly_nonstationary_ibp.2.2 a b hab N c P A hc hP hA
  refine ⟨C, hC, fun φ g hφ hg hgc hgs hlow hφb hgb t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  obtain ⟨δ, hδ, hδg⟩ := pd_margin g a b hgc hgs
  have hmain := (H Unit (fun _ => φ)
    (fun _ j => if j = Fin.last N then g else fun _ => 0)
    (fun _ x _ => (hφ.of_le (pd_natCast_le _)).contDiffAt)
    (fun _ x hx => hlow x hx)
    (fun _ x hx r hr1 hr2 => hφb x hx r hr1 hr2)
    (fun _ j x _ => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        exact (hg.of_le (pd_natCast_le _)).contDiffAt
      · simp only [hj, ite_false]
        exact contDiffAt_const)
    (fun _ j => ⟨δ, hδ, fun k hk => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        exact hδg k hk
      · simp only [hj, ite_false]⟩)
    (fun _ j x hx r hr => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        refine hgb x hx r (hr.trans ?_)
        have := j.2
        omega
      · simp only [hj, ite_false]
        rw [iteratedDeriv_const]
        split_ifs <;> simpa using hA) ()).1 t (by rwa [abs_of_pos ht0])
  have hsum : ∀ k : ℝ,
      (∑ j : Fin (N + 1), (t : ℂ) ^ j.1 *
        ((if j = Fin.last N then g else fun _ => 0) : ℝ → ℂ) k) = (t : ℂ) ^ N * g k := by
    intro k
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp only [hsum, mul_assoc ((t : ℂ) ^ N)] at hmain
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht0.le] at hmain
  have htN : 0 < t ^ N := pow_pos ht0 N
  rw [le_div_iff₀ htN, mul_comm]
  refine hmain.trans (div_le_self hC ?_)
  exact one_le_pow₀ ht

/-- Derivatives along a line in a direction of norm at most one. -/
private lemma pd_norm_iteratedDeriv_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ × ℝ → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k0 E : ℝ × ℝ × ℝ) (hE : ‖E‖ ≤ 1)
    (n : ℕ) (u : ℝ) :
    ‖iteratedDeriv n (fun u : ℝ => f (k0 + u • E)) u‖ ≤
      ‖iteratedFDeriv ℝ n f (k0 + u • E)‖ := by
  have h1 : (fun u : ℝ => f (k0 + u • E)) =
      (fun z => f (k0 + z)) ∘ (ContinuousLinearMap.toSpanSingleton ℝ E) := by
    ext u
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => f (k0 + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h1,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 u (i := n) (mod_cast le_top),
    iteratedFDeriv_comp_add_left, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hE

/-- First derivative along a line. -/
private lemma pd_hasDerivAt_line (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k0 E : ℝ × ℝ × ℝ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => f (k0 + u • E)) (fderiv ℝ f (k0 + u • E) E) u := by
  have h1 : HasDerivAt (fun u : ℝ => k0 + u • E) E u := by
    simpa using ((hasDerivAt_id u).smul_const E).const_add k0
  have h2 : HasFDerivAt f (fderiv ℝ f (k0 + u • E)) (k0 + u • E) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt u h1

/-- Outside `t • [lo - δ, hi + δ]` the phase slope is at least a multiple of `|t| + |y|`. -/
private lemma pd_velocity_gap (lo hi δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t y : ℝ, (¬ ∃ w ∈ Set.Icc (lo - δ) (hi + δ), y = t * w) →
      ∀ v ∈ Set.Icc lo hi, c * (|t| + |y|) ≤ |y - t * v| := by
  set M : ℝ := max |lo| |hi| with hM
  have hM0 : 0 ≤ M := (abs_nonneg lo).trans (le_max_left _ _)
  have hpos : 0 < 1 + δ + M := by positivity
  refine ⟨δ / (1 + δ + M), by positivity, fun t y hout v hv => ?_⟩
  have hvM : |v| ≤ M := abs_le_max_abs_abs hv.1 hv.2
  have hgap : δ * |t| ≤ |y - t * v| := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hw : ¬ (y / t ∈ Set.Icc (lo - δ) (hi + δ)) := fun hmem =>
        hout ⟨y / t, hmem, by field_simp⟩
      have hd : δ ≤ |y / t - v| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hw ⟨by linarith [hv.1, hlt.1], by linarith [hv.2, hlt.2]⟩
      have hfac : y - t * v = (y / t - v) * t := by field_simp
      rw [hfac, abs_mul]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg t)
  have hy : |y| ≤ |y - t * v| + M * |t| := by
    calc |y| = |(y - t * v) + t * v| := by ring_nf
      _ ≤ |y - t * v| + |t * v| := abs_add_le _ _
      _ ≤ |y - t * v| + M * |t| := by
        rw [abs_mul, mul_comm M]
        gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hy hδ.le, mul_le_mul_of_nonneg_left hgap hM0]

/-- The packet integral decays in `|t| + |σ|`, where `σ` is the slope of the linear phase along
one direction `E`, once the total phase slope along `E` is bounded below. -/
private lemma pd_direction_decay {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ)
    (fh : (ℝ × ℝ × ℝ) → ℂ) (c d : ℝ × ℝ × ℝ)
    (hfh : ContDiff ℝ (⊤ : ℕ∞) fh) (hsupp : tsupport fh ⊆ Set.Icc c d)
    (hh : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P)
    (e : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) (he : MeasurePreserving e volume volume)
    (hec : Continuous e) (E : ℝ × ℝ × ℝ) (hE : ‖E‖ ≤ 1)
    (heE : ∀ p u, e (p, u) = e (p, 0) + u • E)
    (K : Set (ℝ × ℝ)) (hKfin : volume K < ⊤) (a b : ℝ) (hab : a ≤ b)
    (hmem : ∀ p ∈ K, ∀ u ∈ Set.Icc a b, e (p, u) ∈ Set.Icc c d)
    (hsup : ∀ p u, e (p, u) ∈ tsupport fh → p ∈ K ∧ u ∈ Set.Ioo a b)
    (N : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (t : ℝ) (ℓ : ℝ × ℝ × ℝ → ℝ) (σ : ℝ), Continuous ℓ →
      (∀ k u, ℓ (k + u • E) = ℓ k + u * σ) →
      (∀ k ∈ Set.Icc c d, c₀ * (|t| + |σ|) ≤ |t * fderiv ℝ (h s) k E - σ|) →
      ‖∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h s k - ℓ k : ℝ) : ℂ))‖ ≤
        C / (1 + |t| + |σ|) ^ N := by
  have hcs : HasCompactSupport fh :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp
  have hA : ∀ r : ℕ, ∃ A : ℝ, ∀ k, ‖iteratedFDeriv ℝ r fh k‖ ≤ A := fun r =>
    (hfh.continuous_iteratedFDeriv (m := r) (mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv r)
  choose Af hAf using hA
  choose Pf hPf using hbd
  set A : ℝ := ∑ r ∈ Finset.range (N + 3), |Af r| with hAdef
  set P : ℝ := (∑ r ∈ Finset.range (N + 3), |Pf (r + 1) (Nat.le_add_left 1 r)|) + 1 with hPdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP0 : 0 ≤ P := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
  have hAle : ∀ r : ℕ, r ≤ N + 2 → ∀ k, ‖iteratedFDeriv ℝ r fh k‖ ≤ A := by
    intro r hr k
    refine (hAf r k).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun r => |Af r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hPle : ∀ r : ℕ, r ≤ N + 2 → ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ (r + 1) (h s) k‖ + 1 ≤ P := by
    intro r hr s k hk
    refine add_le_add ((hPf (r + 1) (Nat.le_add_left 1 r) s k hk).trans
      ((le_abs_self _).trans ?_)) le_rfl
    exact Finset.single_le_sum
      (f := fun r => |Pf (r + 1) (Nat.le_add_left 1 r)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  obtain ⟨C₁, hC₁, hline⟩ := pd_line_decay a b hab N c₀ P A hc₀ hP0 hA0
  set C₀ : ℝ := ∫ k, ‖fh k‖ with hC₀def
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hV : 0 ≤ (volume : Measure (ℝ × ℝ)).real K := measureReal_nonneg
  refine ⟨(C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N, by positivity,
    fun s t ℓ σ hℓc hℓ hlow => ?_⟩
  set Λ : ℝ := |t| + |σ| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hassoc : 1 + |t| + |σ| = 1 + Λ := by rw [hΛ]; ring
  rw [hassoc]
  set F : ℝ × ℝ × ℝ → ℂ := fun k =>
    fh k * Complex.exp (Complex.I * ((t * h s k - ℓ k : ℝ) : ℂ)) with hF
  have hexp : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I y
  have hnF : ∀ k, ‖F k‖ = ‖fh k‖ := fun k => by
    simp only [hF, norm_mul, hexp, mul_one]
  have hFc : Continuous F := by
    refine hfh.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ?_)))
    exact (continuous_const.mul (hh s).continuous).sub hℓc
  have hpow : 0 < (1 + Λ) ^ N := by positivity
  rcases le_total Λ 1 with hsmall | hlarge
  · have h1 : ‖∫ k, F k‖ ≤ C₀ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [hnF, hC₀def]
    refine h1.trans ?_
    rw [le_div_iff₀ hpow]
    have h2 : (1 + Λ) ^ N ≤ 2 ^ N := by
      gcongr
      linarith
    calc C₀ * (1 + Λ) ^ N ≤ C₀ * 2 ^ N := by gcongr
      _ ≤ (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · have hΛpos : 0 < Λ := lt_of_lt_of_le one_pos hlarge
    have hFcs : HasCompactSupport F := hcs.mul_right
    have hFi : Integrable F volume := hFc.integrable_of_hasCompactSupport hFcs
    have hFei : Integrable (fun z => F (e z)) (volume : Measure ((ℝ × ℝ) × ℝ)) :=
      (he.integrable_comp hFc.aestronglyMeasurable).2 hFi
    have hfub : ∫ k, F k = ∫ p : ℝ × ℝ, ∫ u : ℝ, F (e (p, u)) := by
      have h1 : ∫ k, F k = ∫ z, F (e z) := by
        rw [← integral_map hec.aemeasurable (by
          rw [he.map_eq]; exact hFc.aestronglyMeasurable), he.map_eq]
      rw [h1]
      exact integral_prod (fun z => F (e z)) hFei
    have hzero : ∀ p, p ∉ K → ∫ u : ℝ, F (e (p, u)) = 0 := by
      intro p hp
      have : ∀ u : ℝ, F (e (p, u)) = 0 := fun u => by
        have : fh (e (p, u)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hin => hp (hsup p u hin).1
        simp [hF, this]
      simp [this]
    have hin : ∀ p ∈ K, ‖∫ u : ℝ, F (e (p, u))‖ ≤ C₁ / Λ ^ N := by
      intro p hp
      set k0 : ℝ × ℝ × ℝ := e (p, 0) with hk0
      have hlinec : Continuous fun u : ℝ => k0 + u • E := by fun_prop
      have hlineC : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => k0 + u • E := by fun_prop
      set g : ℝ → ℂ := fun u => fh (k0 + u • E) with hg
      set H : ℝ → ℝ := fun u => h s (k0 + u • E) with hH
      set φ : ℝ → ℝ := fun u => t / Λ * H u - σ / Λ * u with hφ
      have hgC : ContDiff ℝ (⊤ : ℕ∞) g := hfh.comp hlineC
      have hHC : ContDiff ℝ (⊤ : ℕ∞) H := (hh s).comp hlineC
      have hφC : ContDiff ℝ (⊤ : ℕ∞) φ :=
        (contDiff_const.mul hHC).sub (contDiff_const.mul contDiff_id)
      have hgs : tsupport g ⊆ Set.Ioo a b := by
        intro u hu
        have h1 : k0 + u • E ∈ tsupport fh :=
          tsupport_comp_subset_preimage fh hlinec hu
        rw [hk0, ← heE] at h1
        exact (hsup p u h1).2
      have hgc : HasCompactSupport g :=
        IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
          (hgs.trans Set.Ioo_subset_Icc_self)
      have hbox : ∀ u ∈ Set.Icc a b, k0 + u • E ∈ Set.Icc c d := by
        intro u hu
        rw [hk0, ← heE]
        exact hmem p hp u hu
      have htΛ : |t / Λ| ≤ 1 := by
        rw [abs_div, abs_of_pos hΛpos, div_le_one hΛpos, hΛ]
        exact le_add_of_nonneg_right (abs_nonneg _)
      have hσΛ : |σ / Λ| ≤ 1 := by
        rw [abs_div, abs_of_pos hΛpos, div_le_one hΛpos, hΛ]
        exact le_add_of_nonneg_left (abs_nonneg _)
      have hφ' : ∀ u, deriv φ u = t / Λ * deriv H u - σ / Λ := by
        intro u
        have h1 : HasDerivAt H (deriv H u) u :=
          (hHC.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt φ (t / Λ * deriv H u - σ / Λ * 1) u :=
          (h1.const_mul (t / Λ)).sub ((hasDerivAt_id u).const_mul (σ / Λ))
        rw [h2.deriv, mul_one]
      have hlow' : ∀ u ∈ Set.Icc a b, c₀ ≤ |deriv φ u| := by
        intro u hu
        have h1 : deriv H u = fderiv ℝ (h s) (k0 + u • E) E :=
          (pd_hasDerivAt_line (h s) (hh s) k0 E u).deriv
        have h2 : deriv φ u = (t * fderiv ℝ (h s) (k0 + u • E) E - σ) / Λ := by
          rw [hφ' u, h1]
          ring
        rw [h2, abs_div, abs_of_pos hΛpos, le_div_iff₀ hΛpos]
        exact hlow _ (hbox u hu)
      have hφb : ∀ u ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ N + 3 →
          |iteratedDeriv r φ u| ≤ P := by
        intro u hu r hr1 hr2
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        have hfun : deriv φ = fun u => t / Λ * deriv H u - σ / Λ := funext hφ'
        have hdH : ContDiff ℝ (⊤ : ℕ∞) (deriv H) := (contDiff_infty_iff_deriv.1 hHC).2
        have hsplit : iteratedDeriv (m + 1) φ u =
            t / Λ * iteratedDeriv (m + 1) H u - (if m = 0 then σ / Λ else 0) := by
          rw [iteratedDeriv_succ', hfun, iteratedDeriv_fun_sub
            ((contDiff_const.mul hdH).of_le (mod_cast le_top)).contDiffAt contDiffAt_const,
            iteratedDeriv_const_mul_field, iteratedDeriv_const, ← iteratedDeriv_succ']
        have hHb : |iteratedDeriv (m + 1) H u| ≤
            ‖iteratedFDeriv ℝ (m + 1) (h s) (k0 + u • E)‖ :=
          pd_norm_iteratedDeriv_line (h s) (hh s) k0 E hE (m + 1) u
        have hite : |(if m = 0 then σ / Λ else 0 : ℝ)| ≤ 1 := by
          split_ifs
          · exact hσΛ
          · simp
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        refine le_trans (add_le_add ?_ hite) (hPle m (by omega) s _ (hbox u hu))
        calc |t / Λ| * |iteratedDeriv (m + 1) H u| ≤ 1 * |iteratedDeriv (m + 1) H u| := by
              gcongr
          _ ≤ ‖iteratedFDeriv ℝ (m + 1) (h s) (k0 + u • E)‖ := by rwa [one_mul]
      have hgb : ∀ u ∈ Set.Icc a b, ∀ r : ℕ, r ≤ N + 2 → ‖iteratedDeriv r g u‖ ≤ A := by
        intro u _ r hr
        exact (pd_norm_iteratedDeriv_line fh hfh k0 E hE r u).trans (hAle r hr _)
      have hdec := hline φ g hφC hgC hgc hgs hlow' hφb hgb Λ hlarge
      have hfac : ∀ u : ℝ, F (e (p, u)) = Complex.exp (Complex.I * ((-ℓ k0 : ℝ) : ℂ)) *
          (g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))) := by
        intro u
        have hphase : t * h s (k0 + u • E) - ℓ (k0 + u • E) = -ℓ k0 + Λ * φ u := by
          rw [hℓ]
          simp only [hφ, hH]
          field_simp
          ring
        simp only [hF]
        rw [heE p u, ← hk0, hphase, mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hsuppI : Function.support
          (fun u : ℝ => g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))) ⊆ Set.Ioc a b := by
        intro u hu
        have hgu : g u ≠ 0 := fun h0 => hu (by simp [h0])
        exact Set.Ioo_subset_Ioc_self (hgs (subset_tsupport g hgu))
      calc ‖∫ u : ℝ, F (e (p, u))‖
          = ‖∫ u : ℝ, g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))‖ := by
            simp only [hfac]
            rw [integral_const_mul, norm_mul, hexp, one_mul]
        _ = ‖∫ u in a..b, g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))‖ := by
            rw [intervalIntegral.integral_eq_integral_of_support_subset hsuppI]
        _ ≤ C₁ / Λ ^ N := hdec
    rw [hfub, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (norm_setIntegral_le_of_norm_le_const hKfin hin).trans ?_
    have hΛN : 0 < Λ ^ N := pow_pos hΛpos N
    have h2 : (1 + Λ) ^ N ≤ 2 ^ N * Λ ^ N := by
      rw [← mul_pow]
      gcongr
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hΛN hpow]
    calc C₁ * (volume : Measure (ℝ × ℝ)).real K * (1 + Λ) ^ N
        ≤ C₁ * (volume : Measure (ℝ × ℝ)).real K * (2 ^ N * Λ ^ N) := by gcongr
      _ ≤ (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * (2 ^ N * Λ ^ N) := by
        gcongr
        exact le_add_of_nonneg_left hC₀
      _ = (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N * Λ ^ N := by ring

/-- Slicing along the second coordinate preserves volume. -/
private lemma pd_measurePreserving_mid :
    MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2, z.1.2) : ℝ × ℝ × ℝ))
      volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      volume volume := measurePreserving_prodAssoc volume volume volume
  have h2 : MeasurePreserving (Prod.map id Prod.swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact h2.comp h1

/-- Change of the reference length: from `Y` to a comparable `X`. -/
private lemma pd_compare (N : ℕ) (C C' R X Y : ℝ) (hC : 0 ≤ C) (hCC : C ≤ C')
    (hX : 0 < X) (hY : 0 < Y) (hXY : X ≤ R * Y) : C / Y ^ N ≤ C' * R ^ N / X ^ N := by
  have hpow : X ^ N ≤ R ^ N * Y ^ N := by
    rw [← mul_pow]
    gcongr
  rw [div_le_div_iff₀ (pow_pos hY N) (pow_pos hX N)]
  calc C * X ^ N ≤ C' * (R ^ N * Y ^ N) := by
        have := hC.trans hCC
        gcongr
    _ = C' * R ^ N * Y ^ N := by ring

/-- **A packet is localized on `t • velocity box`, uniformly in `s`.**
For any smooth phase family `h : S → (ℝ × ℝ × ℝ) → ℝ` with uniformly bounded derivatives of all
orders `n ≥ 1` on a momentum box `Set.Icc c d` and velocity `(-∂₁ h, -∂₂ h, ∂₃ h) ∈ Set.Icc lo hi`,
and any smooth `fh : (ℝ × ℝ × ℝ) → ℂ` supported inside the open box `(c, d)`, the packet
`pkt s t x = ∫ k, fh k * exp(i (t * h s k - mink k x))` is continuous, uniformly bounded, and
decays faster than `(1 + |t| + ‖x‖)^{-N}` outside `t • Box lo hi δ` for every `δ > 0` and `N : ℕ`,
uniformly in `s, t, x`. -/
theorem packet_localized_on_box
    {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ) (fh : (ℝ × ℝ × ℝ) → ℂ) (c d lo hi : ℝ × ℝ × ℝ)
    (hfh : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hsupp : tsupport fh ⊆
      {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
        c.2.2 < k.2.2 ∧ k.2.2 < d.2.2})
    (hh : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P)
    (hvel : ∀ s, ∀ k ∈ Set.Icc c d,
      (-(fderiv ℝ (h s) k (1, 0, 0)), -(fderiv ℝ (h s) k (0, 1, 0)), fderiv ℝ (h s) k (0, 0, 1))
        ∈ Set.Icc lo hi) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let pkt : S → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun s t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h s k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    (∀ s t, Continuous (pkt s t)) ∧
    (∃ C : ℝ, ∀ s t x, ‖pkt s t x‖ ≤ C) ∧
    (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s t x,
      (¬ ∃ w ∈ Box lo hi δ, x = t • w) → ‖pkt s t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) := by
  intro mink Box pkt
  have hsub : tsupport fh ⊆ Set.Icc c d := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
    exact ⟨⟨h1.le, h3.le, h5.le⟩, ⟨h2.le, h4.le, h6.le⟩⟩
  have hcs : HasCompactSupport fh :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsub
  have hfi : Integrable fh volume := hfh.continuous.integrable_of_hasCompactSupport hcs
  have hexp : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I y
  have hminkc : ∀ x, Continuous fun k => mink k x := fun x => by
    simp only [mink]
    fun_prop
  refine ⟨fun s t => ?_, ⟨∫ k, ‖fh k‖, fun s t x => ?_⟩, fun δ N hδ => ?_⟩
  · refine continuous_of_dominated (bound := fun k => ‖fh k‖) (fun x => ?_)
      (fun x => Filter.Eventually.of_forall fun k => ?_) hfi.norm
      (Filter.Eventually.of_forall fun k => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact hfh.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul (hh s).continuous).sub (hminkc x)))))
    · rw [norm_mul, hexp, mul_one]
    · simp only [mink]
      fun_prop
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, hexp, mul_one]
  · by_cases hne : ∃ k, fh k ≠ 0
    swap
    · push Not at hne
      refine ⟨0, fun s t x _ => ?_⟩
      simp [pkt, hne]
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hsupp (subset_tsupport fh hq)
    obtain ⟨g₁, hg₁, hgap₁⟩ := pd_velocity_gap lo.1 hi.1 δ hδ
    obtain ⟨g₂, hg₂, hgap₂⟩ := pd_velocity_gap lo.2.1 hi.2.1 δ hδ
    obtain ⟨g₃, hg₃, hgap₃⟩ := pd_velocity_gap lo.2.2 hi.2.2 δ hδ
    obtain ⟨C₁, hC₁, hdec₁⟩ := pd_direction_decay h fh c d hfh hsub hh hbd
      Prod.swap Measure.measurePreserving_swap continuous_swap (1, 0, 0)
      (by simp [Prod.norm_def]) (fun p u => by ext <;> simp)
      (Set.Icc c.2 d.2) isCompact_Icc.measure_lt_top c.1 d.1 (hq1.trans hq2).le
      (fun p hp u hu => ⟨⟨hu.1, hp.1⟩, ⟨hu.2, hp.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h3.le, h5.le⟩, ⟨h4.le, h6.le⟩⟩, ⟨h1, h2⟩⟩) N g₁ hg₁
    obtain ⟨C₂, hC₂, hdec₂⟩ := pd_direction_decay h fh c d hfh hsub hh hbd
      (fun z => (z.1.1, z.2, z.1.2)) pd_measurePreserving_mid (by fun_prop) (0, 1, 0)
      (by simp [Prod.norm_def]) (fun p u => by ext <;> simp)
      (Set.Icc (c.1, c.2.2) (d.1, d.2.2)) isCompact_Icc.measure_lt_top
      c.2.1 d.2.1 (hq3.trans hq4).le
      (fun p hp u hu => ⟨⟨hp.1.1, hu.1, hp.1.2⟩, ⟨hp.2.1, hu.2, hp.2.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h1.le, h5.le⟩, ⟨h2.le, h6.le⟩⟩, ⟨h3, h4⟩⟩) N g₂ hg₂
    obtain ⟨C₃, hC₃, hdec₃⟩ := pd_direction_decay h fh c d hfh hsub hh hbd
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      (measurePreserving_prodAssoc volume volume volume)
      (Homeomorph.prodAssoc ℝ ℝ ℝ).continuous (0, 0, 1)
      (by simp [Prod.norm_def])
      (fun p u => by ext <;> simp [MeasurableEquiv.prodAssoc])
      (Set.Icc (c.1, c.2.1) (d.1, d.2.1)) isCompact_Icc.measure_lt_top
      c.2.2 d.2.2 (hq5.trans hq6).le
      (fun p hp u hu => ⟨⟨hp.1.1, hp.1.2, hu.1⟩, ⟨hp.2.1, hp.2.2, hu.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h1.le, h3.le⟩, ⟨h2.le, h4.le⟩⟩, ⟨h5, h6⟩⟩) N g₃ hg₃
    set M₁ : ℝ := max |lo.1 - δ| |hi.1 + δ| with hM₁
    set M₂ : ℝ := max |lo.2.1 - δ| |hi.2.1 + δ| with hM₂
    set M₃ : ℝ := max |lo.2.2 - δ| |hi.2.2 + δ| with hM₃
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (le_max_left _ _)
    have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (le_max_left _ _)
    have hM₃0 : 0 ≤ M₃ := (abs_nonneg _).trans (le_max_left _ _)
    set Q : ℝ := M₁ + M₂ + M₃ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    refine ⟨(C₁ + C₂ + C₃) * (1 + Q) ^ N, fun s t x hout => ?_⟩
    -- decay along each coordinate that lies outside its interval
    have hb₁ : (¬ ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w) →
        ‖pkt s t x‖ ≤ C₁ / (1 + |t| + |x.1|) ^ N := by
      intro ho
      have := hdec₁ s t (fun k => mink k x) (-x.1) (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₁ t x.1 ho (-(fderiv ℝ (h s) k (1, 0, 0))) ⟨hv.1.1, hv.2.1⟩
          rw [abs_neg]
          refine this.trans (le_of_eq ?_)
          congr 1
          ring)
      rwa [abs_neg] at this
    have hb₂ : (¬ ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w) →
        ‖pkt s t x‖ ≤ C₂ / (1 + |t| + |x.2.1|) ^ N := by
      intro ho
      have := hdec₂ s t (fun k => mink k x) (-x.2.1) (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₂ t x.2.1 ho (-(fderiv ℝ (h s) k (0, 1, 0))) ⟨hv.1.2.1, hv.2.2.1⟩
          rw [abs_neg]
          refine this.trans (le_of_eq ?_)
          congr 1
          ring)
      rwa [abs_neg] at this
    have hb₃ : (¬ ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w) →
        ‖pkt s t x‖ ≤ C₃ / (1 + |t| + |x.2.2|) ^ N := by
      intro ho
      exact hdec₃ s t (fun k => mink k x) x.2.2 (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₃ t x.2.2 ho (fderiv ℝ (h s) k (0, 0, 1)) ⟨hv.1.2.2, hv.2.2.2⟩
          rwa [abs_sub_comm] at this)
    -- a coordinate inside its interval is at most `Q * |t|`
    have hinside : ∀ l r M y : ℝ, max |l| |r| = M → M ≤ Q →
        (∃ w ∈ Set.Icc l r, y = t * w) → |y| ≤ Q * |t| := by
      rintro l r M y hM hMQ ⟨w, hw, rfl⟩
      rw [abs_mul, mul_comm]
      gcongr
      exact ((abs_le_max_abs_abs hw.1 hw.2).trans hM.le).trans hMQ
    have hX : 0 < 1 + |t| + ‖x‖ := by positivity
    have hfinish : ∀ (C y : ℝ), 0 ≤ C → C ≤ C₁ + C₂ + C₃ → ‖x‖ ≤ |y| + Q * |t| →
        ‖pkt s t x‖ ≤ C / (1 + |t| + |y|) ^ N →
        ‖pkt s t x‖ ≤ (C₁ + C₂ + C₃) * (1 + Q) ^ N / (1 + |t| + ‖x‖) ^ N := by
      intro C y hC hCC hxy hp
      refine hp.trans (pd_compare N C _ (1 + Q) _ _ hC hCC hX
        (by positivity) ?_)
      nlinarith [mul_nonneg hQ0 (abs_nonneg y)]
    have hQt : 0 ≤ Q * |t| := by positivity
    -- some coordinate is outside
    have hsome : (¬ ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w) ∨
        (¬ ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w) ∨
        (¬ ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w) := by
      by_contra hall
      push Not at hall
      obtain ⟨⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩, ⟨w₃, hw₃, e₃⟩⟩ := hall
      refine hout ⟨(w₁, w₂, w₃), ⟨⟨hw₁.1, hw₂.1, hw₃.1⟩, ⟨hw₁.2, hw₂.2, hw₃.2⟩⟩, ?_⟩
      ext
      · simpa using e₁
      · simpa using e₂
      · simpa using e₃
    -- if `‖x‖` itself is at most `Q * |t|`, any outside coordinate is enough
    have hsmall : ‖x‖ ≤ Q * |t| →
        ‖pkt s t x‖ ≤ (C₁ + C₂ + C₃) * (1 + Q) ^ N / (1 + |t| + ‖x‖) ^ N := by
      intro hxQ
      rcases hsome with ho | ho | ho
      · exact hfinish C₁ x.1 hC₁ (by linarith) (by linarith [abs_nonneg x.1]) (hb₁ ho)
      · exact hfinish C₂ x.2.1 hC₂ (by linarith) (by linarith [abs_nonneg x.2.1]) (hb₂ ho)
      · exact hfinish C₃ x.2.2 hC₃ (by linarith) (by linarith [abs_nonneg x.2.2]) (hb₃ ho)
    have hnorm : ‖x‖ = |x.1| ∨ ‖x‖ = |x.2.1| ∨ ‖x‖ = |x.2.2| := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |x.1| (max |x.2.1| |x.2.2|) with h1 | h1
      · exact Or.inl h1
      · rw [h1]
        exact Or.inr (max_choice _ _)
    rcases hnorm with hx | hx | hx
    · by_cases ho : ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₁ _ rfl (by linarith) ho))
      · exact hfinish C₁ x.1 hC₁ (by linarith) (by linarith) (hb₁ ho)
    · by_cases ho : ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₂ _ rfl (by linarith) ho))
      · exact hfinish C₂ x.2.1 hC₂ (by linarith) (by linarith) (hb₂ ho)
    · by_cases ho : ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₃ _ rfl (by linarith) ho))
      · exact hfinish C₃ x.2.2 hC₃ (by linarith) (by linarith) (hb₃ ho)

end IsingCompleteness.HR
