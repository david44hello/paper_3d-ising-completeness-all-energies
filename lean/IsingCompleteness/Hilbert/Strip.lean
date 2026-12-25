-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import IsingCompleteness.Hilbert.StripBochner
public import IsingCompleteness.Hilbert.StripGauss
public import IsingCompleteness.Defs.Challenge

/-!
# Analytic functions that are small on a part of the boundary, and imaginary times of a unitary group
-/

@[expose] public section

namespace IsingCompleteness
open scoped InnerProductSpace Real
open MeasureTheory Filter
open Complex (ofReal_re ofReal_im mul_re mul_im zero_re sub_re sub_im one_re one_im add_re add_im log slitPlane continuous_re re_ofReal_mul ofReal_mul ofReal_ne_zero ofReal_one ofReal_zero exp_re exp_log log_im div_ofReal_re mem_slitPlane_iff_arg I exp re im normSq normSq_pos
  normSq_apply I_re I_im div_re div_im mem_slitPlane_iff)
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip
  norm_le_interp_of_mem_verticalClosedStrip₀₁')

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem ne0 (w : ℂ) (h : 0 < w.re) : w ≠ 0 := by
 intro e
 rw [e, zero_re] at h
 exact lt_irrefl _ h

private theorem three01 (G : ℂ → X) (A B C : ℝ)
  (hd : ∀ z : ℂ, 0 < z.re → z.re < 1 → DifferentiableAt ℂ G z)
  (hc : ContinuousOn G {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1})
  (hC : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖G z‖ ≤ C)
  (hA : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ A) (hB : ∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ B)
  (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
  ‖G z‖ ≤ A ^ (1 - z.re) * B ^ z.re := by
 have hcl : closure (verticalStrip 0 1) ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} :=
  closure_minimal (fun w (hw : 0 < w.re ∧ w.re < 1) => ⟨hw.1.le, hw.2.le⟩)
   ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const))
 have hdc : DiffContOnCl ℂ G (verticalStrip 0 1) :=
  ⟨fun w (hw : 0 < w.re ∧ w.re < 1) => (hd w hw.1 hw.2).differentiableWithinAt, hc.mono hcl⟩
 have hbd : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : 0 ≤ w.re ∧ w.re ≤ 1 := hw
  exact hC w hw'.1 hw'.2
 have hz : z ∈ verticalClosedStrip 0 1 := ⟨h0, h1⟩
 exact norm_le_interp_of_mem_verticalClosedStrip₀₁' G hz hdc hbd
  (fun w hw => hA w hw) (fun w hw => hB w hw)

private theorem strip_open (G : ℂ → X) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hd : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → DifferentiableAt ℂ G z)
  (hb : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → ‖G z‖ ≤ 1)
  (hr : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ ε)
  (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re < 1) : ‖G z‖ ≤ ε ^ ((1 - z.re) / 2) := by
 obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (1 + z.re) / 2 := ⟨_, rfl⟩
 have hr0 : 0 < r := by linarith
 have hr1 : z.re < r := by linarith
 have hr2 : r < 1 := by linarith
 have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
 have hre : ∀ w : ℂ, ((r : ℂ) * w).re = r * w.re := fun w => re_ofReal_mul r w
 have hin : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → 0 ≤ ((r : ℂ) * w).re ∧ ((r : ℂ) * w).re < 1 := by
  intro w a b
  rw [hre]
  exact ⟨mul_nonneg hr0.le a, by nlinarith [mul_le_mul_of_nonneg_left b hr0.le]⟩
 have hdG : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
   DifferentiableAt ℂ (fun w : ℂ => G ((r : ℂ) * w)) w := by
  intro w a b
  have hm : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) w := by fun_prop
  exact (hd ((r : ℂ) * w) (hin w a b).1 (hin w a b).2).comp w hm
 have h2 : (r : ℂ) * (z / (r : ℂ)) = z := by field_simp
 have hzr : (z / (r : ℂ)).re = z.re / r := div_ofReal_re z r
 have h := three01 (fun w : ℂ => G ((r : ℂ) * w)) ε 1 1
  (fun w a b => hdG w a.le b.le)
  (fun w hw => (hdG w hw.1 hw.2).continuousAt.continuousWithinAt)
  (fun w a b => hb _ (hin w a b).1 (hin w a b).2)
  (fun w hw => hr _ (by rw [hre, hw, mul_zero]))
  (fun w hw => hb _ (hin w (by rw [hw]; norm_num) hw.le).1
   (hin w (by rw [hw]; norm_num) hw.le).2)
  (z / (r : ℂ)) (by rw [hzr]; exact div_nonneg h0 hr0.le)
  (by rw [hzr]; exact (div_le_one hr0).2 hr1.le)
 simp only [h2, hzr, Real.one_rpow, mul_one] at h
 refine h.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_)
 have h3 : z.re / r ≤ r := by
  rw [div_le_iff₀ hr0, hrd]
  nlinarith [mul_self_nonneg (1 - z.re)]
 linarith

/-- **Two constants, half plane.** An analytic function on the right half plane that is bounded by one and by `ε` on the positive real axis is at most
`ε ^ (s / (4 (s + |t|)))` at the point `s + i t`. -/
theorem two_constants_half (h : ℂ → X) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : DifferentiableOn ℂ h {z | 0 < z.re})
    (hb : ∀ z, 0 < z.re → ‖h z‖ ≤ 1) (hr : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ ε) (s t : ℝ) (hs : 0 < s) :
    ‖h (s + t * Complex.I)‖ ≤ ε ^ (s / (4 * (s + |t|))) := by
 have hpi := Real.pi_pos
 obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (s : ℂ) + (t : ℂ) * I := ⟨_, rfl⟩
 rw [← hz]
 have hzre : z.re = s := by rw [hz]; simp
 have hzim : z.im = t := by rw [hz]; simp
 have hz0 := ne0 z (by rw [hzre]; exact hs)
 have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
 have hdat : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ h w :=
  fun w hw => (hd w hw).differentiableAt (hopen.mem_nhds hw)
 obtain ⟨k, hka, hk⟩ : ∃ k : ℝ, |k| = π / 2 ∧
   ∀ x : ℝ, k * x = z.arg → |z.arg| = π / 2 * x := by
  rcases le_total 0 z.arg with h1 | h1
  ·exact ⟨π / 2, abs_of_pos Real.pi_div_two_pos, fun x hx => by
    rw [abs_of_nonneg h1, hx]⟩
  ·exact ⟨-(π / 2), by rw [abs_neg, abs_of_pos Real.pi_div_two_pos], fun x hx => by
    rw [abs_of_nonpos h1]; linarith⟩
 have hk0 : k ≠ 0 := by
  intro h0
  rw [h0, abs_zero] at hka
  linarith
 have hkI : (k : ℂ) * I ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 hk0) Complex.I_ne_zero
 have him : ∀ u : ℂ, ((k : ℂ) * I * u).im = k * u.re := by
  intro u
  simp [mul_im, mul_re]
 have hre : ∀ u : ℂ, ((k : ℂ) * I * u).re = -(k * u.im) := by
  intro u
  simp [mul_im, mul_re]
 have hpos : ∀ u : ℂ, 0 ≤ u.re → u.re < 1 →
   0 < (exp ((k : ℂ) * I * u)).re := by
  intro u h0 h1
  rw [exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  rw [him]
  have h2 : |k * u.re| < π / 2 := by
   rw [abs_mul, hka, abs_of_nonneg h0]
   nlinarith [mul_pos hpi (sub_pos.2 h1)]
  exact ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2⟩
 have hG := strip_open (fun u : ℂ => h (exp ((k : ℂ) * I * u))) ε hε hε1
  (by
   intro u h0 h1
   have hm : DifferentiableAt ℂ (fun u : ℂ => exp ((k : ℂ) * I * u)) u := by
    fun_prop
   exact (hdat (exp ((k : ℂ) * I * u)) (hpos u h0 h1)).comp u hm)
  (fun u h0 h1 => hb _ (hpos u h0 h1))
  (by
   intro u hu
   have h1 : (k : ℂ) * I * u = ((-(k * u.im) : ℝ) : ℂ) := by
    apply Complex.ext
    ·rw [hre, ofReal_re]
    ·rw [him, hu, mul_zero, ofReal_im]
   show ‖h (exp ((k : ℂ) * I * u))‖ ≤ ε
   rw [h1, ← Complex.ofReal_exp]
   exact hr _ (Real.exp_pos _))
 obtain ⟨u, hu⟩ : ∃ u : ℂ, (k : ℂ) * I * u = log z :=
  ⟨((k : ℂ) * I)⁻¹ * log z, mul_inv_cancel_left₀ hkI _⟩
 have hu' : k * u.re = z.arg := by
  rw [← him, hu, log_im]
 have habs := hk _ hu'
 have hlt : |z.arg| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hzre]; exact hs))
 have hu0 : 0 ≤ u.re := by
  have h1 := abs_nonneg z.arg
  rw [habs] at h1
  by_contra hc
  nlinarith [mul_pos hpi (neg_pos.2 (not_le.1 hc))]
 have hu1 : u.re < 1 := by
  rw [habs] at hlt
  by_contra hc
  nlinarith [mul_nonneg hpi.le (sub_nonneg.2 (not_lt.1 hc))]
 have hmain : ‖h z‖ ≤ ε ^ ((1 - u.re) / 2) := by
  have h1 := hG u hu0 hu1
  simp only [hu, exp_log hz0] at h1
  exact h1
 refine hmain.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_)
 have hnorm : ‖z‖ ≤ s + |t| := by
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rw [hzre, hzim, abs_of_pos hs] at h1
  exact h1
 have hcos : s / ‖z‖ ≤ π / 2 - |z.arg| := by
  have h1 : Real.cos z.arg = s / ‖z‖ := by rw [Complex.cos_arg hz0, hzre]
  have h2 : Real.sin (π / 2 - |z.arg|) = s / ‖z‖ := by
   rw [Real.sin_pi_div_two_sub, Real.cos_abs, h1]
  rw [← h2]
  exact Real.sin_le (by linarith)
 have hq : s / (s + |t|) ≤ s / ‖z‖ :=
  div_le_div_of_nonneg_left hs.le (norm_pos_iff.2 hz0) hnorm
 have hq4 : s / (4 * (s + |t|)) = s / (s + |t|) / 4 := by
  rw [div_div, mul_comm]
 rw [hq4]
 rw [habs] at hcos
 nlinarith [mul_nonneg (sub_nonneg.2 Real.pi_le_four) (sub_nonneg.2 hu1.le)]

private theorem half_transfer (h : ℂ → X) (ψ : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
  (h1 : ∀ ζ : ℂ, 0 < ζ.re →
   DifferentiableAt ℂ h (ψ ζ) ∧ DifferentiableAt ℂ ψ ζ ∧ ‖h (ψ ζ)‖ ≤ 1)
  (h2 : ∀ x : ℝ, 0 < x → ‖h (ψ x)‖ ≤ ε) (ζ : ℂ) (hζ : 0 < ζ.re) (e : ℝ)
  (he : e ≤ ζ.re / (4 * (ζ.re + |ζ.im|))) : ‖h (ψ ζ)‖ ≤ ε ^ e := by
 have h3 := two_constants_half (fun ζ : ℂ => h (ψ ζ)) ε hε hε1
  (fun w hw => ((h1 w hw).1.comp w (h1 w hw).2.1).differentiableWithinAt)
  (fun w hw => (h1 w hw).2.2) h2 ζ.re ζ.im hζ
 simp only [Complex.re_add_im] at h3
 exact h3.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1 he)

private theorem exists_sqrt : ∃ S : ℂ → ℂ, ∀ x ∈ slitPlane,
  S x * S x = x ∧ 0 < (S x).re ∧ DifferentiableAt ℂ S x := by
 refine ⟨fun x => exp (log x / 2), fun x hx => ⟨?_, ?_, ?_⟩⟩
 ·show exp (log x / 2) * exp (log x / 2) = x
  rw [← Complex.exp_add, add_halves, exp_log (mem_slitPlane_iff_arg.1 hx).2]
 ·show 0 < (exp (log x / 2)).re
  have him : (log x / 2).im = x.arg / 2 := by
   have h2 : log x / 2 = log x / ((2 : ℝ) : ℂ) := by simp
   rw [h2, Complex.div_ofReal_im, log_im]
  have h3 : x.arg < π :=
   lt_of_le_of_ne (Complex.arg_le_pi x) (mem_slitPlane_iff_arg.1 hx).1
  have h4 := Complex.neg_pi_lt_arg x
  rw [exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  rw [him]
  constructor <;> linarith
 ·have hl : DifferentiableAt ℂ log x :=
   (Complex.hasStrictDerivAt_log hx).hasDerivAt.differentiableAt
  exact (hl.div_const 2).cexp

private theorem eq_of_mul_self (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) (h : a * a = b * b) :
  a = b := by
 rcases mul_self_eq_mul_self_iff.1 h with h1 | h1
 ·exact h1
 ·exfalso
  have h2 := congrArg re h1
  rw [Complex.neg_re] at h2
  linarith

private theorem seg_map (d : ℝ) (hd : 0 < d) : ∃ ψ : ℂ → ℂ,
  (∀ ζ : ℂ, 0 < ζ.re → 0 < (ψ ζ).re ∧ DifferentiableAt ℂ ψ ζ) ∧
  (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y ≤ d ∧ ψ x = y) ∧
  (∀ ζ : ℂ, 0 < ζ.re → ψ ζ * ψ ζ * (1 + ζ * ζ) = (d : ℂ) * d * (ζ * ζ)) := by
 obtain ⟨S, hS⟩ := exists_sqrt
 have hi : ∀ ζ : ℂ, 0 < ζ.re → 0 < (ζ⁻¹).re := fun ζ h => by
  rw [Complex.inv_re]
  exact div_pos h (normSq_pos.2 (ne0 ζ h))
 have hsl : ∀ ζ : ℂ, 0 < ζ.re → 1 + ζ⁻¹ * ζ⁻¹ ∈ slitPlane := by
  intro ζ hp
  have hp' := hi ζ hp
  rw [mem_slitPlane_iff]
  by_cases h : (ζ⁻¹).im = 0
  ·left
   rw [add_re, mul_re, h, one_re]
   nlinarith [mul_pos hp' hp']
  ·right
   rw [add_im, mul_im, one_im]
   intro h1
   exact mul_ne_zero hp'.ne' h (by linarith)
 refine ⟨fun ζ => (d : ℂ) * (S (1 + ζ⁻¹ * ζ⁻¹))⁻¹, fun ζ hζ => ?_, fun x hx => ?_,
  fun ζ hζ => ?_⟩
 ·obtain ⟨-, h2, h3⟩ := hS _ (hsl ζ hζ)
  constructor
  ·show 0 < ((d : ℂ) * (S (1 + ζ⁻¹ * ζ⁻¹))⁻¹).re
   rw [re_ofReal_mul]
   exact mul_pos hd (hi _ h2)
  ·have h4 : DifferentiableAt ℂ (fun ζ : ℂ => ζ⁻¹) ζ := differentiableAt_inv (ne0 ζ hζ)
   have hW : DifferentiableAt ℂ (fun ζ : ℂ => 1 + ζ⁻¹ * ζ⁻¹) ζ := (h4.fun_mul h4).const_add 1
   have hc : DifferentiableAt ℂ (fun ζ : ℂ => S (1 + ζ⁻¹ * ζ⁻¹)) ζ := h3.comp ζ hW
   exact (hc.fun_inv (ne0 _ h2)).const_mul (d : ℂ)
 ·obtain ⟨h1, h2, -⟩ := hS _ (hsl (x : ℂ) (by rw [ofReal_re]; exact hx))
  have hq : 0 ≤ x⁻¹ * x⁻¹ := mul_self_nonneg _
  have hρ := Real.mul_self_sqrt (by linarith : 0 ≤ 1 + x⁻¹ * x⁻¹)
  have hρ1 : 1 ≤ √(1 + x⁻¹ * x⁻¹) := Real.one_le_sqrt.2 (by linarith)
  have hρ0 : 0 < √(1 + x⁻¹ * x⁻¹) := by linarith
  have hSx : S (1 + (x : ℂ)⁻¹ * (x : ℂ)⁻¹) = ((√(1 + x⁻¹ * x⁻¹) : ℝ) : ℂ) := by
   apply eq_of_mul_self _ _ h2
   ·rw [ofReal_re]
    exact hρ0
   ·rw [h1, ← ofReal_mul, hρ]
    simp
  refine ⟨d * (√(1 + x⁻¹ * x⁻¹))⁻¹, mul_pos hd (inv_pos.2 hρ0),
   mul_le_of_le_one_right hd.le (inv_le_one_of_one_le₀ hρ1), ?_⟩
  show (d : ℂ) * (S (1 + (x : ℂ)⁻¹ * (x : ℂ)⁻¹))⁻¹ = _
  rw [hSx, ofReal_mul, Complex.ofReal_inv]
 ·obtain ⟨h1, h2, -⟩ := hS _ (hsl ζ hζ)
  have key : ∀ s j i : ℂ, s * s = 1 + i * i → ζ * i = 1 → s * j = 1 →
    (d : ℂ) * j * ((d : ℂ) * j) * (1 + ζ * ζ) = (d : ℂ) * d * (ζ * ζ) := by
   intro s j i a1 a2 a3
   linear_combination (d : ℂ) * d * (ζ * ζ * (s * j + 1)) * a3 -
    (d : ℂ) * d * (j * j * ζ * ζ) * a1 - (d : ℂ) * d * (j * j * (ζ * i + 1)) * a2
  exact key _ _ _ h1 (mul_inv_cancel₀ (ne0 ζ hζ)) (mul_inv_cancel₀ (ne0 _ h2))

/-- **Two constants, segment.** The same if the bound `ε` is known for `0 < x ≤ d` only. -/
theorem two_constants_segment : ∃ c : ℝ, 0 < c ∧ ∀ (h : ℂ → X) (ε d : ℝ), 0 < ε → ε ≤ 1 → 2 ≤ d → DifferentiableOn ℂ h {z | 0 < z.re} →
    (∀ z, 0 < z.re → ‖h z‖ ≤ 1) → (∀ x : ℝ, 0 < x → x ≤ d → ‖h x‖ ≤ ε) → ∀ t : ℝ, |t| ≤ d → ‖h (1 + t * Complex.I)‖ ≤ ε ^ (c / (1 + |t|)) := by
 refine ⟨1 / 12, by norm_num, ?_⟩
 intro h ε d hε hε1 hd2 hd hb hr t ht
 have hd0 : 0 < d := by linarith
 have hdd : 4 ≤ d * d := by nlinarith
 have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
 have hdat : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ h w :=
  fun w hw => (hd w hw).differentiableAt (hopen.mem_nhds hw)
 obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := seg_map d hd0
 obtain ⟨S, hS⟩ := exists_sqrt
 obtain ⟨z, hz⟩ : ∃ z : ℂ, z = 1 + (t : ℂ) * I := ⟨_, rfl⟩
 rw [← hz]
 have hzre : z.re = 1 := by rw [hz]; simp
 have hzim : z.im = t := by rw [hz]; simp
 have htt : t * t ≤ d * d := by
  rw [← abs_mul_abs_self t]
  exact mul_self_le_mul_self (abs_nonneg t) ht
 have hWr : ((d : ℂ) * d - z * z).re = d * d - 1 + t * t := by
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, hzre, hzim]
  ring
 have hWi : ((d : ℂ) * d - z * z).im = -(2 * t) := by
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, hzre, hzim]
  ring
 obtain ⟨hv, hp, -⟩ := hS ((d : ℂ) * d - z * z)
  (mem_slitPlane_iff.2 (Or.inl (by rw [hWr]; linarith [mul_self_nonneg t])))
 obtain ⟨v, hvS⟩ : ∃ v : ℂ, v = S ((d : ℂ) * d - z * z) := ⟨_, rfl⟩
 rw [← hvS] at hv hp
 have h1 := congrArg re hv
 have h2 := congrArg im hv
 rw [hWr, mul_re] at h1
 rw [hWi, mul_im] at h2
 have hpr : v.re * v.im = -t := by linarith
 have hA : v.re * (v.re + t * v.im) = v.re * v.re - t * t := by linear_combination t * hpr
 have hB : v.re * (t * v.re - v.im) = t * (v.re * v.re + 1) := by
  linear_combination (-1 : ℝ) * hpr
 have hpp : d * d - 1 + t * t ≤ v.re * v.re := by linarith [mul_self_nonneg v.im]
 have hA0 : 0 < v.re + t * v.im := by
  by_contra hc
  have h3 := mul_nonneg hp.le (neg_nonneg.2 (not_lt.1 hc))
  rw [mul_neg, hA] at h3
  linarith
 have hB1 : |t * v.re - v.im| ≤ 3 * |t| * (v.re + t * v.im) := by
  refine le_of_mul_le_mul_left ?_ hp
  have h4 : 0 < v.re * v.re + 1 := by linarith [mul_self_nonneg v.re]
  have h5 := congrArg abs hB
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos h4] at h5
  have h6 : v.re * (3 * |t| * (v.re + t * v.im)) = |t| * (3 * (v.re * v.re - t * t)) := by
   linear_combination (3 * |t|) * hA
  rw [h5, h6]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
 have hv0 := ne0 v hp
 have hN := normSq_pos.2 hv0
 obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = z / v := ⟨_, rfl⟩
 have hζr : ζ.re = (v.re + t * v.im) / normSq v := by
  rw [hζ, div_re, ← add_div, hzre, hzim, one_mul]
 have hζi : ζ.im = (t * v.re - v.im) / normSq v := by
  rw [hζ, div_im, ← sub_div, hzre, hzim, one_mul]
 have hζre : 0 < ζ.re := by
  rw [hζr]
  exact div_pos hA0 hN
 have hζb : |ζ.im| ≤ 3 * |t| * ζ.re := by
  rw [hζr, hζi, abs_div, abs_of_pos hN, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hB1 hN.le
 have hzv : ζ * v = z := by
  rw [hζ]
  exact div_mul_cancel₀ _ hv0
 have hζ0 := ne0 ζ hζre
 have hdc : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd0.ne'
 have hsum : z * z * (1 + ζ * ζ) = (d : ℂ) * d * (ζ * ζ) := by
  linear_combination ζ * ζ * hv - (ζ * v + z) * hzv
 have h1ne : 1 + ζ * ζ ≠ 0 := by
  intro h0
  rw [h0, mul_zero] at hsum
  exact mul_ne_zero (mul_ne_zero hdc hdc) (mul_ne_zero hζ0 hζ0) hsum.symm
 have hψz : ψ ζ = z := by
  apply eq_of_mul_self _ _ (hψ1 ζ hζre).1 (by rw [hzre]; norm_num)
  exact mul_right_cancel₀ h1ne ((hψ3 ζ hζre).trans hsum.symm)
 have hexp : (1 / 12 : ℝ) / (1 + |t|) ≤ ζ.re / (4 * (ζ.re + |ζ.im|)) := by
  have h3 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have h4 : 0 < 4 * (ζ.re + |ζ.im|) := by linarith [abs_nonneg ζ.im]
  rw [div_le_div_iff₀ h3 h4]
  linarith
 have hfin := half_transfer h ψ ε hε hε1
  (fun w hw => ⟨hdat _ (hψ1 w hw).1, (hψ1 w hw).2, hb _ (hψ1 w hw).1⟩)
  (by
   intro x hx
   obtain ⟨y, hy0, hyd, hy⟩ := hψ2 x hx
   rw [hy]
   exact hr y hy0 hyd)
  ζ hζre _ hexp
 rw [hψz] at hfin
 exact hfin

/-- **Two constants, strip.** An analytic function on the strip `|Re z| < a` that is bounded by one, and by `ε` on the real segment, is at most `ε ^ c` for `|Re z| ≤ a / 2` and
`|Im z| ≤ b a`. -/
theorem two_constants_strip (b : ℝ) (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (h : ℂ → X) (ε a : ℝ), 0 < ε → ε ≤ 1 → 0 < a →
    DifferentiableOn ℂ h {z | |z.re| < a} → (∀ z, |z.re| < a → ‖h z‖ ≤ 1) → (∀ x : ℝ, |x| < a → ‖h x‖ ≤ ε) →
    ∀ z : ℂ, |z.re| ≤ a / 2 → |z.im| ≤ b * a → ‖h z‖ ≤ ε ^ c := by
 have hpi := Real.pi_pos
 obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (b * (π / 2)) := ⟨_, rfl⟩
 have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
 have hM4 : 0 < 4 * (1 + M) := by linarith
 refine ⟨1 / (4 * (1 + M)), div_pos one_pos hM4, (div_le_one hM4).2 (by linarith), ?_⟩
 intro h ε a hε hε1 ha hd hbd hr z hz1 hz2
 have hopen : IsOpen {z : ℂ | |z.re| < a} := isOpen_lt continuous_re.abs continuous_const
 have hdat : ∀ w : ℂ, |w.re| < a → DifferentiableAt ℂ h w :=
  fun w hw => (hd w hw).differentiableAt (hopen.mem_nhds hw)
 obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 * a / π := ⟨_, rfl⟩
 have hm0 : 0 < m := by rw [hm]; exact div_pos (by linarith) hpi
 have hma : m * π = 2 * a := by rw [hm]; exact div_mul_cancel₀ _ hpi.ne'
 have hre : ∀ w : ℂ, ((m : ℂ) * (-I * log w)).re = m * w.arg := by
  intro w
  rw [re_ofReal_mul]
  simp [log_im]
 have hB : ∀ ζ : ℂ, 0 < ζ.re → ζ + I ≠ 0 := fun ζ h0 =>
  ne0 _ (by rw [add_re, I_re, add_zero]; exact h0)
 have hW : ∀ ζ : ℂ, 0 < ζ.re → 0 < ((1 + I * ζ) / (ζ + I)).re := by
  intro ζ h0
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 (hB ζ h0))
  simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, I_re, I_im]
  linarith
 have hS : ∀ w : ℂ, 0 < w.re → |m * w.arg| < a := by
  intro w h0
  have h1 := mul_lt_mul_of_pos_left (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h0)) hm0
  rw [abs_mul, abs_of_pos hm0]
  linarith
 obtain ⟨q, hq⟩ : ∃ q : ℂ, q = z / (m : ℂ) := ⟨_, rfl⟩
 have hmc : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm0.ne'
 have hqz : (m : ℂ) * q = z := by rw [hq]; field_simp
 have hq1 : m * q.re = z.re := by rw [← hqz, re_ofReal_mul]
 have hq2 : m * q.im = z.im := by rw [← hqz]; simp
 have hb1 : |q.re| ≤ π / 4 := by
  rw [← hq1, abs_mul, abs_of_pos hm0] at hz1
  exact le_of_mul_le_mul_left (by linarith) hm0
 have hb2 : |q.im| ≤ b * (π / 2) := by
  rw [← hq2, abs_mul, abs_of_pos hm0] at hz2
  refine le_of_mul_le_mul_left (hz2.trans (le_of_eq ?_)) hm0
  linear_combination (-(b / 2)) * hma
 obtain ⟨w, hw⟩ : ∃ w : ℂ, w = exp (I * q) := ⟨_, rfl⟩
 have hLr : (I * q).re = -q.im := by simp
 have hLi : (I * q).im = q.re := by simp
 obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.exp (-q.im) := ⟨_, rfl⟩
 have hR0 : 0 < R := by rw [hR]; exact Real.exp_pos _
 have hRM : R ≤ M := by
  rw [hR, hM]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hb2).1])
 have hRM1 : 1 ≤ R * M := by
  rw [hR, hM, ← Real.exp_add]
  exact Real.one_le_exp (by linarith [(abs_le.1 hb2).2])
 have hwr : w.re = R * Real.cos q.re := by rw [hw, exp_re, hLr, hLi, hR]
 have hwi : w.im = R * Real.sin q.re := by rw [hw, Complex.exp_im, hLr, hLi, hR]
 have hcos : 1 / 2 ≤ Real.cos q.re := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := q.re)
  have h2 : q.re ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (by linarith [Real.pi_le_four])
  linarith
 have hw2 : R ≤ 2 * w.re := by
  rw [hwr]
  nlinarith [mul_le_mul_of_nonneg_left hcos hR0.le]
 have hwR : w.re * w.re + w.im * w.im = R * R := by
  rw [hwr, hwi]
  linear_combination R * R * Real.sin_sq_add_cos_sq q.re
 have hD : w - I ≠ 0 := ne0 _ (by rw [sub_re, I_re]; linarith)
 have hN := normSq_pos.2 hD
 obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (1 - I * w) / (w - I) := ⟨_, rfl⟩
 have hζr : ζ.re = 2 * w.re / normSq (w - I) := by
  rw [hζ, div_re, ← add_div]
  congr 1
  simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im, I_re, I_im]
  ring
 have hζi : ζ.im = (1 - R * R) / normSq (w - I) := by
  rw [hζ, div_im, ← sub_div, ← hwR]
  congr 1
  simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im, I_re, I_im]
  ring
 have hζ0 : 0 < ζ.re := by
  rw [hζr]
  exact div_pos (by linarith) hN
 have hζ1 : |ζ.im| ≤ M * ζ.re := by
  rw [hζr, hζi, abs_div, abs_of_pos hN, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have h1 := mul_le_mul_of_nonneg_left hw2 hM0.le
  have h2 := mul_le_mul_of_nonneg_left hRM hR0.le
  have h3 := mul_pos hR0 hR0
  exact abs_le.2 ⟨by linarith, by linarith⟩
 have hWζ : (1 + I * ζ) / (ζ + I) = w := by
  have h1 : ζ * (w - I) = 1 - I * w := by rw [hζ]; exact div_mul_cancel₀ _ hD
  rw [div_eq_iff (hB ζ hζ0)]
  linear_combination (-1 : ℂ) * h1
 have hP : 0 < 4 * (ζ.re + |ζ.im|) := by linarith [abs_nonneg ζ.im]
 have hfin := half_transfer h (fun ζ => (m : ℂ) * (-I * log ((1 + I * ζ) / (ζ + I)))) ε hε hε1
  (by
   intro ζ h0
   have h1 : |((m : ℂ) * (-I * log ((1 + I * ζ) / (ζ + I)))).re| < a := by
    rw [hre]
    exact hS _ (hW ζ h0)
   refine ⟨hdat _ h1, ?_, hbd _ h1⟩
   have h2 : DifferentiableAt ℂ (fun ζ : ℂ => 1 + I * ζ) ζ := by fun_prop
   have h3 : DifferentiableAt ℂ (fun ζ : ℂ => ζ + I) ζ := by fun_prop
   have h4 : DifferentiableAt ℂ (fun ζ : ℂ => (1 + I * ζ) / (ζ + I)) ζ := h2.div h3 (hB ζ h0)
   exact ((h4.clog (mem_slitPlane_iff.2 (Or.inl (hW ζ h0)))).const_mul (-I)).const_mul (m : ℂ))
  (by
   intro x hx
   have h0 : 0 < (x : ℂ).re := by rw [ofReal_re]; exact hx
   have h1 : ‖(1 + I * (x : ℂ)) / ((x : ℂ) + I)‖ = 1 := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hB _ h0)), Complex.norm_def,
     Complex.norm_def]
    congr 1
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im,
     ofReal_re, ofReal_im, I_re, I_im]
    ring
   have h2 : (m : ℂ) * (-I * log ((1 + I * (x : ℂ)) / ((x : ℂ) + I))) =
     ((m * ((1 + I * (x : ℂ)) / ((x : ℂ) + I)).arg : ℝ) : ℂ) := by
    apply Complex.ext
    ·rw [hre, ofReal_re]
    ·rw [Complex.im_ofReal_mul, ofReal_im, neg_mul, Complex.neg_im, Complex.I_mul_im,
      Complex.log_re, h1, Real.log_one, neg_zero, mul_zero]
   show ‖h ((m : ℂ) * (-I * log ((1 + I * (x : ℂ)) / ((x : ℂ) + I))))‖ ≤ ε
   rw [h2]
   exact hr _ (hS _ (hW _ h0)))
  ζ hζ0 (1 / (4 * (1 + M))) (by
   rw [div_le_div_iff₀ hM4 hP]
   linarith)
 have hz : (m : ℂ) * (-I * log w) = z := by
  have h1 : -π < (I * q).im := by rw [hLi]; linarith [(abs_le.1 hb1).1]
  have h2 : (I * q).im ≤ π := by rw [hLi]; linarith [(abs_le.1 hb1).2]
  rw [hw, Complex.log_exp h1 h2]
  linear_combination hqz - (m : ℂ) * q * Complex.I_mul_I
 simp only [hWζ, hz] at hfin
 exact hfin

private theorem scale_mem (α x : ℝ) (hα : α ≠ 0) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
  α * x ∈ Set.uIcc 0 α ∧ (0 < x → x < 1 → α * x ∈ Set.Ioo (min 0 α) (max 0 α)) := by
 rcases lt_or_gt_of_ne hα with h | h
 ·have a := mul_nonneg (neg_pos.2 h).le h0
  have b := mul_nonneg (neg_pos.2 h).le (sub_nonneg.2 h1)
  rw [Set.uIcc_of_ge h.le, min_eq_right h.le, max_eq_left h.le]
  exact ⟨⟨by linarith, by linarith⟩, fun p q =>
   ⟨by linarith [mul_pos (neg_pos.2 h) (sub_pos.2 q)], by linarith [mul_pos (neg_pos.2 h) p]⟩⟩
 ·have b := mul_nonneg h.le (sub_nonneg.2 h1)
  rw [Set.uIcc_of_le h.le, min_eq_left h.le, max_eq_right h.le]
  exact ⟨⟨mul_nonneg h.le h0, by linarith⟩, fun p q =>
   ⟨mul_pos h p, by linarith [mul_pos h (sub_pos.2 q)]⟩⟩

private theorem zero_end (G : ℂ → X) (C : ℝ)
  (hd : ∀ z : ℂ, 0 < z.re → z.re < 1 → DifferentiableAt ℂ G z)
  (hc : ContinuousOn G {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1})
  (hC : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖G z‖ ≤ C)
  (hA : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ 0) : G (1 : ℝ) = 0 := by
 have hI : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT zero_lt_one
 have ht : Tendsto (fun r : ℝ => (r : ℂ)) (nhdsWithin 1 (Set.Iio 1))
   (nhdsWithin ((1 : ℝ) : ℂ) {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}) := by
  refine tendsto_nhdsWithin_iff.2
   ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [hI] with r hr
  exact ⟨hr.1.le, hr.2.le⟩
 refine tendsto_nhds_unique ((hc (1 : ℝ) (by simp)).tendsto.comp ht)
  (Tendsto.congr' ?_ tendsto_const_nhds)
 filter_upwards [hI] with r hr
 have h2 := three01 G 0 C C hd hc hC hA (fun w hw => hC w (by rw [hw]; simp) hw.le) (r : ℂ)
  hr.1.le hr.2.le
 rw [ofReal_re, Real.zero_rpow (sub_pos.2 hr.2).ne', zero_mul] at h2
 exact (norm_le_zero_iff.1 h2).symm

end

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

variable (V : UGroup X)

omit [CompleteSpace X] in
theorem UGroup.inner_op (s : ℝ) (x y : X) : ⟪V.op s x, V.op s y⟫_ℂ = ⟪x, y⟫_ℂ :=
 LinearIsometry.inner_map_map (⟨(V.op s : X →ₗ[ℂ] X), V.norm s⟩ : X →ₗᵢ[ℂ] X) x y

omit [CompleteSpace X] in
theorem UGroup.op_add (s t : ℝ) (x : X) : V.op (s + t) x = V.op s (V.op t x) := by
 rw [V.add]; rfl

omit [CompleteSpace X] in
theorem UGroup.op_zero (x : X) : V.op 0 x = x := by rw [V.zero]; rfl

/-- [Stone]: the spectral measure of a vector. -/
theorem UGroup.exists_spectral (u : X) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, ⟪u, V.op t u⟫_ℂ = ∫ k, Complex.exp (Complex.I * (t * k : ℝ)) ∂μ :=
 StripBochner.bochner_orbit (fun t => V.op t u) (V.cont u) (fun t => ⟪u, V.op t u⟫_ℂ) fun s t => by
  rw [V.op_add, V.inner_op]

theorem UGroup.exists_orbit (u : X) : ∃ μ : Measure ℝ, StripGauss.Orbit (fun t => V.op t u) μ := by
 obtain ⟨μ, h1, h2⟩ := V.exists_spectral u
 refine ⟨μ, V.cont u, h1, fun s t => ?_⟩
 have h3 : V.op t u = V.op s (V.op (t - s) u) := by rw [← V.op_add, add_sub_cancel]
 rw [h3, V.inner_op, h2]

theorem UGroup.expAt_unique (α : ℝ) (u v v' : X) (h : V.ExpAt α u v) (h' : V.ExpAt α u v') : v = v' := by
 obtain ⟨F, hc, hd, ⟨C, hC⟩, hU, hF⟩ := h
 obtain ⟨F', hc', hd', ⟨C', hC'⟩, hU', hF'⟩ := h'
 by_cases hα : α = 0
 ·have h1 := (hU 0).trans (hU' 0).symm
  rw [ofReal_zero, zero_mul] at h1
  rw [hα, ofReal_zero] at hF hF'
  rw [← hF, ← hF', h1]
 have hm : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ((α : ℂ) * w).re ∈ Set.uIcc 0 α := fun w a b => by
  rw [re_ofReal_mul]; exact (scale_mem α w.re hα a b).1
 have hL : Continuous (fun w : ℂ => (α : ℂ) * w) := by fun_prop
 have hop : IsOpen {z : ℂ | z.re ∈ Set.Ioo (min 0 α) (max 0 α)} :=
  isOpen_Ioo.preimage continuous_re
 have h := zero_end (fun w : ℂ => F ((α : ℂ) * w) - F' ((α : ℂ) * w)) (C + C')
  (fun w a b => by
   have h1 : ((α : ℂ) * w).re ∈ Set.Ioo (min 0 α) (max 0 α) := by
    rw [re_ofReal_mul]; exact (scale_mem α w.re hα a.le b.le).2 a b
   have h2 : DifferentiableAt ℂ (fun w : ℂ => (α : ℂ) * w) w := by fun_prop
   have h3 := ((hd.sub hd') ((α : ℂ) * w) h1).differentiableAt (hop.mem_nhds h1)
   exact h3.comp w h2)
  ((hc.sub hc').comp hL.continuousOn fun w hw => hm w hw.1 hw.2)
  (fun w a b => (norm_sub_le _ _).trans (add_le_add (hC _ (hm w a b)) (hC' _ (hm w a b))))
  (fun w hw => by
   have h1 : (α : ℂ) * w = ((α * w.im : ℝ) : ℂ) * I :=
    Complex.ext (by simp [hw]) (by simp)
   refine le_of_eq (?_ : ‖F ((α : ℂ) * w) - F' ((α : ℂ) * w)‖ = 0)
   rw [h1, hU, hU', sub_self, norm_zero])
 simp only [ofReal_one, mul_one, hF, hF'] at h
 exact sub_eq_zero.1 h

theorem UGroup.expAt_add (α : ℝ) (u v u' v' : X) (h : V.ExpAt α u v) (h' : V.ExpAt α u' v') : V.ExpAt α (u + u') (v + v') := by
 obtain ⟨F, hFc, hFd, ⟨C, hC⟩, hU, hF⟩ := h
 obtain ⟨F', hFc', hFd', ⟨C', hC'⟩, hU', hF'⟩ := h'
 refine ⟨fun z => F z + F' z, hFc.add hFc', hFd.add hFd', ⟨C + C', fun z hz =>
  (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))⟩, fun t => ?_, ?_⟩
 ·simp only [hU, hU', map_add]
 ·simp only [hF, hF']

theorem UGroup.expAt_smul (α : ℝ) (c : ℂ) (u v : X) (h : V.ExpAt α u v) : V.ExpAt α (c • u) (c • v) := by
 obtain ⟨F, hFc, hFd, ⟨C, hC⟩, hU, hF⟩ := h
 refine ⟨fun z => c • F z, hFc.const_smul c, hFd.const_smul c, ⟨‖c‖ * C, fun z hz => ?_⟩,
  fun t => ?_, ?_⟩
 ·show ‖c • F z‖ ≤ ‖c‖ * C
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)
 ·simp only [hU, map_smul]
 ·simp only [hF]

/-- The bounded operator `e^{zK - aK²/2}`. -/
noncomputable def UGroup.meanL (a : ℝ) (ha : 0 < a) (z : ℂ) : X →L[ℂ] X :=
 LinearMap.mkContinuous
  { toFun := fun u => StripGauss.mean (fun t => V.op t u) a z
    map_add' := fun u w => by
     obtain ⟨μ, h1⟩ := V.exists_orbit u
     obtain ⟨μ', h2⟩ := V.exists_orbit w
     rw [StripGauss.mean, StripGauss.mean, StripGauss.mean, ← integral_add (h1.integrable (StripGauss.gauss_integrable ha z)) (h2.integrable (StripGauss.gauss_integrable ha z))]
     exact integral_congr_ae (Eventually.of_forall fun s => by simp only [map_add, smul_add])
    map_smul' := fun c u => by
     rw [StripGauss.mean, StripGauss.mean, RingHom.id_apply, ← integral_smul]
     exact integral_congr_ae (Eventually.of_forall fun s => by simp only [map_smul]; exact smul_comm _ _ _) }
  (Real.exp (z.re ^ 2 / (2 * a))) fun u => by
   obtain ⟨μ, h1⟩ := V.exists_orbit u
   have h2 := h1.norm_mean_le ha z
   rwa [V.norm] at h2

theorem UGroup.meanL_apply (a : ℝ) (ha : 0 < a) (z : ℂ) (u : X) : V.meanL a ha z u = StripGauss.mean (fun t => V.op t u) a z := rfl

theorem UGroup.norm_meanL_zero (a : ℝ) (ha : 0 < a) (u : X) : ‖V.meanL a ha 0 u‖ ≤ ‖u‖ := by
 obtain ⟨μ, h1⟩ := V.exists_orbit u
 have h2 := h1.norm_mean_le ha 0
 rwa [V.norm, zero_re, zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul] at h2

theorem UGroup.op_meanL (a : ℝ) (ha : 0 < a) (t : ℝ) (u : X) : V.op t (V.meanL a ha 0 u) = ∫ s, StripGauss.gauss a 0 s • V.op (s + t) u := by
 obtain ⟨μ, h1⟩ := V.exists_orbit u
 rw [V.meanL_apply, StripGauss.mean, ← ContinuousLinearMap.integral_comp_comm _ (h1.integrable (StripGauss.gauss_integrable ha 0))]
 exact integral_congr_ae (Eventually.of_forall fun s => by simp only [map_smul]; rw [← V.op_add, add_comm])

theorem UGroup.meanL_axis (a : ℝ) (ha : 0 < a) (t : ℝ) (u : X) : V.meanL a ha (t * Complex.I) u = V.op t (V.meanL a ha 0 u) := by
 rw [V.op_meanL, V.meanL_apply, StripGauss.mean, ← integral_sub_right_eq_self (fun s => StripGauss.gauss a 0 s • V.op (s + t) u) t]
 exact integral_congr_ae (Eventually.of_forall fun s => by simp only [sub_add_cancel, StripGauss.gauss_axis])

theorem UGroup.meanL_op (a : ℝ) (ha : 0 < a) (t : ℝ) (u : X) : V.meanL a ha 0 (V.op t u) = V.op t (V.meanL a ha 0 u) := by
 rw [V.op_meanL, V.meanL_apply, StripGauss.mean]
 exact integral_congr_ae (Eventually.of_forall fun s => by simp only [V.op_add])

theorem UGroup.meanL_symm (a : ℝ) (ha : 0 < a) (x y : X) : ⟪V.meanL a ha 0 x, y⟫_ℂ = ⟪x, V.meanL a ha 0 y⟫_ℂ := by
 obtain ⟨μ, h1⟩ := V.exists_orbit x
 obtain ⟨μ', h2⟩ := V.exists_orbit y
 have g1 := StripGauss.gauss_integrable ha 0
 rw [← inner_conj_symm (𝕜 := ℂ), V.meanL_apply, V.meanL_apply, StripGauss.mean, StripGauss.mean, ← integral_inner (𝕜 := ℂ) (h1.integrable g1),
  ← integral_inner (𝕜 := ℂ) (h2.integrable g1), ← integral_conj, ← integral_neg_eq_self (fun s => ⟪x, StripGauss.gauss a 0 s • V.op s y⟫_ℂ)]
 refine integral_congr_ae (Eventually.of_forall fun s => ?_)
 simp only
 rw [inner_smul_right, inner_smul_right, map_mul, inner_conj_symm, StripGauss.gauss_zero, StripGauss.gauss_zero, Complex.conj_ofReal, neg_sq]
 congr 1
 rw [← V.inner_op s x, ← V.op_add, add_neg_cancel, V.op_zero]

/-- The Gaussian mean moves the value at `α` to the vector `u`. -/
theorem UGroup.ExpAt.mean {V : UGroup X} {α : ℝ} {u v : X} (h : V.ExpAt α u v) {a : ℝ} (ha : 0 < a) : V.meanL a ha α u = V.meanL a ha 0 v := by
 obtain ⟨F, hc, hd, ⟨C, hC⟩, hU, hF⟩ := h
 obtain ⟨μ, h1⟩ := V.exists_orbit u
 refine V.expAt_unique α (V.meanL a ha 0 u) _ _
  ⟨fun z => V.meanL a ha z u, (h1.mean_differentiable ha).continuous.continuousOn, (h1.mean_differentiable ha).differentiableOn, ⟨Real.exp (α ^ 2 / (2 * a)) * ‖u‖, fun z hz => ?_⟩,
   fun t => V.meanL_axis a ha t u, rfl⟩
  ⟨fun z => V.meanL a ha 0 (F z), (V.meanL a ha 0).continuous.comp_continuousOn hc, (V.meanL a ha 0).differentiable.comp_differentiableOn hd,
   ⟨C, fun z hz => (V.norm_meanL_zero a ha _).trans (hC z hz)⟩, fun t => ?_, ?_⟩
 ·have h2 := h1.norm_mean_le ha z
  rw [V.norm] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))) (norm_nonneg _))
  rcases Set.mem_uIcc.1 hz with h3 | h3 <;> nlinarith [h3.1, h3.2]
 ·simp only [hU, V.meanL_op]
 ·simp only [hF]

/-- The exponential moments of the spectral measure. -/
theorem UGroup.ExpAt.moment {V : UGroup X} {α : ℝ} {u v : X} (h : V.ExpAt α u v) {μ : Measure ℝ} (hμ : StripGauss.Orbit (fun t => V.op t u) μ) :
  Integrable (fun k => Real.exp (2 * α * k)) μ ∧ ∫ k, Real.exp (2 * α * k) ∂μ ≤ ‖v‖ ^ 2 := by
 have := hμ.fin
 refine StripGauss.moment μ α _ fun n => ?_
 have h1 := hμ.norm_gauss (StripGauss.eps_pos n) α
 rw [ofReal_re] at h1
 rw [← h1, ← V.meanL_apply _ (StripGauss.eps_pos n), h.mean]
 exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_meanL_zero _ _ _) 2

/-- The operator `e^{αK}` is closed, also for weak limits: a bounded sequence of values is enough. -/
theorem UGroup.expAt_closed (α C : ℝ) (u v : ℕ → X) (u₀ : X) (h : ∀ n, V.ExpAt α (u n) (v n)) (hu : Tendsto u atTop (nhds u₀)) (hv : ∀ n, ‖v n‖ ≤ C) :
    ∃ v₀, V.ExpAt α u₀ v₀ ∧ ‖v₀‖ ≤ C ∧ ∀ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ⟪x, v (φ n)⟫_ℂ) atTop (nhds ⟪x, v₀⟫_ℂ) := by
 have hC : 0 ≤ C := (norm_nonneg _).trans (hv 0)
 obtain ⟨μ, hμ⟩ := V.exists_orbit u₀
 have := hμ.fin
 have hlim : ∀ j, Tendsto (fun n => V.meanL _ (StripGauss.eps_pos j) α (u n)) atTop (nhds (V.meanL _ (StripGauss.eps_pos j) α u₀)) := fun j =>
  ((V.meanL _ (StripGauss.eps_pos j) α).continuous.tendsto u₀).comp hu
 have hb : ∀ j, ‖V.meanL _ (StripGauss.eps_pos j) α u₀‖ ≤ C := fun j =>
  le_of_tendsto (hlim j).norm (Eventually.of_forall fun n => by
   rw [(h n).mean]; exact (V.norm_meanL_zero _ _ _).trans (hv n))
 obtain ⟨I1, M1⟩ := StripGauss.moment μ α (C ^ 2) fun j => by
  have h1 := hμ.norm_gauss (StripGauss.eps_pos j) α
  rw [ofReal_re] at h1
  rw [← h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
 have I0 : Integrable (fun k : ℝ => Real.exp (2 * 0 * k)) μ := by simp
 have M0 : ∫ k, Real.exp (2 * 0 * k) ∂μ ≤ (max C ‖u₀‖) ^ 2 := by
  have h1 := hμ.norm_sq 0
  rw [V.norm] at h1
  have h2 : ∫ k, Real.exp (2 * 0 * k) ∂μ = μ.real Set.univ := by simp
  rw [h2, ← h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
 have M1' : ∫ k, Real.exp (2 * α * k) ∂μ ≤ (max C ‖u₀‖) ^ 2 := M1.trans (pow_le_pow_left₀ hC (le_max_left _ _) 2)
 have hp : Integrable (fun k : ℝ => Real.exp (2 * min 0 α * k)) μ ∧ ∫ k, Real.exp (2 * min 0 α * k) ∂μ ≤ (max C ‖u₀‖) ^ 2 := by
  rcases min_choice 0 α with h1 | h1 <;> rw [h1]
  exacts [⟨I0, M0⟩, ⟨I1, M1'⟩]
 have hq : Integrable (fun k : ℝ => Real.exp (2 * max 0 α * k)) μ ∧ ∫ k, Real.exp (2 * max 0 α * k) ∂μ ≤ (max C ‖u₀‖) ^ 2 := by
  rcases max_choice 0 α with h1 | h1 <;> rw [h1]
  exacts [⟨I0, M0⟩, ⟨I1, M1'⟩]
 obtain ⟨F, hc, hd, hF, hU⟩ := hμ.strip (min_le_left 0 α) (le_max_left 0 α) hp.1 hq.1 (hC.trans (le_max_left _ _)) hp.2 hq.2
 have hE : V.ExpAt α u₀ (F α) := ⟨F, hc, hd, ⟨_, hF⟩, hU, rfl⟩
 have hw : ∀ x, Tendsto (fun n => ⟪x, v n⟫_ℂ) atTop (nhds ⟪x, F α⟫_ℂ) := by
  intro x
  have e1 : ∀ j, Tendsto (fun n => ⟪V.meanL _ (StripGauss.eps_pos j) 0 x, v n⟫_ℂ) atTop (nhds ⟪V.meanL _ (StripGauss.eps_pos j) 0 x, F α⟫_ℂ) := fun j => by
   simp_rw [V.meanL_symm, ← (h _).mean, ← hE.mean]
   exact tendsto_const_nhds.inner (hlim j)
  obtain ⟨μ', hμ'⟩ := V.exists_orbit x
  have e2 : Tendsto (fun j => ‖x - V.meanL _ (StripGauss.eps_pos j) 0 x‖ * (C + ‖F α‖)) atTop (nhds 0) := by
   have h1 := hμ'.mean_axis_lim 0
   rw [V.op_zero, ofReal_zero, zero_mul] at h1
   simp only [V.meanL_apply]
   simpa using ((h1.const_sub x).norm).mul_const (C + ‖F α‖)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := (e2.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (e1 j) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 : ⟪x, v n⟫_ℂ - ⟪x, F α⟫_ℂ = ⟪x - V.meanL _ (StripGauss.eps_pos j) 0 x, v n - F α⟫_ℂ +
    (⟪V.meanL _ (StripGauss.eps_pos j) 0 x, v n⟫_ℂ - ⟪V.meanL _ (StripGauss.eps_pos j) 0 x, F α⟫_ℂ) := by
   simp only [inner_sub_left, inner_sub_right]; ring
  have h3 : ‖⟪x - V.meanL _ (StripGauss.eps_pos j) 0 x, v n - F α⟫_ℂ‖ ≤ ‖x - V.meanL _ (StripGauss.eps_pos j) 0 x‖ * (C + ‖F α‖) :=
   (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hv n])) (norm_nonneg _))
  rw [h2]
  exact (norm_add_le _ _).trans_lt (by linarith)
 refine ⟨F α, hE, ?_, fun x => ⟨id, strictMono_id, hw x⟩⟩
 have h1 : ‖F α‖ * ‖F α‖ ≤ ‖F α‖ * C := by
  have h2 := le_of_tendsto (hw (F α)).norm (Eventually.of_forall fun n =>
   (norm_inner_le_norm (𝕜 := ℂ) (F α) (v n)).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)))
  rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
 rcases (norm_nonneg (F α)).eq_or_lt with h3 | h3
 ·rw [← h3]; exact hC
 ·exact le_of_mul_le_mul_left h1 h3

/-- If `u` is in the domains for `α` and `-α`, there is one analytic function on the strip `|Re z| < α`, bounded by the larger one of the norms. -/
theorem UGroup.expAt_strip (α C : ℝ) (hα : 0 < α) (u v v' : X) (h : V.ExpAt α u v) (h' : V.ExpAt (-α) u v') (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) (hu : ‖u‖ ≤ C) :
    ∃ F : ℂ → X, ContinuousOn F {z | |z.re| ≤ α} ∧ DifferentiableOn ℂ F {z | |z.re| < α} ∧ (∀ z, |z.re| ≤ α → ‖F z‖ ≤ C) ∧ (∀ t : ℝ, F (t * Complex.I) = V.op t u) ∧
      F α = v ∧ F (-α) = v' ∧ ∀ x : ℝ, |x| ≤ α → V.ExpAt x u (F x) := by
 have hC : 0 ≤ C := (norm_nonneg _).trans hv
 obtain ⟨μ, hμ⟩ := V.exists_orbit u
 obtain ⟨I1, M1⟩ := h.moment hμ
 obtain ⟨I2, M2⟩ := h'.moment hμ
 obtain ⟨F, hc, hd, hF, hU⟩ := hμ.strip (neg_nonpos.2 hα.le) hα.le I2 I1 hC
  (M2.trans (pow_le_pow_left₀ (norm_nonneg _) hv' 2)) (M1.trans (pow_le_pow_left₀ (norm_nonneg _) hv 2))
 have hE : ∀ x : ℝ, |x| ≤ α → V.ExpAt x u (F x) := fun x hx => by
  have hx' := abs_le.1 hx
  have h0 : (0 : ℝ) ∈ Set.Icc (-α) α := ⟨neg_nonpos.2 hα.le, hα.le⟩
  have s1 : Set.uIcc 0 x ⊆ Set.Icc (-α) α := Set.uIcc_subset_Icc h0 hx'
  exact ⟨F, hc.mono fun z hz => s1 hz, hd.mono fun z hz => Set.Ioo_subset_Ioo (le_min h0.1 hx'.1) (max_le h0.2 hx'.2) hz,
   ⟨C, fun z hz => hF z (s1 hz)⟩, hU, rfl⟩
 have h1 := V.expAt_unique α u _ _ (hE α (abs_of_pos hα).le) h
 have h2 := V.expAt_unique (-α) u _ _ (hE (-α) (by rw [abs_neg, abs_of_pos hα])) h'
 rw [Complex.ofReal_neg] at h2
 exact ⟨F, hc.mono fun z hz => abs_le.1 hz, hd.mono fun z hz => abs_lt.1 hz, fun z hz => hF z (abs_le.1 hz), hU, h1, h2, hE⟩

/-- Exponential tails: a smooth function of `K` that is one on `[-r, r]` changes `u` by at most `2 C B e^{-α r}`, where `B` bounds the function minus one. Here `χ(K) = ∫ g(t) V(t) dt` with
`χ(k) = ∫ g(t) e^{itk} dt`. -/
theorem UGroup.expAt_tail (α C r B : ℝ) (hα : 0 < α) (u v v' : X) (h : V.ExpAt α u v) (h' : V.ExpAt (-α) u v') (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C)
    (g : ℝ → ℂ) (hg : Integrable g) (h1 : ∀ k : ℝ, |k| ≤ r → ∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ)) = 1)
    (hB : ∀ k : ℝ, ‖(∫ t, g t * Complex.exp (Complex.I * (t * k : ℝ))) - 1‖ ≤ B) :
    ‖(∫ t, g t • V.op t u) - u‖ ≤ 2 * C * B * Real.exp (-(α * r)) := by
 have hC : 0 ≤ C := (norm_nonneg _).trans hv
 have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
 obtain ⟨μ, hμ⟩ := V.exists_orbit u
 obtain ⟨I1, M1⟩ := h.moment hμ
 obtain ⟨I2, M2⟩ := h'.moment hμ
 have M1' := M1.trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)
 have M2' := M2.trans (pow_le_pow_left₀ (norm_nonneg _) hv' 2)
 have h2 := hμ.norm_mean_sub hg 0
 rw [V.op_zero] at h2
 refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
 rw [h2]
 have h3 : ∀ k : ℝ, ‖StripGauss.hat g k - Complex.exp (Complex.I * ((0 : ℝ) * k : ℝ))‖ ^ 2 ≤
   B ^ 2 * Real.exp (-(2 * α * r)) * (Real.exp (2 * α * k) + Real.exp (2 * -α * k)) := fun k => by
  rw [zero_mul, ofReal_zero, mul_zero, Complex.exp_zero]
  rcases le_or_gt |k| r with hk | hk
  ·have h4 : StripGauss.hat g k = 1 := h1 k hk
   rw [h4, sub_self, norm_zero, zero_pow two_ne_zero]
   positivity
  ·have h4 : ‖StripGauss.hat g k - 1‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB k) 2
   have h5 : 1 ≤ Real.exp (-(2 * α * r)) * (Real.exp (2 * α * k) + Real.exp (2 * -α * k)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases lt_abs.1 hk with h6 | h6
    ·have h7 : 1 ≤ Real.exp (-(2 * α * r) + 2 * α * k) := Real.one_le_exp (by nlinarith)
     linarith [Real.exp_pos (-(2 * α * r) + 2 * -α * k)]
    ·have h7 : 1 ≤ Real.exp (-(2 * α * r) + 2 * -α * k) := Real.one_le_exp (by nlinarith)
     linarith [Real.exp_pos (-(2 * α * r) + 2 * α * k)]
   rw [mul_assoc]
   exact h4.trans (le_mul_of_one_le_right (sq_nonneg B) h5)
 calc ∫ k, ‖StripGauss.hat g k - Complex.exp (Complex.I * ((0 : ℝ) * k : ℝ))‖ ^ 2 ∂μ
     ≤ ∫ k, B ^ 2 * Real.exp (-(2 * α * r)) * (Real.exp (2 * α * k) + Real.exp (2 * -α * k)) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun k => sq_nonneg _) ((I1.add I2).const_mul _) (Eventually.of_forall h3)
   _ = B ^ 2 * Real.exp (-(2 * α * r)) * (∫ k, Real.exp (2 * α * k) ∂μ + ∫ k, Real.exp (2 * -α * k) ∂μ) := by
      rw [integral_const_mul, integral_add I1 I2]
   _ ≤ B ^ 2 * Real.exp (-(2 * α * r)) * (C ^ 2 + C ^ 2) := mul_le_mul_of_nonneg_left (add_le_add M1' M2') (by positivity)
   _ ≤ (2 * C * B * Real.exp (-(α * r))) ^ 2 := by
      have h4 : Real.exp (-(2 * α * r)) = Real.exp (-(α * r)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h4]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg C)) (sq_nonneg (Real.exp (-(α * r))))]

end

end IsingCompleteness
