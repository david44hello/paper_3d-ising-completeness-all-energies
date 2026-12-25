-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
public import IsingCompleteness.Defs.Graf

/-!
# Tools for `Graf2`: the noise as a density, the mean over the noise as a convolution

`cv T J F v` is the mean of `F (h + v)` over the noise `h`; it is smooth in `v` for every locally integrable `F`.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open MeasureTheory

noncomputable section
open Finset
local notation "O" => (⊤ : ℕ∞)
theorem pne {I : Type} [Fintype I] [DecidableEq I] : Nonempty (Part I) := ⟨⊥⟩
attribute [local instance] pne
section
variable (T : Noise) (J : Type) [Fintype J]
lemma dz {x : ℝ} (h : ¬ |x| < 1) : T.den x = 0 :=
 le_antisymm (not_lt.1 fun h' => h ((T.pos x).1 h')) (T.nonneg x)
lemma di : Integrable T.den := by
 refine T.smooth.continuous.integrable_of_hasCompactSupport ?_
 refine HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc fun x hx => dz T fun h => hx ?_
 exact abs_le.1 h.le
theorem lpr : IsProbabilityMeasure T.law := ⟨by
 rw [Noise.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
  ← ofReal_integral_eq_lintegral_ofReal (di T) (ae_of_all _ T.nonneg), T.mass, ENNReal.ofReal_one]⟩
attribute [local instance] lpr
/-- The law of the noise. -/
abbrev pm : Measure (J → ℝ) := Measure.pi fun _ : J => T.law
/-- Its density. -/
def ro (h : J → ℝ) : ℝ := ∏ C, T.den (h C)
lemma rnn (h : J → ℝ) : 0 ≤ ro T J h := prod_nonneg fun C _ => T.nonneg (h C)
lemma rz {h : J → ℝ} {C : J} (hC : ¬ |h C| < 1) : ro T J h = 0 :=
 prod_eq_zero (mem_univ C) (dz T hC)
lemma rsm : ContDiff ℝ O (ro T J) := by
 change ContDiff ℝ O (fun h : J → ℝ => ∏ C, T.den (h C))
 exact contDiff_prod fun C _ => T.smooth.comp (contDiff_apply ℝ (fun _ : J => ℝ) C)
lemma rsu : HasCompactSupport (ro T J) := by
 refine HasCompactSupport.intro (K := Set.univ.pi fun _ : J => Set.Icc (-1 : ℝ) 1)
  (isCompact_univ_pi fun _ => isCompact_Icc) fun h hh => ?_
 by_contra hne
 refine hh (Set.mem_univ_pi.2 fun C => ?_)
 have h1 : |h C| < 1 := not_not.1 fun hC => hne (rz T J hC)
 exact abs_le.1 h1.le
lemma rme : Measurable fun h : J → ℝ => ENNReal.ofReal (ro T J h) :=
 (rsm T J).continuous.measurable.ennreal_ofReal
lemma pil : pm T J = (volume : Measure (J → ℝ)).withDensity fun h => ENNReal.ofReal (ro T J h) := by
 refine Measure.pi_eq fun s hs => ?_
 have h1 : ∀ i, T.law (s i) = ENNReal.ofReal (∫ x in s i, T.den x) := fun i => by
  rw [Noise.law, withDensity_apply _ (hs i),
   ofReal_integral_eq_lintegral_ofReal (di T).integrableOn (ae_of_all _ T.nonneg)]
 have h2 : (volume : Measure (J → ℝ)).restrict (Set.univ.pi s) = Measure.pi fun i => volume.restrict (s i) := by
  rw [volume_pi]; exact Measure.restrict_pi_pi _ s
 have hI := (rsm T J).continuous.integrable_of_hasCompactSupport (μ := volume) (rsu T J)
 rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
  ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ (rnn T J)), h2]
 simp only [h1]
 rw [← ENNReal.ofReal_prod_of_nonneg (f := fun i => ∫ x in s i, T.den x) fun i _ => integral_nonneg T.nonneg]
 exact congrArg ENNReal.ofReal (integral_fintype_prod_eq_prod fun _ : J => T.den)
lemma aes : ∀ᵐ h ∂(pm T J), ∀ C, |h C| < 1 := by
 rw [pil T J]; refine (ae_withDensity_iff (rme T J)).2 (ae_of_all _ fun h hh C => ?_)
 by_contra hC
 exact hh (by rw [rz T J hC, ENNReal.ofReal_zero])
/-- The mean of `F (h + v)` over the noise `h`, as a convolution. -/
def cv (F : (J → ℝ) → ℝ) : (J → ℝ) → ℝ :=
 convolution F (ro T J) (ContinuousLinearMap.mul ℝ ℝ) volume
lemma ipi (F : (J → ℝ) → ℝ) (v : J → ℝ) :
  ∫ h, F (h+v) ∂(pm T J) = cv T J F v := by
 unfold cv
 rw [pil T J, integral_withDensity_eq_integral_toReal_smul (rme T J)
  (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), convolution_mul]
 have key := integral_add_right_eq_self (μ := (volume : Measure (J → ℝ))) (fun t => F t*ro T J (v - t)) v
 refine Eq.trans (integral_congr_ae (ae_of_all _ fun h => ?_)) key
 have e : ro T J (v - (h+v)) = ro T J h := prod_congr rfl fun C _ => by
  have e1 : (v - (h+v)) C = -(h C) := by simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e1, T.even]
 change (ENNReal.ofReal (ro T J h)).toReal • F (h+v) = F (h+v)*ro T J (v - (h+v))
 rw [e, ENNReal.toReal_ofReal (rnn T J h), smul_eq_mul, mul_comm]
/-- The mean over the noise is smooth in the shift. -/
lemma cvs (F : (J → ℝ) → ℝ) (hF : LocallyIntegrable F volume) : ContDiff ℝ O (cv T J F) :=
 (rsu T J).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hF (rsm T J)
end
/-- The set where `a` has the largest value. -/
def win {A X : Type} (f : A → X → ℝ) (a : A) : Set X := {u | ∀ b, b ≠ a → f b u < f a u}
lemma mwi {A X : Type} [Finite A] [MeasurableSpace X] (f : A → X → ℝ) (hf : ∀ a, Measurable (f a))
  (a : A) : MeasurableSet (win f a) := by
 have e : win f a = ⋂ b, {u | b ≠ a → f b u < f a u} := by ext u; simp [win]
 rw [e]; refine MeasurableSet.iInter fun b => ?_
 by_cases h : b = a
 ·simp [h]
 ·simpa [h] using measurableSet_lt (hf b) (hf a)
lemma seq {A : Type} [Finite A] [Nonempty A] (f : A → ℝ) : ∃ a, (⨆ b, f b) = f a ∧ ∀ b, f b ≤ f a := by
 obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := f)
 exact ⟨a, ha.symm, fun b => (le_ciSup (Set.finite_range f).bddAbove b).trans ha.symm.le⟩
lemma sab {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) : |⨆ b, f b| ≤ ∑ b, |f b| := by
 obtain ⟨a, ha, -⟩ := seq f
 rw [ha]; exact single_le_sum (f := fun b => |f b|) (fun b _ => abs_nonneg _) (mem_univ a)
/-- The largest of finitely many continuous functions is locally integrable. -/
lemma lis {A J : Type} [Fintype J] [Fintype A] [Nonempty A] (f : A → (J → ℝ) → ℝ) (hf : ∀ a, Continuous (f a)) :
  LocallyIntegrable (fun u => ⨆ a, f a u) (volume : Measure (J → ℝ)) := by
 have hc : Continuous fun u : J → ℝ => ∑ a : A, |f a u| := continuous_finsetSum _ fun a _ => (hf a).abs
 refine hc.locallyIntegrable.mono
  (Measurable.iSup fun a => (hf a).measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)
 exact (sab fun a : A => f a u).trans (le_abs_self _)
/-- The indicator of the set where `a` has the largest value is locally integrable. -/
lemma liw {A J : Type} [Fintype J] [Fintype A] (f : A → (J → ℝ) → ℝ) (hf : ∀ a, Continuous (f a)) (a : A) :
  LocallyIntegrable ((win f a).indicator (1 : (J → ℝ) → ℝ)) (volume : Measure (J → ℝ)) := by
 have hm := mwi f (fun b => (hf b).measurable) a
 have hc : Continuous fun _ : J → ℝ => (1 : ℝ) := continuous_const
 refine hc.locallyIntegrable.mono (measurable_one.indicator hm).aestronglyMeasurable (ae_of_all _ fun u => ?_)
 by_cases hu : u ∈ win f a
 ·exact (congrArg norm (Set.indicator_of_mem hu 1)).le
 ·exact (congrArg norm (Set.indicator_of_notMem hu 1)).le.trans (by simp)
variable {I : Type} [Fintype I] [DecidableEq I] (T : Noise) (P S : ℝ) (E : I → ℝ) (k : I → V2)
/-- The value of a partition as a function of the shifted noise. -/
def lin (a : Part I) (u : Finset I → ℝ) : ℝ := S*P^2*∑ C ∈ a.parts, u C - P^2*a.parts.card
/-- The shift. -/
def sh (C : Finset I) : ℝ := part E k C/(S*P^2)
/-- `noisy` with the partition first. -/
def nz (a : Part I) (h : Finset I → ℝ) : ℝ := noisy P S E k h a
local notation "N" => @nz I _ _ P S E k
lemma nz_eq (hP : 0 < P) (hS : 0 < S) (h : Finset I → ℝ) (a : Part I) :
  N a h = lin P S a (h+sh P S E k) := by
 have h0 : S*P^2 ≠ 0 := (mul_pos hS (pow_pos hP 2)).ne'
 simp only [nz, noisy, val, lin, sh, Pi.add_apply, sum_add_distrib, ← sum_div]
 rw [mul_add, mul_comm (S*P^2) (_ / _), div_mul_cancel₀ _ h0]; ring
lemma lct (a : Part I) : Continuous (lin P S a) := by unfold lin; fun_prop
lemma nzc (a : Part I) : Continuous (N a) := by unfold nz noisy; fun_prop
lemma nzm (a : Part I) : MeasurableSet (win N a) :=
 mwi _ (fun b => (nzc P S E k b).measurable) a
/-- The weight as a mean of an indicator. -/
lemma wit (a : Part I) : weight T P S E k a = ∫ h, (win N a).indicator (1 : (Finset I → ℝ) → ℝ) h ∂(pm T (Finset I)) :=
 (integral_indicator_one (nzm P S E k a)).symm
lemma R_eq (hP : 0 < P) (hS : 0 < S) :
  R T P S E k = cv T _ (fun u => ⨆ a : Part I, lin P S a u) (sh P S E k) := by
 rw [← ipi T (Finset I)]; exact integral_congr_ae (ae_of_all _ fun h => iSup_congr fun a => nz_eq P S E k hP hS h a)
lemma weq (hP : 0 < P) (hS : 0 < S) (a : Part I) :
  weight T P S E k a = cv T _ ((win (lin P S) a).indicator 1) (sh P S E k) := by
 rw [← ipi T (Finset I)]; refine (wit T P S E k a).trans (integral_congr_ae (ae_of_all _ fun h => ?_))
 have e : h ∈ win N a ↔ h+sh P S E k ∈ win (lin P S) a := by
  change (∀ b, b ≠ a → N b h < N a h) ↔
   ∀ b, b ≠ a → lin P S b (h+sh P S E k) < lin P S a (h+sh P S E k)
  simp only [nz_eq P S E k hP hS]
 by_cases hh : h ∈ win N a
 ·exact (Set.indicator_of_mem hh 1).trans (Set.indicator_of_mem (e.1 hh) 1).symm
 ·exact (Set.indicator_of_notMem hh 1).trans (Set.indicator_of_notMem (fun H => hh (e.2 H)) 1).symm
omit [DecidableEq I] in
lemma csm (F : (Finset I → ℝ) → ℝ) (hF : LocallyIntegrable F volume) : ContDiffOn ℝ O
  (fun x : (I → ℝ) × (I → V2) => cv T _ F (sh P S x.1 x.2)) {x | ∀ c, 0 < x.1 c} := by
 refine (cvs T (Finset I) F hF).comp_contDiffOn (contDiffOn_pi.2 fun C => ?_)
 change ContDiffOn ℝ O (fun x : (I → ℝ) × (I → V2) => sh P S x.1 x.2 C) _
 rcases C.eq_empty_or_nonempty with rfl | hC
 ·exact (contDiffOn_const (c := (0 : ℝ))).congr fun x _ => by simp [sh, part]
 ·have h1 : ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => ∑ c ∈ C, x.2 c) :=
   ContDiff.sum fun c _ => (contDiff_apply ℝ (fun _ : I => V2) c).comp contDiff_snd
  have h2 : ContDiff ℝ O (fun x : (I → ℝ) × (I → V2) => ∑ c ∈ C, x.1 c) :=
   ContDiff.sum fun c _ => (contDiff_apply ℝ (fun _ : I => ℝ) c).comp contDiff_fst
  have h3 : ∀ x ∈ {x : (I → ℝ) × (I → V2) | ∀ c, 0 < x.1 c}, ∑ c ∈ C, x.1 c ≠ 0 := fun x hx => by
   have hx' : ∀ c, 0 < x.1 c := hx
   exact (sum_pos (fun c _ => hx' c) hC).ne'
  have h4 := (h1.norm_sq ℝ).contDiffOn.div h2.contDiffOn h3
  exact h4.div_const (S*P^2)
end
end IsingCompleteness.Graf.G2
