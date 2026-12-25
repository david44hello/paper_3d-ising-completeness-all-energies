-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Conditional expectations given two almost independent sigma-algebras
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An integral that is not negative on a semiring of sets is not negative on the sigma-algebra. -/
lemma setIntegral_nonneg_of_semiring {m : MeasurableSpace Ω} (hm : m ≤ m0) {C : Set (Set Ω)} (hC : IsSetSemiring C) (huniv : Set.univ ∈ C)
    (hgen : m = MeasurableSpace.generateFrom C) {X : Ω → ℝ} (hX : Integrable X μ) (K : ℝ) (hK : ∀ᵐ ω ∂μ, |X ω| ≤ K) (h : ∀ s ∈ C, 0 ≤ ∫ ω in s, X ω ∂μ)
    {s : Set Ω} (hs : MeasurableSet[m] s) : 0 ≤ ∫ ω in s, X ω ∂μ := by
  classical
  have hK0 : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hK.exists
    exact (abs_nonneg _).trans hω
  have hCm : ∀ t ∈ C, MeasurableSet[m] t := fun t ht => by rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (K + 1) := by positivity
  obtain ⟨t, ht, hts⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring Ω m (μ.trim hm) _ C hC
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 huniv, by simp⟩ hgen s hs (ENNReal.ofReal (ε / (K + 1))) (by simpa using hη)
  obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.1 ht
  have htm : MeasurableSet[m] t := by
    have h1 : t = ⋃ a ∈ P.parts, a := by
      have := P.sup_parts
      rw [Finset.sup_eq_iSup] at this
      simpa using this.symm
    rw [h1]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a ha => hCm a (hP ha)
  have h1 : 0 ≤ ∫ ω in t, X ω ∂μ := by
    have e1 : t = ⋃ a ∈ P.parts, a := by
      have := P.sup_parts
      rw [Finset.sup_eq_iSup] at this
      simpa using this.symm
    have e2 := integral_biUnion_finset (μ := μ) (f := X) P.parts (s := id) (fun a ha => hm _ (hCm a (hP ha))) (fun a ha b hb hab => P.disjoint ha hb hab) fun a _ => hX.integrableOn
    simp only [id] at e2
    rw [e1, e2]
    exact Finset.sum_nonneg fun a ha => h a (hP ha)
  have h2 : |∫ ω in t, X ω ∂μ - ∫ ω in s, X ω ∂μ| ≤ K * μ.real (symmDiff t s) := by
    have e1 : ∫ ω in t, X ω ∂μ - ∫ ω in s, X ω ∂μ = ∫ ω, (t.indicator X ω - s.indicator X ω) ∂μ := by
      rw [integral_sub (hX.indicator (hm _ htm)) (hX.indicator (hm _ hs)), integral_indicator (hm _ htm), integral_indicator (hm _ hs)]
    have hsd : MeasurableSet[m0] (symmDiff t s) := (hm _ htm).symmDiff (hm _ hs)
    rw [e1, ← Real.norm_eq_abs]
    have e2 : ∫ ω, (symmDiff t s).indicator (fun _ => K) ω ∂μ = K * μ.real (symmDiff t s) := by
      rw [integral_indicator hsd, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← e2]
    refine norm_integral_le_of_norm_le ((integrable_const K).indicator hsd) (hK.mono fun ω hω => ?_)
    by_cases a1 : ω ∈ t <;> by_cases a2 : ω ∈ s <;> simp [a1, a2, Set.indicator, Set.mem_symmDiff, hω, hK0]
  have h3 : μ.real (symmDiff t s) ≤ ε / (K + 1) := by
    have e1 : (μ.trim hm) (symmDiff t s) = μ (symmDiff t s) := trim_measurableSet_eq hm (@MeasurableSet.symmDiff Ω m _ _ htm hs)
    rw [e1] at hts
    exact ENNReal.toReal_le_of_le_ofReal hη.le hts.le
  have h4 : K * μ.real (symmDiff t s) ≤ ε := by
    calc K * μ.real (symmDiff t s) ≤ K * (ε / (K + 1)) := by gcongr
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have h5 := (abs_le.1 (h2.trans h4)).2
  linarith

/-- The intersections of sets from two sigma-algebras. -/
def rects (mN mV : MeasurableSpace Ω) : Set (Set Ω) := {s | ∃ A B, MeasurableSet[mN] A ∧ MeasurableSet[mV] B ∧ s = A ∩ B}

lemma rects_semiring (mN mV : MeasurableSpace Ω) : IsSetSemiring (rects mN mV) where
  empty_mem := ⟨∅, ∅, @MeasurableSet.empty _ mN, @MeasurableSet.empty _ mV, by simp⟩
  inter_mem := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩
    exact ⟨A ∩ A', B ∩ B', @MeasurableSet.inter _ mN _ _ hA hA', @MeasurableSet.inter _ mV _ _ hB hB', by ext x; simp only [Set.mem_inter_iff]; tauto⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩
    refine ⟨{(A \ A') ∩ B, (A ∩ A') ∩ (B \ B')}, ?_, ?_, ?_⟩
    · intro s hs
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, _, @MeasurableSet.diff _ mN _ _ hA hA', hB, rfl⟩
      · exact ⟨_, _, @MeasurableSet.inter _ mN _ _ hA hA', @MeasurableSet.diff _ mV _ _ hB hB', rfl⟩
    · have hd : Disjoint ((A \ A') ∩ B) ((A ∩ A') ∩ (B \ B')) := Set.disjoint_left.2 fun x h1 h2 => h1.1.2 h2.1.2
      intro s hs t ht hst
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact absurd rfl hst
      · exact hd
      · exact hd.symm
      · exact absurd rfl hst
    · ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union]
      tauto

lemma rects_univ (mN mV : MeasurableSpace Ω) : Set.univ ∈ rects mN mV := ⟨Set.univ, Set.univ, @MeasurableSet.univ _ mN, @MeasurableSet.univ _ mV, by simp⟩

lemma rects_generate (mN mV : MeasurableSpace Ω) : mN ⊔ mV = MeasurableSpace.generateFrom (rects mN mV) := by
  refine le_antisymm (sup_le (fun A hA => ?_) fun B hB => ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA, @MeasurableSet.univ _ mV, by simp⟩
  · exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, @MeasurableSet.univ _ mN, hB, by simp⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    exact @MeasurableSet.inter _ (mN ⊔ mV) _ _ ((le_sup_left : mN ≤ mN ⊔ mV) _ hA) ((le_sup_right : mV ≤ mN ⊔ mV) _ hB)

/-- A function with nonnegative integrals over the rectangles has a nonnegative conditional expectation. -/
lemma condExp_nonneg_of_rects {mN mV : MeasurableSpace Ω} (hN : mN ≤ m0) (hV : mV ≤ m0) {X : Ω → ℝ} (hX : Integrable X μ) (K : ℝ) (hK : ∀ᵐ ω ∂μ, |X ω| ≤ K)
    (h : ∀ A B, MeasurableSet[mN] A → MeasurableSet[mV] B → 0 ≤ ∫ ω in A ∩ B, X ω ∂μ) : 0 ≤ᵐ[μ] μ[X|mN ⊔ mV] := by
  have hm : mN ⊔ mV ≤ m0 := sup_le hN hV
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine @ae_nonneg_of_forall_setIntegral_nonneg Ω (mN ⊔ mV) (μ.trim hm) _ (integrable_condExp.trim hm stronglyMeasurable_condExp) fun s hs _ => ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs, setIntegral_condExp hm hX hs]
  refine setIntegral_nonneg_of_semiring hm (rects_semiring mN mV) (rects_univ mN mV) (rects_generate mN mV) hX K hK ?_ hs
  rintro _ ⟨A, B, hA, hB, rfl⟩
  exact h A B hA hB

/-- **More conditions change little.** If `F` is almost independent of the sigma-algebra `mV` given `mN`, then the conditional expectations of `F` given both and given `mN` are close. -/
theorem condExp_sup_close {mN mV : MeasurableSpace Ω} (hN : mN ≤ m0) (hV : mV ≤ m0) {F : Ω → ℝ} (hF : Measurable[m0] F) (h01 : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ B, MeasurableSet[mV] B →
      μ[fun ω => F ω * B.indicator 1 ω|mN] ≤ᵐ[μ] (fun ω => Real.exp δ * (μ[F|mN] ω * μ[B.indicator (1 : Ω → ℝ)|mN] ω)) ∧
      (fun ω => Real.exp (-δ) * (μ[F|mN] ω * μ[B.indicator (1 : Ω → ℝ)|mN] ω)) ≤ᵐ[μ] μ[fun ω => F ω * B.indicator 1 ω|mN]) :
    ∀ᵐ ω ∂μ, |μ[F|mN ⊔ mV] ω - μ[F|mN] ω| ≤ (Real.exp δ - 1) * μ[F|mN] ω := by
  have hm : mN ⊔ mV ≤ m0 := sup_le hN hV
  have hFi : Integrable F μ := (integrable_const (1 : ℝ)).mono' (Measurable.stronglyMeasurable hF).aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (h01 ω).1]; exact (h01 ω).2)
  set G := μ[F|mN] with hG
  have hGi : Integrable G μ := integrable_condExp
  have hG0 : ∀ᵐ ω ∂μ, 0 ≤ G ω := condExp_nonneg (Eventually.of_forall fun ω => (h01 ω).1)
  have hG1 : ∀ᵐ ω ∂μ, G ω ≤ 1 := by
    have h1 : G ≤ᵐ[μ] μ[fun _ => (1 : ℝ)|mN] := condExp_mono hFi (integrable_const _) (Eventually.of_forall fun ω => (h01 ω).2)
    rw [condExp_const hN] at h1
    exact h1
  have hGn : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ 1 := by filter_upwards [hG0, hG1] with ω a b; rw [Real.norm_of_nonneg a]; exact b
  have hind : ∀ {B : Set Ω}, MeasurableSet[mV] B → ∀ Y : Ω → ℝ, Integrable Y μ → Integrable (fun ω => Y ω * B.indicator 1 ω) μ := fun {B} hB Y hY => by
    have : (fun ω => Y ω * B.indicator (1 : Ω → ℝ) ω) = B.indicator Y := by funext ω; by_cases hω : ω ∈ B <;> simp [hω]
    rw [this]; exact hY.indicator (hV _ hB)
  have hind1 : ∀ {B : Set Ω}, MeasurableSet[mV] B → Integrable (B.indicator (1 : Ω → ℝ)) μ := fun hB => (integrable_const (1 : ℝ)).indicator (hV _ hB)
  -- integrals over a rectangle
  have hint : ∀ {A B : Set Ω}, MeasurableSet[mN] A → MeasurableSet[mV] B → ∀ Y : Ω → ℝ, Integrable Y μ →
      ∫ ω in A ∩ B, Y ω ∂μ = ∫ ω in A, μ[fun ω => Y ω * B.indicator 1 ω|mN] ω ∂μ := fun {A B} hA hB Y hY => by
    rw [setIntegral_condExp hN (hind hB Y hY) hA, ← setIntegral_indicator (hV _ hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [hω]
  have hpull : ∀ {B : Set Ω}, MeasurableSet[mV] B → μ[fun ω => G ω * B.indicator 1 ω|mN] =ᵐ[μ] fun ω => G ω * μ[B.indicator (1 : Ω → ℝ)|mN] ω := fun hB =>
    condExp_stronglyMeasurable_mul_of_bound hN stronglyMeasurable_condExp (hind1 hB) 1 hGn
  have hXc : ∀ c : ℝ, ∀ᵐ ω ∂μ, |c * G ω - F ω| ≤ |c| + 1 := fun c => by
    filter_upwards [hGn] with ω hω
    rw [← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hω
    · rw [Real.norm_of_nonneg (h01 ω).1]; exact (h01 ω).2
  have hup := condExp_nonneg_of_rects (μ := μ) hN hV ((hGi.const_mul (Real.exp δ)).sub hFi) _ (hXc _) fun A B hA hB => by
    change 0 ≤ ∫ ω in A ∩ B, (Real.exp δ * G ω - F ω) ∂μ
    rw [integral_sub (hGi.const_mul _).integrableOn hFi.integrableOn, integral_const_mul, hint hA hB G hGi, hint hA hB F hFi, ← integral_const_mul, sub_nonneg]
    refine setIntegral_mono_ae integrable_condExp.integrableOn (integrable_condExp.const_mul _).integrableOn ?_
    filter_upwards [(h B hB).1, hpull hB] with ω a b
    rw [b]; exact a
  have hlo := condExp_nonneg_of_rects (μ := μ) hN hV (hFi.sub (hGi.const_mul (Real.exp (-δ)))) (|Real.exp (-δ)| + 1) ((hXc (Real.exp (-δ))).mono fun ω hω => by
      rw [Pi.sub_apply, abs_sub_comm]; exact hω) fun A B hA hB => by
    change 0 ≤ ∫ ω in A ∩ B, (F ω - Real.exp (-δ) * G ω) ∂μ
    rw [integral_sub hFi.integrableOn (hGi.const_mul _).integrableOn, integral_const_mul, hint hA hB G hGi, hint hA hB F hFi, ← integral_const_mul, sub_nonneg]
    refine setIntegral_mono_ae (integrable_condExp.const_mul _).integrableOn integrable_condExp.integrableOn ?_
    filter_upwards [(h B hB).2, hpull hB] with ω a b
    rw [b]; exact a
  have hGG : ∀ c : ℝ, μ[fun ω => c * G ω|mN ⊔ mV] = fun ω => c * G ω := fun c =>
    condExp_of_stronglyMeasurable hm ((stronglyMeasurable_condExp.mono le_sup_left).const_mul c) (hGi.const_mul c)
  have e1 : μ[(fun ω => Real.exp δ * G ω) - F|mN ⊔ mV] =ᵐ[μ] (fun ω => Real.exp δ * G ω) - μ[F|mN ⊔ mV] := by
    have := condExp_sub (μ := μ) (hGi.const_mul (Real.exp δ)) hFi (mN ⊔ mV)
    rwa [hGG] at this
  have e2 : μ[F - (fun ω => Real.exp (-δ) * G ω)|mN ⊔ mV] =ᵐ[μ] μ[F|mN ⊔ mV] - fun ω => Real.exp (-δ) * G ω := by
    have := condExp_sub (μ := μ) hFi (hGi.const_mul (Real.exp (-δ))) (mN ⊔ mV)
    rwa [hGG] at this
  filter_upwards [hup, hlo, e1, e2, hG0] with ω a b c d e
  have a' : 0 ≤ μ[(fun ω => Real.exp δ * G ω) - F|mN ⊔ mV] ω := a
  have b' : 0 ≤ μ[F - (fun ω => Real.exp (-δ) * G ω)|mN ⊔ mV] ω := b
  rw [c, Pi.sub_apply] at a'
  rw [d, Pi.sub_apply] at b'
  have h1 : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    have h2 : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
    have h4 := Real.exp_pos (-δ)
    nlinarith [sq_nonneg (Real.exp δ - 1)]
  rw [abs_le]
  constructor <;> nlinarith

end IsingCompleteness.LimB
