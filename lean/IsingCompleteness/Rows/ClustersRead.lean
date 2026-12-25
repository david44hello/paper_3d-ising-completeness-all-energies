-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersDensity

/-!
# Clusters: reading functions of several copies in fewer copies
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-! ### Integrals for two measures that agree up to a factor -/

theorem sm_pos {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : StronglyMeasurable f) : StronglyMeasurable fun x => max (f x) 0 :=
  hf.sup stronglyMeasurable_const

section close
variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P Q : Measure Ω} {δ : ℝ}

theorem CloseOn.symm (h : CloseOn m P Q δ) : CloseOn m Q P δ := fun s hs => ⟨(h s hs).2, (h s hs).1⟩

theorem CloseOn.trim_le (h : CloseOn m P Q δ) (hm : m ≤ m0) : P.trim hm ≤ ENNReal.ofReal (Real.exp δ) • Q.trim hm := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]
  exact (h s hs).1

theorem CloseOn.ae (h : CloseOn m P Q δ) {f g : Ω → ℂ} (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) (hfg : f =ᵐ[Q] g) :
    f =ᵐ[P] g := by
  have hs : MeasurableSet[m] {x | f x = g x} := StronglyMeasurable.measurableSet_eq_fun hf hg
  have h1 : Q {x | f x = g x}ᶜ = 0 := hfg
  have h2 := (h _ hs.compl).1
  rw [h1, mul_zero] at h2
  exact le_antisymm h2 bot_le

theorem CloseOn.eLpNorm_le (h : CloseOn m P Q δ) (hm : m ≤ m0) {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    eLpNorm f 2 P ≤ ENNReal.ofReal (Real.exp (δ / 2)) * eLpNorm f 2 Q := by
  rw [← eLpNorm_trim hm hf, ← eLpNorm_trim hm hf]
  refine (eLpNorm_mono_measure f (h.trim_le hm)).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  simp; ring

theorem CloseOn.memLp (h : CloseOn m P Q δ) (hm : m ≤ m0) {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : StronglyMeasurable[m] f)
    (hf2 : MemLp f 2 Q) : MemLp f 2 P :=
  (h.eLpNorm_le hm hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2)

theorem CloseOn.integral_le (h : CloseOn m P Q δ) (hm : m ≤ m0) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hf0 : ∀ x, 0 ≤ f x)
    (hQ : Integrable f Q) : Integrable f P ∧ ∫ x, f x ∂P ≤ Real.exp δ * ∫ x, f x ∂Q := by
  have hl : ∫⁻ x, ENNReal.ofReal (f x) ∂P ≤ ENNReal.ofReal (Real.exp δ) * ∫⁻ x, ENNReal.ofReal (f x) ∂Q := by
    have hme : Measurable[m] fun x => ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hf.measurable
    rw [← lintegral_trim hm hme, ← lintegral_trim hm hme, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' (h.trim_le hm) le_rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂Q < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQ (Eventually.of_forall hf0)]; exact ENNReal.ofReal_lt_top
  have hP : Integrable f P := by
    refine ⟨(hf.mono hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
    exact hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨hP, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hQ (Eventually.of_forall hf0), ← ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall hf0),
    ← ENNReal.ofReal_mul (Real.exp_pos δ).le] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos δ).le (integral_nonneg hf0))).1 hl

theorem CloseOn.integral_sub_le (h : CloseOn m P Q δ) (hδ : 0 ≤ δ) (hm : m ≤ m0) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hQ : Integrable f Q) : |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ (Real.exp δ - 1) * ∫ x, |f x| ∂Q := by
  have key : ∀ {g : Ω → ℝ}, StronglyMeasurable[m] g → (∀ x, 0 ≤ g x) → Integrable g Q → Integrable g P ∧
      |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ (Real.exp δ - 1) * ∫ x, g x ∂Q := by
    intro g hg hg0 hgQ
    obtain ⟨h1, h2⟩ := h.integral_le hm hg hg0 hgQ
    obtain ⟨-, h3⟩ := h.symm.integral_le hm hg hg0 h1
    have h4 : 0 ≤ ∫ x, g x ∂P := integral_nonneg hg0
    have h5 := Real.one_le_exp hδ
    refine ⟨h1, abs_le.2 ⟨by nlinarith, by linarith⟩⟩
  have p1 := key (g := fun x => max (f x) 0) (sm_pos hf) (fun x => le_max_right _ _) hQ.pos_part
  have p2 := key (g := fun x => max (-f x) 0) (sm_pos (f := fun x => -f x) hf.neg) (fun x => le_max_right _ _) hQ.neg_part
  have e1 : ∀ t : ℝ, t = max t 0 - max (-t) 0 := by
    intro t; rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e2 : ∀ t : ℝ, |t| = max t 0 + max (-t) 0 := by
    intro t; rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have s1 : ∫ x, f x ∂P = ∫ x, max (f x) 0 ∂P - ∫ x, max (-f x) 0 ∂P := by
    rw [← integral_sub p1.1 p2.1]; exact integral_congr_ae (Eventually.of_forall fun x => e1 _)
  have s2 : ∫ x, f x ∂Q = ∫ x, max (f x) 0 ∂Q - ∫ x, max (-f x) 0 ∂Q := by
    rw [← integral_sub hQ.pos_part hQ.neg_part]; exact integral_congr_ae (Eventually.of_forall fun x => e1 _)
  have s3 : ∫ x, |f x| ∂Q = ∫ x, max (f x) 0 ∂Q + ∫ x, max (-f x) 0 ∂Q := by
    rw [← integral_add hQ.pos_part hQ.neg_part]; exact integral_congr_ae (Eventually.of_forall fun x => e2 _)
  rw [s1, s2, s3]
  have a1 := abs_le.1 p1.2
  have a2 := abs_le.1 p2.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem CloseOn.integral_mul_sub_le (h : CloseOn m P Q δ) (hδ : 0 ≤ δ) (hm : m ≤ m0) {a b : Ω → ℝ} (ha : StronglyMeasurable[m] a)
    (hb : StronglyMeasurable[m] b) (ha2 : MemLp a 2 Q) (hb2 : MemLp b 2 Q) :
    |∫ x, a x * b x ∂P - ∫ x, a x * b x ∂Q| ≤ (Real.exp δ - 1) * (n2 Q a * n2 Q b) := by
  refine (h.integral_sub_le hδ hm (ha.mul hb) (ha2.integrable_mul hb2)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.one_le_exp hδ])
  have := abs_integral_mul_le (f := fun x => |a x|) (g := fun x => |b x|) ha2.abs hb2.abs
  rw [n2_abs ha2, n2_abs hb2] at this
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
  exact integral_congr_ae (Eventually.of_forall fun x => abs_mul _ _)

end close

/-! ### The reading of a set of sites -/

section read
variable {S : ScalingSequence} {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `J` reads the functions of the spins on `W`, with the error `δ`. -/
structure SRead (S : ScalingSequence) (k : ℕ) (β : ι → κ) (W : Set (ι × Site)) (δ : ℝ) (J : S.L2 ι k →L[ℂ] S.L2 κ k) : Prop where
  fix : ∀ f, J (SE S k W f) = J f
  ae : ∀ (f : S.L2 ι k) (g : (ι → Spins) → ℂ), StronglyMeasurable[copyAlg W] g → f =ᵐ[S.lawN ι k] g → J f =ᵐ[S.lawN κ k] fun σ => g (pull β σ)
  norm : ∀ f, ‖J f‖ ≤ Real.exp (δ / 2) * ‖f‖
  inner : ∀ f g, ‖⟪J f, J g⟫_ℂ - ⟪SE S k W f, SE S k W g⟫_ℂ‖ ≤ 4 * (Real.exp δ - 1) * (‖f‖ * ‖g‖)

theorem exists_sread {β : ι → κ} {W : Set (ι × Site)} {δ : ℝ} (hδ : 0 ≤ δ) (h : CloseOn (copyAlg W) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ) :
    ∃ J : S.L2 ι k →L[ℂ] S.L2 κ k, SRead S k β W δ J := by
  have hm := copyAlg_le W
  have mp : AEMeasurable (pull β) (S.lawN κ k) := (measurable_pull β).aemeasurable
  -- transport
  have tr : ∀ {f g : (ι → Spins) → ℂ}, StronglyMeasurable[copyAlg W] f → StronglyMeasurable[copyAlg W] g → f =ᵐ[S.lawN ι k] g →
      (f ∘ pull β) =ᵐ[S.lawN κ k] (g ∘ pull β) := fun hf hg hfg => ae_eq_comp mp (h.ae hf hg hfg)
  have nm : ∀ {f : (ι → Spins) → ℂ}, StronglyMeasurable[copyAlg W] f →
      eLpNorm (f ∘ pull β) 2 (S.lawN κ k) ≤ ENNReal.ofReal (Real.exp (δ / 2)) * eLpNorm f 2 (S.lawN ι k) := by
    intro f hf
    rw [← eLpNorm_map_measure (hf.mono hm).aestronglyMeasurable mp]
    exact h.eLpNorm_le hm hf
  -- representatives
  have aesm : ∀ f : S.L2 ι k, AEStronglyMeasurable[copyAlg W] (SE S k W f) (S.lawN ι k) := fun f => EE_aesm _ _ f
  let rep : S.L2 ι k → (ι → Spins) → ℂ := fun f => (aesm f).mk _
  have rsm : ∀ f, StronglyMeasurable[copyAlg W] (rep f) := fun f => (aesm f).stronglyMeasurable_mk
  have rae : ∀ f, SE S k W f =ᵐ[S.lawN ι k] rep f := fun f => (aesm f).ae_eq_mk
  have rL : ∀ f, eLpNorm (rep f) 2 (S.lawN ι k) = eLpNorm (SE S k W f) 2 (S.lawN ι k) := fun f => (eLpNorm_congr_ae (rae f)).symm
  have rm : ∀ f, MemLp (rep f) 2 (S.lawN ι k) := fun f => (memLp_congr_ae (rae f)).1 (Lp.memLp _)
  have rc : ∀ f, MemLp (rep f ∘ pull β) 2 (S.lawN κ k) := fun f =>
    (nm (rsm f)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rm f))
  let L : S.L2 ι k →ₗ[ℂ] S.L2 κ k :=
    { toFun := fun f => (rc f).toLp _
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
        refine tr (f := rep (f + g)) (g := rep f + rep g) (rsm _) ((rsm f).add (rsm g)) ?_
        have h1 := rae (f + g)
        rw [map_add] at h1
        filter_upwards [h1, Lp.coeFn_add (SE S k W f) (SE S k W g), rae f, rae g] with x h1 h2 h3 h4
        rw [← h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
        refine tr (f := rep (c • f)) (g := c • rep f) (rsm _) ((rsm f).const_smul c) ?_
        have h1 := rae (c • f)
        rw [map_smul] at h1
        filter_upwards [h1, Lp.coeFn_smul c (SE S k W f), rae f] with x h1 h2 h3
        rw [← h1, h2, Pi.smul_apply, Pi.smul_apply, h3] }
  have Ln : ∀ f, ‖L f‖ ≤ Real.exp (δ / 2) * ‖f‖ := by
    intro f
    have h1 : ‖L f‖ = (eLpNorm (rep f ∘ pull β) 2 (S.lawN κ k)).toReal := Lp.norm_toLp (rep f ∘ pull β) (rc f)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rm f)).ne (nm (rsm f))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, rL, ← Lp.norm_def, ← h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (SE_apply_norm_le S k W f) (Real.exp_pos _).le)
  let J : S.L2 ι k →L[ℂ] S.L2 κ k := L.mkContinuous _ Ln
  have Jae : ∀ f, J f =ᵐ[S.lawN κ k] rep f ∘ pull β := fun f => MemLp.coeFn_toLp (rc f)
  refine ⟨J, ?_, ?_, Ln, ?_⟩
  · intro f
    refine Lp.ext ?_
    refine (Jae _).trans (EventuallyEq.trans ?_ (Jae f).symm)
    refine tr (rsm _) (rsm _) ?_
    have := rae (SE S k W f)
    rw [SE_idem] at this
    exact this.symm.trans (rae f)
  · intro f g hg hfg
    refine (Jae f).trans (tr (rsm f) hg ?_)
    have h1 : SE S k W f = f := (SE_eq_self_iff S k W f).2 (hg.aestronglyMeasurable.congr hfg.symm)
    have h2 := rae f
    rw [h1] at h2
    exact h2.symm.trans hfg
  · intro f g
    have hsm : ∀ f, StronglyMeasurable[copyAlg W] (fun x => (rep f x).re) ∧ StronglyMeasurable[copyAlg W] (fun x => (rep f x).im) := fun f =>
      ⟨Complex.continuous_re.comp_stronglyMeasurable (rsm f), Complex.continuous_im.comp_stronglyMeasurable (rsm f)⟩
    have hL : ∀ f, MemLp (fun x => (rep f x).re) 2 (S.lawN ι k) ∧ MemLp (fun x => (rep f x).im) 2 (S.lawN ι k) := fun f => ⟨(rm f).re, (rm f).im⟩
    have hL' : ∀ f, MemLp (fun x => (rep f (pull β x)).re) 2 (S.lawN κ k) ∧ MemLp (fun x => (rep f (pull β x)).im) 2 (S.lawN κ k) :=
      fun f => ⟨(rc f).re, (rc f).im⟩
    have hn : ∀ f, n2 (S.lawN ι k) (fun x => (rep f x).re) ≤ ‖f‖ ∧ n2 (S.lawN ι k) (fun x => (rep f x).im) ≤ ‖f‖ := by
      intro f
      have h1 : (eLpNorm (rep f) 2 (S.lawN ι k)).toReal ≤ ‖f‖ := by
        rw [rL, ← Lp.norm_def]; exact SE_apply_norm_le S k W f
      constructor
      · refine le_trans (ENNReal.toReal_mono (rm f).ne (eLpNorm_mono_ae (hL f).1.aestronglyMeasurable (Eventually.of_forall fun x => ?_))) h1
        simpa using Complex.abs_re_le_norm (rep f x)
      · refine le_trans (ENNReal.toReal_mono (rm f).ne (eLpNorm_mono_ae (hL f).2.aestronglyMeasurable (Eventually.of_forall fun x => ?_))) h1
        simpa using Complex.abs_im_le_norm (rep f x)
    have eι : ∀ f, SE S k W f =ᵐ[S.lawN ι k] fun x => (((rep f x).re : ℝ) : ℂ) + ((rep f x).im : ℝ) * Complex.I := fun f => by
      filter_upwards [rae f] with x hx; rw [hx]; exact (Complex.re_add_im _).symm
    have eκ : ∀ f, J f =ᵐ[S.lawN κ k] fun x => (((rep f (pull β x)).re : ℝ) : ℂ) + ((rep f (pull β x)).im : ℝ) * Complex.I := fun f => by
      filter_upwards [Jae f] with x hx; rw [hx]; exact (Complex.re_add_im _).symm
    rw [inner_formula _ (hL g).1 (hL g).2 (hL f).1 (hL f).2 (eι g) (eι f), inner_formula _ (hL' g).1 (hL' g).2 (hL' f).1 (hL' f).2 (eκ g) (eκ f)]
    have ch : ∀ {a b : (ι → Spins) → ℝ}, StronglyMeasurable[copyAlg W] a → StronglyMeasurable[copyAlg W] b →
        ∫ x, a (pull β x) * b (pull β x) ∂(S.lawN κ k) = ∫ x, a x * b x ∂((S.lawN κ k).map (pull β)) := fun ha hb =>
      (integral_map_of_stronglyMeasurable (measurable_pull β) ((ha.mul hb).mono hm)).symm
    rw [ch (hsm f).1 (hsm g).1, ch (hsm f).2 (hsm g).2, ch (hsm f).1 (hsm g).2, ch (hsm f).2 (hsm g).1]
    have bd : ∀ {a b : (ι → Spins) → ℝ}, StronglyMeasurable[copyAlg W] a → StronglyMeasurable[copyAlg W] b → MemLp a 2 (S.lawN ι k) →
        MemLp b 2 (S.lawN ι k) → n2 (S.lawN ι k) a ≤ ‖f‖ → n2 (S.lawN ι k) b ≤ ‖g‖ →
        |∫ x, a x * b x ∂((S.lawN κ k).map (pull β)) - ∫ x, a x * b x ∂(S.lawN ι k)| ≤ (Real.exp δ - 1) * (‖f‖ * ‖g‖) := by
      intro a b ha hb ha2 hb2 na nb
      refine (h.integral_mul_sub_le hδ hm ha hb ha2 hb2).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul na nb (n2_nonneg _) (norm_nonneg _)) (by linarith [Real.one_le_exp hδ])
    have j1 := bd (hsm f).1 (hsm g).1 (hL f).1 (hL g).1 (hn f).1 (hn g).1
    have j2 := bd (hsm f).2 (hsm g).2 (hL f).2 (hL g).2 (hn f).2 (hn g).2
    have j3 := bd (hsm f).1 (hsm g).2 (hL f).1 (hL g).2 (hn f).1 (hn g).2
    have j4 := bd (hsm f).2 (hsm g).1 (hL f).2 (hL g).1 (hn f).2 (hn g).1
    generalize ∫ x, (rep f x).re * (rep g x).re ∂((S.lawN κ k).map (pull β)) = A1 at *
    generalize ∫ x, (rep f x).im * (rep g x).im ∂((S.lawN κ k).map (pull β)) = A2 at *
    generalize ∫ x, (rep f x).re * (rep g x).im ∂((S.lawN κ k).map (pull β)) = A3 at *
    generalize ∫ x, (rep f x).im * (rep g x).re ∂((S.lawN κ k).map (pull β)) = A4 at *
    generalize ∫ x, (rep f x).re * (rep g x).re ∂(S.lawN ι k) = B1 at *
    generalize ∫ x, (rep f x).im * (rep g x).im ∂(S.lawN ι k) = B2 at *
    generalize ∫ x, (rep f x).re * (rep g x).im ∂(S.lawN ι k) = B3 at *
    generalize ∫ x, (rep f x).im * (rep g x).re ∂(S.lawN ι k) = B4 at *
    have e2 : ((A1 + A2 : ℝ) : ℂ) + ((A3 - A4 : ℝ) : ℂ) * Complex.I - (((B1 + B2 : ℝ) : ℂ) + ((B3 - B4 : ℝ) : ℂ) * Complex.I) =
        (((A1 - B1) + (A2 - B2) : ℝ) : ℂ) + (((A3 - B3) - (A4 - B4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 := abs_add_le (A1 - B1) (A2 - B2)
    have t2 := abs_sub (A3 - B3) (A4 - B4)
    linarith

end read

end Clus

end IsingCompleteness
