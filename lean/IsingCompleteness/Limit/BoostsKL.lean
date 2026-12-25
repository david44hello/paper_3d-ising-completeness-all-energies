-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsEx
public import IsingCompleteness.Limit.BoostsHeat

/-!
# The rotations of exponentials as a symmetric local semigroup

`Tst i κ a` are the tests that stay at positive times under all rotations by `κ b`, `0 ≤ b ≤ a`. The pairs `(e^{iX(f)} Ω, e^{iX(R f)} Ω)` span the graph of a symmetric operator with a dense domain.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

/-- Tests that stay at positive times under the rotations by `κ b`, `0 ≤ b ≤ a`. -/
def Tst (i : Fin 2) (κ a : ℝ) : Set (Vec3 → ℝ) := {f | IsTest f ∧ ∀ b ∈ Set.Icc 0 a, IsPosTest (rt i (κ * b) f)}

lemma tst_pos {i : Fin 2} {κ a : ℝ} {f : Vec3 → ℝ} (h : f ∈ Tst i κ a) {b : ℝ} (hb : b ∈ Set.Icc 0 a) : IsPosTest (rt i (κ * b) f) := h.2 b hb

lemma tst_pos0 {i : Fin 2} {κ a : ℝ} {f : Vec3 → ℝ} (h : f ∈ Tst i κ a) (ha : 0 ≤ a) : IsPosTest f := by
  have := tst_pos h ⟨le_rfl, ha⟩
  rwa [mul_zero, rt_zero] at this

lemma tst_mono {i : Fin 2} {κ a b : ℝ} (hab : a ≤ b) : Tst i κ b ⊆ Tst i κ a := fun _ h => ⟨h.1, fun c hc => h.2 c ⟨hc.1, hc.2.trans hab⟩⟩

lemma tst_rot {i : Fin 2} {κ a b : ℝ} {f : Vec3 → ℝ} (h : f ∈ Tst i κ a) (hb : 0 ≤ b) : rt i (κ * b) f ∈ Tst i κ (a - b) :=
  ⟨isTest_rt h.1 _ _, fun c hc => by
    rw [rt_rt, ← mul_add]
    exact tst_pos h ⟨add_nonneg hb hc.1, by linarith [hc.2]⟩⟩

lemma tst_sum {i : Fin 2} {κ a : ℝ} {d : ℕ} {f : Fin d → Vec3 → ℝ} (h : ∀ l, f l ∈ Tst i κ a) (t : Fin d → ℝ) : (fun x => ∑ l, t l * f l x) ∈ Tst i κ a :=
  ⟨isTest_sum (fun l => (h l).1) t, fun b hb => isPosTest_sum (f := fun l => rt i (κ * b) (f l)) (fun l => tst_pos (h l) hb) t⟩

section
variable {S : ScalingSequence} (T : ScalingLimit S) (i : Fin 2) (κ : ℝ)

/-- The graph of the rotation by `κ a` on exponentials. -/
def G (a : ℝ) : Submodule ℂ (T.H × T.H) := Submodule.span ℂ {q | ∃ f ∈ Tst i κ a, q = (ex T f, ex T (rt i (κ * a) f))}

/-- The domain. -/
def Dom (a : ℝ) : Submodule ℂ T.H := (G T i κ a).map (LinearMap.fst ℂ T.H T.H)

variable {T i κ}

lemma mem_G {a : ℝ} {f : Vec3 → ℝ} (h : f ∈ Tst i κ a) : (ex T f, ex T (rt i (κ * a) f)) ∈ G T i κ a := Submodule.subset_span ⟨f, h, rfl⟩

lemma mem_Dom {a : ℝ} {ψ : T.H} : ψ ∈ Dom T i κ a ↔ ∃ φ, (ψ, φ) ∈ G T i κ a := by
  constructor
  · rintro ⟨⟨ψ', φ⟩, h, rfl⟩; exact ⟨φ, h⟩
  · rintro ⟨φ, h⟩; exact ⟨(ψ, φ), h, rfl⟩

lemma ex_mem_Dom {a : ℝ} {f : Vec3 → ℝ} (h : f ∈ Tst i κ a) : ex T f ∈ Dom T i κ a := mem_Dom.2 ⟨_, mem_G h⟩

/-- An induction principle for the graph. -/
lemma G_induction {a : ℝ} {P : T.H → T.H → Prop} (h1 : ∀ f ∈ Tst i κ a, P (ex T f) (ex T (rt i (κ * a) f))) (h0 : P 0 0)
    (hadd : ∀ ψ φ ψ' φ', P ψ φ → P ψ' φ' → P (ψ + ψ') (φ + φ')) (hsmul : ∀ (c : ℂ) ψ φ, P ψ φ → P (c • ψ) (c • φ)) {ψ φ : T.H} (h : (ψ, φ) ∈ G T i κ a) : P ψ φ := by
  refine Submodule.span_induction (p := fun q _ => P q.1 q.2) ?_ h0 (fun x y _ _ h h' => hadd _ _ _ _ h h') (fun c x _ h => hsmul c _ _ h) h
  rintro _ ⟨f, hf, rfl⟩
  exact h1 f hf

/-- The operator is symmetric. -/
lemma G_symm (hE : EuclideanInvariance S) {a : ℝ} (ha : 0 ≤ a) {ψ φ ψ' φ' : T.H} (h : (ψ, φ) ∈ G T i κ a) (h' : (ψ', φ') ∈ G T i κ a) : ⟪φ, ψ'⟫_ℂ = ⟪ψ, φ'⟫_ℂ := by
  have key : ∀ f ∈ Tst i κ a, ⟪ex T (rt i (κ * a) f), ψ'⟫_ℂ = ⟪ex T f, φ'⟫_ℂ := by
    intro f hf
    refine G_induction (P := fun ψ' φ' => ⟪ex T (rt i (κ * a) f), ψ'⟫_ℂ = ⟪ex T f, φ'⟫_ℂ) ?_ (by rw [inner_zero_right, inner_zero_right]) ?_ ?_ h'
    · intro g hg
      exact ex_symm T hE i (κ * a) (tst_pos0 hf ha) (tst_pos0 hg ha) (tst_pos hf ⟨ha, le_rfl⟩) (tst_pos hg ⟨ha, le_rfl⟩)
    · intro _ _ _ _ e1 e2; rw [inner_add_right, inner_add_right, e1, e2]
    · intro c _ _ e1; rw [inner_smul_right, inner_smul_right, e1]
  refine G_induction (P := fun ψ φ => ⟪φ, ψ'⟫_ℂ = ⟪ψ, φ'⟫_ℂ) key (by rw [inner_zero_left, inner_zero_left]) ?_ ?_ h
  · intro _ _ _ _ e1 e2; rw [inner_add_left, inner_add_left, e1, e2]
  · intro c _ _ e1; rw [inner_smul_left, inner_smul_left, e1]

/-- Trigonometric polynomials of fields give pairs of the graph. -/
lemma trig_mem_G {a : ℝ} (ha : 0 ≤ a) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, f l ∈ Tst i κ a) {p : (Fin d → ℝ) → ℂ} (hp : p ∈ trig d) :
    (T.locVec d f p, T.locVec d (fun l => rt i (κ * a) (f l)) p) ∈ G T i κ a := by
  have hf0 : ∀ l, IsPosTest (f l) := fun l => tst_pos0 (hf l) ha
  have hfa : ∀ l, IsPosTest (rt i (κ * a) (f l)) := fun l => tst_pos (hf l) ⟨ha, le_rfl⟩
  have hz : ∀ {g : Fin d → Vec3 → ℝ}, (∀ l, IsPosTest (g l)) → T.locVec d g 0 = 0 := by
    intro g hg
    have h0 : PolyGrowth (0 : (Fin d → ℝ) → ℂ) := polyGrowth_bdd continuous_const 0 fun x => by simp
    have h1 := locVec_add T hg h0 h0 (-1)
    have h2 : (fun x : Fin d → ℝ => (0 : (Fin d → ℝ) → ℂ) x + -1 * (0 : (Fin d → ℝ) → ℂ) x) = 0 := by funext x; simp
    rw [h2, neg_one_smul, add_neg_cancel] at h1
    exact h1
  refine Submodule.span_induction (p := fun p _ => (T.locVec d f p, T.locVec d (fun l => rt i (κ * a) (f l)) p) ∈ G T i κ a) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩
    rw [locVec_chr T hf0, locVec_chr T hfa]
    exact mem_G (tst_sum hf t)
  · rw [hz hf0, hz hfa]; exact zero_mem _
  · intro p q hp hq h1 h2
    have e : p + q = fun x => p x + 1 * q x := by funext x; simp
    rw [e, locVec_add T hf0 (polyGrowth_trig hp) (polyGrowth_trig hq), locVec_add T hfa (polyGrowth_trig hp) (polyGrowth_trig hq), one_smul, one_smul]
    exact add_mem h1 h2
  · intro c p hp h1
    have h0 : PolyGrowth (0 : (Fin d → ℝ) → ℂ) := polyGrowth_bdd continuous_const 0 fun x => by simp
    have e : c • p = fun x => (0 : (Fin d → ℝ) → ℂ) x + c * p x := by funext x; simp
    rw [e, locVec_add T hf0 h0 (polyGrowth_trig hp), locVec_add T hfa h0 (polyGrowth_trig hp), hz hf0, hz hfa, zero_add, zero_add]
    exact Submodule.smul_mem _ c h1

/-- Products of fields are limits of trigonometric polynomials. -/
lemma tendsto_quoP (T : ScalingLimit S) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsPosTest (f l)) :
    Tendsto (fun n : ℕ => T.locVec d f (quoP d (1 / ((n : ℝ) + 1)))) atTop (𝓝 (vec T d f)) := by
  have hG : PolyGrowth fun x : Fin d → ℝ => ((3 * d * (1 + ‖x‖) ^ (d + 2) : ℝ) : ℂ) := ⟨by fun_prop, 3 * d, d + 2, fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ‖T.locVec d f fun x => ((3 * d * (1 + ‖x‖) ^ (d + 2) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖T.locVec d f fun x => ((3 * d * (1 + ‖x‖) ^ (d + 2) : ℝ) : ℂ)‖
    rwa [zero_mul] at this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set h := 1 / ((n : ℝ) + 1)
  have hp := polyGrowth_trig (quoP_mem d h)
  have hz : PolyGrowth (0 : (Fin d → ℝ) → ℂ) := polyGrowth_bdd continuous_const 0 fun x => by simp
  have e1 : T.locVec d f (quoP d h) - vec T d f = T.locVec d f fun x => quoP d h x + -1 * prodF d x := by
    rw [locVec_add T hf hp (prodF_poly d), neg_one_smul, ← sub_eq_add_neg]; rfl
  have hGh : PolyGrowth fun x : Fin d → ℝ => ((h * (3 * d * (1 + ‖x‖) ^ (d + 2)) : ℝ) : ℂ) := ⟨by fun_prop, h * (3 * d), d + 2, fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)⟩
  rw [e1]
  refine (norm_locVec_mono T hf (G := fun x => h * (3 * d * (1 + ‖x‖) ^ (d + 2))) (polyGrowth_add hp (prodF_poly d) _) hGh fun x => ?_).trans (le_of_eq ?_)
  · rw [neg_one_mul, ← sub_eq_add_neg]
    exact norm_quoP_sub_le d hn x
  · have e2 := locVec_add T hf hz hG (h : ℂ)
    have e3 := locVec_add T hf hz hz (-1)
    have e4 : (fun x : Fin d → ℝ => (0 : (Fin d → ℝ) → ℂ) x + -1 * (0 : (Fin d → ℝ) → ℂ) x) = 0 := by funext x; simp
    rw [e4, neg_one_smul, add_neg_cancel] at e3
    have e5 : (fun x : Fin d → ℝ => (0 : (Fin d → ℝ) → ℂ) x + (h : ℂ) * ((3 * d * (1 + ‖x‖) ^ (d + 2) : ℝ) : ℂ)) =
        fun x : Fin d → ℝ => ((h * (3 * d * (1 + ‖x‖) ^ (d + 2)) : ℝ) : ℂ) := by funext x; simp
    rw [e5, e3, zero_add] at e2
    rw [e2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hn.le]

/-- A vector that is orthogonal to all exponentials is zero. -/
lemma eq_zero_of_ex {χ : T.H} (h : ∀ f, IsPosTest f → ⟪χ, ex T f⟫_ℂ = 0) : χ = 0 := by
  refine dense_all T fun n f hf => ?_
  have h1 : Tendsto (fun m : ℕ => ⟪χ, T.locVec n f (quoP n (1 / ((m : ℝ) + 1)))⟫_ℂ) atTop (𝓝 ⟪χ, vec T n f⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_quoP T hf.pos)
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ f ∈ G T 0 0 0, ⟪χ, f.1⟫_ℂ = 0 := fun q hq =>
    G_induction (P := fun ψ _ => ⟪χ, ψ⟫_ℂ = 0) (fun f hf => h f (tst_pos0 hf le_rfl)) (inner_zero_right _) (fun _ _ _ _ e1 e2 => by rw [inner_add_right, e1, e2, add_zero])
      (fun c _ _ e1 => by rw [inner_smul_right, e1, mul_zero]) hq
  have h3 : ∀ m : ℕ, ⟪χ, T.locVec n f (quoP n (1 / ((m : ℝ) + 1)))⟫_ℂ = 0 := fun m => by
    have hT : ∀ l, f l ∈ Tst 0 0 0 := fun l => ⟨(hf.pos l).1, fun b hb => by rw [zero_mul, rt_zero]; exact hf.pos l⟩
    exact h2 _ (trig_mem_G le_rfl hT (quoP_mem n _))
  simp only [h3]
  exact tendsto_const_nhds

/-- The semigroup is continuous at time zero, weakly. -/
lemma heat_tendsto (φ ψ : T.H) : Tendsto (fun n : ℕ => ⟪φ, T.heat (1 / ((n : ℝ) + 1)) ψ⟫_ℂ) atTop (𝓝 ⟪φ, ψ⟫_ℂ) := by
  have h1 : Rep T (ContinuousLinearMap.id ℂ T.H) (eE 0) := by
    have := rep_heat T le_rfl
    have h0 : T.heat 0 = ContinuousLinearMap.id ℂ T.H := by
      have e : D T 0 = T.heat 0 := by simpa using D_ofReal T 0
      refine Rep.ext (T := T) (g := fun _ => 1) (this.congr fun k _ => by simp [eE]) fun ψ => ?_
      have h2 := T.spec_U ψ 0
      rw [T.U_zero] at h2
      rw [h2]
      exact integral_congr_ae (Eventually.of_forall fun k => by simp [mink])
    rw [h0] at this
    simpa using this
  refine weak_of_quad (B := fun n : ℕ => T.heat (1 / ((n : ℝ) + 1))) (B₀ := ContinuousLinearMap.id ℂ T.H) (fun ψ => ?_) φ ψ
  have h2 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
  simp only [rep_heat T (h2 _) ψ, h1 ψ]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (measurable_eE _).aestronglyMeasurable) (integrable_const _)
    (fun n => (energy_ae T ψ).mono fun k hk => norm_eE_le (by rw [Complex.ofReal_re]; exact h2 n) k hk) (Eventually.of_forall fun k => ?_)
  have h3 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 : Continuous fun ζ : ℂ => eE ζ k := by unfold eE; fun_prop
  rw [Complex.ofReal_zero] at h3
  exact (h4.tendsto 0).comp h3

/-- Tests far up in time stay at positive times under rotations by small angles. -/
lemma exists_translate (hκ : |κ| ≤ Real.pi / 4) {f : Vec3 → ℝ} (hf : IsPosTest f) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, t₀ ≤ t → translate (0, 0, t) f ∈ Tst i κ 1 := by
  obtain ⟨M, hM⟩ := hf.1.2.isCompact.isBounded.exists_norm_le
  refine ⟨2 * |M| + 1, by positivity, fun t ht => ?_⟩
  let e : Vec3 ≃ₜ Vec3 := Homeomorph.subRight ((0, 0, t) : Vec3)
  have h1 : IsTest (translate (0, 0, t) f) := ⟨hf.1.1.comp (contDiff_id.sub contDiff_const), hf.1.2.comp_homeomorph e⟩
  refine ⟨h1, fun b hb => ⟨isTest_rt h1 _ _, fun x hx => ?_⟩⟩
  rw [tsupport_rt] at hx
  have hx1 : rotE i (κ * b) x - (0, 0, t) ∈ tsupport f := by
    have h2 : tsupport (translate (0, 0, t) f) = e ⁻¹' tsupport f := tsupport_comp_eq_preimage f e
    rw [Set.mem_preimage, h2] at hx
    exact hx
  set y := rotE i (κ * b) x with hy
  have hxy : x = rotE i (-(κ * b)) y := by rw [hy, rotE_add, neg_add_cancel, rotE_zero]
  have hn := hM _ hx1
  have hp : 0 < (y - (0, 0, t)).2.2 := hf.2 hx1
  simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff, Prod.fst_sub, Prod.snd_sub, sub_zero] at hn hp
  have hang : |κ * b| ≤ Real.pi / 4 := by
    rw [abs_mul]
    calc |κ| * |b| ≤ |κ| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb.1]; exact hb.2) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hκ
  have hcos : 1 / 2 ≤ Real.cos (κ * b) := by
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos |κ * b| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hang
    rw [Real.cos_abs, Real.cos_pi_div_four] at h2
    have h3 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have hsin := Real.abs_sin_le_one (κ * b)
  have hMM := le_abs_self M
  have key : ∀ w : ℝ, |w| ≤ M → 0 < w * Real.sin (-(κ * b)) + y.2.2 * Real.cos (-(κ * b)) := by
    intro w hw
    rw [Real.sin_neg, Real.cos_neg]
    have h2 : |w * Real.sin (κ * b)| ≤ |M| := by
      rw [abs_mul]
      calc |w| * |Real.sin (κ * b)| ≤ |M| * 1 := mul_le_mul (hw.trans hMM) hsin (abs_nonneg _) (abs_nonneg _)
        _ = |M| := mul_one _
    have h3 := (abs_le.1 h2).2
    have h4 : t < y.2.2 := by linarith
    have h5 : (2 * |M| + 1) * (1 / 2) ≤ y.2.2 * Real.cos (κ * b) := mul_le_mul (by linarith) hcos (by norm_num) (by linarith [abs_nonneg M])
    linarith
  change 0 < x.2.2
  rw [hxy]
  unfold rotE
  split_ifs
  · exact key _ hn.1
  · exact key _ hn.2.1

/-- **The domains are dense.** -/
theorem dense_Dom (hκ : |κ| ≤ Real.pi / 4) : Dense (Dom T i κ 1 : Set T.H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro χ hχ
  refine eq_zero_of_ex fun f hf => ?_
  obtain ⟨t₀, ht₀, h⟩ := exists_translate (i := i) hκ hf
  have h1 : ∀ t, t₀ ≤ t → ⟪χ, T.heat t (ex T f)⟫_ℂ = 0 := fun t ht => by
    rw [ex, T.heat_locVec t 1 _ _ (ht₀.le.trans ht) (fun _ => hf) (polyGrowth_chr _)]
    have := (Submodule.mem_orthogonal _ _).1 hχ _ (ex_mem_Dom (h t ht))
    rw [← inner_conj_symm]
    exact (congrArg _ this).trans (map_zero _)
  let g : ℂ → ℂ := fun ζ => ⟪χ, D T ζ (ex T f)⟫_ℂ
  have hg : DifferentiableOn ℂ g {ζ | 0 < ζ.re} := fun ζ hζ => by
    have h2 : DifferentiableAt ℂ (fun ζ => D T ζ (ex T f)) ζ := (differentiableAt_D T hζ).clm_apply (differentiableAt_const _)
    exact ((innerSL ℂ χ).differentiableAt.comp ζ h2).differentiableWithinAt
  have ho : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected {ζ : ℂ | 0 < ζ.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hmem : ((t₀ + 1 : ℝ) : ℂ) ∈ {ζ : ℂ | 0 < ζ.re} := by
    change 0 < ((t₀ + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; linarith
  have hfr : ∃ᶠ ζ in 𝓝[≠] ((t₀ + 1 : ℝ) : ℂ), g ζ = 0 := by
    have h2 : Tendsto (fun n : ℕ => ((t₀ + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] ((t₀ + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine (Complex.continuous_ofReal.tendsto _).comp ?_
        simpa using (tendsto_const_nhds (x := t₀ + 1)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · intro h3
        have h4 : t₀ + 1 + 1 / ((n : ℝ) + 1) = t₀ + 1 := Complex.ofReal_injective h3
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine h2.frequently (Frequently.of_forall fun n => ?_)
    change ⟪χ, D T _ (ex T f)⟫_ℂ = 0
    rw [D_ofReal]
    refine h1 _ ?_
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hz := (hg.analyticOnNhd ho).eqOn_zero_of_preconnected_of_frequently_eq_zero hpc hmem hfr
  refine tendsto_nhds_unique (heat_tendsto χ (ex T f)) ?_
  have h3 : ∀ n : ℕ, ⟪χ, T.heat (1 / ((n : ℝ) + 1)) (ex T f)⟫_ℂ = 0 := fun n => by
    have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h5 := hz (x := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) (by change 0 < Complex.re _; rw [Complex.ofReal_re]; exact h4)
    change ⟪χ, D T _ (ex T f)⟫_ℂ = 0 at h5
    rwa [D_ofReal] at h5
  simp only [h3]
  exact tendsto_const_nhds

/-- The operator is well defined. -/
lemma G_functional (hE : EuclideanInvariance S) (hκ : |κ| ≤ Real.pi / 4) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {ψ φ φ' : T.H} (h : (ψ, φ) ∈ G T i κ a)
    (h' : (ψ, φ') ∈ G T i κ a) : φ = φ' := by
  have h0 : (0, φ - φ') ∈ G T i κ a := by
    have := sub_mem h h'
    rwa [Prod.mk_sub_mk, sub_self] at this
  have h1 : ∀ χ ∈ Dom T i κ 1, ⟪χ, φ - φ'⟫_ℂ = 0 := by
    rintro χ hχ
    obtain ⟨χ', h2⟩ := mem_Dom.1 hχ
    have h3 : χ ∈ Dom T i κ a := by
      refine G_induction (P := fun ψ _ => ψ ∈ Dom T i κ a) (fun f hf => ex_mem_Dom (tst_mono ha1 hf)) (zero_mem _) (fun _ _ _ _ e1 e2 => add_mem e1 e2)
        (fun c _ _ e1 => Submodule.smul_mem _ c e1) h2
    obtain ⟨χ'', h4⟩ := mem_Dom.1 h3
    have h5 := G_symm hE ha h0 h4
    rw [inner_zero_left] at h5
    rw [← inner_conj_symm, h5, map_zero]
  have h2 := (dense_Dom (T := T) (i := i) hκ).eq_zero_of_inner_left (𝕜 := ℂ) (x := φ - φ') fun v hv => by
    rw [← inner_conj_symm, h1 v hv, map_zero]
  exact sub_eq_zero.1 h2

end

end IsingCompleteness.LimB
