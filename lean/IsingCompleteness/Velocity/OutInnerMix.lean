-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingRows

/-!
# Functions of the spins in distant regions are almost independent

1. Two functions of finitely many spins, at a distance of `d R`: the mean of the product is the product of the means up to `ε E|F| E|G|`.
2. The same for finitely many functions.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutInner
open scoped BigOperators
open MeasureTheory Filter Emb

section two
variable {S : ScalingSequence} {k : ℕ}

/-- The configuration `u` on `U`, and `false` elsewhere. -/
noncomputable def fill (U : Finset Site) (u : U → Bool) : Spins := by
  classical exact fun x => if h : x ∈ U then u ⟨x, h⟩ else false

lemma fill_mem {U : Finset Site} (u : U → Bool) {x : Site} (hx : x ∈ U) : fill U u x = u ⟨x, hx⟩ := by
  unfold fill
  rw [dite_eq_left hx]

/-- The spins on `U`. -/
def cut (U : Finset Site) (σ : Spins) : U → Bool := fun x => σ x.1

lemma measurable_cut (U : Finset Site) : Measurable (cut U) := measurable_pi_iff.2 fun x => measurable_pi_apply x.1

lemma fill_cut {E : Type*} {U : Finset Site} {F : Spins → E} (hF : LocalOn U F) (σ : Spins) : F (fill U (cut U σ)) = F σ :=
  hF _ _ fun _ hx => fill_mem _ hx

/-- The mean of a function of the spins on `U` and on `V` is a finite sum. -/
lemma mean_pair {U V : Finset Site} {F G : Spins → ℂ} (hF : LocalOn U F) (hG : LocalOn V G) :
    ∫ σ, F σ * G σ ∂(S.μ k) = ∑ u : U → Bool, ∑ v : V → Bool, ((S.μ k).real {σ | cut U σ = u ∧ cut V σ = v} : ℂ) * (F (fill U u) * G (fill V v)) := by
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  have hm : Measurable fun σ : Spins => (cut U σ, cut V σ) := (measurable_cut U).prodMk (measurable_cut V)
  have : IsFiniteMeasure ((S.μ k).map fun σ => (cut U σ, cut V σ)) := Measure.isFiniteMeasure_map _ _
  have h1 : ∫ σ, F σ * G σ ∂(S.μ k) = ∫ w : (U → Bool) × (V → Bool), F (fill U w.1) * G (fill V w.2) ∂((S.μ k).map fun σ => (cut U σ, cut V σ)) := by
    rw [integral_map hm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => by simp only [fill_cut hF, fill_cut hG])
  rw [h1, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton _), Complex.real_smul]
  congr 3
  ext σ
  simp [Prod.ext_iff]

lemma mean_one {U : Finset Site} {F : Spins → ℂ} (hF : LocalOn U F) :
    ∫ σ, F σ ∂(S.μ k) = ∑ u : U → Bool, ((S.μ k).real {σ | cut U σ = u} : ℂ) * F (fill U u) := by
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  have hm := measurable_cut U
  have : IsFiniteMeasure ((S.μ k).map (cut U)) := Measure.isFiniteMeasure_map _ _
  have h1 : ∫ σ, F σ ∂(S.μ k) = ∫ w : U → Bool, F (fill U w) ∂((S.μ k).map (cut U)) := by
    rw [integral_map hm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => by simp only [fill_cut hF])
  rw [h1, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton _), Complex.real_smul]
  rfl

lemma near_one {a c δ : ℝ} (ha : 0 < a) (hc : 0 < c) (h : |Real.log (a / c)| ≤ δ) : |a - c| ≤ (Real.exp δ - 1) * c := by
  have hr : 0 < a / c := div_pos ha hc
  have h2 : a / c ≤ Real.exp δ := by
    rw [← Real.exp_log hr]; exact Real.exp_le_exp.2 (abs_le.1 h).2
  have h3 : Real.exp (-δ) ≤ a / c := by
    rw [← Real.exp_log hr]; exact Real.exp_le_exp.2 (abs_le.1 h).1
  have h4 : 2 ≤ Real.exp δ + Real.exp (-δ) := by linarith [Real.add_one_le_exp δ, Real.add_one_le_exp (-δ)]
  have h5 : a - c = (a / c - 1) * c := by field_simp
  rw [h5, abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hc.le

/-- The weights of the patterns on two distant sets. -/
lemma pair_weight {C ν d : ℝ} (hB : S.PinsBulk k d C ν) {p : ℕ} {U V : Finset Site} (hUV : Disjoint U V) (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) (u : U → Bool) (v : V → Bool) :
    |(S.μ k).real {σ | cut U σ = u ∧ cut V σ = v} - (S.μ k).real {σ | cut U σ = u} * (S.μ k).real {σ | cut V σ = v}| ≤
      (Real.exp (C * p * Real.exp (-(ν * d))) - 1) * ((S.μ k).real {σ | cut U σ = u} * (S.μ k).real {σ | cut V σ = v}) := by
  classical
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  let ζ : Spins := fun x => if x ∈ U then fill U u x else fill V v x
  have z1 : ∀ x (hx : x ∈ U), ζ x = u ⟨x, hx⟩ := fun x hx => by simp only [ζ]; rw [ite_eq_left hx, fill_mem u hx]
  have z2 : ∀ x (hx : x ∈ V), ζ x = v ⟨x, hx⟩ := fun x hx => by
    simp only [ζ]; rw [ite_eq_right (Finset.disjoint_right.1 hUV hx), fill_mem v hx]
  have e1 : {σ | cut U σ = u} = {σ | AgreeOn (U ∪ ∅) ζ σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, AgreeOn, Finset.union_empty]
    exact ⟨fun h x hx => by rw [z1 x hx, ← h]; rfl, fun h => funext fun x => by rw [← z1 x.1 x.2, h x.1 x.2]; rfl⟩
  have e2 : {σ | cut V σ = v} = {σ | AgreeOn (V ∪ ∅) ζ σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, AgreeOn, Finset.union_empty]
    exact ⟨fun h x hx => by rw [z2 x hx, ← h]; rfl, fun h => funext fun x => by rw [← z2 x.1 x.2, h x.1 x.2]; rfl⟩
  have e3 : {σ | cut U σ = u ∧ cut V σ = v} = {σ | AgreeOn (U ∪ V ∪ ∅) ζ σ} := by
    have : {σ | cut U σ = u ∧ cut V σ = v} = {σ | cut U σ = u} ∩ {σ | cut V σ = v} := rfl
    rw [this, e1, e2]
    ext σ
    simp only [Set.mem_ofPred_eq, AgreeOn, Finset.union_empty, Set.mem_inter_iff, Finset.mem_union]
    exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
  have e0 : (S.μ k).real {σ | AgreeOn ∅ ζ σ} = 1 := by
    have : {σ : Spins | AgreeOn ∅ ζ σ} = Set.univ := by ext σ; simp [AgreeOn]
    rw [this, probReal_univ]
  have h := hB p U V ∅ hUV (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) hcov hdist ζ
  rw [e0, mul_one, ← e1, ← e2, ← e3] at h
  have hpos : ∀ A : Finset Site, 0 < (S.μ k).real {σ | AgreeOn A ζ σ} := fun A => IsingCompleteness.cylProb_pos _ _ (S.bulk k) A ζ
  refine near_one ?_ (mul_pos ?_ ?_) h
  · rw [e3]; exact hpos _
  · rw [e1]; exact hpos _
  · rw [e2]; exact hpos _

/-- **Two functions of distant spins are almost independent.** -/
theorem mix_two {C ν d : ℝ} (hB : S.PinsBulk k d C ν) {p : ℕ} {U V : Finset Site} (hUV : Disjoint U V) (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) {F G : Spins → ℂ} (hF : LocalOn U F) (hG : LocalOn V G) :
    ‖∫ σ, F σ * G σ ∂(S.μ k) - (∫ σ, F σ ∂(S.μ k)) * ∫ σ, G σ ∂(S.μ k)‖ ≤
      (Real.exp (C * p * Real.exp (-(ν * d))) - 1) * ((∫ σ, ‖F σ‖ ∂(S.μ k)) * ∫ σ, ‖G σ‖ ∂(S.μ k)) := by
  have hn : ∀ {W : Finset Site} {H : Spins → ℂ}, LocalOn W H → ∫ σ, ‖H σ‖ ∂(S.μ k) = ∑ u : W → Bool, (S.μ k).real {σ | cut W σ = u} * ‖H (fill W u)‖ := by
    intro W H hH
    have h1 := mean_one (S := S) (k := k) (U := W) (F := fun σ => ((‖H σ‖ : ℝ) : ℂ)) fun σ τ h => by simp only [hH σ τ h]
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  rw [mean_pair hF hG, mean_one hF, mean_one hG, hn hF, hn hG, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  have h1 := pair_weight hB hUV hcov hdist u v
  set q := (S.μ k).real {σ | cut U σ = u ∧ cut V σ = v}
  set a := (S.μ k).real {σ | cut U σ = u}
  set b := (S.μ k).real {σ | cut V σ = v}
  have h2 : (q : ℂ) * (F (fill U u) * G (fill V v)) - (a : ℂ) * F (fill U u) * ((b : ℂ) * G (fill V v)) = ((q - a * b : ℝ) : ℂ) * (F (fill U u) * G (fill V v)) := by
    push_cast; ring
  rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The mean of the absolute value of a product. -/
theorem mix_two_abs {C ν d : ℝ} (hB : S.PinsBulk k d C ν) {p : ℕ} {U V : Finset Site} (hUV : Disjoint U V) (hcov : CoveredBy (S.R k) p (U : Set Site))
    (hdist : ∀ x ∈ U, ∀ y ∈ V, d * S.R k ≤ (siteDist x y : ℝ)) {F G : Spins → ℂ} (hF : LocalOn U F) (hG : LocalOn V G) :
    ∫ σ, ‖F σ * G σ‖ ∂(S.μ k) ≤ Real.exp (C * p * Real.exp (-(ν * d))) * ((∫ σ, ‖F σ‖ ∂(S.μ k)) * ∫ σ, ‖G σ‖ ∂(S.μ k)) := by
  have h1 := mix_two hB hUV hcov hdist (F := fun σ => ((‖F σ‖ : ℝ) : ℂ)) (G := fun σ => ((‖G σ‖ : ℝ) : ℂ)) (fun σ τ h => by simp only [hF σ τ h])
    fun σ τ h => by simp only [hG σ τ h]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h1
  have h2 := (abs_le.1 h1).2
  simp only [norm_mul]
  linarith

end two

section many
variable {S : ScalingSequence} {k : ℕ}

lemma localOn_prod {κ : Type*} [DecidableEq κ] (s : Finset κ) (U : κ → Finset Site) (φ : κ → Spins → ℂ) (hφ : ∀ c, LocalOn (U c) (φ c)) :
    LocalOn (s.biUnion U) fun σ => ∏ c ∈ s, φ c σ := fun σ τ h =>
  Finset.prod_congr rfl fun c hc => hφ c σ τ fun x hx => h x (Finset.mem_biUnion.2 ⟨c, hc, hx⟩)

/-- **Functions of the spins in several distant regions are almost independent.** -/
theorem mix_prod {C ν d : ℝ} (hB : S.PinsBulk k d C ν) (hC : 0 ≤ C) (hd : 0 < d) (hR : 0 < S.R k) {p : ℕ} {κ : Type*} (s : Finset κ) (U : κ → Finset Site)
    (hcov : ∀ c, CoveredBy (S.R k) p (U c : Set Site)) (hdist : ∀ c c', c ≠ c' → ∀ x ∈ U c, ∀ y ∈ U c', d * S.R k ≤ (siteDist x y : ℝ))
    (φ : κ → Spins → ℂ) (hφ : ∀ c, LocalOn (U c) (φ c)) :
    ‖∫ σ, ∏ c ∈ s, φ c σ ∂(S.μ k) - ∏ c ∈ s, ∫ σ, φ c σ ∂(S.μ k)‖ ≤ (Real.exp (C * p * Real.exp (-(ν * d))) ^ s.card - 1) * ∏ c ∈ s, ∫ σ, ‖φ c σ‖ ∂(S.μ k) ∧
      ∫ σ, ‖∏ c ∈ s, φ c σ‖ ∂(S.μ k) ≤ Real.exp (C * p * Real.exp (-(ν * d))) ^ s.card * ∏ c ∈ s, ∫ σ, ‖φ c σ‖ ∂(S.μ k) := by
  classical
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  set q := Real.exp (C * p * Real.exp (-(ν * d)))
  have hq : 1 ≤ q := Real.one_le_exp (by positivity)
  have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hdist' : ∀ x ∈ U c, ∀ y ∈ s.biUnion U, d * S.R k ≤ (siteDist x y : ℝ) := fun x hx y hy => by
      obtain ⟨c', hc', hy'⟩ := Finset.mem_biUnion.1 hy
      exact hdist c c' (fun h => hc (h ▸ hc')) x hx y hy'
    have hdisj : Disjoint (U c) (s.biUnion U) := Finset.disjoint_left.2 fun x hx hy => by
      have h1 := hdist' x hx x hy
      have h2 : siteDist x x = 0 := by simp [siteDist]
      rw [h2, Int.cast_zero] at h1
      exact absurd h1 (not_le.2 (mul_pos hd hR'))
    have h1 := mix_two hB hdisj (hcov c) hdist' (hφ c) (localOn_prod s U φ hφ)
    have h2 := mix_two_abs hB hdisj (hcov c) hdist' (hφ c) (localOn_prod s U φ hφ)
    simp only [Finset.prod_insert hc, Finset.card_insert_of_notMem hc]
    set a := ∫ σ, ‖φ c σ‖ ∂(S.μ k)
    set P := ∏ c ∈ s, ∫ σ, ‖φ c σ‖ ∂(S.μ k)
    have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
    have hI : ‖∫ σ, φ c σ ∂(S.μ k)‖ ≤ a := norm_integral_le_integral_norm _
    constructor
    · have e : ∫ σ, φ c σ * ∏ c ∈ s, φ c σ ∂(S.μ k) - (∫ σ, φ c σ ∂(S.μ k)) * ∏ c ∈ s, ∫ σ, φ c σ ∂(S.μ k) =
          (∫ σ, φ c σ * ∏ c ∈ s, φ c σ ∂(S.μ k) - (∫ σ, φ c σ ∂(S.μ k)) * ∫ σ, ∏ c ∈ s, φ c σ ∂(S.μ k)) +
            (∫ σ, φ c σ ∂(S.μ k)) * (∫ σ, ∏ c ∈ s, φ c σ ∂(S.μ k) - ∏ c ∈ s, ∫ σ, φ c σ ∂(S.μ k)) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc _ ≤ (q - 1) * (a * (q ^ s.card * P)) + a * ((q ^ s.card - 1) * P) := by
            refine add_le_add (h1.trans ?_) (mul_le_mul hI ih1 (norm_nonneg _) ha)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih2 ha) (by linarith)
        _ = _ := by ring
    · refine h2.trans ?_
      calc _ ≤ q * (a * (q ^ s.card * P)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih2 ha) (by linarith)
        _ = _ := by ring

end many

end IsingCompleteness.VelMain.OutInner
