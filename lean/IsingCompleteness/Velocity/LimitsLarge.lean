-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsMain

/-!
# No large velocities

The second derivative `∂² ρ` in the direction of the motion is at least `m` if one of the velocities is large (`exists_gpB`). So the values of functions with support at large velocities tend to zero on controlled vectors, and with the
localization at the scale of the time this gives `velocity_bound_proof`.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

section
variable {P : CalcParam}

/-- A cluster with a large velocity. -/
theorem cluster_low {n : ℕ} {l : Fin n → Pt} (hl : l ∈ RS P n) (C : Finset (Fin n)) (c₀ : Fin n) (hc₀ : c₀ ∈ C) {B : ℝ} (hB : ∀ i ∈ C, ‖(l i).2.2 - (l c₀).2.2‖ ≤ B) (hx : B + 3 < ‖(l c₀).2.2‖) :
    P.m ≤ 2 * ‖∑ i ∈ C, dd 1 l i‖ ^ 2 / ∑ i ∈ C, en l i := by
  have hos := rs_sub_os hl
  have hm := P.m_pos
  set e := ∑ i ∈ C, (l i).1 with he
  have he0 : (l c₀).1 ≤ e := Finset.single_le_sum (f := fun i => (l i).1) (fun i _ => (hos i).le) hc₀
  have he1 : 5 / 6 * P.m < e := (rs_low hl c₀).trans_le he0
  have he2 : 0 < e := by linarith
  have h1 : ‖∑ i ∈ C, (l i).2.1‖ ≤ 7 / 6 * e := by
    refine (norm_sum_le _ _).trans ?_
    rw [he, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (rs_mom hl i).le
  have h2 : ‖∑ i ∈ C, (l i).1 • ((l i).2.2 - (l c₀).2.2)‖ ≤ e * B := by
    refine (norm_sum_le _ _).trans ?_
    rw [he, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_smul, Real.norm_of_nonneg (hos i).le]
    exact mul_le_mul_of_nonneg_left (hB i hi) (hos i).le
  have h3 : e • (l c₀).2.2 = ∑ i ∈ C, (l i).2.1 - ∑ i ∈ C, dd 1 l i - ∑ i ∈ C, (l i).1 • ((l i).2.2 - (l c₀).2.2) := by
    rw [he, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dd]
    module
  have h4 : e * ‖(l c₀).2.2‖ ≤ 7 / 6 * e + ‖∑ i ∈ C, dd 1 l i‖ + e * B := by
    have h5 : ‖e • (l c₀).2.2‖ = e * ‖(l c₀).2.2‖ := by rw [norm_smul, Real.norm_of_nonneg he2.le]
    rw [← h5, h3]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 le_rfl)) h2)
  have h6 : e ≤ ‖∑ i ∈ C, dd 1 l i‖ := by
    have := mul_le_mul_of_nonneg_left hx.le he2.le
    nlinarith
  change P.m ≤ 2 * ‖∑ i ∈ C, dd 1 l i‖ ^ 2 / e
  rw [le_div_iff₀ he2]
  have h7 : e ^ 2 ≤ ‖∑ i ∈ C, dd 1 l i‖ ^ 2 := pow_le_pow_left₀ he2.le h6 2
  nlinarith

/-- A choice of the parameters for which close points merge, and `∂² ρ` is large for large velocities. -/
theorem exists_gpB (Z : Cut) (P : CalcParam) : ∃ (G : GP) (ℓ : ℝ), G.Merges P (2 * P.ε₀) ∧ 0 ≤ ℓ ∧ ∀ n, ∀ l ∈ RS P n, (∃ c, ℓ < ‖(l c).2.2‖) → P.m ≤ G.Q n l := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hε := P.ε₀_pos
  obtain ⟨σ₀, c₀, hσ₀, hc₀, hmg⟩ := Graf.merge Z.θ (P.m / 2) (2 * P.Y) (by linarith) (by linarith [P.Y_large])
  obtain ⟨σ₁, c₁, C₁, hσ₁, hc₁, hC₁, hgeo⟩ := Graf.relevant_geometry (P.m / 2) (2 * P.Y) (by linarith) (by linarith [P.Y_large])
  let σ := min σ₀ σ₁
  have hσ : 0 < σ := lt_min hσ₀ hσ₁
  let ε := 2 * P.ε₀ / c₀
  have hε0 : 0 < ε := by positivity
  let G : GP := { θ := Z.θ, σ := σ, εs := {ε}, a := 1, σ_pos := hσ, pos := fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hε0, ne := Finset.singleton_nonempty _, a_pos := one_pos, a_le := le_rfl }
  refine ⟨G, C₁ * ε + 3, fun x hx n n' π E k E' k' hπ hE hEs hmer hd => ?_, by positivity, fun n l hl ⟨c, hc⟩ => ?_⟩
  · have hx' : x = ε := Finset.mem_singleton.1 hx
    subst hx'
    refine (hmg (Fin n) (Fin n') π _ σ E k E' k' hπ hε0 hσ (min_le_left _ _) ⟨hE, hEs⟩ hmer fun i j hij => (hd i j hij).trans (le_of_eq ?_)).1
    dsimp only [ε]
    field_simp
  · have hos := rs_sub_os hl
    have hQ : G.Q n l = iteratedDeriv 2 (fun s : ℝ => Graf.R Z.θ ε σ (en l) (kk 1 l + s • dd 1 l)) 0 := Finset.sum_singleton _ _
    rw [hQ]
    refine le_trans ?_ (Graf.R_deriv2 Z.θ ε σ hε0 hσ (en l) hos (kk 1 l) (dd 1 l))
    have hw := Graf.weight_sum Z.θ ε σ hε0 hσ (en l) (kk 1 l)
    calc P.m = ∑ a, Graf.weight Z.θ ε σ (en l) (kk 1 l) a * P.m := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => ?_
    by_cases h0 : Graf.weight Z.θ ε σ (en l) (kk 1 l) a = 0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (Graf.weight_nonneg _ _ _ _ _ _)
      have hrel := Graf.relevant_of_weight Z.θ ε σ hσ (en l) (kk 1 l) a h0
      have hC := a.part_mem.2 (Finset.mem_univ c)
      have hcC : c ∈ a.part c := a.mem_part (Finset.mem_univ c)
      have h1 := cluster_low hl (a.part c) c hcC (B := C₁ * ε) (fun i hi => by
        have h2 := (hgeo (Fin n) ε σ (en l) (kk 1 l) a hε0 hσ (min_le_right _ _) (admissible hl) hrel i c).1 ⟨a.part c, hC, hi, hcC⟩
        rwa [pos_kk 1 hos, pos_kk 1 hos, one_smul, one_smul] at h2) hc
      refine h1.trans (Finset.single_le_sum (f := fun C => 2 * ‖∑ i ∈ C, dd 1 l i‖ ^ 2 / ∑ i ∈ C, en l i) (fun C _ => ?_) hC)
      exact div_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hos i).le)

/-- Cutoffs with values between zero and one. -/
theorem cut01 (G : GP) {r : ℝ} (hr : P.ε₀ < r) (hG : G.Merges P r) (K₁ : ℝ) : ∃ χ : ∀ n, (Fin n → Pt) → ℝ, FV P χ ∧ (∀ n l, 0 ≤ χ n l ∧ χ n l ≤ 1) ∧ (∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ K₁) → χ n l = 1) ∧ ∀ n, ∀ l ∉ RS P n, χ n l = 0 := by
  obtain ⟨C, hC, hg⟩ := g_bdd G P K₁
  refine ⟨G.obs P Real.smoothTransition (C + 1), obs_fv G hr hG Real.smoothTransition.contDiff (fun y hy => Real.smoothTransition.zero_of_nonpos hy) _, fun n l => ?_, fun n l hl hK => ?_, fun n l hl => if_neg hl⟩
  · unfold GP.obs
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rw [obs_eq G _ _ hl]
    have h1 := (abs_le.1 (hg n l hl hK)).1
    exact Real.smoothTransition.one_of_one_le (by linarith)

theorem tendsto_zero_of_small {x : ℝ → ℝ} (h0 : ∀ t, 0 ≤ x t) (h : ∀ ε > 0, ∀ᶠ t in atTop, x t ≤ ε) : Tendsto x atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 t)]
  linarith

end

section
variable {Z : Cut} {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- A symbol of a function that is one where `w` does not vanish, times the symbol of `w`. -/
theorem diag_comp_dg {ι : Type} [Fintype ι] [DecidableEq ι] {f : ∀ n, (Fin n → Pt) → ℂ} {w : ∀ n, (Fin n → Pt) → ℝ} (h : ∀ n l, w n l ≠ 0 → f n l = 1) :
    (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l).comp (dg ι w) = dg ι w := by
  classical
  funext a b n o t l
  have e : (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l).comp (dg ι w) a b n o t l = ∑ y : Fin n → ι, (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) (one ι) b n y t l * dg ι w a (one ι) n o y l :=
    single_sum (ι := ι) (fun x => ∑ y : Fin n → ι, (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) x b n y t l * dg ι w a x n o y l)
  have hd : ∀ y : Fin n → ι, (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) (one ι) b n y t l = if @Eq (Fin n → ι) y t ∧ @Function.Surjective (Fin n) ι y then f n l else 0 := fun y => by
    have hw : one ι = b := rfl
    unfold Sym.diag
    refine (dif_pos hw).trans ?_
    by_cases h1 : @Eq (Fin n → ι) y t ∧ @Function.Surjective (Fin n) ι y
    · rw [if_pos h1]; exact if_pos h1
    · rw [if_neg h1]; exact if_neg h1
  have hz : ∀ y ∈ (Finset.univ : Finset (Fin n → ι)), y ≠ t → (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) (one ι) b n y t l * dg ι w a (one ι) n o y l = 0 := fun y _ hy => by
    rw [hd, if_neg fun h => hy h.1, zero_mul]
  refine e.trans ((Finset.sum_eq_single (t : Fin n → ι) hz fun h => absurd (Finset.mem_univ _) h).trans ?_)
  refine (congrArg₂ (· * ·) (hd t) (dg_apply a (one ι) n o t l)).trans ?_
  refine Eq.trans ?_ (dg_apply a b n o t l).symm
  · by_cases h1 : @Eq (Fin n → ι) o t ∧ @Function.Surjective (Fin n) ι o
    · obtain ⟨h2, h3⟩ := h1
      have h4 : @Function.Surjective (Fin n) ι t := by rw [← h2]; exact h3
      rw [if_pos ⟨rfl, h4⟩, if_pos ⟨h2, h3⟩]
      by_cases h5 : w n l = 0
      · rw [h5, Complex.ofReal_zero, mul_zero]
      · rw [h n l h5, one_mul]
    · rw [if_neg h1, mul_zero]

/-- **Lemma 5.16, second part, for one cutoff**: the operator of a cutoff that is one for velocities at most `ℓ` tends to the identity. -/
theorem cut_tends (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (G : GP) (ℓ : ℝ) (hG : G.Merges P (2 * P.ε₀)) (hℓ : 0 ≤ ℓ) (hQ : ∀ n, ∀ l ∈ RS P n, (∃ c, ℓ < ‖(l c).2.2‖) → P.m ≤ G.Q n l) {w : ∀ n, (Fin n → Pt) → ℝ} (hw : FV P w)
    (hw01 : ∀ n l, 0 ≤ w n l ∧ w n l ≤ 1) (hw1 : ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ ℓ) → w n l = 1) (ι : Type) [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) (hu : T.Occupied (val1 u)) (hE : EnergiesIn (T.stepH ι) (Iic (P.Y / 8)) (val1 u)) :
    Tendsto (fun t => ‖opt 𝒞 t (dg ι w) (T.evolF _ t u) - T.evolF _ t u‖) atTop (nhds 0) := by
  have hm := P.m_pos
  have hY : 0 < P.Y := hm.trans_le P.Y_large
  have hr : P.ε₀ < 2 * P.ε₀ := by linarith [P.ε₀_pos]
  let D := labels P ι + labels P ι
  have hD : 0 < D := by dsimp only [D]; linarith [labels_one P ι]
  refine tendsto_zero_of_small (fun t => norm_nonneg _) fun ε hε => ?_
  -- the radius
  obtain ⟨ϱ, t₁, hϱ, ht₁, hball⟩ := late_ball Em hIn hω P ι u hu (P.Y / 8) (by linarith) hE (ε / (4 * (D + 2))) (by positivity)
  obtain ⟨χ, hχ, hχ01, hχ1, -⟩ := cut01 G hr hG (max ℓ (2 * (ϱ + 𝒞.r₀)))
  obtain ⟨C1, t2, hC1, ht2, g1⟩ := opt_cut 𝒞 ι hχ (by linarith : 0 ≤ ϱ) (fun n l hl hx => hχ1 n l hl fun c => (hx c).trans (le_max_right _ _)) 1 one_pos
  -- the difference of the two cutoffs
  let Λ : Sym (Idx.single ι) (Idx.single ι) := fun a b n o t l => dg ι w a b n o t l + (-1 : ℂ) * dg ι χ a b n o t l
  have hΛ : VS P Λ := hw.vs.add (hχ.vs.smul (-1))
  have hΛe : ∀ n (o t : Fin n → ι) l, Λ () () n o t l = 0 ∨ Λ () () n o t l = ((w n l - χ n l : ℝ) : ℂ) := fun n o t l => by
    classical
    simp only [Λ]
    rw [dg_apply () () n o t l, dg_apply () () n o t l]
    split_ifs
    · right; push_cast; ring
    · left; ring
  have hdiff : ∀ n l, |w n l - χ n l| ≤ 1 := fun n l => by
    obtain ⟨a1, a2⟩ := hw01 n l
    obtain ⟨b1, b2⟩ := hχ01 n l
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hΛn : ∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ≤ 1 := fun n o t l _ => by
    rcases hΛe n o t l with h | h
    · rw [h, norm_zero]; exact zero_le_one
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hdiff n l
  obtain ⟨Kw, Ew, rw', hrw, hwb⟩ := hw
  obtain ⟨Kχ, Eχ, rχ, hrχ, hχb⟩ := hχ
  obtain ⟨f, hf, hfQ⟩ := obs_of G hr hG (max Ew Eχ)
  have hcut := cutOK_of G hr hG
  have hsq : ∀ n o t, ∀ l ∈ RS P n, ‖Λ () () n o t l‖ ^ 2 ≤ P.m⁻¹ * der (f n) l := fun n o t l hl => by
    have hd := hf.mono n l hl
    rcases hΛe n o t l with h | h
    · rw [h, norm_zero, zero_pow two_ne_zero]
      positivity
    · by_cases h0 : w n l - χ n l = 0
      · rw [h, h0, Complex.ofReal_zero, norm_zero, zero_pow two_ne_zero]
        positivity
      · have h1 : ∃ c, ℓ < ‖(l c).2.2‖ := by
          by_contra hcon
          push Not at hcon
          refine h0 ?_
          rw [hw1 n l hl hcon, hχ1 n l hl fun c => (hcon c).trans (le_max_left _ _), sub_self]
        have h2 : ∀ c, ‖(l c).2.2‖ ≤ max Ew Eχ := fun c => by
          by_cases h3 : w n l = 0
          · have h4 : χ n l ≠ 0 := fun h4 => h0 (by rw [h3, h4, sub_self])
            exact (hχb.supp n l hl h4 c).trans (le_max_right _ _)
          · exact (hwb.supp n l hl h3 c).trans (le_max_left _ _)
        have h3 := (hQ n l hl h1).trans (hfQ n l hl h2)
        have h4 : ‖Λ () () n o t l‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hΛn n o t l hl)
        refine h4.trans ?_
        rw [← div_eq_inv_mul, le_div_iff₀ hm]
        linarith
  -- a controlled vector
  obtain ⟨u', c', q, t₃, hc', hu1, -, hu'⟩ := exists_ctrl (Em := Em) (P := P) hIn hω ι u hu hE (ε / (4 * (D + 1))) (by positivity)
  have hvan := van_ctrl 𝒞 ι ι hΛ hf hcut (inv_nonneg.2 hm.le) hsq c' hc' u' (P.Y / 4) q t₃ (by linarith) hu'
  -- norms
  obtain ⟨K₁, E₁, k1⟩ := hΛ.sbK
  obtain ⟨C2, t4, hC2, ht4, g2⟩ := opt_sup 𝒞 ι ι K₁
  have hsw : SB P Kw Ew P.ε₀ P.ε₂ 1 (dg ι w) := (hwb.sb P.ε₂).mono (fun _ => le_rfl) le_rfl hrw.le le_rfl le_rfl
  have hsχ : SB P Kχ Eχ P.ε₀ P.ε₂ 1 (dg ι χ) := (hχb.sb P.ε₂).mono (fun _ => le_rfl) le_rfl hrχ.le le_rfl le_rfl
  obtain ⟨C3, t5, hC3, ht5, g3⟩ := opt_sup 𝒞 ι ι Kχ
  let K₂ : ℕ → ℝ := fun N => Kw N + Kχ N
  have hsw2 : SB P K₂ (max Ew Eχ) P.ε₀ P.ε₂ 1 (dg ι w) := hsw.mono (fun N => by dsimp only [K₂]; linarith [hsχ.pos N]) (le_max_left _ _) le_rfl le_rfl le_rfl
  have hsχ2 : SB P K₂ (max Ew Eχ) P.ε₀ P.ε₂ 1 (dg ι χ) := hsχ.mono (fun N => by dsimp only [K₂]; linarith [hsw.pos N]) (le_max_right _ _) le_rfl le_rfl le_rfl
  obtain ⟨t6, ht6, g4⟩ := opt_add' 𝒞 (I := Idx.single ι) (J := Idx.single ι) K₂
  obtain ⟨t7, ht7, g5⟩ := opt_smul' 𝒞 (I := Idx.single ι) (J := Idx.single ι) K₂
  have hpw : ∀ C : ℝ, Tendsto (fun t : ℝ => C * 1 * t ^ (-(P.δ / 4))) atTop (nhds 0) := fun C => by
    have := (tendsto_rpow_neg_atTop (by linarith [P.δ_pos] : 0 < P.δ / 4)).const_mul (C * 1)
    rwa [mul_zero] at this
  have hcu : Tendsto (fun t : ℝ => C1 * ‖u‖ / t) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (max (max (max t₁ t2) (max t4 t5)) (max t6 t7)), (hpw C2).eventually (gt_mem_nhds one_pos), (hpw C3).eventually (gt_mem_nhds one_pos), hcu.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    hvan.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with t ht n1 n2 n3 n4
  simp only [max_le_iff] at ht
  obtain ⟨⟨⟨a1, a2⟩, a4, a5⟩, a6, a7⟩ := ht
  have ht0 : 0 ≤ t := by linarith
  have hbl : InBall P t (wide P t (Idx.single ι)) := inBall_wide ht0 _
  obtain ⟨v, hv, hv'⟩ := hball t a1
  have hYY : 2 * (P.Y / 8) ≤ P.Y := by linarith
  have b1 := g1 t a2 v _ _ hYY hv
  have b2 : ‖opt 𝒞 t Λ‖ ≤ D + 1 := (g2 t a4 E₁ 1 1 Λ k1 zero_le_one hΛn).trans (by rw [mul_one]; linarith)
  have b3 : ‖opt 𝒞 t (dg ι χ)‖ ≤ D + 1 := (g3 t a5 Eχ 1 1 (dg ι χ) hsχ zero_le_one fun n o t l _ => by
    classical
    rw [dg_apply () () n o t l]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (hχ01 n l).1]
      exact (hχ01 n l).2
    · rw [norm_zero]; exact zero_le_one).trans (by rw [mul_one]; linarith)
  have hsm := hsχ2.smul (-1)
  rw [norm_neg, norm_one, one_mul] at hsm
  have e1 : opt 𝒞 t Λ = opt 𝒞 t (dg ι w) - opt 𝒞 t (dg ι χ) := by
    have m1 : opt 𝒞 t Λ = opt 𝒞 t (dg ι w) + opt 𝒞 t (fun a b n o u l => (-1 : ℂ) * dg ι χ a b n o u l) := g4 t a6 _ _ _ _ 1 1 _ _ hbl le_rfl le_rfl hsw2 hsm
    have m2 : opt 𝒞 t (fun a b n o u l => (-1 : ℂ) * dg ι χ a b n o u l) = (-1 : ℂ) • opt 𝒞 t (dg ι χ) := g5 t a7 _ _ _ _ 1 (-1) _ hbl le_rfl le_rfl hsχ2
    rw [m1, m2]
    refine ContinuousLinearMap.ext fun y => ?_
    rw [_root_.add_apply, _root_.smul_apply, neg_one_smul ℂ, _root_.sub_apply, sub_eq_add_neg]
  set x := T.evolF _ t u with hx
  have e2 : opt 𝒞 t (dg ι w) x - x = opt 𝒞 t Λ (T.evolF _ t u') + opt 𝒞 t Λ (T.evolF _ t (u - u')) + opt 𝒞 t (dg ι χ) (x - v) + (opt 𝒞 t (dg ι χ) v - v) - (x - v) := by
    have e3 : T.evolF _ t (u - u') = x - T.evolF _ t u' := map_sub _ _ _
    rw [e3, map_sub, map_sub, e1]
    simp only [_root_.sub_apply]
    abel
  rw [e2]
  have b4 := (opt 𝒞 t Λ).le_of_opNorm_le b2 (T.evolF _ t (u - u'))
  rw [evolF_norm] at b4
  have b5 := (opt 𝒞 t (dg ι χ)).le_of_opNorm_le b3 (x - v)
  rw [mov_norm] at n4
  have b6 : (D + 1) * ‖u - u'‖ ≤ ε / 4 := by
    calc _ ≤ (D + 1) * (ε / (4 * (D + 1))) := mul_le_mul_of_nonneg_left hu1 (by linarith)
      _ = ε / 4 := by field_simp
  have b7 : (D + 1) * ‖x - v‖ + ‖x - v‖ ≤ ε / 4 := by
    calc _ = (D + 2) * ‖x - v‖ := by ring
      _ ≤ (D + 2) * (ε / (4 * (D + 2))) := mul_le_mul_of_nonneg_left hv' (by linarith)
      _ = ε / 4 := by field_simp
  have m1 := norm_sub_le (opt 𝒞 t Λ (T.evolF _ t u') + opt 𝒞 t Λ (T.evolF _ t (u - u')) + opt 𝒞 t (dg ι χ) (x - v) + (opt 𝒞 t (dg ι χ) v - v)) (x - v)
  have m2 := norm_add_le (opt 𝒞 t Λ (T.evolF _ t u') + opt 𝒞 t Λ (T.evolF _ t (u - u')) + opt 𝒞 t (dg ι χ) (x - v)) (opt 𝒞 t (dg ι χ) v - v)
  have m3 := norm_add_le (opt 𝒞 t Λ (T.evolF _ t u') + opt 𝒞 t Λ (T.evolF _ t (u - u'))) (opt 𝒞 t (dg ι χ) (x - v))
  have m4 := norm_add_le (opt 𝒞 t Λ (T.evolF _ t u')) (opt 𝒞 t Λ (T.evolF _ t (u - u')))
  linarith

/-- **No large velocities** (Lemma 5.16, second part). -/
theorem velocity_bound_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Z : Cut) (εs : Finset ℝ) : ∃ ℓ₁ : ℝ, ∀ (K : ℕ → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : ∀ n, (Fin n → Pt) → ℂ) (u : T.Fam (Idx.single ι)), InS Z P εs K (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) → (∀ n l, (∀ c, ‖(l c).2.2‖ ≤ ℓ₁) → f n l = 1) → T.Occupied (val1 u) →
      EnergiesIn (T.stepH ι) (Iic (P.Y / 8)) (val1 u) → Tendsto (fun t : ℝ => ‖opt 𝒞 t (Sym.diag (I := Idx.single ι) fun _ n _ l => f n l) (T.evolF (Idx.single ι) t u) - T.evolF (Idx.single ι) t u‖) atTop (nhds 0) := by
  have hr : P.ε₀ < 2 * P.ε₀ := by linarith [P.ε₀_pos]
  obtain ⟨G, ℓ, hG, hℓ, hQ⟩ := exists_gpB Z P
  obtain ⟨w, hw, hw01, hw1, hw0⟩ := cut01 G hr hG ℓ
  have hw' := hw
  obtain ⟨Kw, Ew, rw', hrw, hwb⟩ := hw'
  refine ⟨Ew, fun K ι _ _ f u hF hf1 hu hE => ?_⟩
  set F : Sym (Idx.single ι) (Idx.single ι) := Sym.diag fun _ n _ l => f n l with hFdef
  have hFw : F.comp (dg ι w) = dg ι w := diag_comp_dg fun n l h => hf1 n l fun c => hwb.supp n l (by
    by_contra hl
    exact h (hw0 n l hl)) h c
  have hsF : SB P (fun N => |K N|) (K 0) P.ε₀ P.ε₂ 1 F := sb_of_sym (hF.sym 1 le_rfl).1 hF.compact
  have hsw : SB P Kw Ew P.ε₀ P.ε₂ 1 (dg ι w) := (hwb.sb P.ε₂).mono (fun _ => le_rfl) le_rfl hrw.le le_rfl le_rfl
  let K₂ : ℕ → ℝ := fun N => |K N| + Kw N
  have hsF2 : SB P K₂ (K 0) P.ε₀ P.ε₂ 1 F := hsF.mono (fun N => by dsimp only [K₂]; linarith [hsw.pos N]) le_rfl le_rfl le_rfl le_rfl
  have hsw2 : SB P K₂ Ew P.ε₀ P.ε₂ 1 (dg ι w) := hsw.mono (fun N => by dsimp only [K₂]; linarith [abs_nonneg (K N)]) le_rfl le_rfl le_rfl le_rfl
  obtain ⟨C0, t1, hC0, ht1, g1⟩ := opt_norm' 𝒞 (I := Idx.single ι) (J := Idx.single ι) K₂
  have h1 := cut_tends 𝒞 hIn hω G ℓ hG hℓ hQ hw hw01 hw1 ι u hu hE
  refine tendsto_zero_of_small (fun t => norm_nonneg _) fun ε hε => ?_
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨u', c', q, t₃, hc', hu1, -, hu'⟩ := exists_ctrl (Em := Em) (P := P) hIn hω ι u hu hE (ε / (4 * (C0 * C0 + C0 + 1))) (by positivity)
  obtain ⟨C2, t2, hC2, ht2, g2⟩ := opt_comp 𝒞 (I := Idx.single ι) (J := Idx.single ι) (J' := Idx.single ι) K₂ Ew c' hc'
  have hq := hu'.q_nonneg
  have hlim : Tendsto (fun t : ℝ => (C0 * C0 + C0) * (q * t ^ (-(3 / 2) : ℝ)) + C2 * 1 * 1 * q * t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) := by
    have a1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul q).const_mul (C0 * C0 + C0)
    have a2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C2 * 1 * 1 * q)
    have := a1.add a2
    simpa using this
  filter_upwards [eventually_ge_atTop (max (max t1 t2) t₃), h1.eventually (gt_mem_nhds (by positivity : 0 < ε / (4 * (C0 + 1)))), hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with t ht n1 n2
  simp only [max_le_iff] at ht
  obtain ⟨⟨a1, a2⟩, a3⟩ := ht
  have ht0 : 0 ≤ t := by linarith
  have hbl : InBall P t (wide P t (Idx.single ι)) := inBall_wide ht0 _
  have b1 : ‖opt 𝒞 t F‖ ≤ C0 := by
    have := g1 t a1 t le_rfl _ (K 0) _ _ 1 F hbl le_rfl le_rfl hsF2
    rwa [mul_one] at this
  have b2 : ‖opt 𝒞 t (dg ι w)‖ ≤ C0 := by
    have := g1 t a1 t le_rfl _ Ew _ _ 1 (dg ι w) hbl le_rfl le_rfl hsw2
    rwa [mul_one] at this
  obtain ⟨v, hv, hv'⟩ := hu' t a3
  have b3 := g2 t a2 (K 0) _ _ _ _ 1 1 (dg ι w) F v (P.Y / 4) q le_rfl le_rfl le_rfl le_rfl hsw2 hsF2 (by linarith) (hv.mono_reg (core_sub_wide ht0 _))
  rw [hFw] at b3
  -- the operator `F w - w`
  let L : T.Fam (Idx.single ι) → T.Fam (Idx.single ι) := fun x => opt 𝒞 t F (opt 𝒞 t (dg ι w) x) - opt 𝒞 t (dg ι w) x
  have hL1 : ∀ x y, L (x + y) = L x + L y := fun x y => by simp only [L, map_add]; abel
  have hL2 : ∀ x, ‖L x‖ ≤ (C0 * C0 + C0) * ‖x‖ := fun x => by
    have d1 := (opt 𝒞 t (dg ι w)).le_of_opNorm_le b2 x
    have d2 := (opt 𝒞 t F).le_of_opNorm_le b1 (opt 𝒞 t (dg ι w) x)
    have d3 := mul_le_mul_of_nonneg_left d1 hC0
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ C0 * (C0 * ‖x‖) + C0 * ‖x‖ := add_le_add (d2.trans d3) d1
      _ = _ := by ring
  set x := T.evolF _ t u with hx
  have e1 : x = T.evolF _ t (u - u') + (T.evolF _ t u' - v) + v := by
    have : T.evolF _ t (u - u') = x - T.evolF _ t u' := map_sub _ _ _
    rw [this]
    abel
  have b4 : ‖L x‖ ≤ (C0 * C0 + C0) * ‖u - u'‖ + ((C0 * C0 + C0) * (q * t ^ (-(3 / 2) : ℝ)) + C2 * 1 * 1 * q * t ^ (-(1 / 2) : ℝ)) := by
    rw [e1, hL1, hL1]
    have d1 := hL2 (T.evolF _ t (u - u'))
    rw [evolF_norm] at d1
    have d2 := (hL2 (T.evolF _ t u' - v)).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    have d3 := norm_add_le (L (T.evolF _ t (u - u')) + L (T.evolF _ t u' - v)) (L v)
    have d4 := norm_add_le (L (T.evolF _ t (u - u'))) (L (T.evolF _ t u' - v))
    have d5 : ‖L v‖ ≤ C2 * 1 * 1 * q * t ^ (-(1 / 2) : ℝ) := b3
    linarith
  have b5 : (C0 * C0 + C0) * ‖u - u'‖ ≤ ε / 4 := by
    have h0 : 0 ≤ C0 * C0 + C0 := by positivity
    calc _ ≤ (C0 * C0 + C0) * (ε / (4 * (C0 * C0 + C0 + 1))) := mul_le_mul_of_nonneg_left hu1 h0
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have e2 : opt 𝒞 t F x - x = -opt 𝒞 t F (opt 𝒞 t (dg ι w) x - x) + L x + (opt 𝒞 t (dg ι w) x - x) := by
    simp only [L, map_sub]
    abel
  rw [e2]
  have d1 := (opt 𝒞 t F).le_of_opNorm_le b1 (opt 𝒞 t (dg ι w) x - x)
  have d2 := norm_add_le (-opt 𝒞 t F (opt 𝒞 t (dg ι w) x - x) + L x) (opt 𝒞 t (dg ι w) x - x)
  have d3 := norm_add_le (-opt 𝒞 t F (opt 𝒞 t (dg ι w) x - x)) (L x)
  rw [norm_neg] at d3
  have d4 : C0 * ‖opt 𝒞 t (dg ι w) x - x‖ + ‖opt 𝒞 t (dg ι w) x - x‖ ≤ ε / 4 := by
    calc _ = (C0 + 1) * ‖opt 𝒞 t (dg ι w) x - x‖ := by ring
      _ ≤ (C0 + 1) * (ε / (4 * (C0 + 1))) := mul_le_mul_of_nonneg_left n1.le (by linarith)
      _ = ε / 4 := by field_simp
  linarith

end

end IsingCompleteness.Vel
