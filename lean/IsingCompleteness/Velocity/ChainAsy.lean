-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainCut

/-!
# The calculus on sequences that are close to states at late times

For a symbol `F` of the velocities let `opV F t` be the operator of the symbol `F (x / t)` at the scale `t`. On sequences `w t` that are asymptotically states (`AS`) the rules of the calculus hold with errors that tend to zero:
products, adjoints, localization, the change of the parameters. The limits of `velocity_limit` keep the bound of the energies.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Symbols at the scale `t` -/

section scaled
variable {P : CalcParam} {K : ℕ → ℝ} {I J : Idx} {F : Sym I J}

/-- The positions divided by `t`. -/
noncomputable def shrink (t : ℝ) {n : ℕ} (l : Fin n → Pt) : Fin n → Pt := fun c => ((l c).1, (l c).2.1, t⁻¹ • (l c).2.2)

lemma scaled_apply (F : Sym I J) (t : ℝ) (w z n o u) (l : Fin n → Pt) : F.scaled t w z n o u l = F w z n o u (shrink t l) := rfl

lemma _root_.IsingCompleteness.Room.shrink {m Y r : ℝ} {n : ℕ} {l : Fin n → Pt} (h : Room m Y r l) (t : ℝ) : Room m Y r (VelMain.shrink t l) := h

lemma symDeriv_shrink {t : ℝ} (ht : 0 < t) (N : ℕ) {n : ℕ} (G : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : symDeriv t N (fun l => G (shrink t l)) l = symDeriv 1 N G (shrink t l) := by
  unfold symDeriv
  have h : (fun u => (fun l => G (shrink t l)) (movePts t l u)) = fun u => G (movePts 1 (shrink t l) u) := by
    funext u
    change G (shrink t (movePts t l u)) = _
    congr 1
    funext c
    simp only [shrink, movePts, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [h]

lemma scaled_one (F : Sym I J) : F.scaled 1 = F := by
  funext w z n o u l
  rw [scaled_apply]
  congr 1
  funext c
  simp [shrink]

lemma mergedPts_shrink {n n' : ℕ} {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (h : MergedPts π l l') (t : ℝ) : MergedPts π (shrink t l) (shrink t l') := fun j => by
  obtain ⟨h1, h2, h3⟩ := h j
  refine ⟨h1, h2, ?_⟩
  change (l' j).1 • t⁻¹ • (l' j).2.2 = ∑ c with π c = j, (l c).1 • t⁻¹ • (l c).2.2
  rw [smul_comm, h3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

/-- The bounds at the scale one give bounds without growth at every scale. -/
lemma flat_scaled (h : IsSym P K 1 1 F) {t : ℝ} (ht : 0 < t) : Flat P K t 1 (F.scaled t) := by
  constructor
  · intro N w n o l hl s
    have h1 := h.row N w n o (shrink t l) (hl.shrink t) s
    rw [Real.one_rpow, mul_one] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => symDeriv_shrink ht N (F w z n o u) l
  · intro N z n u l hl s
    have h1 := h.col N z n u (shrink t l) (hl.shrink t) s
    rw [Real.one_rpow, mul_one] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => symDeriv_shrink ht N (F w z n o u) l

lemma isSym_scaled (h : IsSym P K 1 1 F) {t : ℝ} (ht : 1 ≤ t) : IsSym P K t 1 (F.scaled t) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hf := flat_scaled h ht0
  have hg : ∀ N : ℕ, 1 ≤ t ^ (P.δ * N) := fun N => Real.one_le_rpow ht (mul_nonneg P.δ_pos.le (Nat.cast_nonneg N))
  have key : ∀ {a : ℝ} (N : ℕ), 0 ≤ a → a ≤ K N * 1 → a ≤ K N * 1 * t ^ (P.δ * N) := fun N h0 h1 => h1.trans (le_mul_of_one_le_right (h0.trans h1) (hg N))
  refine ⟨ht0, zero_le_one, fun w z n π o u l => h.perm w z n π o u (shrink t l), fun w z n o u => ?_, fun N w n o l hl s => key N ?_ (hf.1 N w n o l hl s), fun N z n u l hl s => key N ?_ (hf.2 N z n u l hl s), ?_, fun w z n o u l h0 => h.occupied w z n o u _ h0, ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (shrink t : (Fin n → Pt) → Fin n → Pt) := by unfold shrink; fun_prop
    exact (h.smooth w z n o u).comp h1.contDiffOn fun l hl => Room.shrink hl t
  · exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ => symDeriv_nonneg _ _ _ _
  · exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ => symDeriv_nonneg _ _ _ _
  · intro w z n n' π o u l l' hπ hM hl hd
    refine h.merge w z n n' π o u (shrink t l) (shrink t l') hπ (mergedPts_shrink hM t) (hl.shrink t) fun c c' hc => ?_
    have h1 := hd c c' hc
    simp only [shrink]
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_one, inv_mul_le_iff₀ ht0, mul_comm]
    exact h1
  · intro w z n o u l hl h0 c c' hc
    have h1 := h.sep w z n o u (shrink t l) (hl.shrink t) h0 c c' hc
    simp only [shrink] at h1
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_one, le_inv_mul_iff₀ ht0, mul_comm] at h1
    exact h1

lemma supLE_scaled {s : ℝ} (h : F.SupLE P s) (t : ℝ) : (F.scaled t).SupLE P s := ⟨h.1, fun n l hl X X' a => h.2 n (shrink t l) (hl.shrink t) X X' a⟩

/-- Smaller distances in the parameters. -/
lemma isSym_param {P' : CalcParam} (h : IsSym P K 1 1 F) (hm : P'.m = P.m) (hY : P'.Y = P.Y) (hδ : P'.δ = P.δ) (h0 : P'.ε₀ ≤ P.ε₀) (h2 : P'.ε₂ ≤ P.ε₂) : IsSym P' K 1 1 F := by
  refine ⟨one_pos, zero_le_one, h.perm, ?_, ?_, ?_, ?_, h.occupied, ?_⟩
  · rw [hm, hY]; exact h.smooth
  · rw [hm, hY, hδ]; exact h.row
  · rw [hm, hY, hδ]; exact h.col
  · rw [hm, hY]
    exact fun w z n n' π o u l l' hπ hM hl hd => h.merge w z n n' π o u l l' hπ hM hl fun c c' hc => (hd c c' hc).trans (by linarith)
  · rw [hm, hY]
    exact fun w z n o u l hl h0' c c' hc => le_trans (by linarith) (h.sep w z n o u l hl h0' c c' hc)

end scaled

/-! ### Regions -/

section ops
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} {I J J' : Idx}

lemma wide_cell (P : CalcParam) : ∀ᶠ t : ℝ in atTop, ∀ I : Idx, IsCell t (wide P t I) := by
  filter_upwards [eventually_cell P.δ 4] with t ht I w
  exact ⟨fun _ => 0, fun z hz => le_trans hz ht⟩

lemma wide_tame (P : CalcParam) {r : ℝ} (hr : 0 ≤ r) : ∀ᶠ t : ℝ in atTop, ∀ (I J : Idx) (Ψ : Sym I J), Tame P r t (wide P t I) Ψ := by
  obtain ⟨L₀, h⟩ := Tame.of_ball P r hr
  filter_upwards [eventually_ge_atTop L₀, eventually_cell P.δ 4] with t h1 h2 I J Ψ
  exact h t h1 I J _ Ψ fun w z hz => le_trans hz h2

lemma mid_sub_wide (P : CalcParam) {t : ℝ} (ht : 0 ≤ t) (I : Idx) (w : I.W) : mid P.δ t I w ⊆ wide P t I w := fun x hx => by
  have h1 : dist x.2 0 ≤ 3 * t ^ (1 + P.δ) := hx
  have h2 : 0 ≤ t ^ (1 + P.δ) := by positivity
  change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
  linarith

/-- A linear bound is smaller than the radius of the balls. -/
lemma linear_le {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : ∀ᶠ t : ℝ in atTop, R * t ≤ t ^ (1 + δ) := by
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop R, eventually_gt_atTop 0] with t h1 h2
  rw [Real.rpow_add h2, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 h2.le

lemma toPlane_le (x : Graf.V2) : dist (toPlane x) 0 ≤ ‖x‖ := by
  have h := dist_toPlane_le x 0
  rwa [sub_zero, show toPlane 0 = 0 from rfl] at h

lemma state_wide {c t y q : ℝ} (ht : 0 ≤ t) {v : T.Fam I} (h : IsState Em c t y q (mid P.δ t I) v) : IsState Em c t y q (wide P t I) v :=
  h.widen (mid_sub_wide P ht I) h.norm le_rfl

lemma state_energy {c L y y' q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L y q B v) (hy : y ≤ y') : IsState Em c L y' q B v :=
  ⟨h.occupied, by obtain ⟨u, hu, hu'⟩ := h.energy; exact ⟨u, fun w => energies_mono (hu w) (Set.Iic_subset_Iic.2 hy), hu'⟩, h.norm, h.summable, h.tail⟩

/-! ### Sequences -/

lemma AS.bdd {δ y : ℝ} {w : ℝ → T.Fam I} (h : AS Em δ y w) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℝ in atTop, ‖w t‖ ≤ M := by
  obtain ⟨c, hc, q, h1⟩ := h 1 one_pos
  refine ⟨|q| + 1, by positivity, ?_⟩
  filter_upwards [h1] with t ⟨v, hv, hv'⟩
  have h2 := norm_add_le (w t - v) v
  rw [sub_add_cancel] at h2
  linarith [hv.norm, le_abs_self q]

variable (𝒞 : Calculus Em P)

/-- **Norms.** -/
lemma opV_le {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) {s : ℝ} (hs : F.SupLE P s) {e : ℝ} (he : 0 < e) : ∀ᶠ t : ℝ in atTop, ‖opV 𝒞 F t‖ ≤ s + e := by
  obtain ⟨C, L₀, h⟩ := 𝒞.norm_le K
  have h1 : Tendsto (fun t : ℝ => C * 1 * t ^ (-(P.δ / 4))) atTop (nhds (C * 1 * 0)) := (tendsto_rpow_neg_atTop (by linarith [P.δ_pos])).const_mul _
  rw [mul_zero] at h1
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, wide_tame P 𝒞.r₀_pos.le, h1.eventually_lt_const he] with t a1 a2 a3 a4 a5
  have h2 := h t a1 I J (F.scaled t) 1 s (wide P t I) (isSym_scaled hF a2) (a3 I) (a4 I J _) (supLE_scaled hs t)
  exact h2.trans (by linarith)

lemma opV_bdd {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℝ in atTop, ‖opV 𝒞 F t‖ ≤ M :=
  ⟨|K 0| * 1 + 1, by positivity, opV_le 𝒞 hF hF.supLE one_pos⟩

/-- An error estimate for states with an error that tends to zero, for a bounded family of operators, holds for all asymptotic states. -/
lemma as_error {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {δ y : ℝ} {w : ℝ → T.Fam I} (hw : AS Em δ y w) {D : ℝ → T.Fam I →L[ℂ] X} {M : ℝ} (hM : 0 ≤ M) (hD : ∀ᶠ t : ℝ in atTop, ‖D t‖ ≤ M)
    (h : ∀ c > 0, ∃ e : ℝ → ℝ, Tendsto e atTop (nhds 0) ∧ ∀ᶠ t : ℝ in atTop, ∀ (v : T.Fam I) (q : ℝ), IsState Em c t y q (mid δ t I) v → ‖D t v‖ ≤ q * e t) : Tendsto (fun t => ‖D t (w t)‖) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc, q, h1⟩ := hw (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨e, he, h2⟩ := h c hc
  have h3 : Tendsto (fun t => q * e t) atTop (nhds (q * 0)) := he.const_mul q
  rw [mul_zero] at h3
  filter_upwards [h1, h2, hD, h3.eventually_lt_const (half_pos hε)] with t ⟨v, hv, hv'⟩ a2 a3 a4
  rw [dist_zero_right, norm_norm]
  have h4 : D t (w t) = D t (w t - v) + D t v := by rw [← map_add, sub_add_cancel]
  have h5 : ‖D t (w t - v)‖ ≤ ε / 2 := by
    refine ((D t).le_opNorm _).trans ((mul_le_mul a3 hv' (norm_nonneg _) hM).trans ?_)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [h4]
  linarith [norm_add_le (D t (w t - v)) (D t v), a2 v q hv]

variable {𝒞} in
/-- The images of the points of a symbol with bounded velocities lie in the balls. -/
lemma image_wide {F : Sym I J} {R : ℝ} (hR : VBdd P R F) : ∀ᶠ t : ℝ in atTop, ∀ w z n o u l, Room P.m P.Y (1 / 6) l → F.scaled t w z n o u l ≠ 0 → ∀ i, nbhd (𝒞.r₀ * t) {(u i, toPlane (l i).2.2)} ⊆ wide P t J z := by
  filter_upwards [linear_le P.δ_pos (R + 𝒞.r₀), eventually_gt_atTop 0] with t h1 h2 w z n o u l hl h0 i x hx
  obtain ⟨y, hy, hxy⟩ := hx
  have e1 : y = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hy)
  have h3 := hR w z n o u (shrink t l) (hl.shrink t) h0 i
  simp only [shrink] at h3
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2] at h3
  have h4 := toPlane_le (l i).2.2
  have h5 : 0 ≤ t ^ (1 + P.δ) := by positivity
  change dist x.2 0 ≤ 4 * t ^ (1 + P.δ)
  rw [e1] at hxy
  linarith [dist_triangle x.2 (toPlane (l i).2.2) 0]

/-- **Products.** -/
lemma as_comp {K K' K'' : ℕ → ℝ} {F : Sym I J} {G : Sym J J'} {H : Sym I J'} (hF : IsSym P K 1 1 F) (hG : IsSym P K' 1 1 G) (hH : IsSym P K'' 1 1 H) (hGF : G.comp F = H) {R : ℝ} (hR : VBdd P R F) {y : ℝ} (hy : y ≤ P.Y) {w : ℝ → T.Fam I} (hw : AS Em P.δ y w) :
    Tendsto (fun t => ‖opV 𝒞 G t (opV 𝒞 F t (w t)) - opV 𝒞 H t (w t)‖) atTop (nhds 0) := by
  obtain ⟨M₁, hM₁, h1⟩ := opV_bdd 𝒞 hF
  obtain ⟨M₂, hM₂, h2⟩ := opV_bdd 𝒞 hG
  obtain ⟨M₃, hM₃, h3⟩ := opV_bdd 𝒞 hH
  have key := as_error (D := fun t => (opV 𝒞 G t).comp (opV 𝒞 F t) - opV 𝒞 H t) hw (M := M₂ * M₁ + M₃) (by positivity) ?_ ?_
  · exact key
  · filter_upwards [h1, h2, h3] with t a1 a2 a3
    exact (norm_sub_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul a2 a1 (norm_nonneg _) hM₂)) a3)
  · intro c hc
    obtain ⟨C, L₀, h⟩ := 𝒞.comp (fun N => |K N| + |K' N|) c hc
    refine ⟨fun t => C * t ^ (-(1 / 2) : ℝ), ?_, ?_⟩
    · have := (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).const_mul C
      rwa [mul_zero] at this
    · have hF' : IsSym P (fun N => |K N| + |K' N|) 1 1 F := hF.mono fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
      have hG' : IsSym P (fun N => |K N| + |K' N|) 1 1 G := hG.mono fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
      filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, wide_tame P 𝒞.r₀_pos.le, image_wide (𝒞 := 𝒞) hR] with t a1 a2 a3 a4 a5 v q hv
      have h4 := h t a1 I J J' (F.scaled t) (G.scaled t) 1 1 (wide P t I) (wide P t J) v y q (isSym_scaled hF' a2) (isSym_scaled hG' a2) (a3 I) (a3 J) hy (state_wide (zero_le_one.trans a2) hv)
        (fun w z n o u l hl h0 _ i => a5 w z n o u l hl h0 i) (a4 J J' _)
      have e1 : (G.scaled t).comp (F.scaled t) = H.scaled t := by rw [← hGF]; rfl
      rw [e1] at h4
      refine h4.trans (le_of_eq ?_)
      ring

/-- **Adjoints**, tested with a bounded sequence. -/
lemma as_adj {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) {R : ℝ} (hR : VBdd P R F) {y : ℝ} (hy : y ≤ P.Y) {w : ℝ → T.Fam I} (hw : AS Em P.δ y w) {b : ℝ → T.Fam J} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᶠ t : ℝ in atTop, ‖b t‖ ≤ M) :
    Tendsto (fun t => ⟪b t, opV 𝒞 F t (w t)⟫_ℂ - ⟪opV 𝒞 F.adj t (b t), w t⟫_ℂ) atTop (nhds 0) := by
  obtain ⟨M₁, hM₁, h1⟩ := opV_bdd 𝒞 hF
  obtain ⟨M₂, hM₂, h2⟩ := opV_bdd 𝒞 hF.adj
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have key := as_error (D := fun t => (innerSL ℂ (b t)).comp (opV 𝒞 F t) - innerSL ℂ (opV 𝒞 F.adj t (b t))) hw (M := M * M₁ + M₂ * M) (by positivity) ?_ ?_
  · exact key
  · filter_upwards [h1, h2, hb] with t a1 a2 a3
    refine (norm_sub_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) ?_)
    · rw [innerSL_apply_norm]; exact mul_le_mul a3 a1 (norm_nonneg _) hM
    · rw [innerSL_apply_norm]
      exact ((opV 𝒞 F.adj t).le_opNorm _).trans (mul_le_mul a2 a3 (norm_nonneg _) hM₂)
  · intro c hc
    obtain ⟨C, L₀, h⟩ := 𝒞.adj K c hc
    refine ⟨fun t => |C| * M * t ^ (-(1 / 2) : ℝ), ?_, ?_⟩
    · have := (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).const_mul (|C| * M)
      rwa [mul_zero] at this
    · filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, wide_tame P 𝒞.r₀_pos.le, image_wide (𝒞 := 𝒞) hR, hb] with t a1 a2 a3 a4 a5 a6 v q hv
      have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
      have h4 := h t a1 I J (F.scaled t) 1 (wide P t I) (wide P t J) v (b t) y q (isSym_scaled hF a2) (a3 I) (a3 J) hy (state_wide (zero_le_one.trans a2) hv) (fun w z n o u l hl h0 _ i => a5 w z n o u l hl h0 i) (a4 J I _)
      refine (show _ ≤ _ from h4).trans ?_
      have ht : 0 ≤ t ^ (-(1 / 2) : ℝ) := by have := zero_le_one.trans a2; positivity
      calc C * 1 * q * ‖b t‖ * t ^ (-(1 / 2) : ℝ) ≤ |C| * 1 * q * M * t ^ (-(1 / 2) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) zero_le_one) hq) a6 (norm_nonneg _) (by positivity)) ht
        _ = _ := by ring

/-- **Localization.** If the points of the symbol go to the regions `B' t`, the values are states near these regions, up to every `ε`. -/
lemma as_localize {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) {y y' : ℝ} (hy : y ≤ P.Y) (hyy : y < y') {w : ℝ → T.Fam I} (hw : AS Em P.δ y w) (B' : ℝ → Reg J) (hB : ∀ᶠ t : ℝ in atTop, IsCell t (B' t))
    (hin : ∀ᶠ t : ℝ in atTop, ∀ w z n o u l, Room P.m P.Y (1 / 6) l → F.scaled t w z n o u l ≠ 0 → InReg (B' t z) u l) :
    ∀ ε > 0, ∃ c > 0, ∃ q : ℝ, ∀ᶠ t : ℝ in atTop, ∃ v, IsState Em c t y' q (Reg.nbhd (𝒞.r₀ * t) (B' t)) v ∧ ‖opV 𝒞 F t (w t) - v‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, h1⟩ := opV_bdd 𝒞 hF
  obtain ⟨c, hc, q, h2⟩ := hw (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨c', hc', h3⟩ := 𝒞.localize K c hc
  obtain ⟨C, L₀, h4⟩ := h3 1
  refine ⟨c', hc', C * 1 * q, ?_⟩
  have e1 : Tendsto (fun t : ℝ => C * 1 * q * t ^ (-((1 : ℕ) : ℝ))) atTop (nhds (C * 1 * q * 0)) := (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
  rw [mul_zero] at e1
  have e2 : Tendsto (fun t : ℝ => (1 + 1 / Real.log t) * y) atTop (nhds ((1 + 0) * y)) := (tendsto_const_nhds.add (Real.tendsto_log_atTop.const_div_atTop 1)).mul_const y
  rw [add_zero, one_mul] at e2
  filter_upwards [h1, h2, eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, hB, hin, e1.eventually_lt_const (half_pos hε), e2.eventually_le_const hyy] with t a1 ⟨v, hv, hv'⟩ a3 a4 a5 a6 a7 a8 a9
  obtain ⟨u, hu, hu'⟩ := h4 t a3 I J (F.scaled t) 1 (wide P t I) (B' t) v y q (isSym_scaled hF a4) (a5 I) a6 hy (state_wide (zero_le_one.trans a4) hv) fun w z n o u l hl h0 _ => a7 w z n o u l hl h0
  refine ⟨u, state_energy hu a9, ?_⟩
  have h5 : opV 𝒞 F t (w t) - u = opV 𝒞 F t (w t - v) + (opV 𝒞 F t v - u) := by rw [map_sub]; abel
  have h6 : ‖opV 𝒞 F t (w t - v)‖ ≤ ε / 2 := by
    refine ((opV 𝒞 F t).le_opNorm _).trans ((mul_le_mul a1 hv' (norm_nonneg _) hM).trans ?_)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h7 : ‖opV 𝒞 F t v - u‖ ≤ ε / 2 := (show _ ≤ _ from hu').trans a8.le
  rw [h5]
  linarith [norm_add_le (opV 𝒞 F t (w t - v)) (opV 𝒞 F t v - u)]

/-- The images of asymptotic states are asymptotic states. -/
lemma as_op {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) {R : ℝ} (hR : VBdd P R F) {y y' : ℝ} (hy : y ≤ P.Y) (hyy : y < y') {w : ℝ → T.Fam I} (hw : AS Em P.δ y w) : AS Em P.δ y' fun t => opV 𝒞 F t (w t) := by
  intro ε hε
  have hlin := linear_le P.δ_pos (|R| + 𝒞.r₀)
  have hr := 𝒞.r₀_pos
  obtain ⟨c, hc, q, h1⟩ := as_localize 𝒞 hF hy hyy hw (fun t => fun _ => {x | dist x.2 0 ≤ |R| * t}) (by
      filter_upwards [hlin, eventually_cell P.δ 1, eventually_ge_atTop 0] with t a1 a2 a3 w
      refine ⟨fun _ => 0, fun z hz => le_trans hz (le_trans ?_ a2)⟩
      rw [one_mul]
      nlinarith) (by
      filter_upwards [eventually_gt_atTop 0] with t a1 w z n o u l hl h0 i
      have h3 := hR w z n o u (shrink t l) (hl.shrink t) h0 i
      simp only [shrink] at h3
      rw [norm_smul, norm_inv, Real.norm_of_nonneg a1.le, inv_mul_le_iff₀ a1] at h3
      change dist (toPlane (l i).2.2) 0 ≤ |R| * t
      nlinarith [toPlane_le (l i).2.2, le_abs_self R]) ε hε
  refine ⟨c, hc, q, ?_⟩
  filter_upwards [h1, hlin, eventually_ge_atTop 0] with t ⟨v, hv, hv'⟩ a1 a2
  refine ⟨v, hv.widen (fun w => ?_) hv.norm le_rfl, hv'⟩
  rintro x ⟨z, hz, hxz⟩
  have b1 : dist z 0 ≤ |R| * t := hz
  have b2 : 0 ≤ t ^ (1 + P.δ) := by positivity
  change dist x.2 0 ≤ 3 * t ^ (1 + P.δ)
  linarith [dist_triangle x.2 z 0]

/-- **Change of the parameters.** -/
lemma as_compat {𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P} (h𝒦 : Compatible Em 𝒦) {P P' : CalcParam} (hm : P.m = T.m) (hm' : P'.m = T.m) (hδ : P'.δ = P.δ) {K : ℕ → ℝ} {F : Sym I J} (hF : IsSym P K 1 1 F) (hF' : IsSym P' K 1 1 F)
    {y : ℝ} (hy : y ≤ P.Y) (hy' : y ≤ P'.Y) {w : ℝ → T.Fam I} (hw : AS Em P.δ y w) : Tendsto (fun t => ‖opV (𝒦 P hm) F t (w t) - opV (𝒦 P' hm') F t (w t)‖) atTop (nhds 0) := by
  obtain ⟨M₁, hM₁, h1⟩ := opV_bdd (𝒦 P hm) hF
  obtain ⟨M₂, hM₂, h2⟩ := opV_bdd (𝒦 P' hm') hF'
  have key := as_error (D := fun t => opV (𝒦 P hm) F t - opV (𝒦 P' hm') F t) hw (M := M₁ + M₂) (by positivity) ?_ ?_
  · exact key
  · filter_upwards [h1, h2] with t a1 a2
    exact (norm_sub_le _ _).trans (add_le_add a1 a2)
  · intro c hc
    obtain ⟨C, L₀, h⟩ := h𝒦 P P' hm hm' K c hc 1
    refine ⟨fun t => C * t ^ (-((1 : ℕ) : ℝ)), ?_, ?_⟩
    · have := (tendsto_rpow_neg_atTop (y := ((1 : ℕ) : ℝ)) (by norm_num)).const_mul C
      rwa [mul_zero] at this
    · filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1, wide_cell P, wide_tame P P.ε₀_pos.le, wide_tame P' P'.ε₀_pos.le] with t a1 a2 a3 a4 a5 v q hv
      have hw' : wide P' t I = wide P t I := by unfold wide; rw [hδ]
      have h5 := a5 I J (F.scaled t)
      rw [hw'] at h5
      have h4 := h t a1 I J (F.scaled t) 1 (wide P t I) v y q (isSym_scaled hF a2) (isSym_scaled hF' a2) (a3 I) (a4 I J _) h5 hy hy' (state_wide (zero_le_one.trans a2) hv)
      have h6 : opV (𝒦 P' hm') F t = (𝒦 P' hm').op t (wide P t I) (F.scaled t) := by rw [opV, hw']
      rw [_root_.sub_apply, h6]
      refine (show _ ≤ _ from h4).trans (le_of_eq ?_)
      ring

end ops

/-! ### Limits -/

section limits
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma evolF_cancel {I : Idx} (t : ℝ) (v : T.Fam I) : T.evolF I (-t) (T.evolF I t v) = v := by
  ext w
  rw [evolF_apply, evolF_apply]
  have h : (T.evol (ι := I.ι w) (-t)).comp (T.evol t) = ContinuousLinearMap.id ℂ _ := by
    rw [ScalingLimit.evol, ScalingLimit.evol, HT.map_comp, ← HT.map_id]
    congr 1
    funext i
    refine ContinuousLinearMap.ext fun x => ?_
    change T.U (0, 0, - -t) (T.U (0, 0, -t) x) = x
    rw [← T.U_add]
    have : ((0, 0, - -t) : Vec3) + (0, 0, -t) = 0 := by ext <;> simp
    rw [this, T.U_zero]; rfl
  exact congrArg (fun L : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w) => L (v w)) h

lemma norm_ev (u : T.HH ι) (t : ℝ) : ‖ev T u t‖ = ‖u‖ := by rw [ev, norm_evolF]; exact (sgl T).norm_map u

lemma ev_add (u v : T.HH ι) (t : ℝ) : ev T (u + v) t = ev T u t + ev T v t := by rw [ev, ev, ev, map_add, map_add]

lemma ev_apply (u : T.HH ι) (t : ℝ) : T.comp1 (ev T u t) = T.evol t u := (comp1_evolF t _).trans (congrArg (T.evol t) (comp1_single u))

lemma inner_evolF {I : Idx} (t : ℝ) (u v : T.Fam I) : ⟪T.evolF I t u, T.evolF I t v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (⟨(T.evolF I t).toLinearMap, fun x => norm_evolF t x⟩ : T.Fam I →ₗᵢ[ℂ] T.Fam I).inner_map_map u v

lemma inner_ev (u v : T.HH ι) (t : ℝ) : ⟪ev T u t, ev T v t⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [ev, ev, inner_evolF]
  exact (sgl T).inner_map_map u v

/-- The limit of an asymptotic state, seen in the moving frame, is occupied and has the energies of the states. -/
lemma as_lim {δ y : ℝ} {w : ℝ → T.Fam (Idx.single κ)} (hw : AS Em δ y w) {v : T.Fam (Idx.single κ)} (hv : Tendsto (fun t => T.evolF (Idx.single κ) (-t) (w t)) atTop (nhds v)) :
    T.Occupied (T.comp1 v) ∧ EnergiesIn (T.stepH κ) (Set.Iic y) (T.comp1 v) := by
  have hocc : ∀ (t : ℝ) (x : T.HH κ), T.Occupied x → T.Occupied (T.evol t x) := fun t x hx => by
    have h1 : (T.occ (ι := κ)).comp (T.evol t) = (T.evol t).comp (T.occ (ι := κ)) := by
      rw [occ_eq, ScalingLimit.evol, HT.map_comp, HT.map_comp]
      congr 1
      funext i
      refine ContinuousLinearMap.ext fun x => ?_
      change Qv T (T.U _ x) = T.U _ (Qv T x)
      rw [Qv_apply, Qv_apply, map_sub, map_smul, HR.U_vac, ← HR.U_inner T (0, 0, -t) T.vac x, HR.U_vac]
    have h2 := congrArg (fun L : T.HH κ →L[ℂ] T.HH κ => L x) h1
    change T.occ (T.evol t x) = T.evol t (T.occ x) at h2
    rw [ScalingLimit.Occupied, h2, show T.occ x = x from hx]
  have hen : ∀ (t : ℝ) (x : T.HH κ), EnergiesIn (T.stepH κ) (Set.Iic y) x → EnergiesIn (T.stepH κ) (Set.Iic y) (T.evol t x) := fun t x hx => by
    refine energies_commute ?_ hx
    change (T.stepH κ).comp (T.evol t) = (T.evol t).comp (T.stepH κ)
    rw [ScalingLimit.stepH, ScalingLimit.evol, HT.map_comp, HT.map_comp]
    congr 1
    funext i
    exact ContinuousLinearMap.ext fun x => heat_U _ x
  have hc1 : IsClosed {x : T.HH κ | T.Occupied x} := isClosed_eq (T.occ (ι := κ)).continuous continuous_id
  have hc2 := energies_isClosed (T.stepH κ) (Set.Iic y)
  have hexp : ∀ c > (0 : ℝ), Tendsto (fun t : ℝ => Real.exp (-(c * t ^ (1 / 20 : ℝ)))) atTop (nhds 0) := fun c hc =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc)
  have key : ∀ ε > 0, (∃ x : T.HH κ, T.Occupied x ∧ ‖T.comp1 v - x‖ < ε) ∧ ∃ x : T.HH κ, EnergiesIn (T.stepH κ) (Set.Iic y) x ∧ ‖T.comp1 v - x‖ < ε := by
    intro ε hε
    obtain ⟨c, hc, q, h1⟩ := hw (ε / 4) (by positivity)
    have h2 : Tendsto (fun t : ℝ => q * Real.exp (-(c * t ^ (1 / 20 : ℝ)))) atTop (nhds (q * 0)) := (hexp c hc).const_mul q
    rw [mul_zero] at h2
    obtain ⟨t, ⟨x, hx, hx'⟩, a2, a3⟩ := (h1.and ((h2.eventually_lt_const (by positivity : 0 < ε / 4)).and (Metric.tendsto_nhds.1 hv (ε / 4) (by positivity)))).exists
    rw [dist_eq_norm] at a3
    have h3 : ‖v - T.evolF (Idx.single κ) (-t) x‖ < ε / 2 := by
      have b1 : ‖T.evolF (Idx.single κ) (-t) (w t) - T.evolF (Idx.single κ) (-t) x‖ ≤ ε / 4 := by rw [← map_sub, norm_evolF]; exact hx'
      rw [norm_sub_rev] at a3
      exact (norm_sub_le_norm_sub_add_norm_sub _ (T.evolF (Idx.single κ) (-t) (w t)) _).trans_lt (by linarith)
    have h4 : ∀ z : T.Fam (Idx.single κ), ‖T.comp1 v - T.evol (-t) (T.comp1 z)‖ = ‖v - T.evolF (Idx.single κ) (-t) z‖ := fun z => by
      rw [norm_single (v - T.evolF (Idx.single κ) (-t) z), ← comp1_evolF]; rfl
    refine ⟨⟨T.evol (-t) (T.comp1 x), hocc _ _ (hx.occupied ()), by rw [h4]; linarith⟩, ?_⟩
    obtain ⟨u, hu, hu'⟩ := hx.energy
    refine ⟨T.evol (-t) (T.comp1 u), hen _ _ (hu ()), ?_⟩
    rw [h4]
    have b1 : ‖T.evolF (Idx.single κ) (-t) x - T.evolF (Idx.single κ) (-t) u‖ ≤ ε / 4 := by rw [← map_sub, norm_evolF]; exact hu'.trans a2.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (T.evolF (Idx.single κ) (-t) x) _).trans_lt (by linarith)
  constructor
  · refine hc1.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨x, hx, hx'⟩ := (key ε hε).1
    exact ⟨x, hx, by rw [dist_eq_norm]; exact hx'⟩
  · refine hc2.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨x, hx, hx'⟩ := (key ε hε).2
    exact ⟨x, hx, by rw [dist_eq_norm]; exact hx'⟩

/-- **The limits** of `velocity_limit` as vectors of the tensor product, with the energies of the source. -/
theorem exists_lim (𝒞 : Calculus Em P) [Nonempty ι] (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {εs : Finset ℝ} (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) {K : ℕ → ℝ}
    {F : Sym (Idx.single ι) (Idx.single κ)} (hF : InS Z P εs K F) {u : T.HH ι} (hu : T.Occupied u) {y : ℝ} (hy : y ≤ P.Y / 8) (hE : EnergiesIn (T.stepH ι) (Set.Iic y) u) :
    ∃ v : T.HH κ, T.Occupied v ∧ EnergiesIn (T.stepH κ) (Set.Iic y) v ∧ Tendsto (fun t => ‖opV 𝒞 F t (ev T u t) - ev T v t‖) atTop (nhds 0) := by
  have hself : T.comp1 (sgl T u) = u := comp1_single u
  obtain ⟨v, hv⟩ := velocity_limit 𝒞 hIn hω hm h εs hεs K ι κ F hF (sgl T u) (by rw [hself]; exact hu) (by rw [hself]; exact energies_mono hE (Set.Iic_subset_Iic.2 hy))
  have hsym : IsSym P K 1 1 F := by have := (hF.sym 1 le_rfl).1; rwa [scaled_one] at this
  have hR : VBdd P (K 0) F := fun w z n o u l _ h0 => hF.compact w z n o u l h0
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have h1 : ∀ y' > y, T.Occupied (T.comp1 v) ∧ EnergiesIn (T.stepH κ) (Set.Iic y') (T.comp1 v) := fun y' hy' => by
    obtain ⟨y₁, hy1, hy2⟩ := exists_between (lt_min hy' (show y < P.Y by linarith))
    exact as_lim (as_op 𝒞 hsym hR (hy2.le.trans (min_le_right _ _)) (hy2.trans_le (min_le_left _ _)) (as_evol Em hIn hω hm hu hy1 hy hE)) hv
  refine ⟨T.comp1 v, (h1 (y + 1) (by linarith)).1, energies_of_gt stepH_selfAdjoint fun y' hy' => (h1 y' hy').2, ?_⟩
  have h2 : ∀ t, ‖opV 𝒞 F t (ev T u t) - ev T (T.comp1 v) t‖ = ‖T.evolF (Idx.single κ) (-t) (opV 𝒞 F t (ev T u t)) - v‖ := fun t => by
    rw [← norm_evolF (T := T) (-t) (opV 𝒞 F t (ev T u t) - ev T (T.comp1 v) t), map_sub]
    have h3 : T.evolF (Idx.single κ) (-t) (ev T (T.comp1 v) t) = v := (evolF_cancel t _).trans (single_eta v).symm
    rw [h3]
  simp only [h2]
  exact tendsto_iff_norm_sub_tendsto_zero.1 hv

end limits

end IsingCompleteness.VelMain
