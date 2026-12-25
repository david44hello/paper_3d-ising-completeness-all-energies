-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneTime

/-!
# Translations in space-time and product maps

`read_motion`: for a localized vector of bounded energy the translation by `b i ∈ ℝ³` in the factor `i` after the reading of the cells of a name is the reading after the translation of every cluster by the vector of its factor, up to `e^{-c L^{1/20}}`. The cells may be anywhere in the plane;
the vectors `b i` are at most `L^{1/40}`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

/-- `e^{-c L^{1/20}}`. -/
noncomputable def sml (c L : ℝ) : ℝ := Real.exp (-(c * L ^ (1 / 20 : ℝ)))

theorem sml_pos (c L : ℝ) : 0 < sml c L := Real.exp_pos _

theorem sml_le_one {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) : sml c L ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem sml_mono {c c' L : ℝ} (h : c' ≤ c) (hL : 0 ≤ L) : sml c L ≤ sml c' L := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity)))

/-- The largest length of a translation, as a natural number. -/
noncomputable def stN (L : ℝ) : ℕ := ⌈L ^ (1 / 40 : ℝ)⌉₊

/-- The numbers of one step. -/
theorem num_step (K Y c : ℝ) (hK : 1 ≤ K) (hY : 0 ≤ Y) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K * (err L + sml c L) ≤ 1 ∧ K * Real.exp (Y * stN L) * (K * (err L + sml c L)) ^ (1 / 20 : ℝ) + K * (err L + sml c L) ≤ sml (c / 40) L := by
  filter_upwards [ev_state 0 0 c hc, ev_dom (40 / c * (4 * K ^ 2 + Y)) (1 / 20) (1 / 40) (by norm_num) (by norm_num)] with L h1 h2
  obtain ⟨hL, herr, -⟩ := h1
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  set X := L ^ (1 / 20 : ℝ) with hX
  have hX0 : 0 < X := by positivity
  set u := L ^ (1 / 40 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hst : (stN L : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu0.le).le
  have h3 : 4 * K ^ 2 + Y * (u + 1) ≤ c / 40 * X := by
    have h4 := mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ c / 40 by positivity)
    have e : c / 40 * (40 / c * (4 * K ^ 2 + Y) * (1 + Real.log L + u)) = (4 * K ^ 2 + Y) * (1 + Real.log L + u) := by field_simp
    rw [e] at h4
    refine le_trans ?_ h4
    have h5 : 0 ≤ (4 * K ^ 2 + Y) * Real.log L := by positivity
    have h6 : 0 ≤ 4 * K ^ 2 * u := by positivity
    nlinarith
  have hE : 4 * K ^ 2 * Real.exp (Y * stN L) ≤ Real.exp (c / 40 * X) := by
    calc _ ≤ Real.exp (4 * K ^ 2) * Real.exp (Y * (u + 1)) := mul_le_mul (by linarith [Real.add_one_le_exp (4 * K ^ 2)]) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hY)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (4 * K ^ 2 + Y * (u + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 h3
  have hEY : 1 ≤ Real.exp (Y * stN L) := Real.one_le_exp (by positivity)
  have hs := sml_pos c L
  have hKs : K * (err L + sml c L) ≤ 2 * K * sml c L := by
    have : err L ≤ sml c L := herr
    nlinarith
  have hK2 : 2 * K ≤ 4 * K ^ 2 := by nlinarith
  have hc1 : sml c L = Real.exp (-(c / 40 * X)) * Real.exp (-(39 * c / 40 * X)) := by rw [← Real.exp_add]; unfold sml; congr 1; ring
  have h7 : 2 * K * Real.exp (-(c / 40 * X)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    calc 2 * K ≤ 4 * K ^ 2 * 1 := by linarith
      _ ≤ 4 * K ^ 2 * Real.exp (Y * stN L) := mul_le_mul_of_nonneg_left hEY (by positivity)
      _ ≤ _ := hE
  have h8 : 2 * K * sml c L ≤ Real.exp (-(39 * c / 40 * X)) := by
    rw [hc1, ← mul_assoc]; exact mul_le_of_le_one_left (Real.exp_pos _).le h7
  have h9 : Real.exp (-(39 * c / 40 * X)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have herr0 := err_pos L
  have hb0 : 0 ≤ K * (err L + sml c L) := by positivity
  refine ⟨hL, hKs.trans (h8.trans h9), ?_⟩
  -- the power
  have h10 : (K * (err L + sml c L)) ^ (1 / 20 : ℝ) ≤ 2 * K * Real.exp (-(c / 20 * X)) := by
    calc _ ≤ (2 * K * sml c L) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hb0 hKs (by norm_num)
      _ = (2 * K) ^ (1 / 20 : ℝ) * sml c L ^ (1 / 20 : ℝ) := Real.mul_rpow (by positivity) hs.le
      _ ≤ (2 * K) * Real.exp (-(c / 20 * X)) := by
          refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
          · calc (2 * K) ^ (1 / 20 : ℝ) ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = _ := Real.rpow_one _
          · unfold sml; rw [← Real.exp_mul]; congr 1; ring
  have h11 : K * Real.exp (Y * stN L) * (K * (err L + sml c L)) ^ (1 / 20 : ℝ) ≤ 1 / 2 * sml (c / 40) L := by
    calc _ ≤ K * Real.exp (Y * stN L) * (2 * K * Real.exp (-(c / 20 * X))) := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = 1 / 2 * (4 * K ^ 2 * Real.exp (Y * stN L)) * Real.exp (-(c / 20 * X)) := by ring
      _ ≤ 1 / 2 * Real.exp (c / 40 * X) * Real.exp (-(c / 20 * X)) := by gcongr
      _ = _ := by unfold sml; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h12 : K * (err L + sml c L) ≤ 1 / 2 * sml (c / 40) L := by
    have h13 : 2 * (2 * K) * sml c L ≤ sml (c / 40) L := by
      have h14 : 2 * (2 * K) * Real.exp (-(c / 40 * X)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        calc 2 * (2 * K) ≤ 4 * K ^ 2 * 1 := by nlinarith
          _ ≤ 4 * K ^ 2 * Real.exp (Y * stN L) := mul_le_mul_of_nonneg_left hEY (by positivity)
          _ ≤ _ := hE
      rw [hc1, ← mul_assoc]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le h14).trans (Real.exp_le_exp.2 ?_)
      have : 0 ≤ c * X := by positivity
      change -(39 * c / 40 * X) ≤ -(c / 40 * X)
      nlinarith
    linarith
  linarith

section motions
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]

/-- The translation in space-time by `b i` in the factor `i`. -/
noncomputable def mvH (T : ScalingLimit S) (b : ι → Vec3) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U (b i)

theorem mvH_norm (b : ι → Vec3) (x : T.HH ι) : ‖mvH T b x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ ψ => T.U_norm _ ψ) x

theorem mvH_occ (b : ι → Vec3) (y : T.HH ι) : T.occ (mvH T b y) = mvH T b (T.occ y) := by
  have hv : ∀ a, T.U a T.vac = T.vac := fun a => by rw [← T.expo_trans (0, 0) 1 a, T.expo_vac]
  have h : ∀ i, (offVac T).comp (T.U (b i)) = (T.U (b i)).comp (offVac T) := fun i => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h1 : ⟪T.vac, T.U (b i) ψ⟫_ℂ = ⟪T.vac, ψ⟫_ℂ := by
      conv_lhs => rw [← hv (b i)]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.U (b i))).1 (T.U_norm (b i)) T.vac ψ
    simp only [ContinuousLinearMap.comp_apply, offVac_apply, map_sub, map_smul, h1, hv]
  have e : (T.occ : T.HH ι →L[ℂ] T.HH ι).comp (mvH T b) = (mvH T b).comp T.occ := by
    rw [occ_eq, mvH, HT.map_comp, HT.map_comp]; exact congrArg HT.map (funext h)
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) e

theorem mvH_occupied {b : ι → Vec3} {y : T.HH ι} (h : T.Occupied y) : T.Occupied (mvH T b y) := by
  change T.occ _ = _
  rw [mvH_occ, show T.occ y = y from h]

theorem commute_mvH (b : ι → Vec3) : Commute (T.stepH ι) (mvH T b) := by
  change (T.stepH ι).comp (mvH T b) = (mvH T b).comp (T.stepH ι)
  rw [ScalingLimit.stepH, mvH, HT.map_comp, HT.map_comp]
  exact congrArg HT.map (funext fun _ => heat_U_comm _)

theorem mvH_energies {b : ι → Vec3} {s : Set ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) s y) : EnergiesIn (T.stepH ι) s (mvH T b y) := fun g hg h0 => by
  have h1 : cfc g (T.stepH ι) (mvH T b y) = mvH T b (cfc g (T.stepH ι) y) := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) ((commute_mvH b).cfc_real g).eq
  rw [h1, h g hg h0, map_zero]

/-- The positive and the negative part of the time. -/
noncomputable def tP (b : ι → Vec3) (i : ι) : ℝ := max (b i).2.2 0

noncomputable def tM (b : ι → Vec3) (i : ι) : ℝ := max (-(b i).2.2) 0

/-- The part in space. -/
def spc (b : ι → Vec3) (i : ι) : Plane := ((b i).1, (b i).2.1)

/-- A translation is a translation in space after two evolutions in time with positive weights. -/
theorem mvH_split (b : ι → Vec3) (x : T.HH ι) : mvH T b x = T.moveH (spc b) (evW T (tP b) (-1) (evW T (tM b) 1 x)) := by
  have h : mvH T b = (T.moveH (spc b)).comp ((evW T (tP b) (-1)).comp (evW T (tM b) 1)) := by
    rw [mvH, ScalingLimit.moveH, evW, evW, HT.map_comp, HT.map_comp]
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun ψ => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← T.U_add, ← T.U_add]
    congr 2
    have h1 : max (b i).2.2 0 - max (-(b i).2.2) 0 = (b i).2.2 := by
      rcases le_total 0 (b i).2.2 with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    refine Prod.ext (by simp [spc]) (Prod.ext (by simp [spc]) ?_)
    simp only [Prod.snd_add, tP, tM]
    linarith
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h

theorem time_bounds {b : ι → Vec3} {ρ : ℝ} {M : ℕ} (hρ : ρ ≤ M) (hb : ∀ i, ‖b i‖ ≤ ρ) : (∀ i, 0 ≤ tP b i ∧ tP b i ≤ M) ∧ (∀ i, 0 ≤ tM b i ∧ tM b i ≤ M) ∧ ∀ i, ‖spc b i‖ ≤ ρ := by
  have h : ∀ i, |(b i).1| ≤ ρ ∧ |(b i).2.1| ≤ ρ ∧ |(b i).2.2| ≤ ρ := fun i => by
    have h1 := norm_prod_le_iff.1 (hb i)
    have h2 := norm_prod_le_iff.1 h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  refine ⟨fun i => ⟨le_max_right _ _, max_le ?_ (Nat.cast_nonneg _)⟩, fun i => ⟨le_max_right _ _, max_le ?_ (Nat.cast_nonneg _)⟩, fun i => norm_prod_le_iff.2 ⟨(h i).1, (h i).2.1⟩⟩
  · exact ((le_abs_self _).trans (h i).2.2).trans hρ
  · exact ((neg_le_abs _).trans (h i).2.2).trans hρ

end motions

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Localization after an evolution in time with weights.** -/
theorem evW_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A : Set (ι × Plane)) (y : T.HH ι) (β : ι → ℝ) (M : ℕ) (Y τ ε θ : ℝ),
    d₀ ≤ s → Covered p A → 0 ≤ Y → EnergiesIn (T.stepH ι) (Set.Iic Y) y → (∀ i, 0 ≤ β i ∧ β i ≤ M) → |τ| = 1 → 0 < ε → C * p * Real.exp (-(T.m / 2 * s)) + θ ≤ ε → ε ≤ 1 → tl Em A y ≤ θ * ‖y‖ →
      tl Em (nbhd s A) (evW T β τ y) ≤ 2 * Real.exp (Y * M) * ε ^ (1 / 20 : ℝ) * ‖y‖ := by
  have hm := T.m_pos
  obtain ⟨C, d₀, hC, hd₀, hql⟩ := K_ql T hIn hω (T.m / 2) (half_pos hm) (half_lt_self hm)
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A y β M Y τ ε θ hs hA hY hy hβ hτ hε hεs hε1 hδ => ?_⟩
  let R : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd s A)).comp (Em.emb ι).toContinuousLinearMap
  have hR : ∀ x, ‖R x‖ = tl Em (nbhd s A) x := fun x => rfl
  have hR1 : ∀ x, ‖R x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [hR, one_mul, ← (Em.emb ι).norm_map x]; exact norm_sub_KE_le S _ _
  have h := complex_tool T R (0 : T.HH ι →L[ℂ] S.KK ω ι) le_rfl hR1 (fun u => by simp) hβ hβ hY hy hy le_rfl le_rfl hε hε1 (fun t ht => ?_) hτ
  · rw [_root_.zero_apply, add_zero, hR, mul_one] at h; exact h
  · rw [_root_.zero_apply, add_zero, hR]
    unfold tl at hδ ⊢
    rw [Em.emb_heat ι _ y fun i => mul_nonneg (hβ i).1 ht.le]
    set f := Em.emb ι y with hf
    set H := S.Kheat ω fun i => β i * t with hH
    have e : H f - S.KE ω (nbhd s A) (H f) = (H (S.KE ω A f) - S.KE ω (nbhd s A) (H (S.KE ω A f))) + (H (f - S.KE ω A f) - S.KE ω (nbhd s A) (H (f - S.KE ω A f))) := by
      simp only [map_sub]; abel
    rw [e]
    have h4 := hql ι p s A hs hA (fun i => β i * t) f
    have hfn : ‖f‖ = ‖y‖ := (Em.emb ι).norm_map y
    rw [hfn] at h4
    have h5 := (norm_sub_KE_le S (nbhd s A) (H (f - S.KE ω A f))).trans (norm_Kheat_apply_le S _ (f - S.KE ω A f))
    calc _ ≤ C * p * Real.exp (-(T.m / 2 * s)) * ‖y‖ + θ * ‖y‖ := (norm_add_le _ _).trans (add_le_add h4 (h5.trans hδ))
      _ = (C * p * Real.exp (-(T.m / 2 * s)) + θ) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεs (norm_nonneg _)

variable {ν κ : Type} [Fintype ν] [Fintype κ] {o : ν → κ} {D : ν → Set Plane} {B' : Set (ν × Plane)} {d e : ℝ}

/-- The readings on a larger region are the same for vectors that live on the smaller one. -/
theorem read_larger (hn : ∀ f, ‖S.Kread ω o B' f‖ ≤ 2 * ‖f‖) (hsub : ∀ f, S.Kread ω o B' (S.KE ω (ownCells D) f) = S.Kread ω o (ownCells D) f) (x : T.HH ν) :
    ‖Em.back κ (S.Kread ω o B' (Em.emb ν x)) - Em.readH o D x‖ ≤ 2 * tl Em (ownCells D) x := by
  rw [readH_apply, ← hsub, ← map_sub, ← map_sub]
  exact (back_norm Em _).trans (hn _)

/-- **Product maps and evolutions in time with weights.** -/
theorem evW_read (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (F : ReadFacts S ω o (ownCells D) d e) (hn : ∀ f, ‖S.Kread ω o (nbhd (d / 3) (ownCells D)) f‖ ≤ 2 * ‖f‖)
    (hsub : ∀ f, S.Kread ω o (nbhd (d / 3) (ownCells D)) (S.KE ω (ownCells D) f) = S.Kread ω o (ownCells D) f) {x : T.HH ν} {z : T.HH κ} {β : κ → ℝ} {M : ℕ} {Y τ ε η θ : ℝ} (hY : 0 ≤ Y)
    (hx : EnergiesIn (T.stepH ν) (Set.Iic Y) x) (hz : EnergiesIn (T.stepH κ) (Set.Iic Y) z) (hzn : ‖z‖ ≤ 2 * ‖x‖) (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ M) (hτ : |τ| = 1) (hε : 0 < ε) (hεs : η + e + 2 * θ ≤ ε) (hε1 : ε ≤ 1)
    (hη : ‖Em.readH o D x - z‖ ≤ η * ‖x‖) (hθ : tl Em (ownCells D) x ≤ θ * ‖x‖) :
    ‖evW T β τ (Em.readH o D x) - Em.readH o D (evW T (β ∘ o) τ x)‖ ≤ η * ‖x‖ + 8 * Real.exp (Y * M) * ε ^ (1 / 20 : ℝ) * ‖x‖ + 2 * tl Em (ownCells D) (evW T (β ∘ o) τ x) := by
  set B := ownCells D with hB
  let A₂ : T.HH ν →L[ℂ] T.HH κ := -((Em.back κ).comp ((S.Kread ω o (nbhd (d / 3) B)).comp (Em.emb ν).toContinuousLinearMap))
  have hA₂ : ∀ u, A₂ u = -Em.back κ (S.Kread ω o (nbhd (d / 3) B) (Em.emb ν u)) := fun u => rfl
  have hA₂n : ∀ u, ‖A₂ u‖ ≤ 2 * ‖u‖ := fun u => by
    rw [hA₂, norm_neg, ← (Em.emb ν).norm_map u]; exact (back_norm Em _).trans (hn _)
  have h := complex_tool T (ContinuousLinearMap.id ℂ (T.HH κ)) A₂ (show (1 : ℝ) ≤ 2 by norm_num) (fun u => by rw [ContinuousLinearMap.id_apply]; linarith [norm_nonneg u]) hA₂n hβ (fun i => hβ (o i)) hY hz hx hzn
    (show ‖x‖ ≤ 2 * ‖x‖ by linarith [norm_nonneg x]) hε hε1 (fun t ht => ?_) hτ
  · rw [ContinuousLinearMap.id_apply, hA₂, ← sub_eq_add_neg] at h
    have h1 := read_larger Em hn hsub (evW T (β ∘ o) τ x)
    have h2 : ‖evW T β τ (Em.readH o D x) - evW T β τ z‖ ≤ η * ‖x‖ := by rw [← map_sub, evW_norm]; exact hη
    have h3 : evW T β τ (Em.readH o D x) - Em.readH o D (evW T (β ∘ o) τ x) = (evW T β τ (Em.readH o D x) - evW T β τ z) +
        (evW T β τ z - Em.back κ (S.Kread ω o (nbhd (d / 3) B) (Em.emb ν (evW T (β ∘ o) τ x)))) + (Em.back κ (S.Kread ω o (nbhd (d / 3) B) (Em.emb ν (evW T (β ∘ o) τ x))) - Em.readH o D (evW T (β ∘ o) τ x)) := by abel
    rw [h3]
    refine norm_add₃_le.trans (add_le_add (add_le_add h2 (h.trans (le_of_eq (by ring)))) h1)
  · have ht0 : ∀ i, 0 ≤ β i * t := fun i => mul_nonneg (hβ i).1 ht.le
    set f := Em.emb ν x with hf
    have hfn : ‖f‖ = ‖x‖ := (Em.emb ν).norm_map x
    rw [ContinuousLinearMap.id_apply, hA₂, Em.emb_heat ν _ x fun i => ht0 (o i), ← hf]
    set H := S.Kheat ω fun i => β i * t with hH
    set H' := S.Kheat ω fun i => (β ∘ o) i * t with hH'
    have h1 := F.heat (fun i => β i * t) f
    change ‖H (S.Kread ω o B f) - S.Kread ω o (nbhd (d / 3) B) (H' (S.KE ω B f))‖ ≤ e * ‖f‖ at h1
    have e1 : T.heatH (fun i => β i * t) z + -Em.back κ (S.Kread ω o (nbhd (d / 3) B) (H' f)) = -T.heatH (fun i => β i * t) (Em.readH o D x - z) + Em.back κ (H (S.Kread ω o B f) - S.Kread ω o (nbhd (d / 3) B) (H' (S.KE ω B f))) +
        -Em.back κ (S.Kread ω o (nbhd (d / 3) B) (H' (f - S.KE ω B f))) := by
      have h2 : Em.back κ (H (S.Kread ω o B f)) = T.heatH (fun i => β i * t) (Em.readH o D x) := back_heat Em hIn hω ht0 _
      simp only [map_sub, h2]; abel
    refine (le_of_eq (congrArg norm e1)).trans ?_
    have h2 : ‖-T.heatH (fun i => β i * t) (Em.readH o D x - z)‖ ≤ η * ‖x‖ := by rw [norm_neg]; exact (heatH_norm ht0 _).trans hη
    have h3 : ‖Em.back κ (H (S.Kread ω o B f) - S.Kread ω o (nbhd (d / 3) B) (H' (S.KE ω B f)))‖ ≤ e * ‖x‖ := by rw [← hfn]; exact (back_norm Em _).trans h1
    have h4 : ‖-Em.back κ (S.Kread ω o (nbhd (d / 3) B) (H' (f - S.KE ω B f)))‖ ≤ 2 * (θ * ‖x‖) := by
      rw [norm_neg]
      exact (back_norm Em _).trans ((hn _).trans (mul_le_mul_of_nonneg_left ((norm_Kheat_apply_le S _ _).trans hθ) (by norm_num)))
    have hx0 := norm_nonneg x
    calc _ ≤ η * ‖x‖ + e * ‖x‖ + 2 * (θ * ‖x‖) := norm_add₃_le.trans (add_le_add (add_le_add h2 h3) h4)
      _ = (η + e + 2 * θ) * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hεs hx0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- **Product maps and translations in space.** -/
theorem move_read (hω : (ω : Filter ℕ) ≤ atTop) (hn : ∀ f, ‖S.Kread ω o B' f‖ ≤ 2 * ‖f‖) (hsub : ∀ f, S.Kread ω o B' (S.KE ω (ownCells D) f) = S.Kread ω o (ownCells D) f) (b : κ → Plane)
    (hcov : ∀ f, S.Kmove ω b (S.Kread ω o (ownCells D) f) = S.Kread ω o B' (S.Kmove ω (b ∘ o) (S.KE ω (ownCells D) f))) (x : T.HH ν) :
    ‖T.moveH b (Em.readH o D x) - Em.readH o D (T.moveH (b ∘ o) x)‖ ≤ 2 * tl Em (ownCells D) x + 2 * tl Em (ownCells D) (T.moveH (b ∘ o) x) := by
  have h1 := read_larger Em hn hsub (T.moveH (b ∘ o) x)
  have h2 : ‖T.moveH b (Em.readH o D x) - Em.back κ (S.Kread ω o B' (Em.emb ν (T.moveH (b ∘ o) x)))‖ ≤ 2 * tl Em (ownCells D) x := by
    rw [readH_apply, back_move Em hω, hcov, Em.emb_move, ← map_sub, ← map_sub, ← map_sub]
    refine (back_norm Em _).trans ((hn _).trans (le_of_eq ?_))
    rw [Kmove_norm hω, norm_sub_rev]; rfl
  have e1 : T.moveH b (Em.readH o D x) - Em.readH o D (T.moveH (b ∘ o) x) = (T.moveH b (Em.readH o D x) - Em.back κ (S.Kread ω o B' (Em.emb ν (T.moveH (b ∘ o) x)))) +
      (Em.back κ (S.Kread ω o B' (Em.emb ν (T.moveH (b ∘ o) x))) - Em.readH o D (T.moveH (b ∘ o) x)) := by abel
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

end one

end StepsOne
end IsingCompleteness
