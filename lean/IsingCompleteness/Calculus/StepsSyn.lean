-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsAna

/-!
# The synthesis of a state of the blocks is a state

Only names with all factors matter, since the symbols vanish if a factor is empty.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section geo
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)}

theorem inner_nbhd {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : Set Plane) : nbhd s (inner 𝒯 𝒩 r (Metric.cthickening t X)) ⊆ inner 𝒯 𝒩 (r - s) (Metric.cthickening (s + t) X) := by
  rintro x ⟨y, ⟨⟨c, hc, hy⟩, hyX⟩, hxy⟩
  refine ⟨⟨c, hc, fun u hu => hy u ?_⟩, Metric.cthickening_cthickening_subset hs ht X (Metric.mem_cthickening_of_dist_le _ y _ _ hyX hxy)⟩
  have h1 := dist_triangle y x.2 u
  rw [dist_comm y x.2] at h1
  simp only
  linarith

theorem inner_nbhd₀ {r s : ℝ} (X : Set Plane) : nbhd s (inner 𝒯 𝒩 r X) ⊆ inner 𝒯 𝒩 (r - s) (Metric.cthickening s X) := by
  rintro x ⟨y, ⟨⟨c, hc, hy⟩, hyX⟩, hxy⟩
  refine ⟨⟨c, hc, fun u hu => hy u ?_⟩, Metric.mem_cthickening_of_dist_le _ y _ _ hyX hxy⟩
  have h1 := dist_triangle y x.2 u
  rw [dist_comm y x.2] at h1
  simp only
  linarith

theorem covered_inner {s d r : ℝ} (hr : 0 ≤ r) (X : Set Plane) (h : 𝒯.Fits s d) : ∃ P : ℕ, Covered P (inner 𝒯 𝒩 r X) ∧ (P : ℝ) ≤ 25 * (1 + max s 1) ^ 2 * 𝒩.card := by
  obtain ⟨P, h1, h2⟩ := covered_balls (fun j : 𝒩 => 𝒯.z j.1.2) (max s 1) (le_max_right _ _)
  rw [Fintype.card_coe] at h2
  refine ⟨P, covered_mono ?_ (Clus.Covered.img h1 fun j : 𝒩 => j.1.1), h2⟩
  rintro x ⟨⟨c, hc, hx⟩, -⟩
  have h1 : dist x.2 (𝒯.z c) ≤ s := h.small c (hx x.2 (by rw [dist_self]; exact hr))
  exact ⟨⟨(x.1, c), hc⟩, rfl, show dist x.2 (𝒯.z c) ≤ max s 1 from h1.trans (le_max_left s 1)⟩

end geo

section ends
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem tl_add {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x y : T.HH ι) : tl Em B (x + y) ≤ tl Em B x + tl Em B y := by
  have e : Em.emb ι (x + y) - S.KE ω B (Em.emb ι (x + y)) = (Em.emb ι x - S.KE ω B (Em.emb ι x)) + (Em.emb ι y - S.KE ω B (Em.emb ι y)) := by simp only [map_add]; abel
  unfold tl; rw [e]; exact norm_add_le _ _

theorem tl_smul {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (a : ℂ) (x : T.HH ι) : tl Em B (a • x) = ‖a‖ * tl Em B x := by
  unfold tl; rw [map_smul, map_smul, ← smul_sub, norm_smul]

theorem tl_sum {ι α : Type} [Fintype ι] (B : Set (ι × Plane)) (s : Finset α) (x : α → T.HH ι) : tl Em B (∑ i ∈ s, x i) ≤ ∑ i ∈ s, tl Em B (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tl]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (tl_add Em B _ _).trans (add_le_add_right ih _)

theorem energies_sum {X α : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {E : Set ℝ} (s : Finset α) (x : α → X) (h : ∀ i ∈ s, EnergiesIn A E (x i)) : EnergiesIn A E (∑ i ∈ s, x i) :=
  fun g hg h0 => by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi g hg h0

theorem energies_smul {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {E : Set ℝ} (a : ℂ) {x : X} (h : EnergiesIn A E x) : EnergiesIn A E (a • x) :=
  fun g hg h0 => by rw [map_smul, h g hg h0, smul_zero]

/-- The first and the last step keep bounds of the energy. -/
theorem ends_energies {ι : Type} [Fintype ι] {E : Set ℝ} {b : T.HH ι} (h : EnergiesIn (T.stepH ι) E b) : EnergiesIn (T.stepH ι) E (𝒟.ends T ι b) := by
  have h1 := occ_energies h
  unfold OpData.ends ScalingLimit.ecut
  rw [ContinuousLinearMap.comp_apply]
  split_ifs
  · exact h1
  · intro g hg h0
    have h2 : Commute (cfc g (T.stepH ι)) (funOf 𝒟.φ (T.stepH ι)) := cfc_commute_cfc g (ofEnergy 𝒟.φ) (T.stepH ι)
    have h3 : cfc g (T.stepH ι) (funOf 𝒟.φ (T.stepH ι) (T.occ b)) = funOf 𝒟.φ (T.stepH ι) (cfc g (T.stepH ι) (T.occ b)) := congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A (T.occ b)) h2.eq
    rw [h3, h1 g hg h0, map_zero]

/-- **The first and the last step keep the localization.** -/
theorem ends_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (r : ℝ) (X : Set Plane) (b : T.HH ι), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) →
    (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → 2 * stp L ≤ r → tl Em (inner 𝒯 𝒩 (r - 2 * stp L) (Metric.cthickening (2 * stp L) X)) (𝒟.ends T ι b) ≤ 2 ^ P.n₀ * (2 * err L * ‖b‖ + tl Em (inner 𝒯 𝒩 r X) b) := by
  have hm0 := T.m_pos
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hYm : T.m ≤ P.Y := hm ▸ P.Y_large
  obtain ⟨Λ₀, hΛ₀⟩ := 𝒟.φ_gevrey
  rw [hm] at hΛ₀
  set Λ := max |Λ₀| 1 with hΛ
  have hF : 𝒟.φ ∈ Gevrey Λ (T.m / 4) (21 / 20 * P.Y) := ⟨hΛ₀.1, hΛ₀.2.1, fun k x => (hΛ₀.2.2 k x).trans (mul_le_mul_of_nonneg_right (by
    calc Λ₀ ^ (k + 1) ≤ |Λ₀| ^ (k + 1) := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) (by positivity))⟩
  obtain ⟨C₄, c₄, d₄, hC₄, hc₄, h₄⟩ := K_fun_local (T := T) (ω := ω) hIn.lattice hω (T.m / 4) (21 / 20 * P.Y) (by positivity) (by linarith)
  obtain ⟨C₅, d₅, hC₅, hd₅, h₅⟩ := occ_local Em hIn hω
  filter_upwards [ev_scale (max d₄ d₅), ev_cover 1 𝒟.ε₁, ev_gevrey C₄ c₄ Λ hc₄, ev_dist C₅ (T.m / 2) (by positivity), eventually_ge_atTop (Real.exp 1)] with L g₀ g₁ g₇ g₈ g₉
  intro 𝒯 ι _ 𝒩 r X b hfit hcard hr
  have hL : 1 ≤ L := g₀.1
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 g₉
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hdd : max d₄ d₅ ≤ stp L := g₀.2
  have hr0 : 0 ≤ r := by linarith
  by_cases hc : P.n₀ < Fintype.card ι
  · rw [ends_zero 𝒟 ι hm hc]
    have : tl Em (inner 𝒯 𝒩 (r - 2 * stp L) (Metric.cthickening (2 * stp L) X)) ((0 : T.HH ι →L[ℂ] T.HH ι) b) = 0 := by unfold tl; simp
    rw [this]; have := tl_nonneg Em (inner 𝒯 𝒩 r X) b; positivity
  push Not at hc
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : tl Em (inner 𝒯 𝒩 (r - 2 * stp L) (Metric.cthickening (2 * stp L) X)) (𝒟.ends T ι b) = 0 := by unfold tl; rw [empty_local, sub_self, norm_zero]
    rw [this]; have := tl_nonneg Em (inner 𝒯 𝒩 r X) b; positivity
  have hcov : ∀ (r' : ℝ) (X' : Set Plane), 0 ≤ r' → ∃ R : ℕ, Covered R (inner 𝒯 𝒩 r' X') ∧ (R : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := fun r' X' hr' => by
    obtain ⟨R, hR, hRn⟩ := covered_inner (𝒩 := 𝒩) hr' X' hfit
    refine ⟨R, hR, le_trans ?_ g₁⟩
    have h4L : 1 ≤ 4 * L := by linarith
    calc (R : ℝ) ≤ 25 * (1 + max (𝒟.ε₁ * L) 1) ^ 2 * Real.exp (L ^ (1 / 40 : ℝ)) := hRn.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
      _ = 1 * (25 * (1 + max (𝒟.ε₁ * L) 1) ^ 2) * Real.exp (L ^ (1 / 40 : ℝ)) * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  set A := inner 𝒯 𝒩 r X with hA
  set A₁ := inner 𝒯 𝒩 (r - stp L) (Metric.cthickening (stp L) X) with hA₁
  obtain ⟨R, hR, hRe⟩ := hcov r X hr0
  obtain ⟨R₁, hR₁, hRe₁⟩ := hcov (r - stp L) (Metric.cthickening (stp L) X) (by linarith)
  set y := T.occ b with hy
  have hyn : ‖y‖ ≤ ‖b‖ := occ_norm_le T ι b
  have h2n : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ P.n₀ := pow_le_pow_right₀ (by norm_num) hc
  have h1 : tl Em A₁ y ≤ 2 ^ P.n₀ * (err L * ‖b‖ + tl Em A b) := by
    have h2 := h₅ ι R (stp L) A b ((le_max_right _ _).trans hdd) hR
    refine (tl_mono Em (inner_nbhd₀ X) y).trans (h2.trans ?_)
    have h3 := g₈ R (stp L) (Nat.cast_nonneg _) hRe le_rfl
    have h4 := tl_nonneg Em A b
    change (2 : ℝ) ^ Fintype.card ι * (C₅ * R * Real.exp (-(T.m / 2 * stp L)) * ‖b‖ + tl Em A b) ≤ _
    gcongr
    exact h3
  have hends : 𝒟.ends T ι b = funOf 𝒟.φ (T.stepH ι) y := by
    unfold OpData.ends ScalingLimit.ecut
    rw [ite_eq_right (not_isEmpty_iff.2 hι)]; rfl
  have h2 : tl Em (nbhd (stp L) A₁) (funOf 𝒟.φ (T.stepH ι) y) ≤ err L * ‖y‖ + tl Em A₁ y := by
    unfold tl
    rw [emb_funOf Em (by positivity) hF]
    set f := Em.emb ι y with hf
    set F := funOf 𝒟.φ (KH1 S ω ι) with hFd
    have e : F f - S.KE ω (nbhd (stp L) A₁) (F f) = (F (S.KE ω A₁ f) - S.KE ω (nbhd (stp L) A₁) (F (S.KE ω A₁ f))) + (F (f - S.KE ω A₁ f) - S.KE ω (nbhd (stp L) A₁) (F (f - S.KE ω A₁ f))) := by
      simp only [map_sub]; abel
    rw [e]
    have h3 := h₄ ι R₁ (stp L) Λ 𝒟.φ A₁ ((le_max_left _ _).trans hdd) (le_max_right _ _) hF hR₁ f
    have h4 := g₇ R₁ (stp L) Λ (Nat.cast_nonneg _) hRe₁ (le_max_right _ _) (le_mul_of_one_le_right (by positivity) hlog) le_rfl
    refine (norm_add_le _ _).trans (add_le_add (h3.trans ?_) ((norm_sub_KE_le S _ _).trans (funOf_K_norm hIn.lattice hω 𝒟.φ_range _)))
    rw [hf, (Em.emb ι).norm_map]
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have h3 : nbhd (stp L) A₁ ⊆ inner 𝒯 𝒩 (r - 2 * stp L) (Metric.cthickening (2 * stp L) X) := by
    have h4 := inner_nbhd (𝒯 := 𝒯) (𝒩 := 𝒩) (r := r - stp L) hs0 hs0 X
    rwa [show r - stp L - stp L = r - 2 * stp L by ring, show stp L + stp L = 2 * stp L by ring] at h4
  rw [hends]
  refine (tl_mono Em h3 _).trans (h2.trans ?_)
  have h5 : 1 ≤ (2 : ℝ) ^ P.n₀ := one_le_pow₀ (by norm_num)
  have h6 : err L * ‖y‖ ≤ 2 ^ P.n₀ * (err L * ‖b‖) := by
    calc err L * ‖y‖ ≤ err L * ‖b‖ := mul_le_mul_of_nonneg_left hyn he.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h5
  calc _ ≤ 2 ^ P.n₀ * (err L * ‖b‖) + 2 ^ P.n₀ * (err L * ‖b‖ + tl Em A b) := add_le_add h6 h1
    _ = _ := by ring

end ends

/-! ### The synthesis of a state -/

section syn
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- Plain square summable families of vectors of `n` clusters. -/
abbrev Pl (T : ScalingLimit S) (W : Type) (n : ℕ) : Type := lp (fun _ : W => T.HH (Fin n)) 2

open Classical in
/-- The components of the projection to the names that use every factor. -/
noncomputable def fullL {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (x : NIx 𝒯 𝒩 n) : Pl T (NIx 𝒯 𝒩 n) n →ₗ[ℂ] T.HH (Fin n) :=
  if Function.Surjective x.2.fac then (lp.evalCLM ℂ (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 x).toLinearMap else 0

open Classical in
theorem fullL_apply {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (x : NIx 𝒯 𝒩 n) (y : Pl T (NIx 𝒯 𝒩 n) n) : fullL 𝒩 n x y = if Function.Surjective x.2.fac then y x else 0 := by
  unfold fullL; split_ifs <;> rfl

theorem fullL_bound {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) (s : Finset (NIx 𝒯 𝒩 n)) : ∑ x ∈ s, ‖fullL 𝒩 n x y‖ ^ 2 ≤ (1 * ‖y‖) ^ 2 := by
  classical
  rw [one_mul]
  refine (Finset.sum_le_sum fun x _ => ?_).trans (fam_sum_sq_le y s)
  rw [fullL_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- The projection to the names that use every factor. -/
noncomputable def full {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] Pl T (NIx 𝒯 𝒩 n) n := famOp (fullL 𝒩 n) 1 (fullL_bound 𝒩 n) zero_le_one

open Classical in
theorem full_apply {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) (x : NIx 𝒯 𝒩 n) : (full 𝒩 n y) x = if Function.Surjective x.2.fac then y x else 0 :=
  fullL_apply 𝒩 n x y

theorem full_norm {𝒯 : Cutting} {J : Idx} (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (n : ℕ) (y : Pl T (NIx 𝒯 𝒩 n) n) : ‖full 𝒩 n y‖ ≤ ‖y‖ := by
  simpa using (full 𝒩 n).le_of_opNorm_le (famOp_norm (fullL 𝒩 n) 1 (fullL_bound 𝒩 n) zero_le_one) y

/-- The synthesis of plain families. -/
noncomputable def synP {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : Pl T (NIx 𝒯 𝒩 n) n →L[ℂ] T.Fam J := syn Em 𝒟 hm h hn

theorem synP_apply {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : Pl T (NIx 𝒯 𝒩 n) n) (z : J.W) :
    (synP Em 𝒟 hm h hn y) z = ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (𝒩 z) n, Em.readH q.fac q.cell (T.occ (y ⟨z, q⟩))) := rfl

theorem synP_norm {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : Pl T (NIx 𝒯 𝒩 n) n) : ‖synP Em 𝒟 hm h hn y‖ ≤ Real.sqrt 2 * ‖y‖ :=
  (syn Em 𝒟 hm h hn).le_of_opNorm_le (syn_norm Em 𝒟 hm h hn) y

/-- What a state of the blocks gives for plain families. -/
theorem pts_low {W : Type} {n : ℕ} {c L Y q : ℝ} {B : W → Set (Fin n × Plane)} {y : Pl T W n} (h : IsState Em c L Y q (I := Idx.pts W n) B y) : ∃ u : Pl T W n, (∀ w, T.Occupied (u w) ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) (u w)) ∧
    ‖y - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ∧ ‖y‖ ≤ q ∧ ∀ s : Finset W, ∑ w ∈ s, tl Em (B w) (y w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 := by
  obtain ⟨u, hu, hyu⟩ := state_low Em h
  exact ⟨u, hu, hyu, h.norm, state_tail Em h⟩

set_option maxHeartbeats 3200000 in
/-- **The synthesis of a state** of the blocks is a state. -/
theorem syn_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r Y' q : ℝ) (X : Set Plane) (y : Pl T (NIx 𝒯 𝒩 n) n), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → 3 * stp L ≤ r → Y' ≤ 21 / 20 * P.Y →
      IsState Em c L Y' q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 r X) y →
        IsState Em (c / 2) L (gain L * Y') (C * q) (fun z => inner 𝒯 (𝒩 z) (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (synP Em 𝒟 hm hb hn (full 𝒩 n y)) := by
  classical
  set N₀ := P.n₀ with hN₀
  set K₁ : ℝ := 2 * 2 + 2 * 1000 with hK₁
  set K₂ : ℝ := (2 ^ N₀ * 8) ^ 2 * 4 with hK₂
  refine ⟨Real.sqrt 2, by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num), ?_⟩
  filter_upwards [read_state Em hIn hω N₀ 𝒟.ε₁ (21 / 20 * P.Y), ends_local Em 𝒟 hIn hω hm, ev_state (2 * (K₁ + K₂)) N₀ c hc] with L hread hends hnum
  intro 𝒯 J 𝒩 hb n hn r Y' q X y hfit hcard hr hY hy
  obtain ⟨hL1, herr, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hq := state_nonneg Em hy
  obtain ⟨u, hu, hyu, hyq, hytl⟩ := pts_low Em (W := NIx 𝒯 𝒩 n) (B := fun x => pReg x.2 r X) hy
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hre := err_pos L
  set M := Real.exp (N₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  let R : NIx 𝒯 𝒩 n → Set (Fin n × Plane) := fun x => pReg x.2 r X
  -- the readings of the single names
  have hex : ∀ x : NIx 𝒯 𝒩 n, ∃ b : T.HH (J.ι x.1), EnergiesIn (T.stepH _) (Set.Iic (gain L * Y')) b ∧ ‖b‖ ≤ 2 * ‖(u x : T.HH (Fin n))‖ ∧
      ‖(if Function.Surjective x.2.fac then Em.readH x.2.fac x.2.cell (u x : T.HH (Fin n)) else 0) - b‖ ≤ 8 * tl Em (R x) (u x) + 2 * err L * ‖(u x : T.HH (Fin n))‖ ∧
        tl Em (inner 𝒯 (𝒩 x.1) (r - stp L) (Metric.cthickening (stp L) X)) b ≤ 2 * err L * ‖(u x : T.HH (Fin n))‖ := fun x => by
    by_cases hs : Function.Surjective x.2.fac
    · obtain ⟨b, h1, h2, h3, h4⟩ := hread 𝒯 (J.ι x.1) (𝒩 x.1) n x.2 r Y' (tl Em (R x) (u x)) X (u x) hfit (hcard x.1) hn (by linarith) hY hs (hu x).1 (hu x).2 le_rfl
      exact ⟨b, h1, h2, by rw [ite_eq_left hs]; exact h3, h4⟩
    · refine ⟨0, fun g _ _ => map_zero _, by simp, ?_, ?_⟩
      · rw [ite_eq_right hs, sub_zero, norm_zero]
        have := tl_nonneg Em (R x) (u x : T.HH (Fin n)); positivity
      · have : tl Em (inner 𝒯 (𝒩 x.1) (r - stp L) (Metric.cthickening (stp L) X)) (0 : T.HH (J.ι x.1)) = 0 := by unfold tl; simp
        rw [this]; positivity
  choose b hbE hbn hbd hbt using hex
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le y (y - u)
    rw [sub_sub_cancel] at h1
    nlinarith [hyq]
  have hu2 : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, ‖(u x : T.HH (Fin n))‖ ^ 2 ≤ 4 * q ^ 2 := fun s => (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hut : ∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, tl Em (R x) (u x) ^ 2 ≤ 4 * (q * e) ^ 2 := fun s => by
    have h1 : ∀ x ∈ s, tl Em (R x) (u x) ^ 2 ≤ 2 * tl Em (R x) (y x) ^ 2 + 2 * ‖(y - u) x‖ ^ 2 := fun x _ => by
      have h2 := tl_le Em (R x) (u x : T.HH (Fin n)) (y x)
      rw [norm_sub_rev, show ‖(y x : T.HH (Fin n)) - u x‖ = ‖(y - u) x‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := hytl s
    have h5 := (fam_sum_sq_le (y - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hyu 2)
    have h6 : ∑ x ∈ s, tl Em (R x) (y x) ^ 2 ≤ (q * e) ^ 2 := h4
    linarith
  -- sums over the names of one component
  have hcs : ∀ (g : NIx 𝒯 𝒩 n → ℝ) (G : ℝ), (∀ x, 0 ≤ g x) → (∀ s : Finset (NIx 𝒯 𝒩 n), ∑ x ∈ s, g x ^ 2 ≤ G) → ∀ s : Finset J.W, ∑ z ∈ s, (∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩) ^ 2 ≤ M * G := fun g G hg hG s => by
    have h1 : ∀ z ∈ s, (∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩) ^ 2 ≤ M * ∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩ ^ 2 := fun z _ => by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [Finset.card_univ]; exact card_names_le (hcard z) hL0 hn
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_sigma' s (fun _ => Finset.univ) fun z p => g ⟨z, p⟩ ^ 2]
    exact mul_le_mul_of_nonneg_left (hG _) (by linarith)
  set a₀ : ℂ := (n.factorial : ℂ)⁻¹ with ha₀
  have ha₀1 : ‖a₀‖ ≤ 1 := by
    rw [ha₀, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
  let bb : ∀ z : J.W, Names 𝒯 (𝒩 z) n → T.HH (J.ι z) := fun z p => b ⟨z, p⟩
  let rd : ∀ z : J.W, Names 𝒯 (𝒩 z) n → T.HH (J.ι z) := fun z p => if Function.Surjective p.fac then Em.readH p.fac p.cell (u ⟨z, p⟩) else 0
  have hbbn : ∀ z p, ‖bb z p‖ ≤ 2 * ‖u ⟨z, p⟩‖ := fun z p => hbn ⟨z, p⟩
  have hbbd : ∀ z p, ‖rd z p - bb z p‖ ≤ 8 * tl Em (R ⟨z, p⟩) (u ⟨z, p⟩) + 2 * err L * ‖u ⟨z, p⟩‖ := fun z p => hbd ⟨z, p⟩
  have hbbt : ∀ z p, tl Em (inner 𝒯 (𝒩 z) (r - stp L) (Metric.cthickening (stp L) X)) (bb z p) ≤ 2 * err L * ‖u ⟨z, p⟩‖ := fun z p => hbt ⟨z, p⟩
  have hbbE : ∀ z p, EnergiesIn (T.stepH (J.ι z)) (Set.Iic (gain L * Y')) (bb z p) := fun z p => hbE ⟨z, p⟩
  let w : ∀ z : J.W, T.HH (J.ι z) := fun z => 𝒟.ends T (J.ι z) (a₀ • ∑ p, bb z p)
  have hwn : ∀ z, ‖w z‖ ≤ ∑ p : Names 𝒯 (𝒩 z) n, 2 * ‖u ⟨z, p⟩‖ := fun z => by
    refine (ends_norm_le 𝒟 _ _).trans ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hbbn z p))
  have hwS : ∀ s : Finset J.W, ∑ z ∈ s, ‖w z‖ ^ 2 ≤ M * (16 * q ^ 2) := fun s => by
    have h1 : ∀ z ∈ s, ‖w z‖ ^ 2 ≤ (∑ p : Names 𝒯 (𝒩 z) n, 2 * ‖u ⟨z, p⟩‖) ^ 2 := fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hwn z) 2
    have h2 := hcs (fun x => 2 * ‖u x‖) (16 * q ^ 2) (fun x => by positivity) (fun s => by
      have h3 : ∀ x ∈ s, (2 * ‖u x‖) ^ 2 = 4 * ‖u x‖ ^ 2 := fun x _ => by ring
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]; linarith [hu2 s]) s
    exact (Finset.sum_le_sum h1).trans h2
  let w' : T.Fam J := ⟨w, fam_mem hwS⟩
  -- the distance
  have hsn := synP_norm Em 𝒟 hm hb hn
  have hdist : ‖synP Em 𝒟 hm hb hn (full 𝒩 n y) - w'‖ ≤ Real.sqrt (K₁ * M) * (q * e) := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ z ∈ s, ‖(synP Em 𝒟 hm hb hn (full 𝒩 n y) - w') z‖ ^ 2 ≤ 2 * ‖(synP Em 𝒟 hm hb hn (full 𝒩 n (y - u))) z‖ ^ 2 +
        2 * (∑ p : Names 𝒯 (𝒩 z) n, (8 * tl Em (R ⟨z, p⟩) (u ⟨z, p⟩) + 2 * err L * ‖u ⟨z, p⟩‖)) ^ 2 := fun z _ => by
      have h2 : (synP Em 𝒟 hm hb hn (full 𝒩 n y) - w') z = (synP Em 𝒟 hm hb hn (full 𝒩 n (y - u))) z + a₀ • 𝒟.ends T (J.ι z) (∑ p, (rd z p - bb z p)) := by
        have h3 : (synP Em 𝒟 hm hb hn (full 𝒩 n u)) z = a₀ • 𝒟.ends T (J.ι z) (∑ p, rd z p) := by
          rw [synP_apply]
          congr 2
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [full_apply]
          by_cases hs : Function.Surjective p.fac
          · have h5 : rd z p = Em.readH p.fac p.cell (u ⟨z, p⟩) := ite_eq_left hs
            rw [h5, ite_eq_left hs, show T.occ (u ⟨z, p⟩) = u ⟨z, p⟩ from (hu ⟨z, p⟩).1]
          · have h5 : rd z p = 0 := ite_eq_right hs
            rw [h5, ite_eq_right hs, map_zero, map_zero]
        have h4 : w' z = a₀ • 𝒟.ends T (J.ι z) (∑ p, bb z p) := map_smul _ _ _
        have h5 : (synP Em 𝒟 hm hb hn (full 𝒩 n y) - w') z = synP Em 𝒟 hm hb hn (full 𝒩 n y) z - w' z := rfl
        have h6 : synP Em 𝒟 hm hb hn (full 𝒩 n (y - u)) z = synP Em 𝒟 hm hb hn (full 𝒩 n y) z - synP Em 𝒟 hm hb hn (full 𝒩 n u) z := by rw [map_sub, map_sub]; rfl
        rw [h5, h6, h4, h3, Finset.sum_sub_distrib, map_sub, smul_sub]; abel
      rw [h2]
      have h5 : ‖a₀ • 𝒟.ends T (J.ι z) (∑ p, (rd z p - bb z p))‖ ≤ ∑ p : Names 𝒯 (𝒩 z) n, (8 * tl Em (R ⟨z, p⟩) (u ⟨z, p⟩) + 2 * err L * ‖u ⟨z, p⟩‖) := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((ends_norm_le 𝒟 _ _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hbbd z p)))
      have h6 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_right h5 ‖(synP Em 𝒟 hm hb hn (full 𝒩 n (y - u))) z‖)) 2
      exact h6.trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ z ∈ s, ‖(synP Em 𝒟 hm hb hn (full 𝒩 n (y - u))) z‖ ^ 2 ≤ 2 * (q * e) ^ 2 := by
      refine (fam_sum_sq_le _ s).trans ?_
      have h3 := (hsn (full 𝒩 n (y - u))).trans (mul_le_mul_of_nonneg_left ((full_norm 𝒩 n _).trans hyu) (Real.sqrt_nonneg _))
      calc _ ≤ (Real.sqrt 2 * (q * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = _ := sqrt_mul_sq (by norm_num) _
    have h3 := hcs (fun x => 8 * tl Em (R x) (u x) + 2 * err L * ‖(u x : T.HH (Fin n))‖) (1000 * (q * e) ^ 2) (fun x => by have := tl_nonneg Em (R x) (u x : T.HH (Fin n)); positivity) (fun s => by
      have h4 : ∀ x ∈ s, (8 * tl Em (R x) (u x) + 2 * err L * ‖(u x : T.HH (Fin n))‖) ^ 2 ≤ 128 * tl Em (R x) (u x) ^ 2 + 8 * e ^ 2 * ‖(u x : T.HH (Fin n))‖ ^ 2 := fun x _ => by
        have h5 : err L * ‖(u x : T.HH (Fin n))‖ ≤ e * ‖(u x : T.HH (Fin n))‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        have h6 := tl_nonneg Em (R x) (u x : T.HH (Fin n))
        have h7 : 0 ≤ err L * ‖(u x : T.HH (Fin n))‖ := mul_nonneg hre.le (norm_nonneg _)
        calc _ ≤ (8 * tl Em (R x) (u x) + 2 * (e * ‖(u x : T.HH (Fin n))‖)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ _ := (sq_split _ _).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left (hu2 s) (show 0 ≤ 8 * e ^ 2 by positivity)
      have h9 := hut s
      calc _ ≤ 128 * (4 * (q * e) ^ 2) + 8 * e ^ 2 * (4 * q ^ 2) := by linarith
        _ = 544 * (q * e) ^ 2 := by ring
        _ ≤ _ := by nlinarith [sq_nonneg (q * e)]) s
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : (q * e) ^ 2 ≤ M * (q * e) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM1
    calc _ ≤ 2 * (2 * (q * e) ^ 2) + 2 * (M * (1000 * (q * e) ^ 2)) := add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ ≤ 2 * (2 * (M * (q * e) ^ 2)) + 2 * (M * (1000 * (q * e) ^ 2)) := by linarith
      _ = _ := by rw [hK₁]; ring
  refine isState_of_approx Em (y := w') (a := Real.sqrt (K₁ * M) * (q * e)) (b := Real.sqrt (K₂ * M) * (q * e)) (by positivity) (fun z => ?_) ?_ (fun z => ?_) (by positivity) hdist (fun s => ?_) ?_
  · change T.occ _ = _
    rw [synP_apply, map_smul, show T.occ (𝒟.ends T (J.ι z) _) = _ from ends_occupied 𝒟 _ _]
  · exact (hsn _).trans (mul_le_mul_of_nonneg_left ((full_norm 𝒩 n y).trans hyq) (Real.sqrt_nonneg _))
  · exact ends_energies 𝒟 (energies_smul _ (energies_sum _ _ fun p _ => hbbE z p))
  · have h1 : ∀ z ∈ s, tl Em (inner 𝒯 (𝒩 z) (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (w' z) ^ 2 ≤ (∑ p : Names 𝒯 (𝒩 z) n, 2 ^ N₀ * 8 * err L * ‖u ⟨z, p⟩‖) ^ 2 := fun z _ => by
      refine pow_le_pow_left₀ (tl_nonneg Em _ _) ?_ 2
      have h2 := hends 𝒯 (J.ι z) (𝒩 z) (r - stp L) (Metric.cthickening (stp L) X) (a₀ • ∑ p, bb z p) hfit (hcard z) (by linarith)
      have h3 : inner 𝒯 (𝒩 z) (r - stp L - 2 * stp L) (Metric.cthickening (2 * stp L) (Metric.cthickening (stp L) X)) ⊆ inner 𝒯 (𝒩 z) (r - 3 * stp L) (Metric.cthickening (3 * stp L) X) := by
        rintro x ⟨⟨c', hc', hx⟩, hxX⟩
        refine ⟨⟨c', hc', fun v hv => hx v (by linarith)⟩, ?_⟩
        have h4 := Metric.cthickening_cthickening_subset (show 0 ≤ 2 * stp L by positivity) hs0 X hxX
        rwa [show 2 * stp L + stp L = 3 * stp L by ring] at h4
      refine (tl_mono Em h3 _).trans (h2.trans ?_)
      rw [tl_smul, norm_smul]
      have h5 : ‖a₀‖ * ‖∑ p, bb z p‖ ≤ ∑ p : Names 𝒯 (𝒩 z) n, 2 * ‖u ⟨z, p⟩‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hbbn z p))
      have h6 : ‖a₀‖ * tl Em (inner 𝒯 (𝒩 z) (r - stp L) (Metric.cthickening (stp L) X)) (∑ p, bb z p) ≤ ∑ p : Names 𝒯 (𝒩 z) n, 2 * err L * ‖u ⟨z, p⟩‖ :=
        (mul_le_of_le_one_left (tl_nonneg Em _ _) ha₀1).trans ((tl_sum Em _ _ _).trans (Finset.sum_le_sum fun p _ => hbbt z p))
      rw [← Finset.mul_sum] at h5 h6 ⊢
      set U := ∑ p : Names 𝒯 (𝒩 z) n, ‖u ⟨z, p⟩‖ with hU
      have h7 : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc _ ≤ 2 ^ N₀ * (2 * err L * (2 * U) + 2 * err L * U) := by gcongr
        _ = 2 ^ N₀ * 6 * err L * U := by ring
        _ ≤ 2 ^ N₀ * 8 * err L * U := by gcongr; norm_num
    refine (Finset.sum_le_sum h1).trans ((hcs (fun x => 2 ^ N₀ * 8 * err L * ‖u x‖) ((2 ^ N₀ * 8) ^ 2 * 4 * (q * e) ^ 2) (fun x => by positivity) (fun s => ?_) s).trans (le_of_eq ?_))
    · have h2 : ∀ x ∈ s, (2 ^ N₀ * 8 * err L * ‖(u x : T.HH (Fin n))‖) ^ 2 ≤ (2 ^ N₀ * 8) ^ 2 * e ^ 2 * ‖(u x : T.HH (Fin n))‖ ^ 2 := fun x _ => by
        have h3 := pow_le_pow_left₀ hre.le herr 2
        calc _ = (2 ^ N₀ * 8) ^ 2 * err L ^ 2 * ‖(u x : T.HH (Fin n))‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 ^ N₀ * 8) ^ 2 * e ^ 2 * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (hu2 s) (by positivity)
        _ = _ := by ring
    · rw [sqrt_mul_sq (by positivity), hK₂]; ring
  · have s1 : (Real.sqrt 2 * q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) ^ 2 = 2 * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc, sqrt_mul_sq (by norm_num)]; ring
    rw [s1, sqrt_mul_sq (by positivity), sqrt_mul_sq (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    have h2 : 0 ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by positivity
    calc 2 * (K₁ * M * (q * e) ^ 2 + K₂ * M * (q * e) ^ 2) = q ^ 2 * (2 * (K₁ + K₂) * M * e ^ 2) := by ring
      _ ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := h1
      _ ≤ 2 * q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := by rw [mul_assoc]; linarith

end syn

end Steps
end IsingCompleteness
