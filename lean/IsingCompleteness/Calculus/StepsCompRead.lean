-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsCompSharp
public import IsingCompleteness.Calculus.SpecialRead

/-!
# The last step and the product maps

The last step of an operator, a cutoff of the total energy, commutes with the product maps on localized vectors, up to exponentially small errors. This follows from `Spc.ends_read`.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps LimB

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

/-! ### The regions of a name -/

section good

theorem inner_own {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (r : ℝ) (X : Set Plane) :
    inner 𝒯 (Finset.univ.image fun i : Fin n => (i, (p.1 i).2)) r X = pReg p r X := by
  ext x
  constructor
  · rintro ⟨⟨c, hc, hx⟩, hX⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hi
    refine ⟨fun y hy => ?_, hX⟩
    have h3 := hx y hy
    change y ∈ 𝒯.D (p.1 x.1).2
    have h4 : i = x.1 := h1
    have h5 : (p.1 i).2 = c := h2
    rw [← h4, h5]; exact h3
  · rintro ⟨hx, hX⟩
    exact ⟨⟨(p.1 x.1).2, Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, rfl⟩, hx⟩, hX⟩

/-- The regions of the names fit for the product maps. -/
theorem name_good (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (N₀ : ℕ) (ε : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n), 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → n ≤ N₀ →
    ∃ P₀ P₁ : ℕ, (P₀ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) ∧ Spc.GoodReg C c p.fac P₀ (L ^ (1 / 3 : ℝ) / 3) (ownCells p.cell) ∧ Spc.GoodReg C c (id : Fin n → Fin n) P₀ (L ^ (1 / 3 : ℝ) / 3) (ownCells p.cell) ∧
      Spc.GoodReg C c p.fac P₁ (L ^ (1 / 3 : ℝ) / 3) (nbhd (L ^ (1 / 3 : ℝ) / 3) (ownCells p.cell)) := by
  filter_upwards [ev_scale 0, ev_cover N₀ ε, ev_read C c hc] with L g₀ g₁ g₂
  intro 𝒯 ι _ 𝒩 n p hfit hn
  have hL : 1 ≤ L := g₀.1
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have hdL : d ≤ L := by
    calc d ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
  have hdt : L ^ (1 / 4 : ℝ) / 16 ≤ d / 3 := by
    have h1 : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith
  obtain ⟨P, hP, hPn⟩ := covered_cells p hfit
  set q := 25 * (1 + max (ε * L) 1) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hE1 : 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
  have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
  have hbase : (N₀ : ℝ) * q * Real.exp (L ^ (1 / 40 : ℝ)) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := g₁
  have h4L : 1 ≤ 4 * L := by linarith
  have hPq : (P : ℝ) ≤ N₀ * q := hPn.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnN hq0)
  have hNq : 0 ≤ (N₀ : ℝ) * q := by positivity
  have hP₀ : (P : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P : ℝ) ≤ N₀ * q * 1 * 1 := by simpa using hPq
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  set P₁ : ℕ := P * (2 * ⌈d / 3⌉₊ + 1) ^ 2 with hP₁
  have hP₁' : (P₁ : ℝ) ≤ N₀ * q * (4 * L) ^ 2 := by
    rw [hP₁]; push_cast
    refine mul_le_mul hPq ?_ (by positivity) hNq
    have := (Nat.ceil_lt_add_one (show 0 ≤ d / 3 by positivity)).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hP₁e : (P₁ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P₁ : ℝ) ≤ N₀ * q * 1 * (4 * L) ^ 2 := by simpa using hP₁'
      _ ≤ _ := by gcongr <;> norm_num
  have small : ∀ R : ℕ, (R : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) → C * R * Real.exp (-(c * (d / 3))) ≤ 1 / 2 := fun R hR => by
    refine le_trans ?_ (g₂ R (d / 3) (Nat.cast_nonneg _) hR hdt (by linarith))
    have h1 : (R : ℝ) ≤ R * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ⌈d / 3 / 3⌉₊]))
    gcongr
  have hs₀ := separated_cells p hfit
  refine ⟨P, P₁, hP₀, ⟨hP, fun x hx y hy hne hb => ?_, small P hP₀⟩, ⟨hP, fun x _ y _ hne hb => absurd hb hne, small P hP₀⟩, ⟨Clus.Covered.nbhd' hP (Nat.le_ceil _), separated_nbhd hs₀, small P₁ hP₁e⟩⟩
  exact (show d / 3 ≤ d by linarith).trans (hs₀ x hx y hy hne hb)

end good

section read
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The product maps of the names are bounded. -/
theorem names_bdd (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n), 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → n ≤ N₀ →
    Ultra.OpBdd fun k => S.readN k p.fac (ownCells p.cell) := by
  obtain ⟨C, c, d₀, hC, hc, -, h⟩ := Spc.K_prod (ω := ω) hIn.lattice hω
  filter_upwards [name_good C c hC.le hc N₀ ε, (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (3 * d₀)] with L h1 h2
  intro 𝒯 ι _ 𝒩 n p hfit hn
  obtain ⟨P₀, P₁, -, g, -, -⟩ := h1 𝒯 ι 𝒩 n p hfit hn
  exact (h (Fin n) ι p.fac P₀ _ _ (by linarith) g).1

theorem Kread_id {ι : Type} [Fintype ι] (A : Set (ι × Plane)) (f : S.KK ω ι) : S.Kread ω (id : ι → ι) A f = S.KE ω A f := by
  have e : S.Kread ω (id : ι → ι) A = S.KE ω A := by
    unfold ScalingSequence.Kread ScalingSequence.KE; congr 1; funext k; exact (Spc.readN_id k A).2
  rw [e]

/-- **The last step commutes with the product maps** on localized vectors. -/
theorem read_ends (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n) (r : ℝ) (X : Set Plane) (x : T.HH (Fin n)),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → n ≤ P.n₀ → 2 * stp L ≤ r → Function.Surjective p.fac → T.Occupied x →
      ‖𝒟.ends T ι (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell (𝒟.ends T (Fin n) x)‖ ≤ C₀ * (err L * ‖x‖ + tl Em (pReg p r X) x) := by
  classical
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, h₁⟩ := Spc.K_prod (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, hd₂, h₂⟩ := Spc.ends_read Em hIn hω 𝒟
  refine ⟨3 + 4 * 2 ^ P.n₀, by positivity, ?_⟩
  filter_upwards [name_good C₁ c₁ hC₁.le hc₁ P.n₀ 𝒟.ε₁, name_good C₂ c₂ hC₂.le hc₂ P.n₀ 𝒟.ε₁, (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (3 * max d₁ d₂),
    ev_gevreyS (C₂ * (2 * P.n₀ + 1)) c₂ hc₂, ends_local Em 𝒟 hIn hω hm, eventually_ge_atTop 1, (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop (P.n₀ : ℝ)] with L g1 g2 g3 g4 g5 hL g6
  intro 𝒯 ι _ 𝒩 n p r X x hfit hn hr hsurj hx
  have hL0 : 0 < L := by linarith
  set D := L ^ (1 / 3 : ℝ) / 3 with hD
  set A := ownCells p.cell with hA
  set B' := nbhd (L ^ (1 / 3 : ℝ) / 3) A with hB'
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hr0 : 0 ≤ r := by linarith
  have hD0 : 0 < D := by positivity
  have hdD : max d₁ d₂ ≤ D := by rw [hD]; linarith
  obtain ⟨P₀, P₁, -, k1, -, k3⟩ := g1 𝒯 ι 𝒩 n p hfit hn
  obtain ⟨R₀, R₁, hR₀, l1, l2, l3⟩ := g2 𝒯 ι 𝒩 n p hfit hn
  obtain ⟨b1, -, r1, -, -, -⟩ := h₁ (Fin n) ι p.fac P₀ D A ((le_max_left _ _).trans hdD) k1
  obtain ⟨b3, -, r3, n3, -, -⟩ := h₁ (Fin n) ι p.fac P₁ D B' ((le_max_left _ _).trans hdD) k3
  have hAB : A ⊆ B' := Clus.subset_nbhd (by positivity) A
  have himg : Clus.imgReg (id : Fin n → Fin n) A = A := by
    ext z
    constructor
    · rintro ⟨i, hi, hz⟩
      have hi' : i = z.1 := hi
      rw [hi'] at hz; exact hz
    · intro hz; exact ⟨z.1, rfl, hz⟩
  have hsub : nbhd (D / 3) (Clus.imgReg (id : Fin n → Fin n) A) ⊆ B' := by
    rw [himg]
    rintro z ⟨y, hy, hzy⟩
    exact ⟨y, hy, hzy.trans (by rw [hD]; have : 0 < L ^ (1 / 3 : ℝ) := by positivity
                                linarith)⟩
  have main := h₂ (Fin n) (Fin n) ι id p.fac R₀ R₁ D A B' x ((le_max_right _ _).trans hdD) Function.surjective_id hsurj l2 l1 (by rw [himg]; exact l1) l3 hsub hx
  -- the numbers
  have hcard : (Fintype.card ι : ℝ) ≤ P.n₀ := by
    have h1 := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1.trans hn
  have hnum : C₂ * R₀ * (Fintype.card (Fin n) + Fintype.card ι + 1) * Real.exp (-(c₂ * Real.sqrt D)) ≤ err L := by
    have h1 := g4 R₀ D 1 (Nat.cast_nonneg _) hR₀ le_rfl (Real.one_le_rpow hL (by norm_num)) (by
      have h2 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have h3 : 0 < L ^ (1 / 3 : ℝ) := by positivity
      rw [hD]; linarith)
    rw [one_pow, mul_one, div_one] at h1
    refine le_trans ?_ h1
    have h2 : (Fintype.card (Fin n) : ℝ) ≤ P.n₀ := by rw [Fintype.card_fin]; exact_mod_cast hn
    calc _ ≤ C₂ * R₀ * (P.n₀ + P.n₀ + 1) * Real.exp (-(c₂ * Real.sqrt D)) := by gcongr
      _ = _ := by ring
  set x₁ := Em.back (Fin n) (S.Kread ω (id : Fin n → Fin n) A (Em.emb (Fin n) x)) with hx₁
  have htA : tl Em A x ≤ tl Em (pReg p r X) x := tl_mono Em (pReg_sub p hr0 X) x
  have hx₁x : ‖x₁ - x‖ ≤ tl Em A x := by
    have h1 : x₁ - x = -Em.back (Fin n) (Em.emb (Fin n) x - S.KE ω A (Em.emb (Fin n) x)) := by
      rw [hx₁, Kread_id A, map_sub, back_emb]; abel
    rw [h1, norm_neg]; exact back_norm Em _
  set u := 𝒟.ends T (Fin n) x with hu
  have htu : tl Em A u ≤ 2 ^ P.n₀ * (2 * err L * ‖x‖ + tl Em (pReg p r X) x) := by
    have h1 := g5 𝒯 (Fin n) (Finset.univ.image fun i : Fin n => (i, (p.1 i).2)) r X x hfit (by
      have h2 : ((Finset.univ.image fun i : Fin n => (i, (p.1 i).2)).card : ℝ) ≤ P.n₀ := by
        have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n => (i, (p.1 i).2))
        rw [Finset.card_univ, Fintype.card_fin] at h3
        exact_mod_cast h3.trans hn
      exact h2.trans (g6.trans (by linarith [Real.add_one_le_exp (L ^ (1 / 40 : ℝ))]))) hr
    rw [inner_own, inner_own] at h1
    exact (tl_mono Em (pReg_sub p (by linarith) _) u).trans h1
  -- the two steps
  have s1 : ‖S.Kread ω p.fac B' (Em.emb (Fin n) (𝒟.ends T (Fin n) x₁)) - S.Kread ω p.fac B' (Em.emb (Fin n) u)‖ ≤ 2 * tl Em A x := by
    rw [← map_sub, ← map_sub, hu, ← map_sub]
    refine ((S.Kread ω p.fac B').le_of_opNorm_le n3 _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [LinearIsometry.norm_map]
    exact (ends_norm_le 𝒟 _ _).trans hx₁x
  have s2 : ‖S.Kread ω p.fac B' (Em.emb (Fin n) u) - S.Kread ω p.fac A (Em.emb (Fin n) u)‖ ≤ 2 * tl Em A u := by
    rw [← Spc.Kread_restrict hω hAB b3 r3 b1, ← map_sub]
    exact (S.Kread ω p.fac B').le_of_opNorm_le n3 _
  have e : 𝒟.ends T ι (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell u = Em.back ι (Em.emb ι (𝒟.ends T ι (Em.readH p.fac p.cell x)) - S.Kread ω p.fac A (Em.emb (Fin n) u)) := by
    rw [map_sub, back_emb, readH_apply]; rfl
  rw [e]
  refine (back_norm Em _).trans ?_
  have main' : ‖Em.emb ι (𝒟.ends T ι (Em.readH p.fac p.cell x)) - S.Kread ω p.fac B' (Em.emb (Fin n) (𝒟.ends T (Fin n) x₁))‖ ≤ err L * ‖x‖ := main.trans (mul_le_mul_of_nonneg_right hnum (norm_nonneg _))
  have h9 := norm_add₃_le (a := Em.emb ι (𝒟.ends T ι (Em.readH p.fac p.cell x)) - S.Kread ω p.fac B' (Em.emb (Fin n) (𝒟.ends T (Fin n) x₁)))
    (b := S.Kread ω p.fac B' (Em.emb (Fin n) (𝒟.ends T (Fin n) x₁)) - S.Kread ω p.fac B' (Em.emb (Fin n) u)) (c := S.Kread ω p.fac B' (Em.emb (Fin n) u) - S.Kread ω p.fac A (Em.emb (Fin n) u))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h9
  have ht0 := tl_nonneg Em (pReg p r X) x
  have he0 : 0 ≤ err L * ‖x‖ := mul_nonneg (err_pos L).le (norm_nonneg _)
  calc _ ≤ err L * ‖x‖ + 2 * tl Em (pReg p r X) x + 2 * (2 ^ P.n₀ * (2 * err L * ‖x‖ + tl Em (pReg p r X) x)) := h9.trans (add_le_add (add_le_add main' (s1.trans (by linarith))) (s2.trans (by linarith)))
    _ = (1 + 4 * 2 ^ P.n₀) * (err L * ‖x‖) + (2 + 2 * 2 ^ P.n₀) * tl Em (pReg p r X) x := by ring
    _ ≤ (3 + 4 * 2 ^ P.n₀) * (err L * ‖x‖) + (3 + 4 * 2 ^ P.n₀) * tl Em (pReg p r X) x := by gcongr <;> norm_num
    _ = _ := by ring

end read

end IsingCompleteness.StepsComp
