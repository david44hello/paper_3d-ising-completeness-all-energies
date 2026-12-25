-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsParts
public import IsingCompleteness.Calculus.StepsNum

/-!
# The parts of a localized state of low energy

For one name the part of a localized vector of bounded energy is, up to `e^{-L^{1/11}}`, a localized vector of bounded energy, and so is the reading of such a vector. The distances to the complements of the cells decrease by `3 L^{1/4} / 16`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### No factors -/

section empty
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ν : Type} [Fintype ν] [IsEmpty ν]

theorem empty_local (A : Set (ν × Plane)) (x : T.HH ν) : S.KE ω A (Em.emb ν x) = Em.emb ν x := by
  have h : (S.KE ω A).comp (Em.emb ν).toContinuousLinearMap = (Em.emb ν).toContinuousLinearMap := by
    refine HT.ext_clm fun y => ?_
    have h1 : (HT.tp y : T.HH ν) = T.vacN ν := congrArg HT.tp (funext fun i => isEmptyElim i)
    have hb : Ultra.Bdd (E := fun k => S.L2 ν k) fun k => S.oneN ν k := ⟨1, fun k => by
      have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (S.oneN ν k)
      rw [RowsAux.inner_oneN_oneN S k (ι := ν), RCLike.one_re] at h3
      nlinarith [norm_nonneg (S.oneN ν k)]⟩
    change S.KE ω A (Em.emb ν (HT.tp y)) = Em.emb ν (HT.tp y)
    rw [h1, Em.emb_vac]
    unfold ScalingSequence.KE
    rw [Ultra.map_mk _ (opBdd_EB S A) _ hb]
    simp only [EB_one]
  exact congrArg (fun B : T.HH ν →L[ℂ] S.KK ω ν => B x) h

theorem empty_energies {Y : ℝ} (hY : 0 ≤ Y) (x : T.HH ν) : EnergiesIn (T.stepH ν) (Set.Iic Y) x := fun g _ h0 => by
  have h1 : T.stepH ν = 1 := by
    have : (fun _ : ν => T.heat 1) = fun _ => ContinuousLinearMap.id ℂ T.H := funext fun i => isEmptyElim i
    unfold ScalingLimit.stepH
    rw [this, HT.map_id]; rfl
  have h2 : g 1 = 0 := by have := h0 0 hY; simpa using this
  rw [h1, cfc_apply_one, h2, map_zero]; rfl

theorem empty_occ (x : T.HH ν) : T.occ x = x := by
  have h : (T.occ : T.HH ν →L[ℂ] T.HH ν) = ContinuousLinearMap.id ℂ _ := by
    rw [occ_eq, ← HT.map_id]; exact congrArg HT.map (funext fun i => isEmptyElim i)
  rw [h]; rfl

end empty

/-! ### The geometry of the cells -/

section geo
variable {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ}

/-- The points over `X` in the cells of a list, at distance at least `r` from the complement of their cell. -/
def inner (𝒯 : Cutting) {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) (r : ℝ) (X : Set Plane) : Set (ι × Plane) := {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ ∀ y, dist x.2 y ≤ r → y ∈ 𝒯.D c} ∩ {x | x.2 ∈ X}

/-- The same for the cells of a name, each in its own copy. -/
def pReg (p : Names 𝒯 (ι := ι) 𝒩 n) (r : ℝ) (X : Set Plane) : Set (Fin n × Plane) := {x | (∀ y, dist x.2 y ≤ r → y ∈ p.cell x.1) ∧ x.2 ∈ X}

theorem pReg_sub (p : Names 𝒯 (ι := ι) 𝒩 n) {r : ℝ} (hr : 0 ≤ r) (X : Set Plane) : pReg p r X ⊆ ownCells p.cell := fun x hx => hx.1 x.2 (by rw [dist_self]; exact hr)

theorem pReg_nbhd (p : Names 𝒯 (ι := ι) 𝒩 n) {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : Set Plane) : nbhd s (pReg p r (Metric.cthickening t X)) ⊆ pReg p (r - s) (Metric.cthickening (s + t) X) := by
  rintro x ⟨y, hy, hxy⟩
  refine ⟨fun u hu => hy.1 u ?_, Metric.cthickening_cthickening_subset hs ht X (Metric.mem_cthickening_of_dist_le _ y _ _ hy.2 hxy)⟩
  have h1 := dist_triangle y x.2 u
  rw [dist_comm y x.2] at h1
  simp only
  linarith

theorem separated_cells (p : Names 𝒯 (ι := ι) 𝒩 n) {s d : ℝ} (h : 𝒯.Fits s d) : SeparatedBy p.fac d (ownCells p.cell) := by
  intro x hx y hy hne hβ
  exact h.apart (p.1 x.1).2 (p.1 y.1).2 (fun hc => hne (p.2.1 (Prod.ext hβ hc))) x.2 hx y.2 hy

theorem cells_balls (p : Names 𝒯 (ι := ι) 𝒩 n) {s d : ℝ} (h : 𝒯.Fits s d) : ownCells p.cell ⊆ balls p.base fun _ => max s 1 := fun x hx => by
  have h1 : dist x.2 (p.base x.1) ≤ s := h.small (p.1 x.1).2 hx
  exact h1.trans (le_max_left s 1)

theorem covered_cells (p : Names 𝒯 (ι := ι) 𝒩 n) {s d : ℝ} (h : 𝒯.Fits s d) : ∃ P : ℕ, Covered P (ownCells p.cell) ∧ (P : ℝ) ≤ 25 * (1 + max s 1) ^ 2 * n := by
  obtain ⟨P, h1, h2⟩ := covered_balls p.base (max s 1) (le_max_right _ _)
  rw [Fintype.card_fin] at h2
  exact ⟨P, covered_mono (cells_balls p h) h1, h2⟩

theorem covered_lift (p : Names 𝒯 (ι := ι) 𝒩 n) {s d r : ℝ} (hr : 0 ≤ r) (X : Set Plane) (h : 𝒯.Fits s d) : ∃ P : ℕ, Covered P (liftReg p.fac (inner 𝒯 𝒩 r X)) ∧ (P : ℝ) ≤ 25 * (1 + max s 1) ^ 2 * (n * 𝒩.card) := by
  obtain ⟨P, h1, h2⟩ := covered_balls (fun j : Fin n × 𝒩 => 𝒯.z j.2.1.2) (max s 1) (le_max_right _ _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h2
  refine ⟨P, covered_mono ?_ (Clus.Covered.img h1 Prod.fst), by exact_mod_cast h2⟩
  rintro x ⟨⟨c, hc, hx⟩, -⟩
  have h1 : dist x.2 (𝒯.z c) ≤ s := h.small c (hx x.2 (by rw [dist_self]; exact hr))
  exact ⟨(x.1, ⟨(p.fac x.1, c), hc⟩), rfl, show dist x.2 (𝒯.z c) ≤ max s 1 from h1.trans (le_max_left s 1)⟩

/-- Near the cells of a name only the inner points of these cells are near the inner points of the list. -/
theorem near_cells (p : Names 𝒯 (ι := ι) 𝒩 n) {s d r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (htd : t < 2 * d / 3) (X : Set Plane) (h : 𝒯.Fits s d) (x : Fin n × Plane) (hx : x ∈ nbhd (d / 3) (ownCells p.cell))
    (hxQ : x ∉ pReg p (r - t) (Metric.cthickening t X)) (y : Plane) (hy : (x.1, y) ∈ liftReg p.fac (inner 𝒯 𝒩 r X)) : t ≤ dist x.2 y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨c, hc, hyc⟩, hyX⟩ := hy
  obtain ⟨x', hx', hxx'⟩ := hx
  have hcc : c = (p.1 x.1).2 := by
    by_contra hne
    have h1 := h.apart c _ hne y (hyc y (by rw [dist_self]; exact hr)) x' hx'
    have h2 := dist_triangle y x.2 x'
    rw [dist_comm y x.2] at h2
    linarith
  refine hxQ ⟨fun u hu => ?_, Metric.mem_cthickening_of_dist_le _ y _ _ hyX hlt.le⟩
  have h3 : u ∈ 𝒯.D c := hyc u (by
    have h2 := dist_triangle y x.2 u
    rw [dist_comm y x.2] at h2
    simp only
    linarith)
  rw [hcc] at h3; exact h3

theorem bounded_sub {A : Set (Fin n × Plane)} (p : Names 𝒯 (ι := ι) 𝒩 n) {s d : ℝ} (h : 𝒯.Fits s d) (hA : A ⊆ ownCells p.cell) : Bornology.IsBounded (Prod.snd '' A) :=
  (bounded_balls p.base _).subset (Set.image_mono (hA.trans (cells_balls p h)))

end geo

/-! ### One name -/

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- What the rows give for the cells of one name at the scale `L`, with one error `e`. -/
structure NameFacts (e : ℝ) {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 𝒩 n) (d t : ℝ) (F : ℝ → ℝ) : Prop where
  read : ReadFacts S ω p.fac (ownCells p.cell) d e
  read' : ReadFacts S ω p.fac (nbhd (d / 3) (ownCells p.cell)) (d / 3) e
  norm'' : ∀ f, ‖S.Kread ω p.fac (nbhd (d / 3 / 3) (nbhd (d / 3) (ownCells p.cell))) f‖ ≤ 2 * ‖f‖
  energy : ∀ f, ‖funOf F (KH1 S ω ι) (S.Kread ω p.fac (ownCells p.cell) f) - S.Kread ω p.fac (nbhd (d / 3) (ownCells p.cell)) (funOf F (KH1 S ω (Fin n)) (S.KE ω (ownCells p.cell) f))‖ ≤ e * ‖f‖
  cut : ∀ r X, 0 ≤ r → ∀ A ⊆ liftReg p.fac (inner 𝒯 𝒩 r X), ∀ Q ⊆ nbhd (d / 3) (ownCells p.cell), (∀ x ∈ nbhd (d / 3) (ownCells p.cell), x ∉ Q → ∀ y, (x.1, y) ∈ A → t ≤ dist x.2 y) →
    ∀ f, ‖S.KE ω (nbhd (d / 3) (ownCells p.cell)) (S.KE ω A f) - S.KE ω Q (S.KE ω A f)‖ ≤ e * ‖f‖
  loc : ∀ A ⊆ ownCells p.cell, ∀ f, ‖funOf F (KH1 S ω (Fin n)) (S.KE ω A f) - S.KE ω (nbhd t A) (funOf F (KH1 S ω (Fin n)) (S.KE ω A f))‖ ≤ e * ‖f‖
  loc' : ∀ A ⊆ ownCells p.cell, ∀ f, ‖funOf F (KH1 S ω ι) (S.KE ω (Clus.imgReg p.fac A) f) - S.KE ω (nbhd t (Clus.imgReg p.fac A)) (funOf F (KH1 S ω ι) (S.KE ω (Clus.imgReg p.fac A) f))‖ ≤ e * ‖f‖
  occ : ∀ A ⊆ ownCells p.cell, ∀ b : T.HH (Fin n), ‖Em.emb _ (T.occ b) - S.KE ω (nbhd t A) (Em.emb _ (T.occ b))‖ ≤ 2 ^ n * (e * ‖b‖ + ‖Em.emb _ b - S.KE ω A (Em.emb _ b)‖)

/-- The width of one step of localization. -/
noncomputable def stp (L : ℝ) : ℝ := L ^ (1 / 4 : ℝ) / 16

/-- The error of the rows. -/
noncomputable def err (L : ℝ) : ℝ := Real.exp (-L ^ (1 / 11 : ℝ))

/-- **The facts of the rows hold for all names of all cuttings** that fit to the scale, for cutoffs of the energy with Gevrey constants of the order `log L`. -/
theorem name_facts (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε b A₀ : ℝ) (hb : T.m / 4 < b) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (Λ : ℝ) (F : ℝ → ℝ),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → 1 ≤ Λ → Λ ≤ A₀ * Real.log L → F ∈ Gevrey Λ (T.m / 4) b → NameFacts Em (err L) p (L ^ (1 / 3 : ℝ)) (stp L) F := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := K_read (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, hd₂, h₂⟩ := K_read_fun (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₃, d₃, hC₃, hd₃, h₃⟩ := K_cut (T := T) (ω := ω) hIn.lattice hω
  obtain ⟨C₄, c₄, d₄, hC₄, hc₄, h₄⟩ := K_fun_local (T := T) (ω := ω) hIn.lattice hω (T.m / 4) b hm4 hb
  obtain ⟨C₅, d₅, hC₅, hd₅, h₅⟩ := occ_local Em hIn hω
  filter_upwards [ev_scale (max (max d₁ d₂) (max d₃ (max d₄ d₅))), ev_cover N₀ ε, ev_read C₁ (T.m / 18) (by positivity), ev_dist C₁ (T.m / 6) (by positivity), ev_read C₂ c₂ hc₂, ev_gevrey C₂ c₂ A₀ hc₂,
    ev_dist C₃ (T.m / 2) (by positivity), ev_gevrey C₄ c₄ A₀ hc₄, ev_dist C₅ (T.m / 2) (by positivity)] with L g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈
  intro 𝒯 ι _ 𝒩 n p Λ F hfit hcard hn hΛ hΛL hF
  have hL : 1 ≤ L := g₀.1
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set t := L ^ (1 / 4 : ℝ) / 16 with ht
  have ht0 : 0 < t := by positivity
  have hdt : t ≤ d / 3 / 3 := by
    have : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have h0 : 0 < L ^ (1 / 4 : ℝ) := by positivity
    rw [ht]; linarith
  have hdL : d ≤ L := by
    calc d ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
  have hdd := g₀.2
  have b₁ : d₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans hdd)
  have b₂ : d₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hdd)
  have b₃ : d₃ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hdd)
  have b₄ : d₄ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdd))
  have b₅ : d₅ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdd))
  -- the numbers of balls
  obtain ⟨P, hP, hPn⟩ := covered_cells p hfit
  set q := 25 * (1 + max (ε * L) 1) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hE1 : 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
  have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
  have hbase : (N₀ : ℝ) * q * Real.exp (L ^ (1 / 40 : ℝ)) * (4 * L) ^ 4 ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := g₁
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have h4L : 1 ≤ 4 * L := by linarith
  have hceil : ∀ x : ℝ, 0 ≤ x → x ≤ L → (2 * ⌈x / 3⌉₊ + 1 : ℝ) ^ 2 ≤ (4 * L) ^ 2 := fun x hx hxL => by
    have := (Nat.ceil_lt_add_one (show 0 ≤ x / 3 by positivity)).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hPq : (P : ℝ) ≤ N₀ * q := hPn.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnN hq0)
  have hNq : 0 ≤ (N₀ : ℝ) * q := by positivity
  have hP₀ : (P : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P : ℝ) ≤ N₀ * q * 1 * 1 := by simpa using hPq
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  set P₁ : ℕ := P * (2 * ⌈d / 3⌉₊ + 1) ^ 2 with hP₁
  have hP₁' : (P₁ : ℝ) ≤ N₀ * q * (4 * L) ^ 2 := by
    rw [hP₁]; push_cast
    exact mul_le_mul hPq (hceil d (by positivity) hdL) (by positivity) hNq
  have hP₁e : (P₁ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    calc (P₁ : ℝ) ≤ N₀ * q * 1 * (4 * L) ^ 2 := by simpa using hP₁'
      _ ≤ _ := by gcongr <;> norm_num
  set P₂ : ℕ := P₁ * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 with hP₂
  have hP₂e : (P₂ : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ hbase
    rw [hP₂]; push_cast
    calc (P₁ : ℝ) * (2 * ⌈d / 3 / 3⌉₊ + 1) ^ 2 ≤ (N₀ * q * (4 * L) ^ 2) * (4 * L) ^ 2 := mul_le_mul hP₁' (hceil (d / 3) (by positivity) (by linarith)) (by positivity) (by positivity)
      _ = N₀ * q * 1 * (4 * L) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have hc₁ : Covered P₁ (nbhd (d / 3) (ownCells p.cell)) := Clus.Covered.nbhd' hP (Nat.le_ceil _)
  have hc₂' : Covered P₂ (nbhd (d / 3 / 3) (nbhd (d / 3) (ownCells p.cell))) := Clus.Covered.nbhd' hc₁ (Nat.le_ceil _)
  have hs₀ := separated_cells p hfit
  have hs₁ := separated_nbhd hs₀
  have hs₂ := separated_nbhd hs₁
  have conv : ∀ {β : Fin n → ι} {B : Set (Fin n × Plane)} {D e e' : ℝ}, e ≤ e' → ReadFacts S ω β B D e → ReadFacts S ω β B D e' := fun he h =>
    ⟨h.norm, h.sub, fun f g => (h.inner f g).trans (by gcongr), fun t f => (h.heat t f).trans (by gcongr), fun X f => (h.reg X f).trans (by gcongr)⟩
  have r₀ := h₁ _ _ p.fac P d _ (by linarith) hP hs₀ (g₂ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL)
  have r₁ := h₁ _ _ p.fac P₁ (d / 3) _ (by linarith) hc₁ hs₁ (g₂ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith) (by linarith))
  have r₂ := h₁ _ _ p.fac P₂ (d / 3 / 3) _ (by linarith) hc₂' hs₂ (g₂ P₂ (d / 3 / 3) (Nat.cast_nonneg _) hP₂e (by linarith) (by linarith))
  refine ⟨conv (g₃ P d (Nat.cast_nonneg _) hP₀ (by linarith)) r₀, conv (g₃ P₁ (d / 3) (Nat.cast_nonneg _) hP₁e (by linarith)) r₁, r₂.norm, fun f => ?_, fun r X hr A hA Q hQ hfar f => ?_, fun A hA f => ?_, fun A hA f => ?_, fun A hA b => ?_⟩
  · exact (h₂ _ _ p.fac P d Λ F _ (by linarith) hΛ hF hP hs₀ (g₄ P d (Nat.cast_nonneg _) hP₀ (by linarith) hdL) f).trans (mul_le_mul_of_nonneg_right (g₅ P d Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL (by linarith)) (norm_nonneg _))
  · obtain ⟨R, hR, hRn⟩ := covered_lift p hr X hfit
    have hRe : (R : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
      refine le_trans ?_ hbase
      calc (R : ℝ) ≤ q * (N₀ * Real.exp (L ^ (1 / 40 : ℝ))) := hRn.trans (by gcongr)
        _ = N₀ * q * Real.exp (L ^ (1 / 40 : ℝ)) * 1 := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
    exact (h₃ _ R t _ _ Q b₃ (covered_mono hA hR) hQ hfar f).trans (mul_le_mul_of_nonneg_right (g₆ R t (Nat.cast_nonneg _) hRe le_rfl) (norm_nonneg _))
  · exact (h₄ _ P t Λ F A b₄ hΛ hF (covered_mono hA hP) f).trans (mul_le_mul_of_nonneg_right (g₇ P t Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL le_rfl) (norm_nonneg _))
  · exact (h₄ _ P t Λ F _ b₄ hΛ hF (Clus.Covered.img (covered_mono hA hP) p.fac) f).trans (mul_le_mul_of_nonneg_right (g₇ P t Λ (Nat.cast_nonneg _) hP₀ hΛ hΛL le_rfl) (norm_nonneg _))
  · have h6 := h₅ _ P t A b b₅ (covered_mono hA hP)
    rw [Fintype.card_fin] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right (g₈ P t (Nat.cast_nonneg _) hP₀ le_rfl) (norm_nonneg _)) _) (by positivity))

theorem err_pos (L : ℝ) : 0 < err L := Real.exp_pos _

/-- The allowance for the energy in one step. -/
noncomputable def gain (L : ℝ) : ℝ := 1 + 1 / (16 * Real.log L)

theorem funOf_isSelfAdjoint {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (F : ℝ → ℝ) (A : X →L[ℂ] X) : IsSelfAdjoint (funOf F A) := cfc_predicate (ofEnergy F) A

/-- The cutoff for energies up to `Y'`, with the facts of the rows. -/
theorem exists_cut (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ Real.log L ∧ ∀ Y' : ℝ, T.m ≤ Y' → Y' ≤ Y → ∃ (F : ℝ → ℝ) (Λ b : ℝ), F ∈ Gevrey Λ (T.m / 4) b ∧ b = gain L * Y' ∧
    (∀ E, 0 ≤ F E ∧ F E ≤ 1) ∧ (∀ E, T.m / 2 ≤ E → E ≤ Y' → F E = 1) ∧ ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n),
      𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → NameFacts Em (err L) p (L ^ (1 / 3 : ℝ)) (stp L) F := by
  have hm := T.m_pos
  obtain ⟨A₀, hA₀, hcut⟩ := exists_sharp T.m hm
  have h1 := name_facts Em hIn hω N₀ ε (2 * |Y| + T.m) (16 * A₀) (by linarith [abs_nonneg Y])
  filter_upwards [h1, eventually_ge_atTop (Real.exp 1)] with L h2 h3
  have hL1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans h3
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 h3
  refine ⟨hL1, hlog, fun Y' hY1 hY2 => ?_⟩
  set η := 1 / (16 * Real.log L) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨F, hF, hF01, hF1⟩ := hcut Y' η hY1 hη0 hη1
  have hΛ : A₀ / η = 16 * A₀ * Real.log L := by rw [hη]; field_simp
  refine ⟨F, A₀ / η, (1 + η) * Y', hF, rfl, hF01, hF1, fun 𝒯 ι _ 𝒩 n p hfit hcard hn => ?_⟩
  refine h2 𝒯 ι 𝒩 n p (A₀ / η) F hfit hcard hn ?_ hΛ.le ⟨hF.1, hF.2.1.trans (Set.Icc_subset_Icc le_rfl ?_), hF.2.2⟩
  · rw [hΛ]; nlinarith
  · have h4 : Y' ≤ |Y| := hY2.trans (le_abs_self Y)
    nlinarith [abs_nonneg Y]

theorem gain_ge {L : ℝ} (h : 1 ≤ Real.log L) : 1 ≤ gain L := by
  unfold gain; have : 0 < 1 / (16 * Real.log L) := by positivity
  linarith

/-- **A part of a localized vector of bounded energy** is close to a localized vector of bounded energy. -/
theorem part_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (r Y' δ : ℝ) (X : Set Plane) (v : T.HH ι),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → 3 * stp L ≤ r → Y' ≤ Y → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y') v →
      ‖Em.emb ι v - S.KE ω (inner 𝒯 𝒩 r X) (Em.emb ι v)‖ ≤ δ →
        ∃ y : T.HH (Fin n), T.Occupied y ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic (gain L * Y')) y ∧ ‖y‖ ≤ 2 * ‖v‖ ∧ ‖Em.part p.fac p.cell v - y‖ ≤ 2 * δ + 6 * err L * ‖v‖ ∧
          ‖Em.emb _ y - S.KE ω (pReg p (r - 3 * stp L) (Metric.cthickening (3 * stp L) X)) (Em.emb _ y)‖ ≤ 2 ^ N₀ * (4 * err L) * ‖v‖ := by
  have hm := T.m_pos
  filter_upwards [exists_cut Em hIn hω N₀ ε (max Y T.m)] with L ⟨hL1, hlog, hcut⟩
  intro 𝒯 ι _ 𝒩 n p r Y' δ X v hfit hcard hn hr hY hv hE hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  by_cases hv0 : v = 0
  · refine ⟨0, map_zero _, fun g _ _ => map_zero _, by simp, ?_, ?_⟩
    · rw [hv0, map_zero]; simpa using hδ0
    · simp only [map_zero, sub_zero, norm_zero]; positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no factors, so no cells
    have hn0 : IsEmpty (Fin n) := ⟨fun i => isEmptyElim (p.fac i)⟩
    have hY0 : 0 ≤ Y' := by
      by_contra h
      push Not at h
      exact hv0 (eq_zero_of_energies hv hE (by rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]; exact h))
    obtain ⟨F, Λ, b, -, -, -, -, hN⟩ := hcut T.m le_rfl (le_max_right _ _)
    have hr0 := (hN 𝒯 ι 𝒩 n p hfit hcard hn).read
    refine ⟨Em.part p.fac p.cell v, part_occupied Em _ _ _, empty_energies (mul_nonneg (by linarith [gain_ge hlog]) hY0) _, ?_, ?_, ?_⟩
    · rw [part_apply]
      refine (occ_norm_le T _ _).trans ((back_norm Em _).trans ?_)
      rw [← (Em.emb ι).norm_map v]
      exact adjoint_norm_le (by norm_num) hr0.norm _
    · rw [sub_self, norm_zero]; positivity
    · rw [empty_local, sub_self, norm_zero]; positivity
  -- the energies are at least the gap
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hYm : T.m ≤ Y' := by
    by_contra h
    push Not at h
    exact hv0 (eq_zero_of_energies hv hE (by nlinarith))
  obtain ⟨F, Λ, b, hF, hb, hF01, hF1, hN⟩ := hcut Y' hYm (hY.trans (le_max_left _ _))
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hm4 : 0 < T.m / 4 := by positivity
  set t := stp L with ht
  set d := L ^ (1 / 3 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have htd : t < 2 * d / 3 := by
    have h1 : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : t = L ^ (1 / 4 : ℝ) / 16 := rfl
    rw [h2]; linarith
  have hr1 : 0 ≤ r := by linarith
  set B := ownCells p.cell with hB
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  set Q := pReg p (r - t) (Metric.cthickening t X) with hQ
  set Q₁ := pReg p (r - t - t) (Metric.cthickening (t + t) X) with hQ₁
  have hQB : Q ⊆ B := pReg_sub p (by linarith) _
  have hQ₁B : Q₁ ⊆ B := pReg_sub p (by linarith) _
  have hff : funOf F (KH1 S ω ι) (Em.emb ι v) = Em.emb ι v := by rw [← emb_funOf Em hm4 hF, funOf_id hm4 hF hF1 hv hE]
  obtain ⟨g, hg, h1, h2⟩ := part_core (β := p.fac) (B := B) (B' := nbhd (d / 3) B) (B'' := nbhd (d / 3 / 3) (nbhd (d / 3) B)) he.le (funOf_isSelfAdjoint F _) (funOf_isSelfAdjoint F _)
    (funOf_K_norm hIn.lattice hω hF01) N.read'.norm N.norm'' (N.read'.sub B hBB) (R := inner 𝒯 𝒩 r X) (Q := Q) (Q₁ := Q₁) (N.read'.reg _) N.energy
    (N.cut r X hr1 _ subset_rfl Q (hQB.trans hBB) (near_cells p hr1 hs0 htd X hfit)) hQ₁B (fun f => (norm_sub_KE_mono S (pReg_nbhd p hs0 hs0 X) _).trans (N.loc Q hQB f)) hff hδ
  rw [(Em.emb ι).norm_map] at hg h1 h2
  obtain ⟨y, hy, hyE⟩ := exists_low Em hIn hω hm4 hF (bounded_sub p hfit hQB) g
  rw [← hy] at h1 h2
  have hyn : ‖y‖ ≤ 2 * ‖v‖ := by
    rw [← (Em.emb _).norm_map y, hy]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans ((norm_KE_apply_le S _ _).trans hg)
  refine ⟨T.occ y, occupied_occ T _ y, by rw [← hb]; exact occ_energies hyE, (occ_norm_le T _ y).trans hyn, ?_, ?_⟩
  · rw [part_apply, ← map_sub]
    refine (occ_norm_le T _ _).trans ?_
    have h3 : Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v)) - y =
        Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v) - Em.emb _ y) := by rw [map_sub, back_emb]
    rw [h3]; exact (back_norm Em _).trans h1
  · have h3 := N.occ Q₁ hQ₁B y
    have h4 : nbhd t Q₁ ⊆ pReg p (r - 3 * t) (Metric.cthickening (3 * t) X) := by
      have h5 := pReg_nbhd p (r := r - t - t) hs0 (add_nonneg hs0 hs0) X
      rwa [show r - t - t - t = r - 3 * t by ring, show t + (t + t) = 3 * t by ring] at h5
    refine (norm_sub_KE_mono S h4 _).trans (h3.trans ?_)
    have h5 : (2 : ℝ) ^ n ≤ 2 ^ N₀ := pow_le_pow_right₀ (by norm_num) hn
    calc (2 : ℝ) ^ n * (err L * ‖y‖ + ‖Em.emb _ y - S.KE ω Q₁ (Em.emb _ y)‖) ≤ 2 ^ N₀ * (err L * (2 * ‖v‖) + 2 * err L * ‖v‖) := by gcongr
      _ = _ := by ring

/-- **A reading of a localized vector of bounded energy** is close to a localized vector of bounded energy. -/
theorem read_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (r Y' δ : ℝ) (X : Set Plane) (x : T.HH (Fin n)),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → stp L ≤ r → Y' ≤ Y → Function.Surjective p.fac → T.Occupied x → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y') x →
      ‖Em.emb _ x - S.KE ω (pReg p r X) (Em.emb _ x)‖ ≤ δ →
        ∃ y : T.HH ι, EnergiesIn (T.stepH ι) (Set.Iic (gain L * Y')) y ∧ ‖y‖ ≤ 2 * ‖x‖ ∧ ‖Em.readH p.fac p.cell x - y‖ ≤ 8 * δ + 2 * err L * ‖x‖ ∧
          ‖Em.emb ι y - S.KE ω (inner 𝒯 𝒩 (r - stp L) (Metric.cthickening (stp L) X)) (Em.emb ι y)‖ ≤ 2 * err L * ‖x‖ := by
  have hm := T.m_pos
  filter_upwards [exists_cut Em hIn hω N₀ ε (max Y T.m)] with L ⟨hL1, hlog, hcut⟩
  intro 𝒯 ι _ 𝒩 n p r Y' δ X x hfit hcard hn hr hY hsurj hx hE hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  by_cases hx0 : x = 0
  · refine ⟨0, fun g _ _ => map_zero _, by simp, ?_, ?_⟩
    · rw [hx0, map_zero]; simpa using hδ0
    · simp only [map_zero, sub_zero, norm_zero]; positivity
  rcases isEmpty_or_nonempty (Fin n) with hn0 | hn0
  · have hι : IsEmpty ι := ⟨fun j => isEmptyElim (hsurj j).choose⟩
    have hY0 : 0 ≤ Y' := by
      by_contra h
      push Not at h
      exact hx0 (eq_zero_of_energies hx hE (by rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]; exact h))
    obtain ⟨F, Λ, b, -, -, -, -, hN⟩ := hcut T.m le_rfl (le_max_right _ _)
    have hr0 := (hN 𝒯 ι 𝒩 n p hfit hcard hn).read
    refine ⟨Em.readH p.fac p.cell x, empty_energies (mul_nonneg (by linarith [gain_ge hlog]) hY0) _, ?_, ?_, ?_⟩
    · rw [readH_apply]
      refine (back_norm Em _).trans ?_
      rw [← (Em.emb _).norm_map x]
      exact hr0.norm _
    · rw [sub_self, norm_zero]; positivity
    · rw [empty_local, sub_self, norm_zero]; positivity
  have hcard1 : (1 : ℝ) ≤ Fintype.card (Fin n) := by exact_mod_cast Fintype.card_pos (α := Fin n)
  have hYm : T.m ≤ Y' := by
    by_contra h
    push Not at h
    exact hx0 (eq_zero_of_energies hx hE (by nlinarith))
  obtain ⟨F, Λ, b, hF, hb, hF01, hF1, hN⟩ := hcut Y' hYm (hY.trans (le_max_left _ _))
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hm4 : 0 < T.m / 4 := by positivity
  set t := stp L with ht
  set d := L ^ (1 / 3 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have hr1 : 0 ≤ r := by linarith
  set B := ownCells p.cell with hB
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  set A := pReg p r X with hA
  have hAB : A ⊆ B := pReg_sub p hr1 _
  set Z := Clus.imgReg p.fac A with hZ
  have hAZ : A ⊆ liftReg p.fac Z := fun x hx => ⟨x.1, rfl, hx⟩
  have hff : funOf F (KH1 S ω (Fin n)) (Em.emb _ x) = Em.emb _ x := by rw [← emb_funOf Em hm4 hF, funOf_id hm4 hF hF1 hx hE]
  have h1 := read_core (β := p.fac) (B := B) (B' := nbhd (d / 3) B) (e := err L) (funOf_K_norm hIn.lattice hω hF01) (funOf_K_norm hIn.lattice hω hF01) N.read'.norm
    (fun B₁ hB₁ f => by
      have h2 := N.read'.sub B₁ (hB₁.trans hBB) f
      exact h2) hAB hAZ (N.read.reg Z) N.energy hff hδ
  rw [(Em.emb _).norm_map] at h1
  have hbd : Bornology.IsBounded (Prod.snd '' Z) := by
    refine (bounded_sub p hfit hAB).subset ?_
    rintro _ ⟨z, ⟨i, -, hi⟩, rfl⟩
    exact ⟨(i, z.2), hi, rfl⟩
  set a := S.Kread ω p.fac B (Em.emb _ x) with ha
  have han : ‖a‖ ≤ 2 * ‖x‖ := by rw [← (Em.emb _).norm_map x]; exact N.read.norm _
  obtain ⟨y, hy, hyE⟩ := exists_low Em hIn hω hm4 hF hbd a
  rw [← hy] at h1
  refine ⟨y, by rw [← hb]; exact hyE, ?_, ?_, ?_⟩
  · rw [← (Em.emb ι).norm_map y, hy]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans ((norm_KE_apply_le S _ _).trans han)
  · have h3 : Em.readH p.fac p.cell x - y = Em.back ι (a - Em.emb ι y) := by rw [map_sub, back_emb, readH_apply]
    rw [h3]; exact (back_norm Em _).trans h1
  · have h3 := N.loc' A hAB a
    rw [← hy] at h3
    have h4 : nbhd t Z ⊆ inner 𝒯 𝒩 (r - t) (Metric.cthickening t X) := by
      rintro z ⟨u, ⟨i, hi, hu⟩, hzu⟩
      refine ⟨⟨(p.1 i).2, ?_, fun w hw => hu.1 w ?_⟩, Metric.mem_cthickening_of_dist_le _ u _ _ hu.2 hzu⟩
      · have h5 : (z.1, (p.1 i).2) = p.1 i := Prod.ext hi.symm rfl
        rw [h5]; exact p.2.2 i
      · have h5 := dist_triangle u z.2 w
        rw [dist_comm u z.2] at h5
        simp only
        linarith
    refine (norm_sub_KE_mono S h4 _).trans (h3.trans ?_)
    calc err L * ‖a‖ ≤ err L * (2 * ‖x‖) := mul_le_mul_of_nonneg_left han he.le
      _ = _ := by ring

end one

end Steps
end IsingCompleteness
