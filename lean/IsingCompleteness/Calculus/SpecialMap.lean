-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialRelabel

/-!
# The product map of a symbol that renames the factors

First for one part, then for one cutting.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### The regions of the parts -/

lemma covered_mono {ι : Type} {p : ℕ} {A B : Set (ι × Plane)} (h : Covered p B) (hA : A ⊆ B) : Covered p A := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, fun x hx => hz x (hA hx)⟩

/-- The cells of a name are covered by few balls. -/
lemma covered_cells {𝒯 : Cutting} {r d : ℝ} (hF : 𝒯.Fits r d) (hr : 1 ≤ r) {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n n₀ : ℕ} (hn : n ≤ n₀) (q : Names 𝒯 (ι := ι) 𝒩 n) :
    ∃ p : ℕ, Covered p (ownCells q.cell) ∧ (p : ℝ) ≤ 25 * (1 + r) ^ 2 * n₀ := by
  obtain ⟨p, h1, h2⟩ := LimB.covered_balls (ι := Fin n) q.base r hr
  refine ⟨p, covered_mono h1 fun x hx => hF.small _ hx, h2.trans ?_⟩
  rw [Fintype.card_fin]
  have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
  gcongr

variable {𝒯 : Cutting} {r d D s : ℝ} {ι κ : Type} {B : Set (ι × Plane)} {𝒩 : Finset (ι × 𝒯.Z)} {β : ι → κ} {n : ℕ}

/-- Different clusters in one factor lie in different cells. -/
lemma sep_fac (hF : 𝒯.Fits r D) (q : Names 𝒯 (ι := ι) 𝒩 n) : SeparatedBy q.fac D (ownCells q.cell) := by
  intro x hx y hy hne hf
  refine hF.apart (q.1 x.1).2 (q.1 y.1).2 (fun hc => hne (q.2.1 (Prod.ext hf hc))) _ hx _ hy

/-- Clusters in different factors that `β` puts into one factor are far from each other. -/
lemma sep_far (hF : 𝒯.Fits r d) (h𝒩 : NearB 𝒯 r B 𝒩) (hB : SeparatedBy β s B) (hs : D + 6 * r ≤ s) (q : Names 𝒯 (ι := ι) 𝒩 n) {i j : Fin n} {x y : Plane} (hx : x ∈ q.cell i) (hy : y ∈ q.cell j)
    (hne : q.fac i ≠ q.fac j) (hf : β (q.fac i) = β (q.fac j)) : D ≤ dist x y := by
  obtain ⟨a, ha, hxa⟩ := nearB_cell hF h𝒩 (q.2.2 i) hx
  obtain ⟨b, hb, hyb⟩ := nearB_cell hF h𝒩 (q.2.2 j) hy
  have h1 := hB _ ha _ hb hne hf
  simp only at h1
  have h2 : dist a b ≤ dist a x + dist x y + dist y b := dist_triangle4 _ _ _ _
  rw [dist_comm a x] at h2
  linarith

lemma sep_comp (hF : 𝒯.Fits r D) (h𝒩 : NearB 𝒯 r B 𝒩) (hB : SeparatedBy β s B) (hs : D + 6 * r ≤ s) (q : Names 𝒯 (ι := ι) 𝒩 n) : SeparatedBy (β ∘ q.fac) D (ownCells q.cell) := by
  intro x hx y hy hne hf
  by_cases h : q.fac x.1 = q.fac y.1
  · exact sep_fac hF q x hx y hy hne h
  · exact sep_far hF h𝒩 hB hs q hx hy h hf

lemma sep_img (hF : 𝒯.Fits r d) (h𝒩 : NearB 𝒯 r B 𝒩) (hB : SeparatedBy β s B) (hs : D + 6 * r ≤ s) (q : Names 𝒯 (ι := ι) 𝒩 n) : SeparatedBy β D (Clus.imgReg q.fac (ownCells q.cell)) := by
  rintro ⟨a, x⟩ ⟨i, hi, hx⟩ ⟨b, y⟩ ⟨j, hj, hy⟩ hne hf
  have hi : q.fac i = a := hi
  have hj : q.fac j = b := hj
  subst hi hj
  exact sep_far hF h𝒩 hB hs q hx hy hne hf

lemma img_nbhd (hF : 𝒯.Fits r d) (h𝒩 : NearB 𝒯 r B 𝒩) {r' : ℝ} (hr : D / 3 + 3 * r ≤ r') (q : Names 𝒯 (ι := ι) 𝒩 n) : nbhd (D / 3) (Clus.imgReg q.fac (ownCells q.cell)) ⊆ nbhd r' B := by
  rintro ⟨a, x⟩ ⟨y, ⟨i, hi, hy⟩, hxy⟩
  have hi : q.fac i = a := hi
  subst hi
  obtain ⟨b, hb, hyb⟩ := nearB_cell hF h𝒩 (q.2.2 i) hy
  have hxy : dist x y ≤ D / 3 := hxy
  exact ⟨b, hb, (dist_triangle x y b).trans (by linarith)⟩

lemma sep_nbhd (hB : SeparatedBy β s B) {r' : ℝ} (hs : D + 2 * r' ≤ s) : SeparatedBy β D (nbhd r' B) := by
  rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hne hf
  have h1 := hB _ ha _ hb hne hf
  simp only at h1
  have h2 : dist a b ≤ dist a x.2 + dist x.2 y.2 + dist y.2 b := dist_triangle4 _ _ _ _
  rw [dist_comm a x.2] at h2
  linarith

/-- The neighborhood of a cell is covered by not too many balls. -/
lemma covered_region {ι : Type} [Fintype ι] {n₀ : ℕ} (hι : Fintype.card ι ≤ n₀) {B : Set (ι × Plane)} {L r' : ℝ} (hL : 1 ≤ L) (hr' : 0 ≤ r') (hB : ∃ z : ι → Plane, B ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) :
    ∃ p : ℕ, Covered p (nbhd (r' * L) B) ∧ (p : ℝ) ≤ 25 * (2 + r') ^ 2 * n₀ * (L ^ (2 : ℝ) * Real.exp (4 * L ^ (1 / 100 : ℝ))) := by
  obtain ⟨z, hz⟩ := hB
  set e := Real.exp (2 * L ^ (1 / 100 : ℝ)) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  obtain ⟨p, h1, h2⟩ := LimB.covered_balls (ι := ι) z (e + r' * L) (by nlinarith)
  refine ⟨p, covered_mono h1 ?_, h2.trans ?_⟩
  · rintro x ⟨y, hy, hxy⟩
    have h3 : dist y (z x.1) ≤ e := hz hy
    exact (dist_triangle x.2 y (z x.1)).trans (by linarith)
  · have h4 : (Fintype.card ι : ℝ) ≤ n₀ := by exact_mod_cast hι
    have h5 : 1 + (e + r' * L) ≤ (2 + r') * (L * e) := by
      have a1 : 1 ≤ L * e := one_le_mul_of_one_le_of_one_le hL he1
      have a2 : e ≤ L * e := le_mul_of_one_le_left (by positivity) hL
      have a3 : r' * L ≤ r' * (L * e) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) he1) hr'
      linarith
    have h6 : Real.exp (4 * L ^ (1 / 100 : ℝ)) = e ^ 2 := by rw [he, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h6, Real.rpow_two]
    calc 25 * (1 + (e + r' * L)) ^ 2 * (Fintype.card ι : ℝ) ≤ 25 * ((2 + r') * (L * e)) ^ 2 * n₀ := by gcongr
      _ = _ := by ring

/-! ### One part -/

lemma part_norm_le {ν ι : Type} [Fintype ν] [Fintype ι] {o : ν → ι} {D : ν → Set Plane} (h : ‖S.Kread ω o (ownCells D)‖ ≤ 2) (u : T.HH ι) : ‖Em.part o D u‖ ≤ 2 * ‖u‖ := by
  have h1 : ‖Em.readH o D‖ ≤ 1 * (2 * 1) := norm_comp_le' (norm_backL_le Em ι) (norm_comp_le' h (norm_emb_le Em ν))
  rw [one_mul, mul_one] at h1
  refine (norm_occ_le _).trans ?_
  refine (ContinuousLinearMap.adjoint (Em.readH o D)).le_of_opNorm_le ?_ u
  rw [LinearIsometryEquiv.norm_map]; exact h1

/-- The conditions on a large scale for the regions of the parts. -/
lemma part_scale (𝒟 : OpData P) {C c d₀ : ℝ} (hc : 0 < c) : ∃ L₀ : ℝ, ∀ L ≥ L₀, 1 ≤ L ∧ 1 ≤ 𝒟.ε₁ * L ∧ d₀ ≤ L ^ (1 / 3 : ℝ) ∧
    L ^ (1 / 3 : ℝ) + 6 * (𝒟.ε₁ * L) ≤ (P.ε₂ + 3 * 𝒟.reach) * L ∧ L ^ (1 / 3 : ℝ) + 2 * (𝒟.reach * L) ≤ (P.ε₂ + 3 * 𝒟.reach) * L ∧ L ^ (1 / 3 : ℝ) / 3 + 3 * (𝒟.ε₁ * L) ≤ 𝒟.reach * L ∧
    C * (25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀ * L ^ (2 : ℝ)) * Real.exp (-(c * L ^ (1 / 3 : ℝ))) ≤ 1 / 2 ∧
    C * (25 * (2 + 𝒟.reach) ^ 2 * P.n₀ * (L ^ (2 : ℝ) * Real.exp (4 * L ^ (1 / 100 : ℝ)))) * Real.exp (-(c * L ^ (1 / 3 : ℝ))) ≤ 1 / 2 := by
  have hε := 𝒟.ε₁_pos
  have hP2 : 0 < P.ε₂ := by linarith [P.ε₀_pos, P.ε₀_small]
  have h10 : 10 * 𝒟.ε₁ ≤ 𝒟.reach := by
    have : 0 ≤ 𝒟.κ * (1 + 1 / P.m) := by have := 𝒟.κ_pos; have := P.m_pos; positivity
    unfold OpData.reach; linarith
  have e1 : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ L : ℝ in atTop, L ^ (1 / 3 : ℝ) ≤ ε * L := fun {ε} hε => by
    filter_upwards [rpow_small 1 hε (by norm_num : (1 / 3 : ℝ) < 1)] with L h
    rwa [one_mul, Real.rpow_one] at h
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_mul_atTop hε).eventually_ge_atTop 1, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop d₀, e1 hP2, e1 hε,
    asyC 0 0 2 0 (C * (25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀)) hc (by norm_num : (1 / 40 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 2),
    asyC 0 4 2 0 (C * (25 * (2 + 𝒟.reach) ^ 2 * P.n₀)) hc (by norm_num : (1 / 40 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 2)] with L a1 a2 a3 a4 a5 a6 a7
  have hrL : 10 * (𝒟.ε₁ * L) ≤ 𝒟.reach * L := by have := mul_le_mul_of_nonneg_right h10 (by linarith : 0 ≤ L); linarith
  have hrs : (P.ε₂ + 3 * 𝒟.reach) * L = P.ε₂ * L + 3 * (𝒟.reach * L) := by ring
  have a2' : 1 ≤ 𝒟.ε₁ * L := a2
  rw [neg_zero, Real.rpow_zero, mul_one, zero_mul, zero_mul, add_zero, Real.exp_zero, mul_one] at a6
  rw [neg_zero, Real.rpow_zero, mul_one, zero_mul, zero_add] at a7
  refine ⟨a1, a2, a3, by rw [hrs]; linarith, by rw [hrs]; linarith, by linarith, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) a6; ring
  · refine le_trans (le_of_eq ?_) a7; ring

/-- **One part**, read in the new factors and in the old factors. -/
theorem part_read (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (𝒟 : OpData P) : ∃ Q c L₀ : ℝ, 0 ≤ Q ∧ 0 < c ∧ ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (B : Set (ι × Plane)) (𝒩 : Finset (ι × 𝒯.Z)),
    𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∃ z : ι → Plane, B ⊆ {x | dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))}) → Fintype.card ι ≤ P.n₀ → Function.Surjective β → SeparatedBy β ((P.ε₂ + 3 * 𝒟.reach) * L) B → NearB 𝒯 (𝒟.ε₁ * L) B 𝒩 →
      ∀ n ≤ P.n₀, ∀ q : Names 𝒯 (ι := ι) 𝒩 n, Function.Surjective q.fac → ∀ u : T.HH ι,
        ‖Em.emb κ (𝒟.ends T κ (Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u))) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (𝒟.ends T ι (Em.readH q.fac q.cell (cutPart Em 𝒟 L q u))))‖ ≤
          Q * (L ^ (2 + 5 * P.n₀ * P.δ) * Real.exp (-(c * L ^ (1 / 6 : ℝ)))) * ‖u‖ := by
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, h₁⟩ := ends_read Em hIn hω 𝒟
  obtain ⟨C₂, c₂, d₂, hC₂, hc₂, hd₂, h₂⟩ := K_prod (ω := ω) hIn.lattice hω
  obtain ⟨Kc, hKc0, hKc⟩ := cutB_bounds 𝒟 P.n₀
  obtain ⟨C₃, h₃⟩ := blk_apply (T := T) (P := P) Kc P.n₀
  have hreach := reach_pos 𝒟
  have hε := 𝒟.ε₁_pos
  have hC0 : 0 < max C₁ C₂ := lt_max_of_lt_left hC₁
  have hc0 : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨L₀, h5⟩ := part_scale 𝒟 (C := max C₁ C₂) (d₀ := max d₁ d₂) hc0
  refine ⟨C₁ * (25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀) * (P.n₀ + P.n₀ + 1) * (|C₃| * 2), c₁, L₀, by positivity, hc₁, fun L hL 𝒯 ι κ _ _ β B 𝒩 hF hB hι hβ hsep h𝒩 n hn q hsur u => ?_⟩
  obtain ⟨hL0, b1, b2, hsD, hsR, hsI, b5, b6⟩ := h5 L hL
  have hL00 : 0 < L := by linarith
  have hκ : Fintype.card κ ≤ P.n₀ := (Fintype.card_le_of_surjective β hβ).trans hι
  have hsq : Real.sqrt (L ^ (1 / 3 : ℝ)) = L ^ (1 / 6 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL00.le]; norm_num
  have wk : ∀ {ι κ : Type} {β : ι → κ} {p : ℕ} {A : Set (ι × Plane)} {C' c' : ℝ}, C' ≤ max C₁ C₂ → min c₁ c₂ ≤ c' → GoodReg (max C₁ C₂) (min c₁ c₂) β p (L ^ (1 / 3 : ℝ)) A → GoodReg C' c' β p (L ^ (1 / 3 : ℝ)) A :=
    fun h1 h2 h => ⟨h.cov, h.sep, le_trans (by gcongr) h.small⟩
  obtain ⟨p', hp1, hp2⟩ := covered_region hι hL0 hreach.le hB
  have g4 : GoodReg (max C₁ C₂) (min c₁ c₂) β p' (L ^ (1 / 3 : ℝ)) (nbhd (𝒟.reach * L) B) := ⟨hp1, sep_nbhd hsep hsR, le_trans (by gcongr) b6⟩
  obtain ⟨p, hp, hpn⟩ := covered_cells hF b1 hn q
  have hpn' : (p : ℝ) ≤ 25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀ * L ^ (2 : ℝ) := by
    refine hpn.trans ?_
    rw [Real.rpow_two]
    have : 1 + 𝒟.ε₁ * L ≤ (1 + 𝒟.ε₁) * L := by linarith
    calc 25 * (1 + 𝒟.ε₁ * L) ^ 2 * (P.n₀ : ℝ) ≤ 25 * ((1 + 𝒟.ε₁) * L) ^ 2 * P.n₀ := by gcongr
      _ = _ := by ring
  have hsm : max C₁ C₂ * p * Real.exp (-(min c₁ c₂ * L ^ (1 / 3 : ℝ))) ≤ 1 / 2 := le_trans (by gcongr) b5
  have g1 : GoodReg (max C₁ C₂) (min c₁ c₂) q.fac p (L ^ (1 / 3 : ℝ)) (ownCells q.cell) := ⟨hp, sep_fac hF q, hsm⟩
  have g2 : GoodReg (max C₁ C₂) (min c₁ c₂) (β ∘ q.fac) p (L ^ (1 / 3 : ℝ)) (ownCells q.cell) := ⟨hp, sep_comp hF h𝒩 hsep hsD q, hsm⟩
  have g3 : GoodReg (max C₁ C₂) (min c₁ c₂) β p (L ^ (1 / 3 : ℝ)) (Clus.imgReg q.fac (ownCells q.cell)) := ⟨Clus.Covered.img hp _, sep_img hF h𝒩 hsep hsD q, hsm⟩
  have hocc : T.Occupied (cutPart Em 𝒟 L q u) := quant_occ _ _ _ (occupied_occ _)
  have hu0 := norm_nonneg u
  have hp0 : 0 ≤ L ^ (5 * P.n₀ * P.δ) := Real.rpow_nonneg hL00.le _
  have hxn : ‖cutPart Em 𝒟 L q u‖ ≤ |C₃| * L ^ (5 * P.n₀ * P.δ) * (2 * ‖u‖) := by
    have a1 := quant_norm_le (T := T) h₃ hL0 hn (cutB_isBlk 𝒟 hKc0 hKc hL0 hn q.base) (Em.part q.fac q.cell u)
    have a2 := part_norm_le Em ((h₂ _ _ q.fac p (L ^ (1 / 3 : ℝ)) _ ((le_max_right _ _).trans b2) (wk (le_max_right _ _) (min_le_right _ _) g1)).2.2.2.1) u
    rw [mul_one] at a1
    refine a1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hp0) a2 (norm_nonneg _) (by positivity))
  have main := h₁ (Fin n) ι κ q.fac β p p' (L ^ (1 / 3 : ℝ)) (ownCells q.cell) (nbhd (𝒟.reach * L) B) (cutPart Em 𝒟 L q u) ((le_max_left _ _).trans b2) hsur hβ (wk (le_max_left _ _) (min_le_left _ _) g1)
    (wk (le_max_left _ _) (min_le_left _ _) g2) (wk (le_max_left _ _) (min_le_left _ _) g3) (wk (le_max_left _ _) (min_le_left _ _) g4) (img_nbhd hF h𝒩 hsI q) hocc
  refine main.trans ?_
  rw [hsq]
  have c1 : (Fintype.card ι : ℝ) ≤ P.n₀ := by exact_mod_cast hι
  have c2 : (Fintype.card κ : ℝ) ≤ P.n₀ := by exact_mod_cast hκ
  have hE0 := Real.exp_pos (-(c₁ * L ^ (1 / 6 : ℝ)))
  have f1 : C₁ * p * (Fintype.card ι + Fintype.card κ + 1) ≤ C₁ * (25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀ * L ^ (2 : ℝ)) * (P.n₀ + P.n₀ + 1) := by gcongr
  calc C₁ * p * (Fintype.card ι + Fintype.card κ + 1) * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) * ‖cutPart Em 𝒟 L q u‖ ≤
        C₁ * (25 * (1 + 𝒟.ε₁) ^ 2 * P.n₀ * L ^ (2 : ℝ)) * (P.n₀ + P.n₀ + 1) * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) * (|C₃| * L ^ (5 * P.n₀ * P.δ) * (2 * ‖u‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right f1 hE0.le) hxn (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_add hL00]; ring

/-! ### The sum over the parts -/

open Classical in
/-- The difference of the two operators is the sum of the differences of the parts. -/
lemma sum_read (𝒟 : OpData P) {ι κ : Type} [Fintype ι] [Fintype κ] (L : ℝ) {𝒩 : Finset (ι × 𝒯.Z)} (β : ι → κ) (B' : Set (ι × Plane)) (u : T.HH ι) {Q R : ℝ} (hQ : 0 ≤ Q)
    (hR : ∀ n ≤ P.n₀, (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ R)
    (h : ∀ n ≤ P.n₀, ∀ q : Names 𝒯 (ι := ι) 𝒩 n, Function.Surjective q.fac →
      ‖Em.emb κ (𝒟.ends T κ (Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u))) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι (Em.readH q.fac q.cell (cutPart Em 𝒟 L q u))))‖ ≤ Q) :
    ‖Em.emb κ (𝒟.ends T κ (∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n, if Function.Surjective q.fac then Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u) else 0)) -
        S.Kread ω β B' (Em.emb ι (𝒟.ends T ι (∑ n : Fin (P.n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n, if Function.Surjective q.fac then Em.readH q.fac q.cell (cutPart Em 𝒟 L q u) else 0)))‖ ≤
      (P.n₀ + 1) * (R * Q) := by
  let Φ₁ : T.HH κ →L[ℂ] S.KK ω κ := (Em.emb κ).toContinuousLinearMap.comp (𝒟.ends T κ)
  let Φ₂ : T.HH ι →L[ℂ] S.KK ω κ := (S.Kread ω β B').comp ((Em.emb ι).toContinuousLinearMap.comp (𝒟.ends T ι))
  change ‖Φ₁ _ - Φ₂ _‖ ≤ _
  simp only [map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  have key : ∀ n : Fin (P.n₀ + 1), ‖(((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n, Φ₁ (if Function.Surjective q.fac then Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u) else 0) -
      (((n : ℕ).factorial : ℂ)⁻¹) • ∑ q : Names 𝒯 (ι := ι) 𝒩 n, Φ₂ (if Function.Surjective q.fac then Em.readH q.fac q.cell (cutPart Em 𝒟 L q u) else 0)‖ ≤ R * Q := by
    intro n
    have hn : (n : ℕ) ≤ P.n₀ := Nat.lt_succ_iff.1 n.2
    have f1 : ‖(((n : ℕ).factorial : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) f1).trans ?_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ Q fun q _ => ?_).trans ?_)
    · split_ifs with hs
      · exact h n hn q hs
      · rw [map_zero, map_zero, sub_zero, norm_zero]; exact hQ
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (hR n hn) hQ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => key n).trans_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; push_cast; rfl

/-- The same for the operators themselves. `Ψ` renames the factors by `β` near the cells, and `Φ` is the identity there. -/
lemma entry_read (𝒟 : OpData P) {ι κ : Type} [Fintype ι] [Fintype κ] (L : ℝ) {𝒩 : Finset (ι × 𝒯.Z)} {𝒩' : Finset (κ × 𝒯.Z)} (β : ι → κ) (B' : Set (ι × Plane)) (u : T.HH ι) {Q R : ℝ} (hQ : 0 ≤ Q)
    {Ψ : ∀ n : ℕ, (Fin n → ι) → (Fin n → κ) → (Fin n → Pt) → ℂ} {Φ : ∀ n : ℕ, (Fin n → ι) → (Fin n → ι) → (Fin n → Pt) → ℂ}
    (h1 : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ) l, (∀ i, (o i, c i) ∈ 𝒩) → (t = β ∘ o ∧ Function.Surjective o → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ n o t) l = cutB 𝒟 n l) ∧
      (¬(t = β ∘ o ∧ Function.Surjective o) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ n o t) l = 0))
    (h2 : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → κ) l, (∀ i, (o i, c i) ∈ 𝒩) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ n o t) l ≠ 0 → ∀ i, (t i, c i) ∈ 𝒩')
    (h1' : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → ι) l, (∀ i, (o i, c i) ∈ 𝒩) → (t = o ∧ Function.Surjective o → 𝒟.blk L (fun i => 𝒯.z (c i)) (Φ n o t) l = cutB 𝒟 n l) ∧
      (¬(t = o ∧ Function.Surjective o) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Φ n o t) l = 0))
    (h2' : ∀ n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (t : Fin n → ι) l, (∀ i, (o i, c i) ∈ 𝒩) → 𝒟.blk L (fun i => 𝒯.z (c i)) (Φ n o t) l ≠ 0 → ∀ i, (t i, c i) ∈ 𝒩)
    (hR : ∀ n ≤ P.n₀, (Fintype.card (Names 𝒯 (ι := ι) 𝒩 n) : ℝ) ≤ R)
    (h : ∀ n ≤ P.n₀, ∀ q : Names 𝒯 (ι := ι) 𝒩 n, Function.Surjective q.fac →
      ‖Em.emb κ (𝒟.ends T κ (Em.readH (β ∘ q.fac) q.cell (cutPart Em 𝒟 L q u))) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι (Em.readH q.fac q.cell (cutPart Em 𝒟 L q u))))‖ ≤ Q) :
    ‖Em.emb κ (𝒟.ends T κ (entry Em 𝒟 𝒯 L 𝒩 𝒩' Ψ u)) - S.Kread ω β B' (Em.emb ι (𝒟.ends T ι (entry Em 𝒟 𝒯 L 𝒩 𝒩 Φ u)))‖ ≤ (P.n₀ + 1) * (R * Q) := by
  classical
  rw [entry_relabel Em 𝒟 L β (fun n o c t l hoc => by
      by_cases h : t = β ∘ o ∧ Function.Surjective o
      · rw [if_pos h]; exact (h1 n o c t l hoc).1 h
      · rw [if_neg h]; exact (h1 n o c t l hoc).2 h) h2 u,
    entry_relabel Em 𝒟 L (id : ι → ι) (fun n o c t l hoc => by
      by_cases h : t = id ∘ o ∧ Function.Surjective o
      · rw [if_pos h]; exact (h1' n o c t l hoc).1 h
      · rw [if_neg h]; exact (h1' n o c t l hoc).2 h) h2' u]
  exact sum_read Em 𝒟 L β B' u hQ hR h

/-! ### One cutting -/

lemma oneSym_pos {I : Idx} {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : o = t ∧ Function.Surjective o) (l : Fin n → Pt) : oneSym I w w n o t l = 1 := by
  classical
  unfold oneSym; rw [diag_self]; exact if_pos h

lemma oneSym_neg {I : Idx} {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : ¬ (o = t ∧ Function.Surjective o)) (l : Fin n → Pt) : oneSym I w w n o t l = 0 := by
  classical
  unfold oneSym; rw [diag_self]; exact if_neg h

/-- **A symbol that renames the factors, for one cutting**: the operator is the product map after the operator of the symbol one, on all vectors. -/
theorem opCut_read (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) (K : ℕ → ℝ) (N : ℕ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (β : ι → κ) (B : Set (ι × Plane)) (𝒩 : Lists 𝒯 (Idx.single ι)) (𝒩' : Lists 𝒯 (Idx.single κ)) (Ψ : Sym (Idx.single ι) (Idx.single κ)) (A : ℝ), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsSym P K L A Ψ → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ →
      IsCell (I := Idx.single ι) L (fun _ => B) → Fintype.card ι ≤ P.n₀ → Function.Surjective β → SeparatedBy β ((P.ε₂ + 3 * 𝒟.reach) * L) B → NearB (ι := ι) 𝒯 (𝒟.ε₁ * L) B (𝒩 ()) →
        (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → t = β ∘ o ∧ Function.Surjective o → Ψ () () n o t l = 1) →
        (∀ n (o : Fin n → ι) (t : Fin n → κ) l, Room P.m P.Y (1 / 6) l → InReg (nbhd (𝒟.reach * L) B) o l → ¬(t = β ∘ o ∧ Function.Surjective o) → Ψ () () n o t l = 0) →
          ∀ g : T.Fam (Idx.single ι), ‖Em.emb κ (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ g ()) - S.Kread ω β (nbhd (𝒟.reach * L) B) (Em.emb ι (opCut Em 𝒟 𝒯 L 𝒩 𝒩 (oneSym (Idx.single ι)) g ()))‖ ≤ L ^ (-(N : ℝ)) * ‖g‖ := by
  obtain ⟨Q, c, L₁, hQ, hc, h1⟩ := part_read Em hIn hω 𝒟
  obtain ⟨M, hM, h₄⟩ := ends_norm (T := T) 𝒟
  obtain ⟨Ca, L₂, hap⟩ := opCut_apply Em 𝒟 hIn hω hm K
  obtain ⟨Cb, L₃, hap'⟩ := opCut_apply Em 𝒟 hIn hω hm fun _ => 1
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨L₄, h5⟩ := eventually_atTop.1 (((eventually_ge_atTop (1 : ℝ)).and exp_large).and (asyC P.n₀ 0 (2 + 5 * P.n₀ * P.δ) N ((P.n₀ + 1) * (Q * M)) hc (by norm_num : (1 / 40 : ℝ) < 1 / 6) one_pos))
  refine ⟨max L₁ (max L₂ (max L₃ L₄)), fun L hL 𝒯 ι κ _ _ _ _ β B 𝒩 𝒩' Ψ A hF hs hs' hΨ hR hB hι hβ hsep h𝒩 hrel hrel' g => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  obtain ⟨⟨hL0, hLe⟩, b7⟩ := h5 L hL4
  have hL00 : 0 < L := by linarith
  rw [zero_mul, add_zero, one_mul] at b7
  let N₁ : Finset (ι × 𝒯.Z) := 𝒩 ()
  let N₂ : Finset (κ × 𝒯.Z) := 𝒩' ()
  let u : T.HH ι := 𝒟.ends T ι (g ())
  have hun : ‖u‖ ≤ M * ‖g‖ := ((𝒟.ends T ι).le_of_opNorm_le (h₄ ι) _).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) g ()) hM0)
  have h𝒩' : NearB 𝒯 (𝒟.ε₁ * L) B N₁ := h𝒩
  have hbl := fun n (o : Fin n → ι) (c : Fin n → 𝒯.Z) (hoc : ∀ i, (o i, c i) ∈ N₁) (F : (Fin n → Pt) → ℂ) (a : ℂ) => blk_relabel (κ := κ) 𝒟 hL00.le hF h𝒩' hoc (F := F) (a := a)
  have f1 : (opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ g () : T.HH κ) = 𝒟.ends T κ (entry Em 𝒟 𝒯 L N₁ N₂ (fun n o t l => Ψ () () n o t l) u) := opCut_single Em (hap L hL2 L 𝒯 _ _ 𝒩 𝒩' Ψ A le_rfl hLe hF hs hs' hΨ).2 g
  have f2 : (opCut Em 𝒟 𝒯 L 𝒩 𝒩 (oneSym (Idx.single ι)) g () : T.HH ι) = 𝒟.ends T ι (entry Em 𝒟 𝒯 L N₁ N₁ (fun n o t l => oneSym (Idx.single ι) () () n o t l) u) :=
    opCut_single Em (hap' L hL3 L 𝒯 _ _ 𝒩 𝒩 (oneSym (Idx.single ι)) 1 le_rfl hLe hF hs hs (oneSym_isSym P hL0)).2 g
  have hcard : ∀ n ≤ P.n₀, (Fintype.card (Names 𝒯 (ι := ι) N₁ n) : ℝ) ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) := fun n hn => by
    refine (names_card N₁ n).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hs ()) _).trans ?_)
    rw [← Real.exp_nat_mul]
    have hn : ((n : ℕ) : ℝ) ≤ P.n₀ := by exact_mod_cast hn
    have := Real.rpow_nonneg hL00.le (1 / 40 : ℝ)
    gcongr
  have hp0 : 0 ≤ L ^ (2 + 5 * P.n₀ * P.δ) := Real.rpow_nonneg hL00.le _
  have main := entry_read Em 𝒟 L β (nbhd (𝒟.reach * L) B) u (𝒩 := N₁) (𝒩' := N₂) (Q := Q * (L ^ (2 + 5 * P.n₀ * P.δ) * Real.exp (-(c * L ^ (1 / 6 : ℝ)))) * ‖u‖) (by positivity)
    (Ψ := fun n o t l => Ψ () () n o t l) (Φ := fun n o t l => oneSym (Idx.single ι) () () n o t l)
    (fun n o c t l hoc => ⟨fun h => (hbl n o c hoc _ 1 (fun l h1 h2 => hrel n o t l h1 h2 h) l).trans (mul_one _), fun h => (hbl n o c hoc _ 0 (fun l h1 h2 => hrel' n o t l h1 h2 h) l).trans (mul_zero _)⟩)
    (fun n o c t l hoc hne => hR () () n o c t l hoc hne)
    (fun n o c t l hoc => ⟨fun h => (hbl n o c hoc _ 1 (fun l _ _ => oneSym_pos (I := Idx.single ι) (w := ()) ⟨h.1.symm, h.2⟩ l) l).trans (mul_one _),
      fun h => (hbl n o c hoc _ 0 (fun l _ _ => oneSym_neg (I := Idx.single ι) (w := ()) (fun h' => h ⟨h'.1.symm, h'.2⟩) l) l).trans (mul_zero _)⟩)
    (fun n o c t l hoc hne => reach_diag 𝒟 𝒯 L 𝒩 _ () () n o c t l hoc hne) hcard
    fun n hn q hq => h1 L hL1 𝒯 ι κ β B N₁ hF (hB ()) hι hβ hsep h𝒩' n hn q hq u
  rw [← f1, ← f2] at main
  refine main.trans ?_
  have hg0 := norm_nonneg g
  calc (P.n₀ + 1) * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * (Q * (L ^ (2 + 5 * P.n₀ * P.δ) * Real.exp (-(c * L ^ (1 / 6 : ℝ)))) * ‖u‖)) ≤
        (P.n₀ + 1) * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * (Q * (L ^ (2 + 5 * P.n₀ * P.δ) * Real.exp (-(c * L ^ (1 / 6 : ℝ)))) * (M * ‖g‖))) := by gcongr
    _ = (P.n₀ + 1) * (Q * M) * (L ^ (2 + 5 * P.n₀ * P.δ) * Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * Real.exp (-(c * L ^ (1 / 6 : ℝ)))) * ‖g‖ := by ring
    _ ≤ L ^ (-(N : ℝ)) * ‖g‖ := mul_le_mul_of_nonneg_right b7 hg0

end

end IsingCompleteness.Spc
