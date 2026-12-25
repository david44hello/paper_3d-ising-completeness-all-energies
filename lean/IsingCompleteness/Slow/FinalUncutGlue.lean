-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutGlueExp2

/-!
# Core calculus estimates for `uncut_localized`

Five self-contained building blocks for `Slow/FinalUncut.lean`:
1. `atom_locFam`: a family of atoms forms a `LocFam` with spacing `σ` and radius `(K + 1) * σ`.
2. `scale_loc_margin`: by `Calculus.scale` from `2 / 3 * ρ` to `ρ` before `Calculus.localize`, `S_ρ v` is localized inside `adjReg B (4 / 3 * (r₀ * ρ)) (C + 2 + r₀) ρ` with energy `exp (1 / log ρ) * Y'`.
3. `back_un_eq`: on states supported on `Set.range unW`, `S_ρ⁺` agrees with `op ρ (adjRegUn ...) (oneS Z ρ I).adj` composed with `unProj`.
4. `exists_glue_exp`: recursive GLUE for exponentially many cells (`X ≤ exp (ρ ^ (1 / 300))`), using `exists_cells_sharp` at scales `L₁ = ρ ^ (D ^ k) / (2 * C₃)` and `Calculus.scale`.
5. `exists_le_step`: at the intermediate scale `λ = ρ ^ (2 / 3)`, `op ρ (adjRegUn ...) (Sym.diag (fd Z ρ I))` acts on a sum over polynomially many `λ`-cells as multiplication by `psi Z ρ λ p a`, up to `ρ ^ (-(P.δ / 12))`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### Regions and renaming on `un I` -/

/-- The region `adjReg` pulled back to `un I` along `unW` and `unE`. -/
def adjRegUn {I : Idx} (B : Reg I) (s C₃ L : ℝ) : Reg (un I) :=
  fun x => cellB C₃ L x.2 ∩ nbhd s (B x.1)

theorem imgReg_adjRegUn {I : Idx} (B : Reg I) (s C₃ L : ℝ) (x : (un I).W) :
    Clus.imgReg (unE x) (adjRegUn B s C₃ L x) = adjReg B s C₃ L (unW x) := by
  ext ⟨f, y⟩
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    simp only at hi
    subst hi
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(unE x).symm f, (unE x).apply_symm_apply f, h1, h2⟩

theorem isCell_adjRegUn {I : Idx} (B : Reg I) (s C₃ L : ℝ) (h : C₃ * L ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))) :
    IsCell L (adjRegUn B s C₃ L) := fun x =>
  ⟨fun i => gridPt L (x.2 i), fun _ hy => le_trans hy.1 h⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

theorem unProj_sqLe (T : ScalingLimit S) (I : Idx) (y : T.Fam I.split) :
    OG.SqLe (fun x : (un I).W => ‖renH T (unE x).symm (y (unW x))‖) ‖y‖ :=
  ⟨norm_nonneg y, fun s => by
    have h1 : ∀ x : (un I).W, ‖renH T (unE x).symm (y (unW x))‖ ^ 2 = ‖y (unW x)‖ ^ 2 := fun x => by
      rw [(renH T (unE x).symm).norm_map]
    simp_rw [h1]
    have h2 := (OG.sqLe_norm y).2 (s.map ⟨unW, unW_injective⟩)
    rwa [Finset.sum_map] at h2⟩

/-- The restriction of a family on `I.split` to the uncut components `unW`, with the factors renamed back by `unE`. -/
noncomputable def unProj (T : ScalingLimit S) (I : Idx) (y : T.Fam I.split) : T.Fam (un I) :=
  (OG.exists_fam (fun x : (un I).W => renH T (unE x).symm (y (unW x))) (unProj_sqLe T I y)).choose

theorem unProj_apply (T : ScalingLimit S) (I : Idx) (y : T.Fam I.split) (x : (un I).W) :
    unProj T I y x = renH T (unE x).symm (y (unW x)) :=
  (OG.exists_fam (fun x : (un I).W => renH T (unE x).symm (y (unW x))) (unProj_sqLe T I y)).choose_spec x

theorem unProj_norm_le (T : ScalingLimit S) (I : Idx) (y : T.Fam I.split) : ‖unProj T I y‖ ≤ ‖y‖ := by
  refine OG.norm_le_of_sqLe ⟨norm_nonneg y, fun s => ?_⟩
  have h1 : ∀ x : (un I).W, ‖unProj T I y x‖ ^ 2 = ‖y (unW x)‖ ^ 2 := fun x => by
    rw [unProj_apply, (renH T (unE x).symm).norm_map]
  simp_rw [h1]
  have h2 := (OG.sqLe_norm y).2 (s.map ⟨unW, unW_injective⟩)
  rwa [Finset.sum_map] at h2

/-! ### 1. Atoms form a localized family -/

theorem exists_atom_tail_all (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c_loc σ₀ : ℝ, 0 < c_loc ∧ 1 ≤ σ₀ ∧ ∀ σ ≥ σ₀, ∀ s ≥ 0, ∀ (ι : Type) [Fintype ι] (u : ι → ℤ × ℤ) (g : S.KK ω ι),
      ‖Em.emb ι (atom Em φ K σ u g) - S.KE ω (nbhd (σ + s) (cellB K σ u)) (Em.emb ι (atom Em φ K σ u g))‖ ≤
        Real.exp (-(c_loc * Real.sqrt s)) * ‖g‖ := by
  have hm := T.m_pos
  obtain ⟨C₁, d₁, hC₁, hd₁, h1⟩ := Steps.occ_local Em hIn hω
  obtain ⟨C₂, c, d₂, hC₂, hc, h2⟩ := Steps.K_fun_local (ω := ω) hIn.lattice hω (T.m / 4) b (by positivity) hφ.lt
  have hΛ := hφ.one_le
  set k₀ : ℕ := ⌈b / T.m⌉₊
  have hΛ0 : 0 < Λ := by linarith
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (by positivity)
  set α : ℝ := min (T.m / 4) (c / Real.sqrt (2 * Λ))
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  set c_loc : ℝ := α / 2
  have hc_loc : 0 < c_loc := by positivity
  set D₁ : ℝ := 2 ^ k₀ * C₁ * (1600 * k₀ * K ^ 2)
  set D₂ : ℝ := 2 ^ k₀ * C₂ * (100 * k₀ * K ^ 2) * Λ ^ 3
  have a1 := Spc.asy' 5 hc_loc (show (0 : ℝ) < 1 / 2 by norm_num)
  have a2 := Spc.asy' 3 hc_loc (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (a1.and a2)
  let σ₀ : ℝ := max (max 1 X₀) (max (2 * max d₁ d₂) (max (2 * D₁) (2 * D₂)))
  refine ⟨c_loc, σ₀, hc_loc, (le_max_left _ _).trans (le_max_left _ _), fun σ hσ s hs ι _ u g => ?_⟩
  have hσ1 : 1 ≤ σ := ((le_max_left _ _).trans (le_max_left _ _)).trans hσ
  have hσX₀ : X₀ ≤ σ := ((le_max_right _ _).trans (le_max_left _ _)).trans hσ
  have hσd : 2 * max d₁ d₂ ≤ σ := ((le_max_left _ _).trans (le_max_right _ _)).trans hσ
  have hσD₁ : 2 * D₁ ≤ σ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hσ
  have hσD₂ : 2 * D₂ ≤ σ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hσ
  by_cases hcard : Fintype.card ι ≤ k₀
  swap
  · have h3 : b < Fintype.card ι * T.m := by
      rw [← div_lt_iff₀ hm]; exact (Nat.le_ceil _).trans_lt (by exact_mod_cast not_le.1 hcard)
    rw [atom_zero Em hφ h3 u g, map_zero, map_zero, sub_zero, norm_zero]
    positivity
  set X : ℝ := σ + s with hX
  have hσX : σ ≤ X := by linarith
  have hsX : s ≤ X := by linarith
  have hX1 : 1 ≤ X := hσ1.trans hσX
  have hX0 : 0 < X := by linarith
  obtain ⟨b1, b2⟩ := hX₀ X (hσX₀.trans hσX)
  set d : ℝ := X / 2 with hd
  have hd1 : d₁ ≤ d := by linarith [le_max_left d₁ d₂]
  have hd2 : d₂ ≤ d := by linarith [le_max_right d₁ d₂]
  have hd0 : 0 ≤ d := by positivity
  set A := cellB K σ u
  have hKσ1 : 1 ≤ K * σ := one_le_mul_of_one_le_of_one_le hK hσ1
  obtain ⟨p, hp, hpc⟩ := covered_cellB (K := K) (R := σ) u hKσ1 le_rfl
  have hp' := Clus.Covered.nbhd' hp (Nat.le_ceil d)
  set p' : ℕ := p * (2 * ⌈d⌉₊ + 1) ^ 2 with hp'def
  have hcR : (Fintype.card ι : ℝ) ≤ k₀ := by exact_mod_cast hcard
  have hpk : (p : ℝ) ≤ 100 * k₀ * K ^ 2 * X ^ 2 := by
    have hσ2 : σ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hσX 2
    calc (p : ℝ) ≤ 100 * (K * σ) ^ 2 * Fintype.card ι := hpc
      _ ≤ 100 * (K * σ) ^ 2 * k₀ := by gcongr
      _ = 100 * k₀ * K ^ 2 * σ ^ 2 := by ring
      _ ≤ 100 * k₀ * K ^ 2 * X ^ 2 := by gcongr
  have hpk' : (p' : ℝ) ≤ 1600 * k₀ * K ^ 2 * X ^ 4 := by
    have e1 : (2 * (⌈d⌉₊ : ℝ) + 1) ≤ 4 * X := by linarith [(Nat.ceil_lt_add_one hd0).le]
    calc (p' : ℝ) = p * (2 * (⌈d⌉₊ : ℝ) + 1) ^ 2 := by rw [hp'def]; push_cast; ring
      _ ≤ (100 * k₀ * K ^ 2 * X ^ 2) * (4 * X) ^ 2 := by gcongr
      _ = 1600 * k₀ * K ^ 2 * X ^ 4 := by ring
  set y : T.HH ι := funOf φ (T.stepH ι) (Em.back ι (S.KE ω A g))
  have hyn : ‖y‖ ≤ ‖g‖ := (funOf_norm_le hφ.mem _ _).trans ((Spc.norm_back_le Em _).trans (OG.KE_apply_le _ g))
  have hye : Em.emb ι y = funOf φ (Steps.KH1 S ω ι) (S.KE ω A g) :=
    Spc.emb_funOf_back Em hIn hω (by positivity) hφ.lt hφ.gev hp (OG.KE_idem A g)
  have t1 := h2 ι p d Λ φ A hd2 hΛ hφ.gev hp g
  rw [← hye] at t1
  have t2 := h1 ι p' d (nbhd d A) y hd1 hp'
  have hsub : nbhd d (nbhd d A) ⊆ nbhd (σ + s) A := by
    rintro x ⟨y₁, ⟨y₂, h3, h4⟩, h5⟩
    refine ⟨y₂, h3, (dist_triangle _ _ _).trans ((add_le_add h5 h4).trans (le_of_eq ?_))⟩
    rw [hd, hX]; ring
  have hatom : atom Em φ K σ u g = T.occ y := rfl
  rw [hatom]
  refine (norm_sub_KE_le hsub _).trans (t2.trans ?_)
  have hsqX : Real.sqrt X ≤ X := (Real.sqrt_le_left hX0.le).2 (le_self_pow₀ hX1 two_ne_zero)
  have hexp1 : Real.exp (-(T.m / 2 * d)) ≤ Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) * Real.exp (-(c_loc * Real.sqrt s)) := by
    rw [← Real.exp_add, ← Real.sqrt_eq_rpow]
    refine Real.exp_le_exp.2 ?_
    have e1 : T.m / 2 * d = T.m / 4 * X := by rw [hd]; ring
    have e2 : α ≤ T.m / 4 := min_le_left _ _
    have e3 : Real.sqrt s ≤ Real.sqrt X := Real.sqrt_le_sqrt hsX
    have e4 : α * Real.sqrt X ≤ T.m / 4 * X := mul_le_mul e2 hsqX (Real.sqrt_nonneg _) (by positivity)
    have e5 : c_loc * Real.sqrt s ≤ c_loc * Real.sqrt X := mul_le_mul_of_nonneg_left e3 hc_loc.le
    have e6 : c_loc * Real.sqrt X + c_loc * Real.sqrt X = α * Real.sqrt X := by simp only [c_loc]; ring
    linarith only [e1, e4, e5, e6]
  have hexp2 : Real.exp (-(c * Real.sqrt (d / Λ))) ≤ Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) * Real.exp (-(c_loc * Real.sqrt s)) := by
    rw [← Real.exp_add, ← Real.sqrt_eq_rpow]
    refine Real.exp_le_exp.2 ?_
    have e1 : d / Λ = X / (2 * Λ) := by rw [hd, div_div]
    have e2 : c * Real.sqrt (d / Λ) = c / Real.sqrt (2 * Λ) * Real.sqrt X := by
      rw [e1, Real.sqrt_div hX0.le]; ring
    have e3 : α ≤ c / Real.sqrt (2 * Λ) := min_le_right _ _
    have e4 : Real.sqrt s ≤ Real.sqrt X := Real.sqrt_le_sqrt hsX
    have e5 : α * Real.sqrt X ≤ c * Real.sqrt (d / Λ) := by
      rw [e2]; exact mul_le_mul_of_nonneg_right e3 (Real.sqrt_nonneg _)
    have e6 : c_loc * Real.sqrt s ≤ c_loc * Real.sqrt X := mul_le_mul_of_nonneg_left e4 hc_loc.le
    have e7 : c_loc * Real.sqrt X + c_loc * Real.sqrt X = α * Real.sqrt X := by simp only [c_loc]; ring
    linarith only [e5, e6, e7]
  have r5 : X ^ (5 : ℝ) = X * X ^ 4 := by
    have : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; ring
  have r3 : X ^ (3 : ℝ) = X * X ^ 2 := by
    have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; ring
  rw [r5] at b1
  rw [r3] at b2
  have hg0 := norm_nonneg g
  have h2k : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ k₀ := pow_le_pow_right₀ one_le_two hcard
  have hD₁X : D₁ * X ^ 4 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) ≤ 1 / 2 := by
    have : 2 * D₁ ≤ X := hσD₁.trans hσX
    have hmul : 2 * (D₁ * X ^ 4 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) ≤ X * X ^ 4 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) := by
      have : 2 * D₁ * X ^ 4 ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
      calc 2 * (D₁ * X ^ 4 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) = (2 * D₁ * X ^ 4) * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    linarith
  have hD₂X : D₂ * X ^ 2 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) ≤ 1 / 2 := by
    have : 2 * D₂ ≤ X := hσD₂.trans hσX
    have hmul : 2 * (D₂ * X ^ 2 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) ≤ X * X ^ 2 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) := by
      have : 2 * D₂ * X ^ 2 ≤ X * X ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      calc 2 * (D₂ * X ^ 2 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) = (2 * D₂ * X ^ 2) * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    linarith
  have f1 : 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 2 * d)) * ‖y‖) ≤ Real.exp (-(c_loc * Real.sqrt s)) / 2 * ‖g‖ := by
    calc 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 2 * d)) * ‖y‖)
        ≤ 2 ^ k₀ * (C₁ * (1600 * k₀ * K ^ 2 * X ^ 4) * (Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) * Real.exp (-(c_loc * Real.sqrt s))) * ‖g‖) := by gcongr
      _ = (D₁ * X ^ 4 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) * (Real.exp (-(c_loc * Real.sqrt s)) * ‖g‖) := by simp only [D₁]; ring
      _ ≤ (1 / 2) * (Real.exp (-(c_loc * Real.sqrt s)) * ‖g‖) := mul_le_mul_of_nonneg_right hD₁X (by positivity)
      _ = _ := by ring
  have f2 : 2 ^ k₀ * (C₂ * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (d / Λ))) * ‖g‖) ≤ Real.exp (-(c_loc * Real.sqrt s)) / 2 * ‖g‖ := by
    calc 2 ^ k₀ * (C₂ * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (d / Λ))) * ‖g‖)
        ≤ 2 ^ k₀ * (C₂ * (100 * k₀ * K ^ 2 * X ^ 2) * Λ ^ 3 * (Real.exp (-(c_loc * X ^ (1 / 2 : ℝ))) * Real.exp (-(c_loc * Real.sqrt s))) * ‖g‖) := by gcongr
      _ = (D₂ * X ^ 2 * Real.exp (-(c_loc * X ^ (1 / 2 : ℝ)))) * (Real.exp (-(c_loc * Real.sqrt s)) * ‖g‖) := by simp only [D₂]; ring
      _ ≤ (1 / 2) * (Real.exp (-(c_loc * Real.sqrt s)) * ‖g‖) := mul_le_mul_of_nonneg_right hD₂X (by positivity)
      _ = _ := by ring
  have f3 : 0 ≤ C₁ * p' * Real.exp (-(T.m / 2 * d)) * ‖y‖ := by positivity
  calc _ ≤ 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 2 * d)) * ‖y‖ + C₂ * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (d / Λ))) * ‖g‖) :=
        mul_le_mul h2k (add_le_add le_rfl t1) (add_nonneg f3 (norm_nonneg _)) (by positivity)
    _ ≤ _ := by rw [mul_add]; linarith

/-- **A family of atoms is a localized family** with spacing `σ`, radius `(K + 1) * σ`, and no growth in the size constant. -/
theorem atom_locFam (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 2 * P.Y) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c_loc σ₀ : ℝ, 0 < c_loc ∧ 1 ≤ σ₀ ∧ ∀ σ ≥ σ₀, ∀ (I : Idx) (G : KFam S ω (un I)) (q : ℝ),
      ‖G‖ ≤ q → LocFam Em σ ((K + 1) * σ) q c_loc (2 * P.Y) (atomF Em hφ K σ I G) := by
  obtain ⟨c_loc, σ₀, hc_loc, hσ₀, htail⟩ := exists_atom_tail_all Em hIn hω hφ hK
  refine ⟨c_loc, σ₀, hc_loc, hσ₀, fun σ hσ I G q hGq => ?_⟩
  have hq0 : 0 ≤ q := (norm_nonneg G).trans hGq
  set V := atomF Em hφ K σ I G
  have hsq : ∀ s ≥ 0, (Summable fun x : (posI I).W => ‖Em.emb _ (V x) - S.KE ω (posReg I σ ((K + 1) * σ + s) x) (Em.emb _ (V x))‖ ^ 2) ∧
      tailSq Em (posReg I σ ((K + 1) * σ + s)) V ≤ (q * Real.exp (-(c_loc * Real.sqrt s))) ^ 2 := fun s hs => by
    have h1 : OG.SqLe (fun x : (un I).W => ‖Em.emb _ (V x) - S.KE ω (posReg I σ ((K + 1) * σ + s) x) (Em.emb _ (V x))‖)
        (q * Real.exp (-(c_loc * Real.sqrt s))) := by
      refine ((OG.sqLe_norm G).smul (Real.exp_pos (-(c_loc * Real.sqrt s))).le).mono (fun x => ⟨norm_nonneg _, ?_⟩) ?_
      · have hsub : nbhd (σ + s) (cellB K σ x.2) ⊆ posReg I σ ((K + 1) * σ + s) x := by
          rintro z ⟨y, hy, hzy⟩
          have hy' : dist y (gridPt σ (x.2 z.1)) ≤ K * σ := hy
          change dist z.2 (σ * (x.2 z.1).1, σ * (x.2 z.1).2) ≤ (K + 1) * σ + s
          have : (σ * (x.2 z.1).1, σ * (x.2 z.1).2) = gridPt σ (x.2 z.1) := rfl
          rw [this]
          refine (dist_triangle z.2 y _).trans ((add_le_add hzy hy').trans (le_of_eq ?_))
          ring
        exact (norm_sub_KE_le hsub _).trans (htail σ hσ s hs (I.ι x.1) x.2 (G x))
      · calc Real.exp (-(c_loc * Real.sqrt s)) * ‖G‖ ≤ Real.exp (-(c_loc * Real.sqrt s)) * q :=
              mul_le_mul_of_nonneg_left hGq (Real.exp_pos _).le
          _ = q * Real.exp (-(c_loc * Real.sqrt s)) := mul_comm _ _
    exact (OG.sqLe_iff_tsum (fun _ => norm_nonneg _) (by positivity)).1 h1
  exact ⟨hq0, (atomF_norm_le Em hφ K σ I G).trans hGq, fun x => atom_occupied Em x.2 (G x),
    fun x => Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hb) (atom_energies Em hφ x.2 (G x)),
    fun s hs => (hsq s hs).1, fun s hs => (hsq s hs).2⟩

/-! ### 2. Localization of one splitting map with a margin inside `adjReg` -/

theorem log_two_thirds_exp {ρ : ℝ} (hρ : Real.exp 10 ≤ ρ) :
    1 + 1 / Real.log (2 / 3 * ρ) ≤ Real.exp (1 / Real.log ρ) := by
  have hρ0 : 0 < ρ := (Real.exp_pos 10).trans_le hρ
  have hs : 10 ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).2 hρ
  set s := Real.log ρ
  have h32 : (3 / 2 : ℝ) ≤ Real.exp (9 / 20) :=
    (by norm_num : (3 / 2 : ℝ) ≤ 1 + 9 / 20 + (9 / 20) ^ 2 / 2).trans
      (Real.quadratic_le_exp_of_nonneg (by norm_num))
  have hlog32 : Real.log (3 / 2) ≤ 9 / 20 := (Real.log_le_iff_le_exp (by norm_num)).2 h32
  have hlog23 : s - 9 / 20 ≤ Real.log (2 / 3 * ρ) := by
    have e1 : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [e1, Real.log_mul (by norm_num) hρ0.ne', Real.log_inv]
    linarith only [hlog32]
  have hs0 : 0 < s := by linarith only [hs]
  have hsm : 0 < s - 9 / 20 := by linarith only [hs]
  have h1 : 1 / Real.log (2 / 3 * ρ) ≤ 1 / (s - 9 / 20) := one_div_le_one_div_of_le hsm hlog23
  have h2 : 1 / (s - 9 / 20) ≤ 1 / s + (1 / s) ^ 2 / 2 := by
    rw [div_le_iff₀ hsm]
    have e2 : (1 / s + (1 / s) ^ 2 / 2) * (s - 9 / 20) = 1 + (2 * s - 9) / (40 * s ^ 2) := by
      field_simp; ring
    rw [e2]
    have hpos : 0 ≤ (2 * s - 9) / (40 * s ^ 2) := div_nonneg (by linarith only [hs]) (by positivity)
    linarith only [hpos]
  have h3 : 1 + 1 / Real.log (2 / 3 * ρ) ≤ 1 + 1 / s + (1 / s) ^ 2 / 2 := by linarith only [h1, h2]
  exact h3.trans (Real.quadratic_le_exp_of_nonneg (by positivity))

/-- **One splitting map localizes inside `adjReg` with a margin**, using `Calculus.scale` from `2 / 3 * ρ` to `ρ`. -/
theorem scale_loc_margin (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) :
    ∃ (D r L₀ : ℝ), 0 ≤ D ∧ 0 < r ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
        ∃ u : T.Fam I.split,
          IsState Em r ρ (Real.exp (1 / Real.log ρ) * Y') ((1 + D * ρ ^ (-(P.δ / 4))) * q) (adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ) u ∧
          ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ D * ρ ^ (-(P.δ / 4)) * q := by
  obtain ⟨M_sp, K, R, -, hS⟩ := exists_split_consts hZ.farH hZ.sep
  obtain ⟨D₀, _, L_cf, hD₀, _, _, hcf⟩ := exists_cutFacts 𝒞 hZ hC₃
  obtain ⟨C_sc, L_sc, hscale⟩ := 𝒞.scale K 1 one_pos 1
  obtain ⟨c', hc', hloc₀⟩ := 𝒞.localize K 1 one_pos
  obtain ⟨C_loc, L_loc, hloc⟩ := hloc₀ 1
  obtain ⟨L_e1, _, he1⟩ := exists_scale_le_exp (3 / 2)
  obtain ⟨L_e2, _, he2⟩ := exists_scale_le_exp (max ((R : ℝ) * (3 / 2)) ((C + 2) * (3 / 2)))
  obtain ⟨L_abs, _, habs⟩ := exists_absorb C_loc c' hc'
  obtain ⟨L_rp, h_rp⟩ := eventually_atTop.1
    (Spc.rpow_small 1 (show (0 : ℝ) < 2 * (2 / 3 : ℝ) ^ (1 / 100 : ℝ) by positivity) (show (1 / 300 : ℝ) < 1 / 100 by norm_num))
  let D : ℝ := D₀ + 3 / 2 * (|C_sc| + |C_loc|)
  let r : ℝ := c' / 2 * (2 / 3 : ℝ) ^ (1 / 20 : ℝ)
  let M₁ : ℝ := max (max 1 L_sc) (max L_loc (max L_e1 (max L_e2 L_abs)))
  let L₀ : ℝ := max (max 3 (Real.exp 10)) (max L_cf (max L_rp (3 / 2 * M₁)))
  refine ⟨D, r, L₀, by positivity, by positivity, (le_max_left _ _).trans (le_max_left _ _), fun ρ hρ I B X hB hX v Y' q hY' hY hv => ?_⟩
  have hρ3 : 3 ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have hρe10 : Real.exp 10 ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have hρcf : L_cf ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρrp : L_rp ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have hρM : 3 / 2 * M₁ ≤ ρ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ3]
  set L₁ : ℝ := 2 / 3 * ρ with hL₁def
  have hL₁M : M₁ ≤ L₁ := by rw [hL₁def]; linarith only [hρM]
  have hL₁1 : 1 ≤ L₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₁M
  have hL₁sc : L_sc ≤ L₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL₁M
  have hL₁loc : L_loc ≤ L₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL₁M
  have hL₁e1 : L_e1 ≤ L₁ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁M
  have hL₁e2 : L_e2 ≤ L₁ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁M
  have hL₁abs : L_abs ≤ L₁ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁M
  have hL₁0 : 0 < L₁ := by linarith only [hL₁1]
  have hL₁ρ : L₁ ≤ ρ := by rw [hL₁def]; linarith only [hρ0]
  have hρL₁ : ρ = 3 / 2 * L₁ := by rw [hL₁def]; ring
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hYY : Y' ≤ P.Y := by
    have hlog0 : 0 ≤ 1 / Real.log ρ := one_div_nonneg.2 (Real.log_nonneg hρ1)
    exact (le_mul_of_one_le_left hY' (Real.one_le_exp hlog0)).trans hY
  have hv₁ : IsState Em 1 L₁ Y' q B v :=
    IsState.relax hv le_rfl le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL₁0.le hL₁ρ (by norm_num)) zero_le_one)
  have hcellB : IsCell L₁ B := by
    refine hB.isCell (hX.trans (Real.exp_le_exp.2 ?_))
    have hrp := h_rp ρ hρrp
    rw [one_mul, mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hρ0.le, ← hL₁def] at hrp
    exact hrp
  have hρ_exp : ρ ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) := by
    rw [hρL₁]
    exact (he1 L₁ hL₁e1).trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL₁1 (by norm_num)))
  have htameM : ∀ M, L₁ ≤ M → M ≤ ρ → Tame P 𝒞.r₀ M B (Z.splitSym ρ I) := fun M hM1 hM2 => by
    refine (hS ρ M I (hL₁1.trans hM1) hM2).1.tame hρ0 B 𝒞.r₀ fun _ _ => ?_
    have g1 : (R : ℝ) * ρ ≤ max ((R : ℝ) * (3 / 2)) ((C + 2) * (3 / 2)) * L₁ := by
      rw [hρL₁, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hL₁0.le
    have g2 := he2 L₁ hL₁e2
    have g3 : L₁ ^ (1 / 100 : ℝ) ≤ 3 * M ^ (1 / 100 : ℝ) := by
      have := Real.rpow_le_rpow hL₁0.le hM1 (show (0 : ℝ) ≤ 1 / 100 by norm_num)
      have h0 : 0 ≤ M ^ (1 / 100 : ℝ) := Real.rpow_nonneg (hL₁0.le.trans hM1) _
      linarith only [this, h0]
    exact g1.trans (g2.trans (Real.exp_le_exp.2 g3))
  have hsc := hscale L₁ hL₁sc ρ I I.split (Z.splitSym ρ I) 1 B v Y' q hL₁ρ hρ_exp
    (hS ρ L₁ I hL₁1 hL₁ρ).2.1 (hS ρ ρ I hρ1 le_rfl).2.1 hcellB htameM hYY hv₁
  set B' : Reg I.split := adjReg B (𝒞.r₀ * L₁) (C + 2) ρ
  have hcellB' : IsCell L₁ B' := by
    refine (isCell_splitReg (L₁ := L₁) (L := ρ) (C₃ := C + 2) (I := I) ?_).mono fun _ => Set.inter_subset_left
    have g1 : (C + 2) * ρ ≤ max ((R : ℝ) * (3 / 2)) ((C + 2) * (3 / 2)) * L₁ := by
      rw [hρL₁, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL₁0.le
    have g2 := he2 L₁ hL₁e2
    have h0 : 0 ≤ L₁ ^ (1 / 100 : ℝ) := Real.rpow_nonneg hL₁0.le _
    exact g1.trans (g2.trans (Real.exp_le_exp.2 (by linarith only [h0])))
  obtain ⟨u, hu, hu'⟩ := hloc L₁ hL₁loc I I.split (Z.splitSym ρ I) 1 B B' v Y' q (hS ρ L₁ I hL₁1 hL₁ρ).2.1 hcellB hcellB' hYY hv₁
    fun w z n o t l hl h0 hin i => by
      refine ⟨dist_grid_le hρ0 ((hZ.farH.near hρ0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 i), ?_⟩
      obtain ⟨rfl, h2, -, -⟩ := lab_of_ne h0
      change ((t i).1, toPlane (l i).2.2) ∈ nbhd (𝒞.r₀ * L₁) (B z.1)
      rw [h2 i]
      exact hin i
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
      linarith only [h11]
    nlinarith only [h8, h9, P.δ_pos]
  have hpow : L₁ ^ (-((1 : ℕ) : ℝ)) ≤ 3 / 2 * ρ ^ (-(P.δ / 4)) := by
    have e1 : L₁ ^ (-((1 : ℕ) : ℝ)) = 3 / 2 * ρ ^ (-(1 : ℝ)) := by
      rw [Nat.cast_one, Real.rpow_neg_one, Real.rpow_neg_one, hL₁def]; field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ1])) (by norm_num)
  have herr : ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ (3 / 2 * (|C_sc| + |C_loc|)) * ρ ^ (-(P.δ / 4)) * q := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (𝒞.op L₁ B (Z.splitSym ρ I) v) _).trans ((add_le_add hsc hu').trans ?_)
    have e1 : C_sc * 1 * q * L₁ ^ (-((1 : ℕ) : ℝ)) + C_loc * 1 * q * L₁ ^ (-((1 : ℕ) : ℝ)) ≤
        (|C_sc| + |C_loc|) * q * L₁ ^ (-((1 : ℕ) : ℝ)) := by
      have hL₁p : 0 ≤ L₁ ^ (-((1 : ℕ) : ℝ)) := Real.rpow_nonneg hL₁0.le _
      have c1 : C_sc ≤ |C_sc| := le_abs_self _
      have c2 : C_loc ≤ |C_loc| := le_abs_self _
      calc C_sc * 1 * q * L₁ ^ (-((1 : ℕ) : ℝ)) + C_loc * 1 * q * L₁ ^ (-((1 : ℕ) : ℝ))
          = (C_sc + C_loc) * (q * L₁ ^ (-((1 : ℕ) : ℝ))) := by ring
        _ ≤ (|C_sc| + |C_loc|) * (q * L₁ ^ (-((1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (add_le_add c1 c2) (mul_nonneg hq0 hL₁p)
        _ = (|C_sc| + |C_loc|) * q * L₁ ^ (-((1 : ℕ) : ℝ)) := by ring
    refine e1.trans ?_
    calc (|C_sc| + |C_loc|) * q * L₁ ^ (-((1 : ℕ) : ℝ))
        ≤ (|C_sc| + |C_loc|) * q * (3 / 2 * ρ ^ (-(P.δ / 4))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (3 / 2 * (|C_sc| + |C_loc|)) * ρ ^ (-(P.δ / 4)) * q := by ring
  have hnorm_op : ‖𝒞.op ρ B (Z.splitSym ρ I) v‖ ≤ (1 + D₀ * ρ ^ (-(P.δ / 4))) * q := by
    have hn := (hcf ρ hρcf I B X hB hX).norm
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hn hv.norm (norm_nonneg v) (add_nonneg zero_le_one (mul_nonneg hD₀ (Real.rpow_nonneg hρ0.le _))))
  have hun : ‖u‖ ≤ (1 + D * ρ ^ (-(P.δ / 4))) * q := by
    have e1 : ‖u‖ ≤ ‖𝒞.op ρ B (Z.splitSym ρ I) v‖ + ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ := by
      have := norm_sub_le (𝒞.op ρ B (Z.splitSym ρ I) v) (𝒞.op ρ B (Z.splitSym ρ I) v - u)
      rwa [sub_sub_cancel] at this
    refine e1.trans ((add_le_add hnorm_op herr).trans (le_of_eq ?_))
    simp only [D]; ring
  have hsubB : ∀ x, Reg.nbhd (𝒞.r₀ * L₁) B' x ⊆ adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ x := fun x => by
    rintro ⟨f, y⟩ ⟨y', ⟨hy'1, y'', hy''1, hy''2⟩, hy⟩
    refine ⟨?_, y'', hy''1, ?_⟩
    · have hr0 := 𝒞.r₀_pos.le
      refine (dist_triangle y y' _).trans ((add_le_add hy hy'1).trans ?_)
      have : 𝒞.r₀ * L₁ ≤ 𝒞.r₀ * ρ := mul_le_mul_of_nonneg_left hL₁ρ hr0
      linarith only [this]
    · refine (dist_triangle y y' y'').trans ((add_le_add hy hy''2).trans (le_of_eq ?_))
      rw [hL₁def]; ring
  have hq' : q ≤ (1 + D * ρ ^ (-(P.δ / 4))) * q := by
    have hd0 : 0 ≤ D * ρ ^ (-(P.δ / 4)) := by positivity
    exact le_mul_of_one_le_left hq0 (by linarith only [hd0])
  have hu1 : IsState Em (c' / 2) L₁ ((1 + 1 / Real.log L₁) * Y') ((1 + D * ρ ^ (-(P.δ / 4))) * q)
      (adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ) u := by
    refine hu.widen hsubB hun ?_
    calc C_loc * 1 * q * Real.exp (-(c' * L₁ ^ (1 / 20 : ℝ)))
        = q * (C_loc * Real.exp (-(c' * L₁ ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ q * Real.exp (-(c' / 2 * L₁ ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left (habs L₁ hL₁abs) hq0
      _ ≤ (1 + D * ρ ^ (-(P.δ / 4))) * q * Real.exp (-(c' / 2 * L₁ ^ (1 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le
  refine ⟨u, IsState.relax hu1 (mul_le_mul_of_nonneg_right (log_two_thirds_exp hρe10) hY') le_rfl ?_, ?_⟩
  · calc r * ρ ^ (1 / 20 : ℝ) = c' / 2 * ((2 / 3 : ℝ) ^ (1 / 20 : ℝ) * ρ ^ (1 / 20 : ℝ)) := by simp only [r]; ring
      _ ≤ c' / 2 * L₁ ^ (1 / 20 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hρ0.le, ← hL₁def]
  · refine herr.trans ?_
    have h1 : 3 / 2 * (|C_sc| + |C_loc|) ≤ D := by simp only [D]; linarith only [hD₀]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hρ0.le _)) hq0

/-! ### 3. The adjoint splitting map on uncut components -/

theorem sqLe_comp_inj {α β : Type} {f : β → ℝ} {a : ℝ} (h : OG.SqLe f a) {g : α → β} (hg : Function.Injective g) :
    OG.SqLe (fun x => f (g x)) a :=
  ⟨h.1, fun s => by
    have h1 := h.2 (s.map ⟨g, hg⟩)
    rwa [Finset.sum_map] at h1⟩

theorem sqLe_single {ι : Type} [Fintype ι] [DecidableEq ι] {f : (Idx.single ι).W → ℝ} {bound : ℝ}
    (h0 : 0 ≤ f ()) (hle : f () ≤ bound) : OG.SqLe f bound :=
  ⟨h0.trans hle, fun s => by
    have h1 : ∀ u ∈ s, f u ^ 2 ≤ f () ^ 2 := fun u _ => by cases u; exact le_rfl
    refine (Finset.sum_le_card_nsmul s _ (f () ^ 2) h1).trans ?_
    have hc : (s.card : ℝ) ≤ 1 := by
      have : s.card ≤ 1 := Finset.card_le_one.2 fun u _ v _ => by cases u; cases v; rfl
      exact_mod_cast this
    rw [nsmul_eq_mul]
    exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans (pow_le_pow_left₀ h0 hle 2)⟩

theorem unProj_isState (hω : (ω : Filter ℕ) ≤ atTop) {I : Idx} {B : Reg I} {r ρ Y' q s C₃ : ℝ} {y : T.Fam I.split}
    (hy : IsState Em r ρ Y' q (adjReg B s C₃ ρ) y) :
    IsState Em r ρ Y' q (adjRegUn B s C₃ ρ) (unProj T I y) := by
  obtain ⟨h1, ⟨yE, hyE1, hyE2⟩, h3, h4⟩ := (OG.isState_iff Em).1 hy
  refine (OG.isState_iff Em).2 ⟨fun x => ?_, ⟨unProj T I yE, fun x => ?_, ?_⟩, ?_, ?_⟩
  · rw [unProj_apply]
    change T.occ (renH T (unE x).symm (y (unW x))) = _
    rw [← renH_occ, h1 (unW x)]
  · rw [unProj_apply]
    intro g hg h0
    rw [← renH_cfc (unE x).symm g hg, hyE1 (unW x) g hg h0, map_zero]
  · refine (sqLe_comp_inj hyE2 unW_injective).mono (fun x => ⟨norm_nonneg _, le_of_eq ?_⟩) le_rfl
    rw [unProj_apply, unProj_apply, ← map_sub, (renH T (unE x).symm).norm_map]
  · refine (sqLe_comp_inj h3 unW_injective).mono (fun x => ⟨norm_nonneg _, le_of_eq ?_⟩) le_rfl
    rw [unProj_apply, (renH T (unE x).symm).norm_map]
  · refine (sqLe_comp_inj h4 unW_injective).mono (fun x => ⟨OG.out_nonneg _ _, ?_⟩) le_rfl
    unfold OG.out
    have e1 : Em.emb _ (unProj T I y x) = renK S ω (unE x).symm (Em.emb _ (y (unW x))) := by
      rw [unProj_apply, ← renK_emb Em hω]
    have e2 : adjRegUn B s C₃ ρ x = Clus.imgReg (unE x).symm (adjReg B s C₃ ρ (unW x)) := by
      rw [← imgReg_adjRegUn, imgReg_symm]
    rw [e1, e2, renK_KE, ← map_sub]
    exact renK_norm_le S ω (unE x).symm _

theorem relS_ne_eq {I : Idx} {x : (un I).W} {j : I.split.W} {n : ℕ} {o : Fin n → (un I).ι x} {t : Fin n → I.split.ι j} {l : Fin n → Pt}
    (h : relS I x j n o t l ≠ 0) : unW x = j := by
  by_contra hne
  unfold relS pullS Sym.diag at h
  rw [dite_eq_right hne] at h
  exact h rfl

theorem relS_self_eq {I : Idx} (x : (un I).W) (n : ℕ) (o : Fin n → (un I).ι x) (t : Fin n → I.split.ι (unW x)) (l : Fin n → Pt) :
    relS I x (unW x) n o t l = if t = unE x ∘ o ∧ Function.Surjective o then 1 else 0 := by
  change (Sym.diag fun _ _ _ _ => (1 : ℂ)) (unW x) (unW x) n (unE x ∘ o) t l = _
  rw [Spc.diag_self]
  have hiff : (unE x ∘ o = t ∧ Function.Surjective (unE x ∘ o)) ↔ (t = unE x ∘ o ∧ Function.Surjective o) := by
    refine and_congr eq_comm ⟨fun h i => ?_, (unE x).surjective.comp⟩
    obtain ⟨c, hc⟩ := h (unE x i)
    exact ⟨c, (unE x).injective hc⟩
  by_cases h : t = unE x ∘ o ∧ Function.Surjective o
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (hiff.1 h'), ite_eq_right h]

theorem tame_relS {I : Idx} {B : Reg I} {r s C₃ ρ : ℝ}
    (h : (r + C₃) * ρ ≤ Real.exp (3 * ρ ^ (1 / 100 : ℝ))) :
    Tame P r ρ (adjRegUn B s C₃ ρ) (relS I) := by
  refine ⟨fun j f => (ρ * (j.2.2 f).1, ρ * (j.2.2 f).2), fun x j n o t l _ h0 hin i => ?_⟩
  have hj := relS_ne_eq h0
  subst hj
  have h1 := h0
  rw [relS_self_eq] at h1
  have ht : t = unE x ∘ o := by
    by_contra hne
    exact h1 (ite_eq_right fun h2 => hne h2.1)
  have hti : t i = unE x (o i) := congrFun ht i
  obtain ⟨p, hp1, hp2⟩ := hin i
  have hp_cell : dist p (gridPt ρ (x.2 (o i))) ≤ C₃ * ρ := hp1.1
  dsimp only
  rw [hti]
  change dist (toPlane (l i).2.2) (gridPt ρ (x.2 (o i))) ≤ _
  refine (dist_triangle _ p _).trans ((add_le_add hp2 hp_cell).trans ?_)
  linarith only [h]

set_option maxHeartbeats 800000 in
/-- **On uncut components, `S_ρ⁺` agrees with `(oneS Z ρ I).adj` composed with `unProj`.** -/
theorem back_un_eq (𝒞 : Calculus Em P) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r) :
    ∃ (D L₀ : ℝ), 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (y : T.Fam I.split) (Y' q : ℝ), 0 ≤ Y' → Y' ≤ P.Y →
        (∀ j, j ∉ Set.range (unW (I := I)) → y j = 0) →
        IsState Em r ρ Y' q (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) y →
          ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y -
            𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj (unProj T I y)‖ ≤ D * q * ρ ^ (-(1 / 2 : ℝ)) := by
  have _ := hC₃
  obtain ⟨K, h_one⟩ := exists_one_consts hZ
  obtain ⟨L_fs, hfs⟩ := op_finsum 𝒞 K
  obtain ⟨L_cp, hcp⟩ := 𝒞.component K
  obtain ⟨C_rel, L_rel, hrel⟩ := 𝒞.relabel K r hr 1
  obtain ⟨C_nm, L_nm, hnorm⟩ := 𝒞.norm_le K
  obtain ⟨C_reg, L_reg, hreg⟩ := 𝒞.region K r hr 1
  obtain ⟨C_cmp, L_cmp, hcomp⟩ := 𝒞.comp K r hr
  obtain ⟨L_e1, _, he1⟩ := exists_scale_le_exp (|C₃| + |𝒞.r₀| + 2)
  obtain ⟨L_sc, hsc_cell⟩ := exists_scale_cell (5 * 𝒞.r₀)
  obtain ⟨L_rm, hrm3, hroom⟩ := exists_room 1
  obtain ⟨L_abs, _, habs⟩ := exists_absorb (|K 0| + |C_nm| + 1) r hr
  obtain ⟨L_asy, hasy⟩ := eventually_atTop.1
    ((Spc.asy_neg 0 1 hr (show (0 : ℝ) < 1 / 20 by norm_num)).and
      (Spc.asy_neg 0 1 (show 0 < r / 2 by positivity) (show (0 : ℝ) < 1 / 20 by norm_num)))
  let M_c : ℝ := 2 * |C_rel| + 1
  let D₁ : ℝ := 3 * M_c
  let D : ℝ := |C_reg| + (|K 0| + |C_nm| + 1) * D₁ + |C_cmp|
  let L₀ : ℝ := max (max L_rm (max L_fs L_cp))
    (max (max L_rel L_nm) (max (max L_reg L_cmp) (max (max L_e1 L_sc) (max L_abs L_asy))))
  refine ⟨D, L₀, by positivity, hrm3.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun ρ hρ I B X hB hX y Y' q hY' hYY hy0 hy => ?_⟩
  have aL := (le_max_left _ _).trans hρ
  have aR := (le_max_right _ _).trans hρ
  have hρrm : L_rm ≤ ρ := (le_max_left _ _).trans aL
  have hρfs : L_fs ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans aL
  have hρcp : L_cp ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans aL
  have hρrel : L_rel ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans aR
  have hρnm : L_nm ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans aR
  have aRR := (le_max_right _ _).trans aR
  have hρreg : L_reg ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans aRR
  have hρcmp : L_cmp ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans aRR
  have hρe1 : L_e1 ≤ ρ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans aRR
  have hρsc : L_sc ≤ ρ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans aRR
  have hρabs : L_abs ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans aRR
  have hρasy : L_asy ≤ ρ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans aRR
  have hρ3 : 3 ≤ ρ := hrm3.trans hρrm
  have hρ1 : 1 ≤ ρ := by linarith only [hρ3]
  have hρ0 : 0 < ρ := by linarith only [hρ3]
  have hq0 : 0 ≤ q := (norm_nonneg y).trans hy.norm
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, hZ.sep, hZ.c_le]
  set B_adj : Reg I.split := adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  set B_wide : Reg I.split := adjReg B (4 * (𝒞.r₀ * ρ)) (C₃ + 2) ρ
  set B_un : Reg (un I) := adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  have he_bound := he1 ρ hρe1
  have h100_nonneg : 0 ≤ ρ ^ (1 / 100 : ℝ) := Real.rpow_nonneg hρ0.le _
  have hC₃_le : C₃ ≤ |C₃| + |𝒞.r₀| + 2 := by linarith [le_abs_self C₃, abs_nonneg 𝒞.r₀]
  have hC₃2_le : C₃ + 2 ≤ |C₃| + |𝒞.r₀| + 2 := by linarith [le_abs_self C₃, abs_nonneg 𝒞.r₀]
  have hrC₃_le : 𝒞.r₀ + C₃ ≤ |C₃| + |𝒞.r₀| + 2 := by linarith [le_abs_self C₃, le_abs_self 𝒞.r₀]
  have hcellB : IsCell ρ B := hB.isCell (hX.trans (by
    have := (hroom ρ hρrm).2.1
    have h4 : 0 ≤ ρ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hρ0.le _
    linarith only [this, h4]))
  have hcell_un : IsCell ρ B_un := isCell_adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ
    ((mul_le_mul_of_nonneg_right hC₃_le hρ0.le).trans
      (he_bound.trans (Real.exp_le_exp.2 (by linarith only [h100_nonneg]))))
  have hcell_adj : IsCell ρ B_adj :=
    (isCell_splitReg (L₁ := ρ) (L := ρ) (C₃ := C₃) (I := I)
      ((mul_le_mul_of_nonneg_right hC₃_le hρ0.le).trans
        (he_bound.trans (Real.exp_le_exp.2 (by linarith only [h100_nonneg]))))).mono fun _ => Set.inter_subset_left
  have hcell_wide : IsCell ρ B_wide :=
    (isCell_splitReg (L₁ := ρ) (L := ρ) (C₃ := C₃ + 2) (I := I)
      ((mul_le_mul_of_nonneg_right hC₃2_le hρ0.le).trans
        (he_bound.trans (Real.exp_le_exp.2 (by linarith only [h100_nonneg]))))).mono fun _ => Set.inter_subset_left
  have htame_rel : Tame P 𝒞.r₀ ρ B_un (relS I) := tame_relS
    ((mul_le_mul_of_nonneg_right hrC₃_le hρ0.le).trans
      (he_bound.trans (Real.exp_le_exp.2 (by linarith only [h100_nonneg]))))
  have hsc5 := hsc_cell ρ hρsc
  have htame_wide : Tame P 𝒞.r₀ ρ B_wide (Z.splitSym ρ I).adj :=
    tame_adj (s := 4 * (𝒞.r₀ * ρ)) (fun _ _ _ _ _ _ h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩)
      B hcellB (by linarith only [hsc5]) B_wide fun _ => Set.inter_subset_right
  have htame_adj : Tame P 𝒞.r₀ ρ B_adj (Z.splitSym ρ I).adj :=
    tame_adj (s := 2 * (𝒞.r₀ * ρ)) (fun _ _ _ _ _ _ h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩)
      B hcellB (by
        have : 0 ≤ 𝒞.r₀ * ρ := mul_nonneg hr0.le hρ0.le
        linarith only [hsc5, this]) B_adj fun _ => Set.inter_subset_right
  have hone_ρ := h_one ρ ρ I hρ1 le_rfl
  have hsym_sp_adj : IsSym P K ρ 1 (Z.splitSym ρ I).adj := hone_ρ.2.1
  have hsym_rel : IsSym P K ρ 1 (relS I) := hone_ρ.2.2.2.2.1
  set u : T.Fam (un I) := unProj T I y
  have hu : IsState Em r ρ Y' q B_un u := unProj_isState hω hy
  -- Step 1: ‖op ρ B_un (relS I) u - y‖ ≤ D₁ * q * ρ ^ (-1)
  have hstep1 : ‖𝒞.op ρ B_un (relS I) u - y‖ ≤ D₁ * q * ρ ^ (-(1 : ℝ)) := by
    obtain ⟨hu_occ, ⟨uE, huE1, huE2⟩, hu_norm, hu_out⟩ := (OG.isState_iff Em).1 hu
    set E : ℝ := Real.exp (r * ρ ^ (1 / 20 : ℝ))
    set E_inv : ℝ := Real.exp (-(r * ρ ^ (1 / 20 : ℝ)))
    have hEE : E * E_inv = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hEinv0 : 0 ≤ E_inv := (Real.exp_pos _).le
    let eF : (un I).W → ℝ := fun x => ‖u x - T.occ (uE x)‖
    let oF : (un I).W → ℝ := fun x => OG.out (B_un x) (Em.emb _ (u x))
    let qF : (un I).W → ℝ := fun x => ‖u x‖ + E * eF x + E * oF x
    have heF_sq : OG.SqLe (fun x => E * eF x) q := by
      refine (huE2.smul hE0).mono (fun x => ⟨mul_nonneg hE0 (norm_nonneg _), ?_⟩)
        (by rw [← mul_assoc, mul_comm E q, mul_assoc, hEE, mul_one])
      refine mul_le_mul_of_nonneg_left ?_ hE0
      have e1 : u x - T.occ (uE x) = T.occ (u x - uE x) := by rw [map_sub, hu_occ x]
      change ‖u x - T.occ (uE x)‖ ≤ _
      rw [e1]; exact norm_occ_le _
    have hoF_sq : OG.SqLe (fun x => E * oF x) q :=
      (hu_out.smul hE0).mono (fun x => ⟨mul_nonneg hE0 (OG.out_nonneg _ _), le_rfl⟩)
        (by rw [← mul_assoc, mul_comm E q, mul_assoc, hEE, mul_one])
    have hqF_sq : OG.SqLe qF (3 * q) :=
      ((hu_norm.add heF_sq).add hoF_sq).mono
        (fun x => ⟨add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hE0 (norm_nonneg _)))
          (mul_nonneg hE0 (OG.out_nonneg _ _)), le_rfl⟩) (by linarith only)
    set d : T.Fam I.split := 𝒞.op ρ B_un (relS I) u - y
    have hd_out : ∀ j, j ∉ Set.range (unW (I := I)) → d j = 0 := fun j hj => by
      change 𝒞.op ρ B_un (relS I) u j - y j = 0
      rw [hy0 j hj, sub_zero,
        hfs ρ hρfs B_un (relS I) 1 hsym_rel hcell_un htame_rel j u ∅
          (fun x _ => Or.inr fun n o t l => by_contra fun h0 => hj ⟨x, relS_ne_eq h0⟩),
        Finset.sum_empty]
    have hEinv_le : E_inv ≤ ρ ^ (-(1 : ℝ)) := by
      have h1 := (hasy ρ hρasy).1
      rwa [Real.rpow_zero, one_mul] at h1
    have habs_le : (|K 0| + |C_nm| + 1) * E_inv ≤ ρ ^ (-(1 : ℝ)) := by
      refine (habs ρ hρabs).trans ?_
      have h1 := (hasy ρ hρasy).2
      rwa [Real.rpow_zero, one_mul] at h1
    have hdec : ρ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by have := P.δ_pos; linarith only [this])
    have hd_in : ∀ x : (un I).W, ‖d (unW x)‖ ≤ M_c * ρ ^ (-(1 : ℝ)) * qF x := fun x => by
      change ‖𝒞.op ρ B_un (relS I) u (unW x) - y (unW x)‖ ≤ _
      have hop_x : 𝒞.op ρ B_un (relS I) u (unW x) =
          𝒞.op ρ (I := Idx.single ((un I).ι x)) (J := Idx.single (I.split.ι (unW x)))
            (fun _ => B_un x) ((relS I).component x (unW x))
            (T.famSingle (Idx.single ((un I).ι x)) () (u x)) () := by
        rw [hfs ρ hρfs B_un (relS I) 1 hsym_rel hcell_un htame_rel (unW x) u {x} (fun x' hx' => Or.inr fun n o t l =>
          by_contra fun h0 => hx' (Finset.mem_singleton.2 (unW_injective (relS_ne_eq h0)))),
          Finset.sum_singleton,
          hcp ρ hρcp B_un (relS I) 1 x (unW x) (u x) hsym_rel hcell_un htame_rel]
      set Ψx := (relS I).component x (unW x)
      set vx := T.famSingle (Idx.single ((un I).ι x)) () (u x)
      have hvx_ap : (vx () : T.HH ((un I).ι x)) = u x := by
        classical
        exact lp.single_apply_self (E := fun w : (Idx.single ((un I).ι x)).W => T.HH ((Idx.single ((un I).ι x)).ι w)) 2 () (u x)
      have hsym_x : IsSym P K ρ 1 Ψx := isSym_comp_single hsym_rel x (unW x)
      have hcell_x : IsCell (I := Idx.single ((un I).ι x)) ρ (fun _ => B_un x) := fun _ => hcell_un x
      have hqFx0 : 0 ≤ qF x :=
        add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hE0 (norm_nonneg _))) (mul_nonneg hE0 (OG.out_nonneg _ _))
      by_cases hcard : Fintype.card ((un I).ι x) * P.m ≤ 2 * P.Y
      · set uEx_occ : T.HH ((un I).ι x) := T.occ (ι := (un I).ι x) (uE x)
        set vEx := T.famSingle (Idx.single ((un I).ι x)) () uEx_occ
        have hvEx_ap : (vEx () : T.HH ((un I).ι x)) = uEx_occ := by
          classical
          exact lp.single_apply_self (E := fun w : (Idx.single ((un I).ι x)).W => T.HH ((Idx.single ((un I).ι x)).ι w)) 2 () uEx_occ
        have hvx_st : IsState Em r ρ Y' (qF x) (I := Idx.single ((un I).ι x)) (fun _ => B_un x) vx := by
          refine (OG.isState_iff Em).2 ⟨fun ⟨⟩ => ?_, ⟨vEx, fun ⟨⟩ => ?_, ?_⟩, ?_, ?_⟩
          · change T.occ (ι := (un I).ι x) (vx ()) = vx ()
            rw [hvx_ap]; exact hu_occ x
          · change EnergiesIn (T.stepH ((un I).ι x)) (Set.Iic Y') (vEx ())
            rw [hvEx_ap]; exact Steps.occ_energies (huE1 x)
          · refine sqLe_single (norm_nonneg _) ?_
            rw [hvx_ap, hvEx_ap]
            have e1 : eF x = (E * eF x) * E_inv := by rw [mul_comm E, mul_assoc, hEE, mul_one]
            have e2 : E * eF x ≤ qF x := by
              have a1 : 0 ≤ ‖u x‖ := norm_nonneg _
              have a2 : 0 ≤ E * oF x := mul_nonneg hE0 (OG.out_nonneg _ _)
              dsimp only [qF]; linarith only [a1, a2]
            change eF x ≤ _
            rw [e1]; exact mul_le_mul_of_nonneg_right e2 hEinv0
          · refine sqLe_single (norm_nonneg _) ?_
            rw [hvx_ap]
            have a1 : 0 ≤ E * eF x := mul_nonneg hE0 (norm_nonneg _)
            have a2 : 0 ≤ E * oF x := mul_nonneg hE0 (OG.out_nonneg _ _)
            exact le_add_of_le_of_nonneg (le_add_of_nonneg_right a1) a2
          · refine sqLe_single (by
                change 0 ≤ OG.out (B_un x) (Em.emb ((un I).ι x) (vx ()))
                exact OG.out_nonneg _ _) ?_
            change OG.out (B_un x) (Em.emb ((un I).ι x) (vx ())) ≤ _
            rw [hvx_ap]
            have e1 : oF x = (E * oF x) * E_inv := by rw [mul_comm E, mul_assoc, hEE, mul_one]
            have e2 : E * oF x ≤ qF x := by
              have a1 : 0 ≤ ‖u x‖ := norm_nonneg _
              have a2 : 0 ≤ E * eF x := mul_nonneg hE0 (norm_nonneg _)
              dsimp only [qF]; linarith only [a1, a2]
            change oF x ≤ _
            rw [e1]; exact mul_le_mul_of_nonneg_right e2 hEinv0
        have k1 := hrel ρ hρrel ((un I).ι x) (I.split.ι (unW x)) (unE x) Ψx 1 (B_un x) vx Y' (qF x)
          hsym_x hcell_x hYY hvx_st (fun p₁ _ p₂ _ hne heq => absurd ((unE x).injective heq) hne)
          hcard (unE x).surjective (fun n o t l _ _ => relS_self_eq x n o t l)
        rw [hvx_ap, Kread_equiv, Nat.cast_one] at k1
        have hy_emb : Em.emb _ (y (unW x)) = renK S ω (unE x) (Em.emb _ (u x)) := by
          have e1 : renH T (unE x) (u x) = y (unW x) := by
            dsimp only [u]; rw [unProj_apply, renH_symm]
          rw [← e1, renK_emb Em hω]
        have k2 : ‖renK S ω (unE x) (S.KE ω (nbhd (𝒞.r₀ * ρ) (B_un x)) (Em.emb _ (u x))) - Em.emb _ (y (unW x))‖ ≤
            ρ ^ (-(1 : ℝ)) * qF x := by
          rw [hy_emb, norm_sub_rev, ← map_sub]
          have hsub0 : B_un x ⊆ nbhd (𝒞.r₀ * ρ) (B_un x) := fun p hp => ⟨p.2, hp, by rw [dist_self]; positivity⟩
          have ho_le : oF x ≤ ρ ^ (-(1 : ℝ)) * qF x := by
            have e1 : oF x = (E * oF x) * E_inv := by rw [mul_comm E, mul_assoc, hEE, mul_one]
            have e2 : E * oF x ≤ qF x := by
              have a1 : 0 ≤ ‖u x‖ := norm_nonneg _
              have a2 : 0 ≤ E * eF x := mul_nonneg hE0 (norm_nonneg _)
              dsimp only [qF]; linarith only [a1, a2]
            rw [e1, mul_comm (ρ ^ (-(1 : ℝ)))]
            exact mul_le_mul e2 hEinv_le hEinv0 hqFx0
          exact (renK_norm_le S ω (unE x) _).trans ((norm_sub_KE_le hsub0 _).trans ho_le)
        have hemb_op : Em.emb (I.split.ι (unW x)) (𝒞.op ρ B_un (relS I) u (unW x)) =
            Em.emb (I.split.ι (unW x)) (𝒞.op ρ (fun _ => B_un x) Ψx vx ()) :=
          congrArg (Em.emb (I.split.ι (unW x))) hop_x
        rw [← (Em.emb (I.split.ι (unW x))).norm_map, map_sub, hemb_op]
        refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k1 k2).trans ?_)
        have hCrel : C_rel * (1 + 1) ≤ 2 * |C_rel| := by linarith [le_abs_self C_rel]
        have hp0 : 0 ≤ ρ ^ (-(1 : ℝ)) := Real.rpow_nonneg hρ0.le _
        calc C_rel * (1 + 1) * qF x * ρ ^ (-(1 : ℝ)) + ρ ^ (-(1 : ℝ)) * qF x
            ≤ 2 * |C_rel| * qF x * ρ ^ (-(1 : ℝ)) + ρ ^ (-(1 : ℝ)) * qF x :=
              add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrel hqFx0) hp0) le_rfl
          _ = M_c * ρ ^ (-(1 : ℝ)) * qF x := by simp only [M_c]; ring
      · have hPY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
        have hlt : Y' < Fintype.card ((un I).ι x) * T.m := by
          have h1 : 2 * P.Y < Fintype.card ((un I).ι x) * P.m := not_le.1 hcard
          rw [← hm]; linarith only [hYY, hPY0, h1]
        have hocc0 : T.occ (uE x) = 0 :=
          Steps.eq_zero_of_energies (occ_idem (uE x)) (Steps.occ_energies (huE1 x)) hlt
        have hu_le : ‖u x‖ ≤ qF x * E_inv := by
          have e1 : ‖u x‖ = eF x := by dsimp only [eF]; rw [hocc0, sub_zero]
          have e2 : eF x = (E * eF x) * E_inv := by rw [mul_comm E, mul_assoc, hEE, mul_one]
          have e3 : E * eF x ≤ qF x := by
            have a1 : 0 ≤ ‖u x‖ := norm_nonneg _
            have a2 : 0 ≤ E * oF x := mul_nonneg hE0 (OG.out_nonneg _ _)
            dsimp only [qF]; linarith only [a1, a2]
          rw [e1, e2]; exact mul_le_mul_of_nonneg_right e3 hEinv0
        have hnm_x := hnorm ρ hρnm _ _ Ψx 1 (|K 0| * 1) (fun _ => B_un x)
          hsym_x hcell_x (tame_comp_single htame_rel x (unW x)) hsym_x.supLE
        have hop_bd : ‖𝒞.op ρ (fun _ => B_un x) Ψx‖ ≤ |K 0| + |C_nm| := by
          refine hnm_x.trans ?_
          have a1 : C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| := by
            calc C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| * ρ ^ (-(P.δ / 4)) :=
                  mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hρ0.le _)
              _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec (abs_nonneg _)
              _ = |C_nm| := mul_one _
          linarith only [a1]
        have hw_bd : ‖𝒞.op ρ B_un (relS I) u (unW x)‖ ≤ (|K 0| + |C_nm|) * ‖u x‖ := by
          set w_op := 𝒞.op ρ (fun _ => B_un x) Ψx vx
          have a0 : ‖𝒞.op ρ B_un (relS I) u (unW x)‖ = ‖(w_op () : T.HH (I.split.ι (unW x)))‖ :=
            congrArg (fun z : T.HH (I.split.ι (unW x)) => ‖z‖) hop_x
          have a1 : ‖(w_op () : T.HH (I.split.ι (unW x)))‖ ≤ ‖w_op‖ := by
            have hsq : ‖(w_op () : T.HH (I.split.ι (unW x)))‖ ^ 2 ≤ ‖w_op‖ ^ 2 :=
              (Finset.single_le_sum (f := fun w => ‖w_op w‖ ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_singleton_self ())).trans ((OG.sqLe_norm w_op).2 {()})
            exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
          have a2 : ‖vx‖ = ‖u x‖ := (T.famSingle (Idx.single ((un I).ι x)) ()).norm_map (u x)
          rw [a0]
          exact a1.trans ((ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [a2]; exact mul_le_mul_of_nonneg_right hop_bd (norm_nonneg _)))
        have hy_bd : ‖y (unW x)‖ = ‖u x‖ := by
          have e1 : renH T (unE x) (u x) = y (unW x) := by dsimp only [u]; rw [unProj_apply, renH_symm]
          rw [← e1, (renH T (unE x)).norm_map]
        refine (norm_sub_le _ _).trans ((add_le_add hw_bd (le_of_eq hy_bd)).trans ?_)
        calc (|K 0| + |C_nm|) * ‖u x‖ + ‖u x‖
            = (|K 0| + |C_nm| + 1) * ‖u x‖ := by ring
          _ ≤ (|K 0| + |C_nm| + 1) * (qF x * E_inv) := mul_le_mul_of_nonneg_left hu_le (by positivity)
          _ = ((|K 0| + |C_nm| + 1) * E_inv) * qF x := by ring
          _ ≤ ρ ^ (-(1 : ℝ)) * qF x := mul_le_mul_of_nonneg_right habs_le hqFx0
          _ ≤ M_c * ρ ^ (-(1 : ℝ)) * qF x := by
              have hMc1 : 1 ≤ M_c := by simp only [M_c]; linarith [abs_nonneg C_rel]
              calc ρ ^ (-(1 : ℝ)) * qF x = 1 * (ρ ^ (-(1 : ℝ)) * qF x) := (one_mul _).symm
                _ ≤ M_c * (ρ ^ (-(1 : ℝ)) * qF x) := mul_le_mul_of_nonneg_right hMc1 (by positivity)
                _ = M_c * ρ ^ (-(1 : ℝ)) * qF x := by ring
    classical
    set α : ℝ := M_c * ρ ^ (-(1 : ℝ))
    have hα0 : 0 ≤ α := by positivity
    have hαq : OG.SqLe (fun x => α * qF x) (α * (3 * q)) := hqF_sq.smul hα0
    have hd_sq : OG.SqLe (fun j => ‖d j‖) (α * (3 * q)) := ⟨hαq.1, fun s => by
      let s' : Finset I.split.W := s.filter fun j => j ∈ Set.range (unW (I := I))
      have heq_sum : ∑ j ∈ s, ‖d j‖ ^ 2 = ∑ j ∈ s', ‖d j‖ ^ 2 := by
        refine (Finset.sum_subset (s.filter_subset fun j => j ∈ Set.range (unW (I := I))) fun j hjs hjns => ?_).symm
        have hnr : j ∉ Set.range (unW (I := I)) := fun hr => hjns (Finset.mem_filter.2 ⟨hjs, hr⟩)
        rw [hd_out j hnr, norm_zero, zero_pow two_ne_zero]
      rw [heq_sum, ← Finset.sum_coe_sort s']
      let g : s' → (un I).W := fun j => (Finset.mem_filter.1 j.2).2.choose
      have hg : ∀ j : s', unW (g j) = j.1 := fun j => (Finset.mem_filter.1 j.2).2.choose_spec
      have hginj : Function.Injective g := fun j₁ j₂ h =>
        Subtype.ext ((hg j₁).symm.trans ((congrArg unW h).trans (hg j₂)))
      have hmap := hαq.2 ((Finset.univ : Finset s').map ⟨g, hginj⟩)
      rw [Finset.sum_map] at hmap
      calc ∑ j : s', ‖d j.1‖ ^ 2
          = ∑ j : s', ‖d (unW (g j))‖ ^ 2 := Finset.sum_congr rfl fun j _ => by rw [hg j]
        _ ≤ ∑ j : s', (α * qF (g j)) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hd_in (g j)) 2
        _ ≤ (α * (3 * q)) ^ 2 := hmap⟩
    refine (OG.norm_le_of_sqLe hd_sq).trans (le_of_eq ?_)
    simp only [α, D₁]; ring
  -- Step 2: Widen B_adj to B_wide and compose with relS I
  have hy_wide : IsState Em r ρ Y' q B_wide y := by
    refine hy.widen (fun j => ?_) hy.norm le_rfl
    rintro ⟨f, p⟩ ⟨hp1, p', hp'1, hp'2⟩
    have hp1_d : dist p (ρ * (j.2.2 f).1, ρ * (j.2.2 f).2) ≤ C₃ * ρ := hp1
    refine ⟨hp1_d.trans (by linarith only [hρ0]), p', hp'1, hp'2.trans ?_⟩
    have : 0 ≤ 𝒞.r₀ * ρ := mul_nonneg hr0.le hρ0.le
    linarith only [this]
  have hstep2a := hreg ρ hρreg I.split I (Z.splitSym ρ I).adj 1 B_adj B_wide y Y' q
    hsym_sp_adj hcell_adj hcell_wide htame_adj htame_wide hYY hy hy_wide
  rw [Nat.cast_one] at hstep2a
  have hnorm_wide : ‖𝒞.op ρ B_wide (Z.splitSym ρ I).adj‖ ≤ |K 0| + |C_nm| + 1 := by
    have h1 := hnorm ρ hρnm I.split I (Z.splitSym ρ I).adj 1 (|K 0| * 1) B_wide
      hsym_sp_adj hcell_wide htame_wide hsym_sp_adj.supLE
    have hdec : ρ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by have := P.δ_pos; linarith only [this])
    have a1 : C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| := by
      calc C_nm * 1 * ρ ^ (-(P.δ / 4)) ≤ |C_nm| * ρ ^ (-(P.δ / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_nm]) (Real.rpow_nonneg hρ0.le _)
        _ ≤ |C_nm| * 1 := mul_le_mul_of_nonneg_left hdec (abs_nonneg _)
        _ = |C_nm| := mul_one _
    linarith only [h1, a1]
  have hstep2b : ‖𝒞.op ρ B_wide (Z.splitSym ρ I).adj y - 𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u)‖ ≤
      (|K 0| + |C_nm| + 1) * D₁ * q * ρ ^ (-(1 : ℝ)) := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u - y)‖
        ≤ (|K 0| + |C_nm| + 1) * ‖𝒞.op ρ B_un (relS I) u - y‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm_wide (norm_nonneg _))
      _ ≤ (|K 0| + |C_nm| + 1) * (D₁ * q * ρ ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (|K 0| + |C_nm| + 1) * D₁ * q * ρ ^ (-(1 : ℝ)) := by ring
  have hstep2c := hcomp ρ hρcmp (un I) I.split I (relS I) (Z.splitSym ρ I).adj 1 1 B_un B_wide u Y' q
    hsym_rel hsym_sp_adj hcell_un hcell_wide hYY hu
    (fun x j n o t l _ h0 hin i => by
      have hj := relS_ne_eq h0
      subst hj
      have h1 := h0
      rw [relS_self_eq] at h1
      have ht : t = unE x ∘ o := by
        by_contra hne
        exact h1 (ite_eq_right fun h2 => hne h2.1)
      have hti : t i = unE x (o i) := congrFun ht i
      rintro ⟨f, p⟩ ⟨p₀, hp₀1, hp₀2⟩
      have hf : f = t i := congrArg Prod.fst (Set.mem_singleton_iff.1 hp₀1)
      have hp0_eq : p₀ = toPlane (l i).2.2 := congrArg Prod.snd (Set.mem_singleton_iff.1 hp₀1)
      subst hf; subst hp0_eq
      obtain ⟨p₁, ⟨hp₁_cell, p₂, hp₂_B, hp₁₂⟩, hp₀₁⟩ := hin i
      have hp₁_d : dist p₁ (gridPt ρ (x.2 (o i))) ≤ C₃ * ρ := hp₁_cell
      dsimp only at hp₀2 hp₀₁ hp₁₂
      refine ⟨?_, p₂, ?_, ?_⟩
      · change dist p (ρ * ((unW x).2.2 (t i)).1, ρ * ((unW x).2.2 (t i)).2) ≤ (C₃ + 2) * ρ
        rw [hti]
        change dist p (gridPt ρ (x.2 (o i))) ≤ (C₃ + 2) * ρ
        refine (dist_triangle4 p (toPlane (l i).2.2) p₁ _).trans ?_
        have h_r : 𝒞.r₀ * ρ ≤ ρ := by nlinarith only [hr1, hρ0]
        linarith only [hp₀2, hp₀₁, hp₁_d, h_r]
      · have hf1 : (t i).1 = o i := by rw [hti]; rfl
        change ((t i).1, p₂) ∈ B x.1
        rw [hf1]; exact hp₂_B
      · exact (dist_triangle4 p (toPlane (l i).2.2) p₁ p₂).trans (by linarith only [hp₀2, hp₀₁, hp₁₂]))
    htame_wide
  rw [adj_comp_relS Z ρ I] at hstep2c
  have hp_le : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
  have hp0 : 0 ≤ ρ ^ (-(1 : ℝ)) := Real.rpow_nonneg hρ0.le _
  have hp20 : 0 ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ0.le _
  have htri : ‖𝒞.op ρ B_adj (Z.splitSym ρ I).adj y - 𝒞.op ρ B_un (oneS Z ρ I).adj u‖ ≤
      ‖𝒞.op ρ B_adj (Z.splitSym ρ I).adj y - 𝒞.op ρ B_wide (Z.splitSym ρ I).adj y‖ +
      ‖𝒞.op ρ B_wide (Z.splitSym ρ I).adj y - 𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u)‖ +
      ‖𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u) - 𝒞.op ρ B_un (oneS Z ρ I).adj u‖ := by
    have e : 𝒞.op ρ B_adj (Z.splitSym ρ I).adj y - 𝒞.op ρ B_un (oneS Z ρ I).adj u =
        (𝒞.op ρ B_adj (Z.splitSym ρ I).adj y - 𝒞.op ρ B_wide (Z.splitSym ρ I).adj y) +
        (𝒞.op ρ B_wide (Z.splitSym ρ I).adj y - 𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u)) +
        (𝒞.op ρ B_wide (Z.splitSym ρ I).adj (𝒞.op ρ B_un (relS I) u) - 𝒞.op ρ B_un (oneS Z ρ I).adj u) := by abel
    rw [e]; exact norm_add₃_le
  refine htri.trans ((add_le_add (add_le_add hstep2a hstep2b) hstep2c).trans ?_)
  have s1 : C_reg * 1 * q * ρ ^ (-(1 : ℝ)) ≤ |C_reg| * q * ρ ^ (-(1 / 2 : ℝ)) := by
    calc C_reg * 1 * q * ρ ^ (-(1 : ℝ)) ≤ |C_reg| * q * ρ ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_reg]) hq0) hp0
      _ ≤ |C_reg| * q * ρ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hp_le (by positivity)
  have s2 : (|K 0| + |C_nm| + 1) * D₁ * q * ρ ^ (-(1 : ℝ)) ≤ (|K 0| + |C_nm| + 1) * D₁ * q * ρ ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hp_le (by positivity)
  have s3 : C_cmp * 1 * 1 * q * ρ ^ (-(1 / 2 : ℝ)) ≤ |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cmp]) hq0) hp20
  calc _ ≤ |C_reg| * q * ρ ^ (-(1 / 2 : ℝ)) + (|K 0| + |C_nm| + 1) * D₁ * q * ρ ^ (-(1 / 2 : ℝ)) +
        |C_cmp| * q * ρ ^ (-(1 / 2 : ℝ)) := add_le_add (add_le_add s1 s2) s3
    _ = D * q * ρ ^ (-(1 / 2 : ℝ)) := by simp only [D]; ring

/-! ### 4. Recursive GLUE for exponentially many cells -/

/-- **GLUE for exponentially many cells**: if `op ρ (adjRegUn ...) (Sym.diag (fd Z ρ I)) U ≈ atomF G`, then
`op ρ (adjRegUn ...) (oneS Z ρ I).adj U ≈ ∑_{a ∈ N} atomF G`. Proved by recursion on the radius `X ≤ ρ ^ (D ^ (k + 1))`. -/
theorem exists_glue_exp (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r)
    {Y₁ b Λ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ) (hb : b ≤ 3 / 4 * P.Y) (K₂ : ℝ) (hK₂ : 1 ≤ K₂) :
    ∃ (Cg L₀ : ℝ), 0 ≤ Cg ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      ∀ (U : T.Fam (un I)) (Y' q η : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y → 0 ≤ η →
        IsState Em r ρ Y' q (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U →
        (∀ w, ((N w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ))) →
        (∀ w, ∀ a ∈ N w, cellB K₂ ρ a ⊆ nbhd ((K₂ + 3) * ρ) (B w)) →
        (∀ w a, a ∉ N w → G ⟨w, a⟩ = 0) →
        ‖G‖ ≤ q →
        IsSum N (atomF Em hφ K₂ ρ I G) F →
        ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U - atomF Em hφ K₂ ρ I G‖ ≤ η * q →
          ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (oneS Z ρ I).adj U - F‖ ≤
            Cg * (ρ ^ (P.δ / 100) * η + ρ ^ (-(P.δ / 16))) * q :=
  exists_glue_exp_core 𝒞 hIn hω hm hZ hC₃ hr hφ hb K₂ hK₂

/-! ### 5. The LE step at the intermediate scale `λ = ρ ^ (2 / 3)` -/

/-- **The LE step**: on a sum over polynomially many cells of side `λ = ρ ^ (2 / 3)`, the diagonal operator
`op ρ (adjRegUn ...) (Sym.diag (fd Z ρ I))` acts as multiplication by `psi Z ρ λ p a`, up to `ρ ^ (-(P.δ / 12))`. -/
theorem exists_le_step (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) {r : ℝ} (hr : 0 < r) (D_lam : ℕ) :
    ∃ (Cle L₀ : ℝ), 0 ≤ Cle ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ),
      InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
      let lam : ℝ := ρ ^ (2 / 3 : ℝ)
      ∀ (M : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ)) (Y : T.Fam (un (un I))) (U_un F_psi : T.Fam (un I)) (Y' q : ℝ),
        0 ≤ Y' → Y' ≤ 3 / 4 * P.Y →
        (∀ x, ((M x).card : ℝ) ≤ lam ^ D_lam) →
        (∀ x, ∀ a ∈ M x, cellB 2 lam a ⊆ nbhd (3 * lam) (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ x)) →
        IsState Em r lam Y' q (cellR 2 lam M) Y →
        (∀ x a, a ∉ M x → Y ⟨x, a⟩ = 0) →
        IsSum M Y U_un →
        IsState Em r lam Y' q (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) U_un →
        (∀ x, F_psi x = ∑ a ∈ M x, (psi Z ρ lam x.2 a : ℂ) • Y ⟨x, a⟩) →
        IsState Em r lam Y' q (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) F_psi →
          ‖𝒞.op ρ (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Sym.diag (fd Z ρ I)) U_un - F_psi‖ ≤
            Cle * q * ρ ^ (-(P.δ / 12)) := by
  obtain ⟨Cle, L₀, hCle, hL₀, hcore⟩ := exists_le_step_core 𝒞 hIn hω hm hZ hC₃ hr D_lam
  refine ⟨Cle, L₀, hCle, hL₀, fun ρ hρ I B _ _ _ =>
    hcore ρ hρ I (adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ) fun x => ⟨fun i => gridPt ρ (x.2 i), fun _ hy => hy.1⟩⟩

end

end IsingCompleteness.Fin6.Tight
