-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalUncutSteps2

/-!
# Step (3) for `uncut_localized`: inductive step `ρ :: σ₁ :: rest'` via `λ = ρ ^ (2 / 3)`

Part 3 of the proof of `uncut_localized`:
- `IsState.change_scale`: transferring a state across `(c, L) → (c', L')` when `c' * L' ^ (1 / 20) ≤ c * L ^ (1 / 20)`.
- `roundLam`, `exists_psi_lip`: rounding `σ`-cells to `λ`-cells and Lipschitz estimate on `psi`.
- `exists_pull_un_atoms`: pulling an `atomF` sum on `I.split` back along `unProj` to `un I`.
- `exists_lam_grouping`: grouping `σ`-atoms on `un I` into `λ`-cell fiber sums `Y` for `exists_le_step`, and comparing `F_psi` with `F_psi_σ`.
- `exists_rho_regroup`: approximating `F_psi_σ` by `ρ`-atoms (under `hφ₂`) for `exists_glue_exp_wide` and swapping sums into `(N_new, G_new, F_new)` with `‖G_new‖ ≤ ‖G_un‖`.
- `uncut_step_cons2`: the full inductive step `ρ :: σ₁ :: rest'`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter
open IsingCompleteness.Fin6.Tight

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Scale transfer for `IsState` -/

theorem IsState.change_scale {I : Idx} {c c' L L' Y' q : ℝ} {B : Reg I} {v : T.Fam I}
    (hv : IsState Em c L Y' q B v) (hle : c' * L' ^ (1 / 20 : ℝ) ≤ c * L ^ (1 / 20 : ℝ)) :
    IsState Em c' L' Y' q B v := by
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hexp : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q * Real.exp (-(c' * L' ^ (1 / 20 : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hle)) hq0
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := (OG.isState_iff Em).1 hv
  exact (OG.isState_iff Em).2 ⟨h1, ⟨u, hu, hvu.mono (fun _ => ⟨norm_nonneg _, le_rfl⟩) hexp⟩, h3,
    h4.mono (fun _ => ⟨OG.out_nonneg _ _, le_rfl⟩) hexp⟩

/-! ### Bounds and Lipschitz continuity for `psi` and `roundLam` -/

theorem psi_abs_le_one (Z : Cut) (ρ lam : ℝ) {ι : Type} [Fintype ι] (p a : ι → ℤ × ℤ) :
    |psi Z ρ lam p a| ≤ 1 := by
  classical
  have h := psi_sq_sum Z ρ lam a {p}
  rw [Finset.sum_singleton] at h
  by_contra hlt
  have ha : 1 < |psi Z ρ lam p a| := not_le.1 hlt
  nlinarith [sq_abs (psi Z ρ lam p a)]

theorem window_abs_le_one (Z : Cut) (x : Graf.V2) : |Z.ϖ x| ≤ 1 := by
  have h := sum_le_hasSum {(0 : ℤ × ℤ)} (fun _ _ => sq_nonneg _) (hasSum_window Z x)
  rw [Finset.sum_singleton] at h
  have h0 : x - ptZ (0 : ℤ × ℤ) = x := by
    ext j
    fin_cases j <;> simp [ptZ]
  rw [h0] at h
  by_contra hlt
  have ha : 1 < |Z.ϖ x| := not_le.1 hlt
  nlinarith [sq_abs (Z.ϖ x)]

theorem psi_ne_zero_dist {Z : Cut} {ρ σ : ℝ} (hρ : 0 < ρ) {ι : Type} [Fintype ι] {p z : ι → ℤ × ℤ}
    (h : psi Z ρ σ p z ≠ 0) (i : ι) : dist (gridPt σ (z i)) (gridPt ρ (p i)) ≤ 2 * ρ := by
  have hf : Z.ϖ ((σ / ρ) • ptZ (z i) - ptZ (p i)) ≠ 0 := fun h0 =>
    h (by unfold psi; exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, (0 : Fin 1)⟩ : Σ _ : ι, Fin 1)) h0)
  have hlt : ‖(σ / ρ) • ptZ (z i) - ptZ (p i)‖ < 2 := not_le.1 fun hge => hf (Z.support _ hge)
  have e1 : toPlane (σ • ptZ (z i)) = gridPt σ (z i) := by simp [toPlane, ptZ, gridPt]
  have e2 : toPlane (ρ • ptZ (p i)) = gridPt ρ (p i) := by simp [toPlane, ptZ, gridPt]
  have e3 : σ • ptZ (z i) - ρ • ptZ (p i) = ρ • ((σ / ρ) • ptZ (z i) - ptZ (p i)) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hρ.ne']
  rw [← e1, ← e2]
  refine (dist_toPlane_le _ _).trans ?_
  rw [e3, norm_smul, Real.norm_of_nonneg hρ.le]
  nlinarith [hlt.le]

/-- Rounding a `σ`-lattice tuple to the nearest `lam`-lattice tuple below. -/
noncomputable def roundLam (σ lam : ℝ) {ι : Type} (z : ι → ℤ × ℤ) : ι → ℤ × ℤ :=
  fun i => (⌊σ * (z i).1 / lam⌋, ⌊σ * (z i).2 / lam⌋)

theorem dist_roundLam_le {σ lam : ℝ} (hlam : 0 < lam) {ι : Type} (z : ι → ℤ × ℤ) (i : ι) :
    dist (gridPt σ (z i)) (gridPt lam (roundLam σ lam z i)) ≤ lam := by
  have hfl : ∀ t : ℝ, |t - lam * (⌊t / lam⌋ : ℝ)| ≤ lam := fun t => by
    have h1 := (le_div_iff₀ hlam).1 (Int.floor_le (t / lam))
    have h2 := (div_le_iff₀ hlam).1 (Int.lt_floor_add_one (t / lam)).le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  unfold gridPt roundLam
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (hfl _) (hfl _)

theorem abs_prod_le_one {α : Type*} (s : Finset α) (u : α → ℝ) (hu : ∀ i ∈ s, |u i| ≤ 1) :
    |∏ i ∈ s, u i| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_mul (hu i (Finset.mem_insert_self i s))
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem prod_sub_prod_le {α : Type*} (s : Finset α) (u v : α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hv : ∀ i ∈ s, |v i| ≤ 1) (huv : ∀ i ∈ s, |u i - v i| ≤ δ) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ s.card * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have e : u i * ∏ j ∈ s, u j - v i * ∏ j ∈ s, v j =
        (u i - v i) * ∏ j ∈ s, u j + v i * (∏ j ∈ s, u j - ∏ j ∈ s, v j) := by ring
    rw [e]
    have hpu : |∏ j ∈ s, u j| ≤ 1 := abs_prod_le_one s u fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hp1 : |(u i - v i) * ∏ j ∈ s, u j| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul (huv i (Finset.mem_insert_self i s)) hpu (abs_nonneg _) hδ).trans (by rw [mul_one])
    have hp2 : |v i * (∏ j ∈ s, u j - ∏ j ∈ s, v j)| ≤ s.card * δ := by
      rw [abs_mul]
      exact (mul_le_mul (hv i (Finset.mem_insert_self i s))
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
            (fun j hj => hv j (Finset.mem_insert_of_mem hj))
            (fun j hj => huv j (Finset.mem_insert_of_mem hj)))
        (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq ?_)
    push_cast; ring

theorem exists_psi_lip (Z : Cut) (k₀ : ℕ) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ {ρ lam σ : ℝ}, 0 < ρ → 0 < lam →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ k₀ → ∀ (p z : ι → ℤ × ℤ),
        |psi Z ρ lam p (roundLam σ lam z) - psi Z ρ σ p z| ≤ C_lip * (lam / ρ) := by
  obtain ⟨V, hV⟩ := exists_DB_of_support Z.smooth Z.support
  have hϖ_lip : ∀ x y : Graf.V2, |Z.ϖ x - Z.ϖ y| ≤ |V 1| * ‖x - y‖ := fun x y => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (f := Z.ϖ)
      (fun w _ => (hV w).1.differentiableAt (by simp))
      (fun w _ => (Virial.db_fderiv (hV w)).val.trans (le_abs_self _))
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    rwa [Real.norm_eq_abs] at h
  refine ⟨2 * (k₀ : ℝ) * |V 1|, by positivity, fun {ρ lam σ} hρ hlam {ι} _ hk p z => ?_⟩
  unfold psi
  have hterm : ∀ f : (Σ _ : ι, Fin 1),
      |Z.ϖ ((lam / ρ) • ptZ (roundLam σ lam z f.1) - ptZ (p f.1)) -
        Z.ϖ ((σ / ρ) • ptZ (z f.1) - ptZ (p f.1))| ≤ |V 1| * (2 * (lam / ρ)) := fun f => by
    refine (hϖ_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have e1 : ((lam / ρ) • ptZ (roundLam σ lam z f.1) - ptZ (p f.1)) - ((σ / ρ) • ptZ (z f.1) - ptZ (p f.1)) =
        ρ⁻¹ • (lam • ptZ (roundLam σ lam z f.1) - σ • ptZ (z f.1)) := by
      rw [sub_sub_sub_cancel_right, smul_sub, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    have e2 : toPlane (lam • ptZ (roundLam σ lam z f.1)) = gridPt lam (roundLam σ lam z f.1) := by simp [toPlane, ptZ, gridPt]
    have e3 : toPlane (σ • ptZ (z f.1)) = gridPt σ (z f.1) := by simp [toPlane, ptZ, gridPt]
    rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    have hnd := norm_le_two_dist (lam • ptZ (roundLam σ lam z f.1)) (σ • ptZ (z f.1))
    rw [e2, e3, dist_comm] at hnd
    have hd2 : ‖lam • ptZ (roundLam σ lam z f.1) - σ • ptZ (z f.1)‖ ≤ 2 * lam :=
      hnd.trans (mul_le_mul_of_nonneg_left (dist_roundLam_le hlam z f.1) zero_le_two)
    calc ρ⁻¹ * ‖lam • ptZ (roundLam σ lam z f.1) - σ • ptZ (z f.1)‖
        ≤ ρ⁻¹ * (2 * lam) := mul_le_mul_of_nonneg_left hd2 (inv_nonneg.2 hρ.le)
      _ = 2 * (lam / ρ) := by ring
  have h1 := prod_sub_prod_le (Finset.univ : Finset (Σ _ : ι, Fin 1))
    (fun f => Z.ϖ ((lam / ρ) • ptZ (roundLam σ lam z f.1) - ptZ (p f.1)))
    (fun f => Z.ϖ ((σ / ρ) • ptZ (z f.1) - ptZ (p f.1)))
    (by positivity : 0 ≤ |V 1| * (2 * (lam / ρ)))
    (fun _ _ => window_abs_le_one Z _) (fun _ _ => window_abs_le_one Z _) (fun f _ => hterm f)
  have hcard : (Finset.univ : Finset (Σ _ : ι, Fin 1)).card ≤ k₀ := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simpa using hk
  calc _ ≤ ((Finset.univ : Finset (Σ _ : ι, Fin 1)).card : ℝ) * (|V 1| * (2 * (lam / ρ))) := h1
    _ ≤ (k₀ : ℝ) * (|V 1| * (2 * (lam / ρ))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 2 * (k₀ : ℝ) * |V 1| * (lam / ρ) := by ring

/-! ### Pulling an `atomF` sum on `I.split` back along `unProj` -/

/-- Reindexing lattice tuples from `I.split.ι (unW x)` to `I.ι x.1`. -/
def unZ {I : Idx} (x : (un I).W) : (I.split.ι (unW x) → ℤ × ℤ) ≃ (I.ι x.1 → ℤ × ℤ) where
  toFun u i := u (unE x i)
  invFun z f := z ((unE x).symm f)
  left_inv u := funext fun f => congrArg u ((unE x).apply_symm_apply f)
  right_inv z := funext fun i => congrArg z ((unE x).symm_apply_apply i)

theorem exists_pull_un_atoms (hω : (ω : Filter ℕ) ≤ atTop)
    {Y₁ b Λ K σ : ℝ} {φ : ℝ → ℝ} (hφ : Cutoff T Y₁ b Λ φ)
    {I : Idx} (N_rest : ∀ y : I.split.W, Finset (I.split.ι y → ℤ × ℤ))
    (G_rest : KFam S ω (un I.split)) (F_rest : T.Fam I.split)
    (hF_rest : IsSum N_rest (atomF Em hφ K σ I.split G_rest) F_rest) :
    let N_un : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ) := fun x => (N_rest (unW x)).map (unZ x).toEmbedding
    let U_un : T.Fam (un I) := Tight.unProj T I (compP T I.split (fun y => y ∈ Set.range unW) F_rest)
    ∃ G_un : KFam S ω (un (un I)),
      (∀ x z, z ∉ N_un x → G_un ⟨x, z⟩ = 0) ∧
      ‖G_un‖ ≤ ‖G_rest‖ ∧
      IsSum N_un (atomF Em hφ K σ (un I) G_un) U_un := by
  classical
  intro N_un U_un
  let g_fn : ∀ xz : (un (un I)).W, S.KK ω (I.ι xz.1.1) := fun xz =>
    if xz.2 ∈ N_un xz.1 then renK S ω (unE xz.1).symm (G_rest ⟨unW xz.1, (unZ xz.1).symm xz.2⟩) else 0
  let f_inj : (un (un I)).W ↪ (un I.split).W :=
    ⟨fun xz => ⟨unW xz.1, (unZ xz.1).symm xz.2⟩, fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := unW_injective h1
      obtain rfl := (unZ x₁).symm.injective (eq_of_heq h2)
      rfl⟩
  have hg_sq : OG.SqLe (fun xz => ‖g_fn xz‖) ‖G_rest‖ := by
    refine ⟨norm_nonneg G_rest, fun s => ?_⟩
    have hle : ∀ xz : (un (un I)).W, ‖g_fn xz‖ ^ 2 ≤ ‖G_rest (f_inj xz)‖ ^ 2 := fun xz => by
      simp only [g_fn]
      split_ifs
      · exact pow_le_pow_left₀ (norm_nonneg _) (renK_norm_le S ω (unE xz.1).symm _) 2
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    refine (Finset.sum_le_sum fun xz _ => hle xz).trans ?_
    have hs := (OG.sqLe_norm G_rest).2 (s.map f_inj)
    rwa [Finset.sum_map] at hs
  obtain ⟨G_un, hGun⟩ := OG.exists_fam g_fn hg_sq
  refine ⟨G_un, fun x z hz => by rw [hGun ⟨x, z⟩]; simp [g_fn, hz],
    OG.norm_le_of_sqLe (hg_sq.mono (fun xz => ⟨norm_nonneg _, by rw [hGun xz]⟩) le_rfl), fun x => ?_⟩
  change U_un x = ∑ z ∈ N_un x, atom Em φ K σ z (G_un ⟨x, z⟩)
  have hU : U_un x = renH T (unE x).symm (F_rest (unW x)) := by
    simp only [U_un, unProj_apply]
    rw [compP_pos ⟨x, rfl⟩]
  rw [hU, hF_rest (unW x)]
  change renH T (unE x).symm (∑ u ∈ N_rest (unW x), atom Em φ K σ u (G_rest ⟨unW x, u⟩)) = _
  rw [map_sum]
  simp only [N_un, Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_mem : unZ x u ∈ N_un x := Finset.mem_map.2 ⟨u, hu, rfl⟩
  simp only [Equiv.coe_toEmbedding]
  rw [hGun ⟨x, unZ x u⟩]
  simp only [g_fn, hu_mem, ↓reduceIte]
  exact (renH_atom (K := K) (R := σ) Em hω hφ (unE x).symm u (G_rest ⟨unW x, u⟩)).trans
    (congrArg (fun t => atom Em φ K σ (unZ x u) (renK S ω (unE x).symm (G_rest ⟨unW x, t⟩)))
      ((unZ x).symm_apply_apply u)).symm

/-! ### Grouping `σ`-atoms into `λ`-cells and comparing `psi(λ)` with `psi(σ)` -/

set_option maxHeartbeats 600000 in
theorem exists_lam_grouping {Z : Cut} {Y₁ b₁ Λ₁ K σ ρ lam A_bes C_lip : ℝ} {φ₁ : ℝ → ℝ}
    (hφ₁ : Cutoff T Y₁ b₁ Λ₁ φ₁) (hA_bes : 0 ≤ A_bes)
    (hbes : ∀ (ι : Type) [Fintype ι] (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
      ‖∑ u ∈ N, atom Em φ₁ K σ u (g u)‖ ^ 2 ≤ A_bes * ∑ u ∈ N, ‖g u‖ ^ 2)
    (hClip0 : 0 ≤ C_lip)
    (hlip : ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ maxF P → ∀ (p z : ι → ℤ × ℤ),
      |psi Z ρ lam p (roundLam σ lam z) - psi Z ρ σ p z| ≤ C_lip * (lam / ρ))
    (hρ0 : 0 < ρ) (hlam0 : 0 < lam)
    {I : Idx} (N_un : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ))
    (G_un : KFam S ω (un (un I))) (U_un : T.Fam (un I))
    (hNun_k : ∀ x, (N_un x).Nonempty → Nonempty (I.ι x.1) ∧ Fintype.card (I.ι x.1) ≤ maxF P)
    (hGun0 : ∀ x z, z ∉ N_un x → G_un ⟨x, z⟩ = 0)
    (hU_sum : IsSum N_un (atomF Em hφ₁ K σ (un I) G_un) U_un) :
    let M_lam : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ) := fun x => (N_un x).image (roundLam σ lam)
    let N_fib : ∀ xa : (un (un I)).W, Finset (I.ι xa.1.1 → ℤ × ℤ) := fun xa =>
      if xa.2 ∈ M_lam xa.1 then (N_un xa.1).filter (fun z => roundLam σ lam z = xa.2) else ∅
    ∃ (G_fib : KFam S ω (un (un (un I)))) (Y : T.Fam (un (un I)))
      (G_psi_lam G_psi_σ : KFam S ω (un (un I))) (F_psi F_psi_σ : T.Fam (un I)),
        ‖G_fib‖ ≤ ‖G_un‖ ∧
        IsSum N_fib (atomF Em hφ₁ K σ (un (un I)) G_fib) Y ∧
        ‖Y‖ ≤ Real.sqrt A_bes * ‖G_un‖ ∧
        (∀ x a, a ∉ M_lam x → Y ⟨x, a⟩ = 0) ∧
        IsSum M_lam Y U_un ∧
        ‖G_psi_lam‖ ≤ ‖G_un‖ ∧
        IsSum N_un (atomF Em hφ₁ K σ (un I) G_psi_lam) F_psi ∧
        ‖F_psi‖ ≤ Real.sqrt A_bes * ‖G_un‖ ∧
        (∀ x, F_psi x = ∑ a ∈ M_lam x, (psi Z ρ lam x.2 a : ℂ) • Y ⟨x, a⟩) ∧
        (∀ x z, G_psi_σ ⟨x, z⟩ = (psi Z ρ σ x.2 z : ℂ) • G_un ⟨x, z⟩) ∧
        ‖G_psi_σ‖ ≤ ‖G_un‖ ∧
        IsSum N_un (atomF Em hφ₁ K σ (un I) G_psi_σ) F_psi_σ ∧
        ‖F_psi_σ‖ ≤ Real.sqrt A_bes * ‖G_un‖ ∧
        ‖F_psi - F_psi_σ‖ ≤ Real.sqrt A_bes * C_lip * (lam / ρ) * ‖G_un‖ := by
  classical
  intro M_lam N_fib
  -- 1. Fiber family `G_fib` and `Y`
  let g_fib : ∀ w : (un (un (un I))).W, S.KK ω (I.ι w.1.1.1) := fun w =>
    if w.2 ∈ N_fib w.1 then G_un ⟨w.1.1, w.2⟩ else 0
  let e_fib : (un (un I)).W ↪ (un (un (un I))).W :=
    ⟨fun xz => ⟨⟨xz.1, roundLam σ lam xz.2⟩, xz.2⟩, fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 h1
      obtain rfl := eq_of_heq h2
      rfl⟩
  have hfib_sq : OG.SqLe (fun w => ‖g_fib w‖) ‖G_un‖ := by
    refine ⟨norm_nonneg G_un, fun s => ?_⟩
    let T_s : Finset (un (un I)).W := s.image fun w => ⟨w.1.1, w.2⟩
    have h0 : ∀ w ∈ s, w ∉ T_s.map e_fib → ‖g_fib w‖ ^ 2 = 0 := fun ⟨⟨x, a⟩, z⟩ hws hwn => by
      have hz : z ∉ N_fib ⟨x, a⟩ := fun hzf => hwn (Finset.mem_map.2 ⟨⟨x, z⟩, Finset.mem_image_of_mem _ hws, by
        by_cases ha : a ∈ M_lam x
        · simp only [N_fib, ha, ↓reduceIte, Finset.mem_filter] at hzf
          change (⟨⟨x, roundLam σ lam z⟩, z⟩ : (un (un (un I))).W) = ⟨⟨x, a⟩, z⟩
          rw [hzf.2]
        · simp only [N_fib, ha, ↓reduceIte, Finset.notMem_empty] at hzf⟩)
      simp only [g_fib, hz, ↓reduceIte, norm_zero, sq, mul_zero]
    calc ∑ w ∈ s, ‖g_fib w‖ ^ 2
        = ∑ w ∈ s with w ∈ T_s.map e_fib, ‖g_fib w‖ ^ 2 :=
            (Finset.sum_filter_of_ne fun w hws hne => by_contra fun hn => hne (h0 w hws hn)).symm
      _ ≤ ∑ w ∈ T_s.map e_fib, ‖g_fib w‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.1 h).2) fun _ _ _ => sq_nonneg _
      _ = ∑ u ∈ T_s, ‖g_fib (e_fib u)‖ ^ 2 := Finset.sum_map _ _ _
      _ ≤ ∑ u ∈ T_s, ‖G_un u‖ ^ 2 := Finset.sum_le_sum fun ⟨x, z⟩ _ => by
            change ‖if z ∈ N_fib ⟨x, roundLam σ lam z⟩ then G_un ⟨x, z⟩ else 0‖ ^ 2 ≤ ‖G_un ⟨x, z⟩‖ ^ 2
            split_ifs
            · exact le_rfl
            · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      _ ≤ ‖G_un‖ ^ 2 := (OG.sqLe_norm G_un).2 T_s
  obtain ⟨G_fib, hGfib⟩ := OG.exists_fam g_fib hfib_sq
  have hGfib_norm : ‖G_fib‖ ≤ ‖G_un‖ :=
    OG.norm_le_of_sqLe (hfib_sq.mono (fun w => ⟨norm_nonneg _, by rw [hGfib w]⟩) le_rfl)
  obtain ⟨Y, hY_sum, hY_norm⟩ := exists_sum Em hφ₁ hA_bes hbes N_fib G_fib
  have hY0 : ∀ x a, a ∉ M_lam x → Y ⟨x, a⟩ = 0 := fun x a ha => by
    rw [hY_sum ⟨x, a⟩]
    have hem : N_fib ⟨x, a⟩ = ∅ := by simp [N_fib, ha]
    rw [hem, Finset.sum_empty]
  have hYU : IsSum M_lam Y U_un := fun x => by
    rw [hU_sum x]
    change ∑ z ∈ N_un x, atom Em φ₁ K σ z (G_un ⟨x, z⟩) = ∑ a ∈ M_lam x, Y ⟨x, a⟩
    have e1 : ∀ a ∈ M_lam x, Y ⟨x, a⟩ =
        ∑ z ∈ (N_un x).filter (fun z => roundLam σ lam z = a), atom Em φ₁ K σ z (G_un ⟨x, z⟩) := fun a ha => by
      rw [hY_sum ⟨x, a⟩]
      change ∑ z ∈ N_fib ⟨x, a⟩, atom Em φ₁ K σ z (G_fib ⟨⟨x, a⟩, z⟩) = _
      have heq_f : N_fib ⟨x, a⟩ = (N_un x).filter (fun z => roundLam σ lam z = a) := by simp [N_fib, ha]
      refine Finset.sum_congr heq_f fun z hz => ?_
      have hzf : z ∈ N_fib ⟨x, a⟩ := heq_f ▸ hz
      rw [hGfib ⟨⟨x, a⟩, z⟩]; simp [g_fib, hzf]
    exact (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _).symm.trans
      (Finset.sum_congr rfl e1).symm
  -- 2. `G_psi_lam`, `F_psi`, `G_psi_σ`, `F_psi_σ`
  obtain ⟨G_psi_lam, hGpl_apply, hGpl_norm⟩ : ∃ G_psi_lam : KFam S ω (un (un I)),
      (∀ x z, G_psi_lam ⟨x, z⟩ = (psi Z ρ lam x.2 (roundLam σ lam z) : ℂ) • G_un ⟨x, z⟩) ∧
      ‖G_psi_lam‖ ≤ ‖G_un‖ := by
    let G0 : KFam S ω (un (un I)) :=
      lp.mapCLM 2 (fun xz : (un (un I)).W => (psi Z ρ lam xz.1.2 (roundLam σ lam xz.2) : ℂ) • ContinuousLinearMap.id ℂ (S.KK ω (I.ι xz.1.1)))
        zero_le_one (fun xz => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (psi_abs_le_one Z ρ lam xz.1.2 (roundLam σ lam xz.2)) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans (by rw [mul_one])) G_un
    exact ⟨G0, fun _ _ => rfl,
      (ContinuousLinearMap.le_of_opNorm_le _ (lp.norm_mapCLM_le _ _ _ _) G_un).trans (by rw [one_mul])⟩
  obtain ⟨F_psi, hFpsi_sum, hFpsi_norm⟩ := exists_sum Em hφ₁ hA_bes hbes N_un G_psi_lam
  have hFpsi_Y : ∀ x, F_psi x = ∑ a ∈ M_lam x, (psi Z ρ lam x.2 a : ℂ) • Y ⟨x, a⟩ := fun x => by
    rw [hFpsi_sum x]
    change ∑ z ∈ N_un x, atom Em φ₁ K σ z (G_psi_lam ⟨x, z⟩) = _
    rw [← Finset.sum_fiberwise_of_maps_to (s := N_un x) (t := M_lam x) (g := roundLam σ lam)
      (fun z hz => Finset.mem_image_of_mem _ hz)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hY_sum ⟨x, a⟩]
    change _ = (psi Z ρ lam x.2 a : ℂ) • ∑ z ∈ N_fib ⟨x, a⟩, atom Em φ₁ K σ z (G_fib ⟨⟨x, a⟩, z⟩)
    rw [Finset.smul_sum]
    have heq_f : (N_un x).filter (fun z => roundLam σ lam z = a) = N_fib ⟨x, a⟩ := by simp [N_fib, ha]
    refine Finset.sum_congr heq_f fun z hz => ?_
    have hz_eq : roundLam σ lam z = a := by
      have : z ∈ (N_un x).filter (fun z => roundLam σ lam z = a) := heq_f.symm ▸ hz
      exact (Finset.mem_filter.1 this).2
    rw [hGpl_apply, hz_eq, map_smul, hGfib ⟨⟨x, a⟩, z⟩]
    simp [g_fib, hz]
  obtain ⟨G_psi_σ, hGps_apply, hGps_norm⟩ : ∃ G_psi_σ : KFam S ω (un (un I)),
      (∀ x z, G_psi_σ ⟨x, z⟩ = (psi Z ρ σ x.2 z : ℂ) • G_un ⟨x, z⟩) ∧
      ‖G_psi_σ‖ ≤ ‖G_un‖ := by
    let G0 : KFam S ω (un (un I)) :=
      lp.mapCLM 2 (fun xz : (un (un I)).W => (psi Z ρ σ xz.1.2 xz.2 : ℂ) • ContinuousLinearMap.id ℂ (S.KK ω (I.ι xz.1.1)))
        zero_le_one (fun xz => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (psi_abs_le_one Z ρ σ xz.1.2 xz.2) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans (by rw [mul_one])) G_un
    exact ⟨G0, fun _ _ => rfl,
      (ContinuousLinearMap.le_of_opNorm_le _ (lp.norm_mapCLM_le _ _ _ _) G_un).trans (by rw [one_mul])⟩
  obtain ⟨F_psi_σ, hFpsis_sum, hFpsis_norm⟩ := exists_sum Em hφ₁ hA_bes hbes N_un G_psi_σ
  -- 3. Lipschitz difference `‖F_psi - F_psi_σ‖`
  have hdiff : ‖F_psi - F_psi_σ‖ ≤ Real.sqrt A_bes * C_lip * (lam / ρ) * ‖G_un‖ := by
    set δ_lip : ℝ := C_lip * (lam / ρ)
    have hδ0 : 0 ≤ δ_lip := by positivity
    have hGdiff_le : ‖G_psi_lam - G_psi_σ‖ ≤ δ_lip * ‖G_un‖ := by
      refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
      have hpt : ∀ u : (un (un I)).W, ‖(G_psi_lam - G_psi_σ) u‖ ^ 2 ≤ δ_lip ^ 2 * ‖G_un u‖ ^ 2 := fun ⟨x, z⟩ => by
        change ‖G_psi_lam ⟨x, z⟩ - G_psi_σ ⟨x, z⟩‖ ^ 2 ≤ _
        by_cases hz : z ∈ N_un x
        · have hk : Fintype.card (I.ι x.1) ≤ maxF P := (hNun_k x ⟨z, hz⟩).2
          have h1 : ‖G_psi_lam ⟨x, z⟩ - G_psi_σ ⟨x, z⟩‖ ≤ δ_lip * ‖G_un ⟨x, z⟩‖ := by
            rw [hGpl_apply, hGps_apply, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hlip hk x.2 z) (norm_nonneg _)
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
        · rw [hGpl_apply, hGps_apply, hGun0 x z hz, smul_zero, smul_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
      rw [← Finset.mul_sum, mul_pow δ_lip ‖G_un‖]
      exact mul_le_mul_of_nonneg_left ((OG.sqLe_norm G_un).2 s) (sq_nonneg δ_lip)
    obtain ⟨F_diff, hFd_sum, hFd_norm⟩ := exists_sum Em hφ₁ hA_bes hbes N_un (G_psi_lam - G_psi_σ)
    have hFd_eq : F_psi - F_psi_σ = F_diff := lp.ext (funext fun x => by
      change F_psi x - F_psi_σ x = F_diff x
      rw [hFpsi_sum x, hFpsis_sum x, hFd_sum x, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [map_sub]; rfl)
    rw [hFd_eq]
    calc ‖F_diff‖ ≤ Real.sqrt A_bes * ‖G_psi_lam - G_psi_σ‖ := hFd_norm
      _ ≤ Real.sqrt A_bes * (δ_lip * ‖G_un‖) := mul_le_mul_of_nonneg_left hGdiff_le (Real.sqrt_nonneg _)
      _ = Real.sqrt A_bes * C_lip * (lam / ρ) * ‖G_un‖ := by simp only [δ_lip]; ring
  exact ⟨G_fib, Y, G_psi_lam, G_psi_σ, F_psi, F_psi_σ,
    hGfib_norm, hY_sum, hY_norm.trans (mul_le_mul_of_nonneg_left hGfib_norm (Real.sqrt_nonneg _)),
    hY0, hYU, hGpl_norm, hFpsi_sum, hFpsi_norm.trans (mul_le_mul_of_nonneg_left hGpl_norm (Real.sqrt_nonneg _)),
    hFpsi_Y, hGps_apply, hGps_norm, hFpsis_sum,
    hFpsis_norm.trans (mul_le_mul_of_nonneg_left hGps_norm (Real.sqrt_nonneg _)), hdiff⟩

/-! ### `ρ`-atom approximation of `F_psi_σ` and sum-swap into `(N_new, G_new, F_new)` -/

set_option maxHeartbeats 600000 in
theorem exists_rho_regroup {Z : Cut} {b₁ Λ₁ b₂ Λ₂ C₃ σ ρ A_bes A_bes2 : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) (hb₁58 : b₁ ≤ 5 / 8 * P.Y)
    (hφ₂ : Cutoff T (5 / 8 * P.Y) b₂ Λ₂ φ₂)
    (hA_bes : 0 ≤ A_bes)
    (hbes1 : ∀ (ι : Type) [Fintype ι] (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
      ‖∑ u ∈ N, atom Em φ₁ C₃ σ u (g u)‖ ^ 2 ≤ A_bes * ∑ u ∈ N, ‖g u‖ ^ 2)
    (hA_bes2 : 0 ≤ A_bes2)
    (hbes2 : ∀ (ι : Type) [Fintype ι] (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
      ‖∑ u ∈ N, atom Em φ₂ C₃ ρ u (g u)‖ ^ 2 ≤ A_bes2 * ∑ u ∈ N, ‖g u‖ ^ 2)
    (htail : ∀ (ι : Type) [Fintype ι] (u : ι → ℤ × ℤ) (g : S.KK ω ι),
      ‖Em.emb ι (atom Em φ₁ C₃ σ u g) - S.KE ω (nbhd (ρ ^ (1 / 2 : ℝ)) (cellB C₃ σ u)) (Em.emb ι (atom Em φ₁ C₃ σ u g))‖ ≤
        Real.exp (-(ρ ^ (1 / 10 : ℝ))) * ‖g‖)
    (hρ0 : 0 < ρ) (hC₃4 : 4 ≤ C₃) (hrad_σρ : ρ ^ (1 / 2 : ℝ) + C₃ * σ ≤ ρ)
    {I : Idx} (N_un : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ))
    (G_un G_psi_σ : KFam S ω (un (un I))) (F_psi_σ : T.Fam (un I))
    (N_ρ : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ))
    (hNρ_complete : ∀ w p, p ∉ N_ρ w → N_un ⟨w, p⟩ = ∅)
    (hNρ_ne : ∀ w, (N_ρ w).Nonempty → Nonempty (I.ι w))
    (hNρ_card : ∀ w, ((N_ρ w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)))
    (hNun_card : ∀ x, ((N_un x).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)))
    (hGun0 : ∀ x z, z ∉ N_un x → G_un ⟨x, z⟩ = 0)
    (hGps_apply : ∀ x z, G_psi_σ ⟨x, z⟩ = (psi Z ρ σ x.2 z : ℂ) • G_un ⟨x, z⟩)
    (hFpsis_sum : IsSum N_un (atomF Em hφ₁ C₃ σ (un I) G_psi_σ) F_psi_σ) :
    let N_new : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) := fun w => (N_ρ w).biUnion fun p => N_un ⟨w, p⟩
    ∃ (G_ρ : KFam S ω (un I)) (F_ρ : T.Fam I) (G_new : KFam S ω (un I)) (F_new : T.Fam I),
      (∀ w p, p ∉ N_ρ w → G_ρ ⟨w, p⟩ = 0) ∧
      ‖G_ρ‖ ≤ ‖F_psi_σ‖ ∧
      IsSum N_ρ (atomF Em hφ₂ C₃ ρ I G_ρ) F_ρ ∧
      (∀ w z, z ∉ N_new w → G_new ⟨w, z⟩ = 0) ∧
      ‖G_new‖ ≤ ‖G_un‖ ∧
      IsSum N_new (atomF Em hφ₁ C₃ σ I G_new) F_new ∧
      ‖F_psi_σ - atomF Em hφ₂ C₃ ρ I G_ρ‖ ≤ Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖ ∧
      ‖F_ρ - F_new‖ ≤ Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖ := by
  classical
  intro N_new
  -- 1. `G_ρ` and `F_ρ`
  have hFpsis0 : ∀ w p, p ∉ N_ρ w → F_psi_σ ⟨w, p⟩ = 0 := fun w p hp => by
    rw [hFpsis_sum ⟨w, p⟩, hNρ_complete w p hp, Finset.sum_empty]
  obtain ⟨G_ρ, hGρ_apply, hGρ_norm⟩ : ∃ G_ρ : KFam S ω (un I),
      (∀ x : (un I).W, G_ρ x = Em.emb (I.ι x.1) (F_psi_σ x)) ∧ ‖G_ρ‖ ≤ ‖F_psi_σ‖ := by
    let G0 : KFam S ω (un I) :=
      lp.mapCLM 2 (fun x : (un I).W => (Em.emb (I.ι x.1)).toContinuousLinearMap)
        zero_le_one (fun x => (Em.emb (I.ι x.1)).norm_toContinuousLinearMap_le) F_psi_σ
    exact ⟨G0, fun _ => rfl,
      (ContinuousLinearMap.le_of_opNorm_le _ (lp.norm_mapCLM_le _ _ _ _) F_psi_σ).trans (by rw [one_mul])⟩
  have hGρ0 : ∀ w p, p ∉ N_ρ w → G_ρ ⟨w, p⟩ = 0 := fun w p hp => by
    rw [hGρ_apply, hFpsis0 w p hp, map_zero]
  obtain ⟨F_ρ, hFρ_sum, -⟩ := exists_sum Em hφ₂ hA_bes2 hbes2 N_ρ G_ρ
  -- 2. Pointwise `ρ`-atom error `‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)‖`
  set t10 : ℝ := Real.exp (-(ρ ^ (1 / 10 : ℝ)))
  have hpt_err : ∀ w p, ‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)‖ ^ 2 ≤
      Real.exp (ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ z ∈ N_un ⟨w, p⟩, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 := fun w p => by
    by_cases hp : p ∈ N_ρ w
    · have hne : Nonempty (I.ι w) := hNρ_ne w ⟨p, hp⟩
      have hocc : T.Occupied (F_psi_σ ⟨w, p⟩) := by
        rw [hFpsis_sum ⟨w, p⟩]
        change T.occ (∑ z ∈ N_un ⟨w, p⟩, atom Em φ₁ C₃ σ z (G_psi_σ ⟨⟨w, p⟩, z⟩)) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun z _ => atom_occupied Em z _
      have hen : EnergiesIn (T.stepH (I.ι w)) (Set.Iic (5 / 8 * P.Y)) (F_psi_σ ⟨w, p⟩) := by
        refine Spc.energiesIn_mono (Set.Iic_subset_Iic.2 hb₁58) ?_
        rw [hFpsis_sum ⟨w, p⟩]
        intro g hg h0
        change cfc g (T.stepH (I.ι w)) (∑ z ∈ N_un ⟨w, p⟩, atom Em φ₁ C₃ σ z (G_psi_σ ⟨⟨w, p⟩, z⟩)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun z _ => atom_energies Em hφ₁ z _ g hg h0
      rw [hGρ_apply]
      have hap := atom_approx_one (Em := Em) hφ₂ hne p (subset_rfl : cellB C₃ ρ p ⊆ cellB C₃ ρ p) hocc hen
      rw [sub_self, norm_zero, mul_zero, zero_add] at hap
      have hout : ‖Em.emb _ (F_psi_σ ⟨w, p⟩) - S.KE ω (cellB C₃ ρ p) (Em.emb _ (F_psi_σ ⟨w, p⟩))‖ ≤
          ∑ z ∈ N_un ⟨w, p⟩, t10 * ‖G_un ⟨⟨w, p⟩, z⟩‖ := by
        rw [hFpsis_sum ⟨w, p⟩]
        change ‖Em.emb _ (∑ z ∈ N_un ⟨w, p⟩, atom Em φ₁ C₃ σ z (G_psi_σ ⟨⟨w, p⟩, z⟩)) -
          S.KE ω (cellB C₃ ρ p) (Em.emb _ (∑ z ∈ N_un ⟨w, p⟩, atom Em φ₁ C₃ σ z (G_psi_σ ⟨⟨w, p⟩, z⟩)))‖ ≤ _
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        by_cases hpsi0 : psi Z ρ σ p z = 0
        · rw [hGps_apply, hpsi0, Complex.ofReal_zero, zero_smul, map_zero, map_zero, map_zero, sub_zero, norm_zero]
          positivity
        · have hsub : nbhd (ρ ^ (1 / 2 : ℝ)) (cellB C₃ σ z) ⊆ cellB C₃ ρ p := fun ⟨i, pt⟩ ⟨y₁, hy₁, hdy⟩ => by
            have d1 : dist y₁ (gridPt σ (z i)) ≤ C₃ * σ := hy₁
            have d2 : dist (gridPt σ (z i)) (gridPt ρ (p i)) ≤ 2 * ρ := psi_ne_zero_dist hρ0 hpsi0 i
            exact (dist_triangle4 pt y₁ (gridPt σ (z i)) _).trans ((add_le_add (add_le_add hdy d1) d2).trans
              (by nlinarith only [hrad_σρ, hC₃4, hρ0]))
          have ht := (norm_sub_KE_le hsub _).trans (htail (I.ι w) z (G_psi_σ ⟨⟨w, p⟩, z⟩))
          refine ht.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          rw [hGps_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (psi_abs_le_one Z ρ σ p z))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (N_un ⟨w, p⟩) (fun _ => (1 : ℝ)) (fun z => t10 * ‖G_un ⟨⟨w, p⟩, z⟩‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
      calc ‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (Em.emb _ (F_psi_σ ⟨w, p⟩))‖ ^ 2
          ≤ (∑ z ∈ N_un ⟨w, p⟩, t10 * ‖G_un ⟨⟨w, p⟩, z⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hap.trans hout) 2
        _ ≤ ((N_un ⟨w, p⟩).card : ℝ) * ∑ z ∈ N_un ⟨w, p⟩, t10 ^ 2 * ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 := hcs
        _ ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) * ∑ z ∈ N_un ⟨w, p⟩, t10 ^ 2 * ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hNun_card ⟨w, p⟩) (Finset.sum_nonneg fun _ _ => by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    · rw [hFpsis0 w p hp, hGρ0 w p hp, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
      positivity
  -- 3. `G_new` and `F_new`, plus sum-swap `∑ p ∈ N_ρ w, F_psi_σ ⟨w, p⟩ = F_new w`
  let h_term : ∀ (w : I.W) (z p : I.ι w → ℤ × ℤ), S.KK ω (I.ι w) := fun w z p =>
    (psi Z ρ σ p z : ℂ) • G_un ⟨⟨w, p⟩, z⟩
  let s_new : ∀ (w : I.W) (z : I.ι w → ℤ × ℤ), S.KK ω (I.ι w) := fun w z =>
    ∑ p ∈ N_ρ w, h_term w z p
  let g_new : ∀ wz : (un I).W, S.KK ω (I.ι wz.1) := fun ⟨w, z⟩ =>
    if z ∈ N_new w then s_new w z else 0
  have hgnew_sq : OG.SqLe (fun wz => ‖g_new wz‖) ‖G_un‖ := by
    refine ⟨norm_nonneg G_un, fun s => ?_⟩
    have hterm : ∀ wz : (un I).W, ‖g_new wz‖ ^ 2 ≤ ∑ p ∈ N_ρ wz.1, ‖G_un ⟨⟨wz.1, p⟩, wz.2⟩‖ ^ 2 := fun ⟨w, z⟩ => by
      simp only [g_new]
      split_ifs with hz
      · have h1 : ‖s_new w z‖ ≤ ∑ p ∈ N_ρ w, |psi Z ρ σ p z| * ‖G_un ⟨⟨w, p⟩, z⟩‖ := by
          refine (norm_sum_le (N_ρ w) (h_term w z)).trans (Finset.sum_le_sum fun p _ => ?_)
          change ‖(psi Z ρ σ p z : ℂ) • G_un ⟨⟨w, p⟩, z⟩‖ ≤ _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq (N_ρ w) (fun p => |psi Z ρ σ p z|) (fun p => ‖G_un ⟨⟨w, p⟩, z⟩‖)
        simp only [sq_abs] at h2
        calc ‖s_new w z‖ ^ 2
            ≤ (∑ p ∈ N_ρ w, |psi Z ρ σ p z| * ‖G_un ⟨⟨w, p⟩, z⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ (∑ p ∈ N_ρ w, psi Z ρ σ p z ^ 2) * ∑ p ∈ N_ρ w, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 := h2
          _ ≤ 1 * ∑ p ∈ N_ρ w, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (psi_sq_sum Z ρ σ z (N_ρ w)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = _ := one_mul _
      · rw [norm_zero, zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    let f_slice : ∀ wz : (un I).W, (I.ι wz.1 → ℤ × ℤ) ↪ (un (un I)).W := fun ⟨w, z⟩ =>
      ⟨fun p => ⟨⟨w, p⟩, z⟩, fun p₁ p₂ h => by
        obtain ⟨h1, _⟩ := Sigma.mk.inj_iff.1 h
        exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2⟩
    let T_s : Finset (un (un I)).W := s.biUnion fun wz => (N_ρ wz.1).map (f_slice wz)
    refine (Finset.sum_le_sum fun wz _ => hterm wz).trans ?_
    have hdisj : (s : Set (un I).W).PairwiseDisjoint (fun wz => (N_ρ wz.1).map (f_slice wz)) :=
      fun ⟨w₁, z₁⟩ _ ⟨w₂, z₂⟩ _ hne => Finset.disjoint_left.2 fun u hu₁ hu₂ => hne (by
        obtain ⟨p₁, -, rfl⟩ := Finset.mem_map.1 hu₁
        obtain ⟨p₂, -, h2⟩ := Finset.mem_map.1 hu₂
        obtain ⟨hw, hz⟩ := Sigma.mk.inj_iff.1 h2
        obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 hw
        obtain rfl := eq_of_heq hz
        rfl)
    have heq_bi : ∑ wz ∈ s, ∑ p ∈ N_ρ wz.1, ‖G_un ⟨⟨wz.1, p⟩, wz.2⟩‖ ^ 2 = ∑ u ∈ T_s, ‖G_un u‖ ^ 2 := by
      simp only [T_s, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun ⟨w, z⟩ _ =>
        (Finset.sum_map (N_ρ w) (f_slice ⟨w, z⟩) (fun u => ‖G_un u‖ ^ 2)).symm
    rw [heq_bi]
    exact (OG.sqLe_norm G_un).2 T_s
  obtain ⟨G_new, hGnew⟩ := OG.exists_fam g_new hgnew_sq
  have hGnew_norm : ‖G_new‖ ≤ ‖G_un‖ :=
    OG.norm_le_of_sqLe (hgnew_sq.mono (fun wz => ⟨norm_nonneg _, by rw [hGnew wz]⟩) le_rfl)
  obtain ⟨F_new, hFnew_sum, -⟩ := exists_sum Em hφ₁ hA_bes hbes1 N_new G_new
  have hFnew_eq : ∀ w, F_new w = ∑ p ∈ N_ρ w, F_psi_σ ⟨w, p⟩ := fun w => by
    rw [hFnew_sum w]
    change ∑ z ∈ N_new w, atom Em φ₁ C₃ σ z (G_new ⟨w, z⟩) = _
    have e1 : ∀ p ∈ N_ρ w, F_psi_σ ⟨w, p⟩ =
        ∑ z ∈ N_new w, atom Em φ₁ C₃ σ z (h_term w z p) := fun p hp => by
      rw [hFpsis_sum ⟨w, p⟩]
      change ∑ z ∈ N_un ⟨w, p⟩, atom Em φ₁ C₃ σ z (G_psi_σ ⟨⟨w, p⟩, z⟩) = _
      simp_rw [hGps_apply]
      refine Finset.sum_subset (fun z hz => Finset.mem_biUnion.2 ⟨p, hp, hz⟩) fun z _ hzn => ?_
      change atom Em φ₁ C₃ σ z ((psi Z ρ σ p z : ℂ) • G_un ⟨⟨w, p⟩, z⟩) = 0
      rw [hGun0 ⟨w, p⟩ z hzn, smul_zero, map_zero]
    symm
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hGnew ⟨w, z⟩]
    simp only [g_new, s_new, hz, ↓reduceIte, map_sum]
  -- 4. Norm estimates `‖F_psi_σ - atomF G_ρ‖` and `‖F_ρ - F_new‖`
  have hexp_sq : Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 = (Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ))) ^ 2 := by
    simp only [t10, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have herr_atomF : ‖F_psi_σ - atomF Em hφ₂ C₃ ρ I G_ρ‖ ≤
      Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖ := by
    refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
    have h1 : Real.exp (ρ ^ (1 / 40 : ℝ)) ≤ Real.exp (2 * ρ ^ (1 / 40 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hρ0.le (1 / 40 : ℝ)])
    calc ∑ x ∈ s, ‖(F_psi_σ - atomF Em hφ₂ C₃ ρ I G_ρ) x‖ ^ 2
        ≤ ∑ x ∈ s, Real.exp (ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ z ∈ N_un x, ‖G_un ⟨x, z⟩‖ ^ 2 :=
          Finset.sum_le_sum fun ⟨w, p⟩ _ => hpt_err w p
      _ = Real.exp (ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ x ∈ s, ∑ z ∈ N_un x, ‖G_un ⟨x, z⟩‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ‖G_un‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (sqLe_sigma N_un G_un s)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖) ^ 2 := by rw [mul_pow, hexp_sq]
  have herr_Fρ : ‖F_ρ - F_new‖ ≤ Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖ := by
    refine OG.norm_le_of_sqLe ⟨by positivity, fun s => ?_⟩
    have hw_le : ∀ w : I.W, ‖(F_ρ - F_new) w‖ ^ 2 ≤
        Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ p ∈ N_ρ w, ∑ z ∈ N_un ⟨w, p⟩, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 := fun w => by
      change ‖F_ρ w - F_new w‖ ^ 2 ≤ _
      rw [hFρ_sum w, hFnew_eq w]
      change ‖(∑ p ∈ N_ρ w, atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)) - ∑ p ∈ N_ρ w, F_psi_σ ⟨w, p⟩‖ ^ 2 ≤ _
      rw [← Finset.sum_sub_distrib]
      have h1 : ‖∑ p ∈ N_ρ w, (atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩) - F_psi_σ ⟨w, p⟩)‖ ≤
          ∑ p ∈ N_ρ w, ‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_sub_rev])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (N_ρ w) (fun _ => (1 : ℝ))
        (fun p => ‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have he2 : Real.exp (ρ ^ (1 / 40 : ℝ)) * (Real.exp (ρ ^ (1 / 40 : ℝ)) * t10 ^ 2) =
          Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf
      calc ‖∑ p ∈ N_ρ w, (atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩) - F_psi_σ ⟨w, p⟩)‖ ^ 2
          ≤ ((N_ρ w).card : ℝ) * ∑ p ∈ N_ρ w, ‖F_psi_σ ⟨w, p⟩ - atom Em φ₂ C₃ ρ p (G_ρ ⟨w, p⟩)‖ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
        _ ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) * ∑ p ∈ N_ρ w, (Real.exp (ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ z ∈ N_un ⟨w, p⟩, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2) :=
            mul_le_mul (hNρ_card w) (Finset.sum_le_sum fun p _ => hpt_err w p)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, he2]
    refine (Finset.sum_le_sum fun w _ => hw_le w).trans ?_
    rw [← Finset.mul_sum]
    have hsig : ∑ w ∈ s, ∑ p ∈ N_ρ w, ∑ z ∈ N_un ⟨w, p⟩, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2 ≤ ‖G_un‖ ^ 2 := by
      rw [← Finset.sum_sigma (s := s) (t := N_ρ) (f := fun x => ∑ z ∈ N_un x, ‖G_un ⟨x, z⟩‖ ^ 2)]
      exact sqLe_sigma N_un G_un (s.sigma N_ρ)
    calc Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ∑ w ∈ s, ∑ p ∈ N_ρ w, ∑ z ∈ N_un ⟨w, p⟩, ‖G_un ⟨⟨w, p⟩, z⟩‖ ^ 2
        ≤ Real.exp (2 * ρ ^ (1 / 40 : ℝ)) * t10 ^ 2 * ‖G_un‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsig (by positivity)
      _ = (Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖) ^ 2 := by rw [mul_pow, hexp_sq]
  exact ⟨G_ρ, F_ρ, G_new, F_new, hGρ0, hGρ_norm, hFρ_sum,
    fun w z hz => by rw [hGnew ⟨w, z⟩]; simp [g_new, hz], hGnew_norm, hFnew_sum, herr_atomF, herr_Fρ⟩

/-! ### Step (3): Full inductive step `ρ :: σ₁ :: rest'` -/

set_option maxHeartbeats 2500000 in
/-- **Step (3) (`ρs = ρ :: σ₁ :: rest'`)**: combines `scale_loc_margin`, `uncut_region_margin`, the induction hypothesis on `σ₁ :: rest'`, `back_un_eq`, `exists_le_step` at `λ = ρ ^ (2 / 3)`, and `exists_glue_exp_wide`. -/
theorem uncut_step_cons2 (𝒞 : Calculus Em P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m)
    {Z : Cut} {c C : ℝ} (hZ : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃)
    {b₁ Λ₁ : ℝ} {φ₁ : ℝ → ℝ} (hφ₁ : Cutoff T (9 / 16 * P.Y) b₁ Λ₁ φ₁) (hb₁ : b₁ ≤ 5 / 8 * P.Y)
    (D_sng : ℝ) (hDsng0 : 0 ≤ D_sng) :
    ∃ (C_st3 D_err D_tot M₀ : ℝ), 0 ≤ C_st3 ∧ D_sng ≤ D_err ∧ D_err ≤ D_tot ∧ 3 ≤ M₀ ∧
      ∀ M ≥ M₀, ∀ (ρ σ₁ : ℝ) (rest' : List ℝ) (I : Idx) (B : Reg I) (X₀ : ℝ),
        InBalls X₀ B → Adm C₃ M (ρ :: σ₁ :: rest') X₀ →
        ∀ (v : T.Fam I) (Y' q E_ih : ℝ), 0 ≤ Y' → 0 ≤ E_ih → Real.exp (logS (ρ :: σ₁ :: rest')) * Y' ≤ P.Y / 2 →
          (∀ w, IsEmpty (I.ι w) → v w = 0) →
          IsState Em 1 (topS M (ρ :: σ₁ :: rest')) Y' q B v →
          (∀ (B' : Reg I.split), InBalls (C₃ * ρ) B' →
            ∀ (u₁ : T.Fam I.split) (Y₁ q₁ : ℝ),
              0 ≤ Y₁ → Real.exp (logS (σ₁ :: rest')) * Y₁ ≤ P.Y / 2 →
              (∀ y, IsEmpty (I.split.ι y) → u₁ y = 0) →
              IsState Em 1 (topS M (σ₁ :: rest')) Y₁ q₁ B' u₁ →
                ∃ (σ : ℝ) (N_r : ∀ y : I.split.W, Finset (I.split.ι y → ℤ × ℤ))
                  (G_r : KFam S ω (un I.split)) (F_r : T.Fam I.split),
                  M ≤ σ ∧ σ ≤ σ₁ ∧ σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) ∧
                  (∀ y, (N_r y).Nonempty → Nonempty (I.split.ι y) ∧ Fintype.card (I.split.ι y) ≤ maxF P) ∧
                  (∀ y, ∀ z ∈ N_r y, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * σ₁) (B' y)) ∧
                  (∀ y z, z ∉ N_r y → G_r ⟨y, z⟩ = 0) ∧
                  ‖G_r‖ ≤ Real.exp (D_err * errS (P.δ / 4) (σ₁ :: rest')) * q₁ ∧
                  IsSum N_r (atomF Em hφ₁ C₃ σ I.split G_r) F_r ∧
                  ‖uncutVec 𝒞 Z C₃ (σ₁ :: rest') I.split B' u₁ - F_r‖ ≤
                    E_ih * Real.exp (D_tot * errS (P.δ / 4) (σ₁ :: rest')) * q₁) →
            ∃ (σ : ℝ) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I),
              M ≤ σ ∧ σ ≤ σ₁ ∧ σ ≤ Real.exp (M ^ (1 / 100 : ℝ)) ∧
              (∀ w, (N w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P) ∧
              (∀ w, ∀ z ∈ N w, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w)) ∧
              (∀ w z, z ∉ N w → G ⟨w, z⟩ = 0) ∧
              ‖G‖ ≤ Real.exp (D_err * errS (P.δ / 4) (ρ :: σ₁ :: rest')) * q ∧
              IsSum N (atomF Em hφ₁ C₃ σ I G) F ∧
              ‖uncutVec 𝒞 Z C₃ (ρ :: σ₁ :: rest') I B v - F‖ ≤
                C_st3 * (ρ ^ (-(P.δ / 20)) + σ₁ ^ (-(P.δ / 4))) * q +
                E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: σ₁ :: rest')) * q := by
  classical
  have hr0 := 𝒞.r₀_pos
  have h3r0 : 3 * 𝒞.r₀ ≤ 1 := by linarith only [𝒞.r₀_small, P.ε₀_small, hZ.sep, hZ.c_le]
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith only [hr0, h3r0]
  have hC0 : 0 ≤ C := by linarith only [hZ.C_ge]
  have hC₃4 : 4 ≤ C₃ := by linarith only [hZ.C_ge, hC₃]
  have hC₃1 : 1 ≤ C₃ := by linarith only [hC₃4]
  have hb₁34 : b₁ ≤ 3 / 4 * P.Y := hb₁.trans (by linarith [P.m_pos.trans_le P.Y_large])
  obtain ⟨b₂, Λ₂, φ₂, hφ₂, hb₂⟩ := exists_cutoff T (hm ▸ P.Y_large)
  obtain ⟨L_cons, hL_cons3, hcons⟩ := uncut_cons_eq 𝒞 hZ C₃
  obtain ⟨L_uf, _, huf⟩ := uncutVec_facts 𝒞 hZ hC₃
  obtain ⟨L_sc, _, hsplit_cl⟩ := split_cutLike 𝒞 hZ
  obtain ⟨D_m, r_m, L_m, hD_m, hr_m, _, hmargin⟩ := scale_loc_margin 𝒞 hZ hC₃
  obtain ⟨C_mrg, L_mrg, hC_mrg, _, hmrg⟩ := uncut_region_margin 𝒞 hω hm hZ hC₃
  obtain ⟨D_cb, L_cb, hD_cb, _, hcb⟩ := exists_cutBack 𝒞 hZ hC₃
  obtain ⟨D_bu, L_bu, hD_bu, _, hbu⟩ := back_un_eq 𝒞 hω hm hZ hC₃ one_pos
  let D_lam : ℕ := 2 * maxF P + 2
  obtain ⟨Cle, L_le, hCle, _, hle_step⟩ := exists_le_step 𝒞 hIn hω hm hZ hC₃ one_pos D_lam
  obtain ⟨Cg, L_gl, hCg, _, hglue⟩ := exists_glue_exp_wide 𝒞 hIn hω hm hZ hC₃ one_pos hφ₂ hb₂ C₃ hC₃1 (maxF P)
  obtain ⟨A_bes, R₀_bes, hA_bes, _, hbes⟩ := exists_atoms_le Em hIn hω hφ₁ (by linarith only [hC₃1] : (0 : ℝ) ≤ C₃)
  obtain ⟨A_bes2, R₀_bes2, hA_bes2, _, hbes2⟩ := exists_atoms_le Em hIn hω hφ₂ (by linarith only [hC₃1] : (0 : ℝ) ≤ C₃)
  obtain ⟨L_ast, _, hast⟩ := exists_atoms_state Em hIn hω hφ₁ C₃
  obtain ⟨L_tl, _, htail⟩ := exists_atom_tail Em hIn hω hφ₁ C₃
  obtain ⟨C_lip, hClip0, hlip⟩ := exists_psi_lip Z (maxF P)
  obtain ⟨L_box, _, hbox_exp⟩ := card_box_le_exp (maxF P) (2 * C₃)
  obtain ⟨L_lg, _, hlog⟩ := logS_le
  let D_err : ℝ := max D_sng D_m
  let D_tot : ℝ := D_err + D_cb
  -- Asymptotic thresholds in `ρ`
  obtain ⟨M_err, _, hM_err⟩ := errS_le (a := P.δ / 4) (by have := P.δ_pos; positivity)
  have hDtot_ev : ∀ᶠ M : ℝ in atTop, D_tot * (2 * M ^ (-(P.δ / 4))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun M : ℝ => D_tot * (2 * M ^ (-(P.δ / 4)))) atTop (nhds (D_tot * (2 * 0))) :=
      ((tendsto_rpow_neg_atTop (by have := P.δ_pos; positivity)).const_mul 2).const_mul D_tot
    rw [mul_zero, mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨M_Dsm, hM_Dsm⟩ := eventually_atTop.1 hDtot_ev
  have hrm_ev : ∀ᶠ ρ : ℝ in atTop, ρ ^ (1 / 40 : ℝ) ≤ r_m * ρ ^ (1 / 20 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop (y := (1 / 40 : ℝ)) (by norm_num)).eventually_ge_atTop (1 / r_m)] with ρ hρ0 hge
    have e : ρ ^ (1 / 20 : ℝ) = ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
    rw [e, ← mul_assoc]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hρ0.le _) (by have := (div_le_iff₀ hr_m).1 hge; linarith)
  obtain ⟨L_rm_sc, hL_rm_sc⟩ := eventually_atTop.1 hrm_ev
  have hlam_ev : ∀ᶠ ρ : ℝ in atTop,
      L_ast ≤ ρ ^ (2 / 3 : ℝ) ∧
      (ρ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ (2 / 3 : ℝ) ∧
      ρ ^ (1 / 2 : ℝ) + (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) ≤ 1 / 3 * (𝒞.r₀ * ρ) ∧
      (((2 * ⌈(3 * C₃ + 1) * ρ⌉₊ + 1) ^ 2) ^ (maxF P) : ℝ) ≤ Real.exp ((ρ ^ (2 / 3 : ℝ)) ^ (1 / 40 : ℝ)) ∧
      ((2 * ⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ + 1 : ℝ) ^ 2) ^ (maxF P) ≤ (ρ ^ (2 / 3 : ℝ)) ^ D_lam ∧
      Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) ≤ ρ ^ (-(1 : ℝ)) := by
    have p1 : ∀ᶠ ρ : ℝ in atTop, L_ast ≤ ρ ^ (2 / 3 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop L_ast
    have p2 : ∀ᶠ ρ : ℝ in atTop, (ρ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ (2 / 3 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop (y := (1 / 6 : ℝ)) (by norm_num)).eventually_ge_atTop (C₃ + 1)] with ρ hρ1 hge
      have hρ0 : 0 < ρ := by linarith
      have e1 : (ρ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) = ρ ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hρ0.le]; norm_num
      have e2 : ρ ^ (1 / 3 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      have e3 : ρ ^ (2 / 3 : ℝ) = ρ ^ (1 / 6 : ℝ) * ρ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
      rw [e1, e3]
      calc ρ ^ (1 / 3 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) ≤ (C₃ + 1) * ρ ^ (1 / 2 : ℝ) := by linarith
        _ ≤ ρ ^ (1 / 6 : ℝ) * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hρ0.le _)
    have p3 : ∀ᶠ ρ : ℝ in atTop, ρ ^ (1 / 2 : ℝ) + (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).eventually_ge_atTop ((9 * C₃ + 6) / 𝒞.r₀)] with ρ hρ0 hge
      have e1 : ρ = ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
      have hge' : 9 * C₃ + 6 ≤ 𝒞.r₀ * ρ ^ (1 / 2 : ℝ) := by have := (div_le_iff₀ hr0).1 hge; linarith
      have hmul := mul_le_mul_of_nonneg_right hge' (Real.rpow_nonneg hρ0.le (1 / 2 : ℝ))
      rw [mul_assoc, ← e1] at hmul
      linarith
    have p4 : ∀ᶠ ρ : ℝ in atTop, (((2 * ⌈(3 * C₃ + 1) * ρ⌉₊ + 1) ^ 2) ^ (maxF P) : ℝ) ≤ Real.exp ((ρ ^ (2 / 3 : ℝ)) ^ (1 / 40 : ℝ)) := by
      set k := maxF P
      have h_exp_dom := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (60 * (2 * k))).comp
        (tendsto_rpow_atTop (y := (1 / 60 : ℝ)) (by norm_num))).eventually (gt_mem_nhds (show (0 : ℝ) < (24 * C₃ + 12) ^ (-(2 * k : ℝ)) by positivity))
      filter_upwards [eventually_ge_atTop (1 : ℝ), h_exp_dom] with ρ hρ1 hlt
      have hρ0 : 0 < ρ := by linarith
      simp only [Function.comp_apply] at hlt
      have e1 : (ρ ^ (2 / 3 : ℝ)) ^ (1 / 40 : ℝ) = ρ ^ (1 / 60 : ℝ) := by rw [← Real.rpow_mul hρ0.le]; norm_num
      have e2 : (ρ ^ (1 / 60 : ℝ)) ^ (60 * (2 * k)) = ρ ^ (2 * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [e1]
      rw [e2, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hlt
      have hbase : (2 * (⌈(3 * C₃ + 1) * ρ⌉₊ : ℝ) + 1) ≤ (24 * C₃ + 12) * ρ := by
        have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 * C₃ + 1) * ρ)).le
        nlinarith only [hc, hC₃1, hρ1]
      have hpow1 : (((2 * ⌈(3 * C₃ + 1) * ρ⌉₊ + 1) ^ 2) ^ k : ℝ) ≤ ((24 * C₃ + 12) ^ (2 * k)) * ρ ^ (2 * k) := by
        rw [← pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase _
      have hrp : ((24 * C₃ + 12 : ℝ) ^ (-(2 * k : ℝ))) * ((24 * C₃ + 12 : ℝ) ^ (2 * k)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < 24 * C₃ + 12)]
        push_cast; simp
      have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ (24 * C₃ + 12 : ℝ) ^ (2 * k))
      rw [← mul_assoc, mul_comm ((24 * C₃ + 12 : ℝ) ^ (2 * k)) ((24 * C₃ + 12 : ℝ) ^ (-(2 * k : ℝ))), hrp, one_mul] at hmul
      exact hpow1.trans (by linarith)
    have p5 : ∀ᶠ ρ : ℝ in atTop, ((2 * ⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ + 1 : ℝ) ^ 2) ^ (maxF P) ≤ (ρ ^ (2 / 3 : ℝ)) ^ D_lam := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop (y := (4 / 3 : ℝ)) (by norm_num)).eventually_ge_atTop (((24 * C₃ + 12) ^ 2) ^ (maxF P))] with ρ hρ1 hge
      have hρ0 : 0 < ρ := by linarith
      have hr3 : 1 ≤ ρ ^ (1 / 3 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
      have hbase : 2 * (⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ : ℝ) + 1 ≤ (24 * C₃ + 12) * ρ ^ (1 / 3 : ℝ) := by
        have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ))).le
        nlinarith only [hc, hC₃1, hr3]
      have e1 : (ρ ^ (1 / 3 : ℝ)) ^ (2 * maxF P) = (ρ ^ (2 / 3 : ℝ)) ^ (maxF P) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le]
        congr 1; push_cast; ring
      have e2 : (ρ ^ (2 / 3 : ℝ)) ^ D_lam = ρ ^ (4 / 3 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ (2 * maxF P) := by
        simp only [D_lam]
        rw [pow_add, mul_comm]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
      have e3 : (ρ ^ (2 / 3 : ℝ)) ^ (maxF P) ≤ (ρ ^ (2 / 3 : ℝ)) ^ (2 * maxF P) :=
        pow_le_pow_right₀ (Real.one_le_rpow hρ1 (by norm_num)) (by omega)
      calc ((2 * (⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ : ℝ) + 1) ^ 2) ^ (maxF P)
          = (2 * (⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ : ℝ) + 1) ^ (2 * maxF P) := by rw [← pow_mul]
        _ ≤ ((24 * C₃ + 12) * ρ ^ (1 / 3 : ℝ)) ^ (2 * maxF P) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (((24 * C₃ + 12) ^ 2) ^ (maxF P)) * (ρ ^ (1 / 3 : ℝ)) ^ (2 * maxF P) := by rw [mul_pow, ← pow_mul]
        _ ≤ ρ ^ (4 / 3 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ (2 * maxF P) := by
            rw [e1]; exact mul_le_mul hge e3 (by positivity) (Real.rpow_nonneg hρ0.le _)
        _ = (ρ ^ (2 / 3 : ℝ)) ^ D_lam := e2.symm
    have p6 : ∀ᶠ ρ : ℝ in atTop, Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) ≤ ρ ^ (-(1 : ℝ)) := by
      have hasy := Spc.asy_neg 0 1 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 10 by norm_num)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hasy, (tendsto_rpow_atTop (y := (1 / 10 - 1 / 40 : ℝ)) (by norm_num)).eventually_ge_atTop 2] with ρ hρ0 ha h2
      rw [Real.rpow_zero, one_mul] at ha
      have hsub : ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ) ≤ -(1 / 2 * ρ ^ (1 / 10 : ℝ)) := by
        have eq1 : ρ ^ (1 / 10 : ℝ) = ρ ^ (1 / 10 - 1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hρ0]; ring_nf
        have hle2 : 2 * ρ ^ (1 / 40 : ℝ) ≤ ρ ^ (1 / 10 : ℝ) := by
          rw [eq1]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hρ0.le _)
        linarith only [hle2]
      exact (Real.exp_le_exp.2 hsub).trans ha
    exact p1.and (p2.and (p3.and (p4.and (p5.and p6))))
  obtain ⟨L_lam_all, hL_lam_all⟩ := eventually_atTop.1 hlam_ev
  let C_eta : ℝ := Cle + C_lip + 1
  let C_st3 : ℝ := 4 * (1 + D_cb) * D_m + 2 * C_mrg * (1 + D_cb) +
    2 * Real.sqrt A_bes * D_bu + 2 * Real.sqrt A_bes * Cg * (C_eta + 1) + 2 + 1
  let G1 := max (max L_cons (max L_uf L_sc)) (max L_m (max L_mrg L_cb))
  let G2 := max (max L_bu L_le) (max L_gl (max R₀_bes R₀_bes2))
  let G3 := max (max L_ast L_tl) (max L_box (max L_lg M_err))
  let G4 := max (max M_Dsm L_rm_sc) L_lam_all
  let M₀ : ℝ := max (max G1 G2) (max G3 G4)
  have hM₀3 : 3 ≤ M₀ :=
    hL_cons3.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨C_st3, D_err, D_tot, M₀, by positivity, le_max_left _ _, le_add_of_nonneg_right hD_cb, hM₀3,
    fun M hM ρ σ₁ rest' I B X₀ hB hadm v Y' q E_ih hY'0 hEih0 hY' hv_emp hv hIH => ?_⟩
  let rest : List ℝ := σ₁ :: rest'
  have hMρ := hadm.1
  have hrest_sq := hadm.2.1
  have hX₀e := hadm.2.2.1
  have hadm_r := hadm.2.2.2
  have hσ₁_sq : σ₁ ^ 2 ≤ ρ := hrest_sq σ₁ List.mem_cons_self
  have hM3 : 3 ≤ M := hM₀3.trans hM
  have hM1 : 1 ≤ M := by linarith only [hM3]
  have hρM : M ≤ ρ := (le_self_pow₀ hM1 (by norm_num)).trans hMρ
  have hM0_ρ : M₀ ≤ ρ := hM.trans hρM
  have g1M : G1 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have g2M : G2 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have g3M : G3 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have g4M : G4 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have g1 : G1 ≤ ρ := g1M.trans hρM
  have g2 : G2 ≤ ρ := g2M.trans hρM
  have g3 : G3 ≤ ρ := g3M.trans hρM
  have g4 : G4 ≤ ρ := g4M.trans hρM
  have hρ1 : 1 ≤ ρ := hM1.trans hρM
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hσ₁M : M ≤ σ₁ := (le_self_pow₀ hM1 (by norm_num)).trans hadm_r.1
  have hσ₁1 : 1 ≤ σ₁ := hM1.trans hσ₁M
  have hσ₁0 : 0 < σ₁ := by linarith only [hσ₁1]
  have hσ₁_sqrt : σ₁ ≤ ρ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hσ₁0.le hρ0.le).2 hσ₁_sq
  have hq0 : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hPY_pos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hδ_pos := P.δ_pos
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have h11 := one_le_pow₀ (n := 4) (by linarith only [h10] : 1 ≤ 1 + P.Y / P.m)
      linarith only [h11]
    nlinarith only [h8, h9, hδ_pos]
  obtain ⟨hlam_ast, hlam_rad1, hrad_margin, hcard_exp_lam, hcard_Mlam, hexp_40_10⟩ :=
    hL_lam_all ρ ((le_max_right _ _).trans g4)
  change IsState Em 1 ρ Y' q B v at hv
  -- 1. `uncut_cons_eq`, `scale_loc_margin`, `IsState.change_scale`, `uncut_region_margin`
  have h_eq1 := hcons M (((le_max_left _ _).trans (le_max_left _ _)).trans g1M) ρ rest I B X₀ hB hadm v
  have hlog_rest0 : 0 ≤ logS rest := (hlog (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g3M) hadm_r).1
  set Y₁ : ℝ := Real.exp (1 / Real.log ρ) * Y'
  have hY₁0 : 0 ≤ Y₁ := mul_nonneg (Real.exp_pos _).le hY'0
  have hY₁_rest : Real.exp (logS rest) * Y₁ ≤ P.Y / 2 := by
    have e : Real.exp (logS rest) * Y₁ = Real.exp (logS (ρ :: rest)) * Y' := by
      simp only [Y₁, logS, List.map_cons, List.sum_cons, Real.exp_add]; ring
    rwa [e]
  have hY₁_le : Y₁ ≤ P.Y / 2 := (le_mul_of_one_le_left hY₁0 (Real.one_le_exp hlog_rest0)).trans hY₁_rest
  obtain ⟨u₀, hu₀_st, hu₀_err⟩ := hmargin ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g1)
    I B X₀ hB hX₀e v Y' q hY'0 (hY₁_le.trans (by linarith only [hPY_pos])) hv
  set q₁ : ℝ := (1 + D_m * ρ ^ (-(P.δ / 4))) * q
  have hq₁0 : 0 ≤ q₁ := by positivity
  set u₁ : T.Fam I.split := compP T I.split (fun y => Nonempty (I.split.ι y)) u₀
  have hSv_ne : compP T I.split (fun y => Nonempty (I.split.ι y)) (𝒞.op ρ B (Z.splitSym ρ I) v) = 𝒞.op ρ B (Z.splitSym ρ I) v := by
    have hcl := hsplit_cl ρ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans g1) I B X₀ hB hX₀e
    refine lp.ext (funext fun y => ?_)
    by_cases hy : Nonempty (I.split.ι y)
    · exact compP_pos hy _
    · rw [compP_neg hy]
      have hemp : IsEmpty (I.split.ι y) := not_nonempty_iff.1 hy
      by_cases hy1 : IsEmpty (I.ι y.1)
      · exact (hcl.zero v y (hv_emp y.1 hy1)).symm
      · by_contra hne0
        obtain ⟨i⟩ := not_isEmpty_iff.1 hy1
        obtain ⟨f, -⟩ := hcl.surj v y (Ne.symm hne0) i
        exact hemp.false f
  have hu₁_err : ‖𝒞.op ρ B (Z.splitSym ρ I) v - u₁‖ ≤ D_m * ρ ^ (-(P.δ / 4)) * q := by
    rw [← hSv_ne, ← map_sub]; exact (norm_compP_le _).trans hu₀_err
  set B₁ : Reg I.split := adjReg B (4 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 𝒞.r₀) ρ
  set B₁' : Reg I.split := adjReg B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ
  have hu₁_st_σ₁ : IsState Em 1 σ₁ Y₁ q₁ B₁ u₁ := by
    refine IsState.change_scale (IsState.compP hu₀_st _) ?_
    rw [one_mul]
    have h1 : σ₁ ^ (1 / 20 : ℝ) ≤ (ρ ^ (1 / 2 : ℝ)) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow hσ₁0.le hσ₁_sqrt (by norm_num)
    have h2 : (ρ ^ (1 / 2 : ℝ)) ^ (1 / 20 : ℝ) = ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_mul hρ0.le]; norm_num
    rw [h2] at h1
    exact h1.trans (hL_rm_sc ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g4))
  have hsub_1_1' : ∀ y, B₁ y ⊆ B₁' y := by
    rintro y _ ⟨h1, h2⟩
    exact ⟨le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, hρ0]),
      OG.nbhd_mono (by linarith [mul_pos hr0 hρ0]) subset_rfl h2⟩
  have hsub_1'_sp : ∀ y, B₁' y ⊆ splitReg C₃ ρ I y := by
    rintro y _ ⟨h1, _⟩
    exact le_trans (show dist _ _ ≤ _ from h1) (by nlinarith only [hr0, h3r0, hC₃, hρ0])
  have hBalls_1' : InBalls (C₃ * ρ) B₁' := fun y =>
    ⟨(inBalls_split C₃ ρ I y).choose, (hsub_1'_sp y).trans (inBalls_split C₃ ρ I y).choose_spec⟩
  have hu₁_emp : ∀ y, IsEmpty (I.split.ι y) → u₁ y = 0 := fun y hemp =>
    compP_neg (not_nonempty_iff.2 hemp) u₀
  have hmrg_err := hmrg M (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1M)
    ρ σ₁ rest' I B X₀ hB hadm u₁ Y₁ q₁ hY₁0 hY₁_rest hu₁_emp hu₁_st_σ₁
  -- 2. Apply IH to `u₁` on `B₁'`
  obtain ⟨σ, N_rest, G_rest, F_rest, hMσ, hσσ₁, hσ_exp, hNr_k, hNr_nbhd, hGr0, hGr_norm, hFr_sum, hIH_err⟩ :=
    hIH B₁' hBalls_1' u₁ Y₁ q₁ hY₁0 hY₁_rest hu₁_emp (IsState.widen hu₁_st_σ₁ hsub_1_1' hu₁_st_σ₁.norm le_rfl)
  have hσ1 : 1 ≤ σ := hM1.trans hMσ
  have hσ0 : 0 < σ := by linarith only [hσ1]
  have hσ_sqrt : σ ≤ ρ ^ (1 / 2 : ℝ) := hσσ₁.trans hσ₁_sqrt
  set q_G : ℝ := Real.exp (D_err * errS (P.δ / 4) rest) * q₁
  have hqG_le_new : q_G ≤ Real.exp (D_err * errS (P.δ / 4) (ρ :: rest)) * q := by
    simp only [q_G, q₁, errS, List.map_cons, List.sum_cons]
    have e : Real.exp (D_err * (ρ ^ (-(P.δ / 4)) + (List.map (fun r => r ^ (-(P.δ / 4))) rest).sum)) * q =
        Real.exp (D_err * (List.map (fun r => r ^ (-(P.δ / 4))) rest).sum) * (Real.exp (D_err * ρ ^ (-(P.δ / 4))) * q) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hq0) (Real.exp_pos _).le
    have hDm : D_m * ρ ^ (-(P.δ / 4)) ≤ D_err * ρ ^ (-(P.δ / 4)) :=
      mul_le_mul_of_nonneg_right (le_max_right D_sng D_m) (Real.rpow_nonneg hρ0.le _)
    linarith [Real.add_one_le_exp (D_err * ρ ^ (-(P.δ / 4)))]
  have hDtot_bound : Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) ≤ 2 := by
    have herr_le := hM_err (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g3M) hadm
    have hsm := hM_Dsm M (((le_max_left _ _).trans (le_max_left _ _)).trans g4M)
    exact exp_half_le ((mul_le_mul_of_nonneg_left herr_le (by positivity)).trans hsm)
  have hqG_le_2q : q_G ≤ 2 * q := by
    refine hqG_le_new.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD_cb)
      (errS_nonneg hM1 hadm))).trans hDtot_bound
  have hq₁_le_2q : q₁ ≤ 2 * q :=
    (le_mul_of_one_le_left hq₁0 (Real.one_le_exp (mul_nonneg (by positivity) (errS_nonneg hM1 hadm_r)))).trans hqG_le_2q
  set q_F : ℝ := Real.sqrt A_bes * q_G
  have hqF0 : 0 ≤ q_F := by positivity
  have hqF_le : q_F ≤ 2 * Real.sqrt A_bes * q := by
    calc Real.sqrt A_bes * q_G ≤ Real.sqrt A_bes * (2 * q) := mul_le_mul_of_nonneg_left hqG_le_2q (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt A_bes * q := by ring
  -- 3. `F_rest` is a state at scale `ρ` on `adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ`, apply `back_un_eq`
  have hC₃σ_le_lam : C₃ * σ ≤ ρ ^ (2 / 3 : ℝ) := by
    have : 0 ≤ (ρ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Real.rpow_nonneg hρ0.le _) _
    have : C₃ * σ ≤ C₃ * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ_sqrt (by positivity)
    linarith only [this, ‹0 ≤ (ρ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)›, hlam_rad1]
  have hlam_le_ρ : ρ ^ (2 / 3 : ℝ) ≤ ρ := by
    calc ρ ^ (2 / 3 : ℝ) ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      _ = ρ := Real.rpow_one ρ
  have hC₃σ_le_ρ : C₃ * σ ≤ ρ := hC₃σ_le_lam.trans hlam_le_ρ
  have hNr_dist_grid : ∀ y : I.split.W, ∀ u ∈ N_rest y, ∀ f : I.split.ι y,
      dist (gridPt σ (u f)) (gridPt ρ (y.2.2 f)) ≤ (3 * C₃ + 1) * ρ := fun y u hu f => by
    have hg_mem : (f, gridPt σ (u f)) ∈ cellB C₃ σ u := by
      show dist (gridPt σ (u f)) (gridPt σ (u f)) ≤ C₃ * σ
      rw [dist_self]; positivity
    obtain ⟨pt₁, hpt₁, hd1⟩ := hNr_nbhd y u hu hg_mem
    have d2 : dist pt₁ (gridPt ρ (y.2.2 f)) ≤ C₃ * ρ := (hsub_1'_sp y hpt₁ : dist pt₁ _ ≤ C₃ * ρ)
    have hσ₁ρ : σ₁ ≤ ρ := hσ₁_sqrt.trans (by
      calc ρ ^ (1 / 2 : ℝ) ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
        _ = ρ := Real.rpow_one ρ)
    exact (dist_triangle _ pt₁ _).trans ((add_le_add hd1 d2).trans (by nlinarith only [hC₃1, hσ₁ρ]))
  have hNr_card_lam : ∀ y : I.split.W, ((N_rest y).card : ℝ) ≤ Real.exp ((ρ ^ (2 / 3 : ℝ)) ^ (1 / 40 : ℝ)) := fun y => by
    by_cases hne : (N_rest y).Nonempty
    · have hk := (hNr_k y hne).2
      have hc := card_cells_inBalls hk hσ0 (by positivity : 0 ≤ (3 * C₃ + 1) * ρ)
        (fun f => gridPt ρ (y.2.2 f)) (N_rest y) (fun u hu f => hNr_dist_grid y u hu f)
      have hm_le : ⌈(3 * C₃ + 1) * ρ / σ⌉₊ ≤ ⌈(3 * C₃ + 1) * ρ⌉₊ :=
        Nat.ceil_mono (div_le_self (by positivity) hσ1)
      have hc' : (N_rest y).card ≤ ((2 * ⌈(3 * C₃ + 1) * ρ⌉₊ + 1) ^ 2) ^ (maxF P) :=
        hc.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) _)
      have hc'' : ((N_rest y).card : ℝ) ≤ (((2 * ⌈(3 * C₃ + 1) * ρ⌉₊ + 1) ^ 2) ^ (maxF P) : ℝ) := by
        exact_mod_cast hc'
      exact hc''.trans hcard_exp_lam
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
  have hNr_card_ρ : ∀ y : I.split.W, ((N_rest y).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := fun y =>
    (hNr_card_lam y).trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (Real.rpow_nonneg hρ0.le _) hlam_le_ρ (by norm_num)))
  have hbes_σ : ∀ (ι : Type) [Fintype ι] (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
      ‖∑ u ∈ N, atom Em φ₁ C₃ σ u (g u)‖ ^ 2 ≤ A_bes * ∑ u ∈ N, ‖g u‖ ^ 2 :=
    fun ι _ => hbes ι σ ((((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2M).trans hMσ)
  obtain ⟨F_rest', hFr'_sum, hFr'_norm⟩ := exists_sum Em hφ₁ (by linarith only [hA_bes]) hbes_σ N_rest G_rest
  have hFr_eq : F_rest = F_rest' := lp.ext (funext fun y => (hFr_sum y).trans (hFr'_sum y).symm)
  have hFr_norm : ‖F_rest‖ ≤ q_F :=
    hFr_eq ▸ hFr'_norm.trans (mul_le_mul_of_nonneg_left hGr_norm (Real.sqrt_nonneg _))
  have hFr_st : IsState Em 1 ρ b₁ q_F (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) F_rest := by
    refine hast ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g3) σ hC₃σ_le_ρ I.split N_rest G_rest F_rest _ q_F
      hFr_sum hNr_card_ρ (fun y u hu ⟨f, pt⟩ ⟨pt₀, hpt₀, hd0⟩ => ?_)
      (hGr_norm.trans (le_mul_of_one_le_left (by positivity) (Real.le_sqrt_of_sq_le (by linarith only [hA_bes])))) hFr_norm
    obtain ⟨pt₁, ⟨hpt₁_sp, pt₂, hpt₂_B, hd12⟩, hd01⟩ := hNr_nbhd y u hu hpt₀
    have d_rad : dist pt pt₁ ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
      refine (dist_triangle pt pt₀ pt₁).trans ((add_le_add hd0 hd01).trans ?_)
      have : (2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ₁_sqrt (by positivity)
      have : 0 ≤ C₃ * ρ ^ (1 / 2 : ℝ) := by positivity
      linarith only [‹(2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ)›, ‹0 ≤ C₃ * ρ ^ (1 / 2 : ℝ)›, hrad_margin]
    have d_sp : dist pt₁ (gridPt ρ (y.2.2 f)) ≤ (C + 2 + 2 * 𝒞.r₀) * ρ := hpt₁_sp
    exact ⟨(dist_triangle pt pt₁ _).trans ((add_le_add d_rad d_sp).trans (by nlinarith only [hr0, h3r0, hC₃, hρ0])),
      pt₂, hpt₂_B, (dist_triangle pt pt₁ pt₂).trans ((add_le_add d_rad hd12).trans (by linarith))⟩
  set y_F : T.Fam I.split := compP T I.split (fun y => y ∈ Set.range unW) F_rest
  set U_un : T.Fam (un I) := Tight.unProj T I y_F
  set R_un : Reg (un I) := adjRegUn B (2 * (𝒞.r₀ * ρ)) C₃ ρ
  have herr_bu : ‖𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj y_F -
      𝒞.op ρ R_un (oneS Z ρ I).adj U_un‖ ≤ D_bu * q_F * ρ ^ (-(1 / 2 : ℝ)) :=
    hbu ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g2) I B X₀ hB hX₀e y_F b₁ q_F
      (by linarith [T.m_pos, hφ₁.lt]) (hb₁34.trans (by linarith only [hPY_pos]))
      (fun j hj => compP_neg hj F_rest) (IsState.compP hFr_st _)
  -- 4. Pull atoms to `un I` and group into `lam`-cells (`lam := ρ ^ (2 / 3)`)
  set lam : ℝ := ρ ^ (2 / 3 : ℝ)
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hρ1 (by norm_num)
  have hlam0 : 0 < lam := by linarith only [hlam1]
  let N_un : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ) := fun x => (N_rest (unW x)).map (unZ x).toEmbedding
  obtain ⟨G_un, hGun0, hGun_le, hUun_sum⟩ := exists_pull_un_atoms hω hφ₁ N_rest G_rest F_rest hFr_sum
  have hGun_norm : ‖G_un‖ ≤ q_G := hGun_le.trans hGr_norm
  have hGun_le_qF : ‖G_un‖ ≤ q_F :=
    hGun_norm.trans (le_mul_of_one_le_left (by positivity) (Real.le_sqrt_of_sq_le (by linarith only [hA_bes])))
  have hNun_k : ∀ x, (N_un x).Nonempty → Nonempty (I.ι x.1) ∧ Fintype.card (I.ι x.1) ≤ maxF P := fun x ⟨z, hz⟩ => by
    obtain ⟨u, hu, -⟩ := Finset.mem_map.1 hz
    obtain ⟨hne, hk⟩ := hNr_k (unW x) ⟨u, hu⟩
    exact ⟨let ⟨f⟩ := hne; ⟨(unE x).symm f⟩, (Fintype.card_congr (unE x)).trans_le hk⟩
  set B₁'_un : Reg (un I) := adjRegUn B (5 / 3 * (𝒞.r₀ * ρ)) (C + 2 + 2 * 𝒞.r₀) ρ
  have hNun_nbhd : ∀ x, ∀ z ∈ N_un x, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * σ₁) (B₁'_un x) := fun x z hz ⟨i, pt⟩ hpt => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
    have hpt' : (unE x i, pt) ∈ cellB C₃ σ u := hpt
    obtain ⟨pt₁, ⟨h1, pt₂, h2, h3⟩, hd⟩ := hNr_nbhd (unW x) u hu hpt'
    exact ⟨pt₁, ⟨h1, pt₂, h2, h3⟩, hd⟩
  have hNun_Run : ∀ x, ∀ z ∈ N_un x, nbhd (ρ ^ (1 / 2 : ℝ)) (cellB C₃ σ z) ⊆ R_un x := fun x z hz ⟨i, pt⟩ ⟨pt₀, hpt₀, hd0⟩ => by
    obtain ⟨pt₁, ⟨h1, pt₂, h2, h3⟩, hd01⟩ := hNun_nbhd x z hz hpt₀
    have d_rad : dist pt pt₁ ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
      refine (dist_triangle pt pt₀ pt₁).trans ((add_le_add hd0 hd01).trans ?_)
      have : (2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ₁_sqrt (by positivity)
      have : 0 ≤ C₃ * ρ ^ (1 / 2 : ℝ) := by positivity
      linarith only [‹(2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ)›, ‹0 ≤ C₃ * ρ ^ (1 / 2 : ℝ)›, hrad_margin]
    have d_sp : dist pt₁ (gridPt ρ (x.2 i)) ≤ (C + 2 + 2 * 𝒞.r₀) * ρ := h1
    exact ⟨(dist_triangle pt pt₁ _).trans ((add_le_add d_rad d_sp).trans (by nlinarith only [hr0, h3r0, hC₃, hρ0])),
      pt₂, h2, (dist_triangle pt pt₁ pt₂).trans ((add_le_add d_rad h3).trans (by linarith))⟩
  have hNun_Run_lam : ∀ x, ∀ z ∈ N_un x, nbhd (lam ^ (1 / 2 : ℝ)) (cellB C₃ σ z) ⊆ R_un x := fun x z hz =>
    (OG.nbhd_mono (Real.rpow_le_rpow (Real.rpow_nonneg hρ0.le _) hlam_le_ρ (by norm_num)) subset_rfl).trans (hNun_Run x z hz)
  have hNun_card_lam : ∀ x, ((N_un x).card : ℝ) ≤ Real.exp (lam ^ (1 / 40 : ℝ)) := fun x => by
    simp only [N_un, Finset.card_map]; exact hNr_card_lam (unW x)
  have hNun_card_ρ : ∀ x, ((N_un x).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := fun x => by
    simp only [N_un, Finset.card_map]; exact hNr_card_ρ (unW x)
  obtain ⟨G_fib, Y, G_psi_lam, G_psi_σ, F_psi, F_psi_σ,
    hGfib_le, hY_sum, hY_le, hY0, hYU, hGpl_le, hFpsi_sum, hFpsi_le, hFpsi_Y,
    hGps_apply, hGps_le, hFpsis_sum, hFpsis_le, hFpsi_diff⟩ :=
    exists_lam_grouping hφ₁ (by linarith only [hA_bes]) hbes_σ hClip0
      (fun hk p z => hlip hρ0 hlam0 hk p z) hρ0 hlam0 N_un G_un U_un hNun_k hGun0 hUun_sum
  let M_lam : ∀ x : (un I).W, Finset (I.ι x.1 → ℤ × ℤ) := fun x => (N_un x).image (roundLam σ lam)
  let N_fib : ∀ xa : (un (un I)).W, Finset (I.ι xa.1.1 → ℤ × ℤ) := fun xa =>
    if xa.2 ∈ M_lam xa.1 then (N_un xa.1).filter (fun z => roundLam σ lam z = xa.2) else ∅
  -- 5. Verify hypotheses of `exists_le_step` and apply it
  have hMlam_card : ∀ x, ((M_lam x).card : ℝ) ≤ lam ^ D_lam := fun x => by
    by_cases hne : (M_lam x).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      obtain ⟨z₀, hz₀, -⟩ := Finset.mem_image.1 ha₀
      have hk := (hNun_k x ⟨z₀, hz₀⟩).2
      have hd_tight : ∀ a ∈ M_lam x, ∀ i, dist (gridPt lam (a i)) (gridPt ρ (x.2 i)) ≤ (3 * C₃ + 1) * ρ := fun a ha i => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
        simp only [Equiv.coe_toEmbedding]
        have d1 : dist (gridPt lam (roundLam σ lam (unZ x u) i)) (gridPt σ (unZ x u i)) ≤ lam := by
          rw [dist_comm]; exact dist_roundLam_le (σ := σ) hlam0 (unZ x u) i
        have hg_mem : (unE x i, gridPt σ (u (unE x i))) ∈ cellB C₃ σ u := by
          show dist _ _ ≤ C₃ * σ; rw [dist_self]; positivity
        obtain ⟨pt₁, hpt₁, hd_u⟩ := hNr_nbhd (unW x) u hu hg_mem
        have d_sp : dist pt₁ (gridPt ρ (x.2 i)) ≤ C₃ * ρ := (hsub_1'_sp (unW x) hpt₁ : dist pt₁ _ ≤ C₃ * ρ)
        have hσ₁_ρ : (2 * C₃ + 1) * σ₁ ≤ C₃ * ρ := by
          have h1 : (2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ₁_sqrt (by positivity)
          have h2 : 0 ≤ ρ ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) := by positivity
          have h3 : 1 / 3 * (𝒞.r₀ * ρ) ≤ C₃ * ρ := by nlinarith only [h3r0, hr0, hρ0, hC₃1]
          linarith only [h1, h2, h3, hrad_margin]
        exact (dist_triangle4 _ (gridPt σ (unZ x u i)) pt₁ _).trans
          ((add_le_add (add_le_add d1 hd_u) d_sp).trans (by
            have hlr : lam ≤ ρ := hlam_le_ρ
            nlinarith only [hσ₁_ρ, hlr, hC₃1, hρ0]))
      have hc_tight := card_cells_inBalls hk hlam0 (by positivity : 0 ≤ (3 * C₃ + 1) * ρ)
        (fun i => gridPt ρ (x.2 i)) (M_lam x) hd_tight
      have erl2 : (3 * C₃ + 1) * ρ / lam = (3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ) := by
        have h1 : ρ ^ (1 / 3 : ℝ) * lam = ρ := by
          calc ρ ^ (1 / 3 : ℝ) * lam = ρ ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := (Real.rpow_add hρ0 _ _).symm
            _ = ρ ^ (1 : ℝ) := by norm_num
            _ = ρ := Real.rpow_one ρ
        rw [mul_div_assoc, (div_eq_iff hlam0.ne').2 h1.symm]
      rw [erl2] at hc_tight
      have hc_tight_r : ((M_lam x).card : ℝ) ≤ ((2 * ⌈(3 * C₃ + 1) * ρ ^ (1 / 3 : ℝ)⌉₊ + 1 : ℝ) ^ 2) ^ (maxF P) := by
        exact_mod_cast hc_tight
      exact hc_tight_r.trans hcard_Mlam
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hMlam_nbhd : ∀ x, ∀ a ∈ M_lam x, cellB 2 lam a ⊆ nbhd (3 * lam) (R_un x) := by
    rintro x a ha ⟨i, pt⟩ hpt
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    have hz_in : (i, gridPt σ (z i)) ∈ R_un x := hNun_Run x z hz
      ⟨gridPt σ (z i), by show dist _ _ ≤ C₃ * σ; rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    have d1 : dist pt (gridPt lam (roundLam σ lam z i)) ≤ 2 * lam := hpt
    have d2 : dist (gridPt lam (roundLam σ lam z i)) (gridPt σ (z i)) ≤ lam := by
      rw [dist_comm]; exact dist_roundLam_le (σ := σ) hlam0 z i
    exact ⟨gridPt σ (z i), hz_in, (dist_triangle pt (gridPt lam (roundLam σ lam z i)) _).trans ((add_le_add d1 d2).trans_eq (by ring))⟩
  have hY_st : IsState Em 1 lam b₁ q_F (cellR 2 lam M_lam) Y :=
    hast lam hlam_ast σ hC₃σ_le_lam (un (un I)) N_fib G_fib Y (cellR 2 lam M_lam) q_F
      hY_sum
      (fun ⟨x, a⟩ => (Nat.cast_le.2 (Finset.card_le_card (by
        intro z hz; by_cases ha : a ∈ M_lam x
        · simp only [N_fib, ha, ↓reduceIte, Finset.mem_filter] at hz; exact hz.1
        · simp only [N_fib, ha, ↓reduceIte, Finset.notMem_empty] at hz))).trans (hNun_card_lam x))
      (fun ⟨x, a⟩ z hz ⟨i, pt⟩ ⟨pt₀, hpt₀, hd0⟩ => by
        by_cases ha : a ∈ M_lam x
        · simp only [N_fib, ha, ↓reduceIte, Finset.mem_filter] at hz
          unfold cellR; simp only [ha, ↓reduceIte]
          have d1 : dist pt₀ (gridPt σ (z i)) ≤ C₃ * σ := hpt₀
          have d2 : dist (gridPt σ (z i)) (gridPt lam (a i)) ≤ lam := by
            rw [← hz.2]; exact dist_roundLam_le hlam0 z i
          have hcs : C₃ * σ ≤ C₃ * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ_sqrt (by positivity)
          exact (dist_triangle4 pt pt₀ (gridPt σ (z i)) _).trans
            ((add_le_add (add_le_add hd0 d1) d2).trans (by linarith only [hcs, hlam_rad1]))
        · simp only [N_fib, ha, ↓reduceIte, Finset.notMem_empty] at hz)
      (hGfib_le.trans hGun_le_qF)
      (hY_le.trans (mul_le_mul_of_nonneg_left hGun_norm (Real.sqrt_nonneg _)))
  have hUun_norm_qF : ‖U_un‖ ≤ q_F := (unProj_norm_le T I y_F).trans ((norm_compP_le F_rest).trans hFr_norm)
  have hUun_st_lam : IsState Em 1 lam b₁ q_F R_un U_un :=
    hast lam hlam_ast σ hC₃σ_le_lam (un I) N_un G_un U_un R_un q_F
      hUun_sum hNun_card_lam hNun_Run_lam hGun_le_qF hUun_norm_qF
  have hUun_st_ρ : IsState Em 1 ρ b₁ q_F R_un U_un :=
    hast ρ (((le_max_left _ _).trans (le_max_left _ _)).trans g3) σ hC₃σ_le_ρ (un I) N_un G_un U_un R_un q_F
      hUun_sum hNun_card_ρ hNun_Run hGun_le_qF hUun_norm_qF
  have hFpsi_st_lam : IsState Em 1 lam b₁ q_F R_un F_psi :=
    hast lam hlam_ast σ hC₃σ_le_lam (un I) N_un G_psi_lam F_psi R_un q_F
      hFpsi_sum hNun_card_lam hNun_Run_lam (hGpl_le.trans hGun_le_qF)
      (hFpsi_le.trans (mul_le_mul_of_nonneg_left hGun_norm (Real.sqrt_nonneg _)))
  have herr_le : ‖𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U_un - F_psi‖ ≤ Cle * q_F * ρ ^ (-(P.δ / 12)) :=
    hle_step ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g2) I B X₀ hB hX₀e
      M_lam Y U_un F_psi b₁ q_F (by linarith [T.m_pos, hφ₁.lt]) hb₁34
      hMlam_card hMlam_nbhd hY_st hY0 hYU hUun_st_lam hFpsi_Y hFpsi_st_lam
  -- 6. Regroup into `ρ`-atoms (`exists_rho_regroup`) and apply `exists_glue_exp_wide`
  set X₁ : ℝ := max X₀ 0
  choose ζ hζ using hB
  obtain ⟨N_ρ, hNρ_def⟩ : ∃ N_ρ : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ),
      N_ρ = fun w => (candBox P C₃ ρ X₁ ζ B₁'_un w).filter fun p => (N_un ⟨w, p⟩).Nonempty := ⟨_, rfl⟩
  have hNρ_complete : ∀ w p, p ∉ N_ρ w → N_un ⟨w, p⟩ = ∅ := fun w p hnp => by
    by_contra hne
    have hne' : (N_un ⟨w, p⟩).Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hpg := hNun_k ⟨w, p⟩ hne'
    have hcand : p ∈ candBox P C₃ ρ X₁ ζ B₁'_un w := by
      unfold candBox
      rw [ite_eq_left_iff.2 fun h => (h hpg).elim, Finset.mem_filter]
      have hslice : ∀ i : I.ι w, ∃ pt : Plane, (i, pt) ∈ B₁'_un ⟨w, p⟩ := fun i => by
        obtain ⟨pt₁, hpt₁, -⟩ := hNun_nbhd ⟨w, p⟩ z₀ hz₀
          (show (i, gridPt σ (z₀ i)) ∈ cellB C₃ σ z₀ by show dist _ _ ≤ C₃ * σ; rw [dist_self]; positivity)
        exact ⟨pt₁, hpt₁⟩
      refine ⟨Fintype.mem_piFinset.2 fun i => ?_, hslice⟩
      obtain ⟨pt₁, hpt₁_sp, y_pt, hyB, hd1y⟩ := hslice i
      have d1 : dist pt₁ (gridPt ρ (p i)) ≤ (C + 2 + 2 * 𝒞.r₀) * ρ := hpt₁_sp
      have d2 : dist y_pt (ζ w i) ≤ X₁ := (show dist y_pt (ζ w i) ≤ X₀ from hζ w hyB).trans (le_max_left _ _)
      have hd : dist (gridPt ρ (p i)) (ζ w i) ≤ X₁ + 2 * C₃ * ρ := by
        rw [dist_comm pt₁ (gridPt ρ (p i))] at d1
        exact (dist_triangle4 _ pt₁ y_pt _).trans ((add_le_add (add_le_add d1 hd1y) d2).trans
          (by nlinarith only [hC0, hr0, h3r0, hC₃, hρ0]))
      set m : ℕ := ⌈(X₁ + 2 * C₃ * ρ) / ρ⌉₊
      unfold gridPt at hd
      rw [Prod.dist_eq] at hd
      have c1 : |(ζ w i).1 / ρ - (p i).1| ≤ m := by
        have e1 : (ζ w i).1 / ρ - (p i).1 = ((ζ w i).1 - ρ * (p i).1) / ρ := by field_simp
        rw [e1, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
        have dd : |(ζ w i).1 - ρ * (p i).1| ≤ X₁ + 2 * C₃ * ρ := by rw [← Real.dist_eq, dist_comm]; exact (le_max_left _ _).trans hd
        exact dd.trans ((div_le_iff₀ hρ0).1 (Nat.le_ceil _))
      have c2 : |(ζ w i).2 / ρ - (p i).2| ≤ m := by
        have e2 : (ζ w i).2 / ρ - (p i).2 = ((ζ w i).2 - ρ * (p i).2) / ρ := by field_simp
        rw [e2, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
        have dd : |(ζ w i).2 - ρ * (p i).2| ≤ X₁ + 2 * C₃ * ρ := by rw [← Real.dist_eq, dist_comm]; exact (le_max_right _ _).trans hd
        exact dd.trans ((div_le_iff₀ hρ0).1 (Nat.le_ceil _))
      exact Finset.mem_product.2 ⟨mem_nearZ c1, mem_nearZ c2⟩
    exact hnp (by rw [hNρ_def]; exact Finset.mem_filter.2 ⟨hcand, hne'⟩)
  have hNρ_k : ∀ w, (N_ρ w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P := fun w ⟨p, hp⟩ => by
    rw [hNρ_def] at hp
    exact hNun_k ⟨w, p⟩ (Finset.mem_filter.1 hp).2
  have hNρ_dist : ∀ w, ∀ p ∈ N_ρ w, ∀ i, ∃ y_pt, (i, y_pt) ∈ B w ∧ dist (gridPt ρ (p i)) y_pt ≤ 2 * C₃ * ρ := fun w p hp i => by
    rw [hNρ_def] at hp
    obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨pt₁, ⟨h1, y_pt, hyB, h2⟩, -⟩ := hNun_nbhd ⟨w, p⟩ z₀ hz₀
      (show (i, gridPt σ (z₀ i)) ∈ cellB C₃ σ z₀ by show dist _ _ ≤ C₃ * σ; rw [dist_self]; positivity)
    have d1 : dist pt₁ (gridPt ρ (p i)) ≤ (C + 2 + 2 * 𝒞.r₀) * ρ := h1
    rw [dist_comm] at d1
    exact ⟨y_pt, hyB, (dist_triangle _ pt₁ _).trans ((add_le_add d1 h2).trans (by nlinarith only [hr0, h3r0, hC₃, hC₃1, hρ0]))⟩
  have hNρ_card : ∀ w, ((N_ρ w).card : ℝ) ≤ Real.exp (ρ ^ (1 / 40 : ℝ)) := fun w => by
    by_cases hne : (N_ρ w).Nonempty
    · have hk := (hNρ_k w hne).2
      have h1 := card_cells_inBalls hk hρ0 (by positivity : 0 ≤ X₁ + 2 * C₃ * ρ) (ζ w) (N_ρ w) fun p hp i => by
        obtain ⟨y_pt, hyB, hdy⟩ := hNρ_dist w p hp i
        have hyζ : dist y_pt (ζ w i) ≤ X₁ := (show dist y_pt (ζ w i) ≤ X₀ from hζ w hyB).trans (le_max_left _ _)
        exact (dist_triangle _ y_pt _).trans ((add_le_add hdy hyζ).trans_eq (by ring))
      refine (Nat.cast_le.2 h1).trans (hbox_exp ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g3) _ ?_)
      have hm_le : (⌈(X₁ + 2 * C₃ * ρ) / ρ⌉₊ : ℝ) ≤ (X₁ + 2 * C₃ * ρ) / ρ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv : (X₁ + 2 * C₃ * ρ) / ρ = X₁ / ρ + 2 * C₃ := by field_simp
      have hXdiv : X₁ / ρ ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) :=
        (div_le_self (le_max_right _ _) hρ1).trans (max_le hX₀e (Real.exp_pos _).le)
      linarith only [hm_le, hdiv, hXdiv]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
  have hrad_σρ : ρ ^ (1 / 2 : ℝ) + C₃ * σ ≤ ρ := by
    have h1 : C₃ * σ ≤ C₃ * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ_sqrt (by positivity)
    have h2 : 0 ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) := by positivity
    have h3 : 1 / 3 * (𝒞.r₀ * ρ) ≤ ρ := by nlinarith only [h3r0, hr0, hρ0]
    linarith only [h1, h2, h3, hrad_margin]
  obtain ⟨G_ρ, F_ρ, G_new, F_new, hGρ0, hGρ_le, hFρ_sum, hGnew0, hGnew_le, hFnew_sum, herr_atomF2, herr_Fρ_new⟩ :=
    exists_rho_regroup hφ₁ hb₁ hφ₂ (by linarith only [hA_bes]) hbes_σ (by linarith only [hA_bes2])
      (fun ι _ => hbes2 ι ρ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g2))
      (fun ι _ => htail ρ (((le_max_right _ _).trans (le_max_left _ _)).trans g3) ι σ hC₃σ_le_ρ)
      hρ0 hC₃4 hrad_σρ N_un G_un G_psi_σ F_psi_σ N_ρ hNρ_complete
      (fun w hne => (hNρ_k w hne).1) hNρ_card hNun_card_ρ hGun0 hGps_apply hFpsis_sum
  let N_new : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ) := fun w => (N_ρ w).biUnion fun p => N_un ⟨w, p⟩
  -- Check `‖op ρ R_un (Sym.diag (fd Z ρ I)) U_un - atomF Em hφ₂ C₃ ρ I G_ρ‖ ≤ (C_eta * ρ ^ (-(P.δ / 12))) * q_F`
  have hp_d12 : 0 ≤ ρ ^ (-(P.δ / 12)) := Real.rpow_nonneg hρ0.le _
  have hp_13_d12 : lam / ρ ≤ ρ ^ (-(P.δ / 12)) := by
    have e : lam / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
      have h1 : ρ ^ (-(1 / 3 : ℝ)) * ρ = lam := by
        calc ρ ^ (-(1 / 3 : ℝ)) * ρ = ρ ^ (-(1 / 3 : ℝ)) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ρ ^ (-(1 / 3 : ℝ) + 1) := (Real.rpow_add hρ0 _ _).symm
          _ = lam := by simp only [lam]; norm_num
      exact (div_eq_iff hρ0.ne').2 h1.symm
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have hp_1_d12 : ρ ^ (-(1 : ℝ)) ≤ ρ ^ (-(P.δ / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have hD_glue : ‖𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U_un - atomF Em hφ₂ C₃ ρ I G_ρ‖ ≤
      (C_eta * ρ ^ (-(P.δ / 12))) * q_F := by
    have t1 : ‖𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U_un - atomF Em hφ₂ C₃ ρ I G_ρ‖ ≤
        ‖𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U_un - F_psi‖ + ‖F_psi - F_psi_σ‖ +
        ‖F_psi_σ - atomF Em hφ₂ C₃ ρ I G_ρ‖ := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub (𝒞.op ρ R_un (Sym.diag (fd Z ρ I)) U_un) F_psi (atomF Em hφ₂ C₃ ρ I G_ρ)
      have e2 := norm_sub_le_norm_sub_add_norm_sub F_psi F_psi_σ (atomF Em hφ₂ C₃ ρ I G_ρ)
      linarith only [e1, e2]
    have b2 : Real.sqrt A_bes * C_lip * (lam / ρ) * ‖G_un‖ ≤ C_lip * ρ ^ (-(P.δ / 12)) * q_F := by
      calc Real.sqrt A_bes * C_lip * (lam / ρ) * ‖G_un‖
          ≤ Real.sqrt A_bes * C_lip * ρ ^ (-(P.δ / 12)) * q_G :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp_13_d12 (by positivity)) hGun_norm (norm_nonneg _) (by positivity)
        _ = C_lip * ρ ^ (-(P.δ / 12)) * q_F := by simp only [q_F]; ring
    have b3 : Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖ ≤ ρ ^ (-(P.δ / 12)) * q_F :=
      (mul_le_mul (hexp_40_10.trans hp_1_d12) hGun_le_qF (norm_nonneg _) hp_d12)
    refine t1.trans ((add_le_add (add_le_add herr_le (hFpsi_diff.trans b2)) (herr_atomF2.trans b3)).trans_eq ?_)
    simp only [C_eta]; ring
  have hglue_res := hglue ρ (((le_max_left _ _).trans (le_max_right _ _)).trans g2) I B X₀
    (fun w => ⟨ζ w, hζ w⟩) hX₀e U_un b₁ q_F (C_eta * ρ ^ (-(P.δ / 12))) N_ρ G_ρ F_ρ
    (by linarith [T.m_pos, hφ₁.lt]) hb₁34 (by positivity) hUun_st_ρ
    (fun w p hp => by
      rw [hUun_sum ⟨w, p⟩]
      change ∑ u ∈ N_un ⟨w, p⟩, _ = 0
      rw [hNρ_complete w p hp, Finset.sum_empty])
    (fun w hne => (hNρ_k w hne).2) hNρ_card hNρ_dist hGρ0
    (hGρ_le.trans (hFpsis_le.trans (mul_le_mul_of_nonneg_left hGun_norm (Real.sqrt_nonneg _))))
    hFρ_sum hD_glue
  -- 7. Check `N_new`, `G_new`, `F_new` properties and assemble total error!
  have hNnew_k : ∀ w, (N_new w).Nonempty → Nonempty (I.ι w) ∧ Fintype.card (I.ι w) ≤ maxF P := fun w ⟨z, hz⟩ => by
    obtain ⟨p, hp, -⟩ := Finset.mem_biUnion.1 hz
    exact hNρ_k w ⟨p, hp⟩
  have hNnew_nbhd : ∀ w, ∀ z ∈ N_new w, cellB C₃ σ z ⊆ nbhd ((2 * C₃ + 1) * ρ) (B w) := fun w z hz ⟨i, pt⟩ hpt => by
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨pt₁, ⟨_, pt₂, hyB, hd12⟩, hd01⟩ := hNun_nbhd ⟨w, p⟩ z hzp hpt
    have hσ₁_le : (2 * C₃ + 1) * σ₁ ≤ 1 / 3 * (𝒞.r₀ * ρ) := by
      have : (2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hσ₁_sqrt (by positivity)
      have : 0 ≤ ρ ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ) := by positivity
      linarith only [‹(2 * C₃ + 1) * σ₁ ≤ (2 * C₃ + 1) * ρ ^ (1 / 2 : ℝ)›, ‹0 ≤ ρ ^ (1 / 2 : ℝ) + C₃ * ρ ^ (1 / 2 : ℝ)›, hrad_margin]
    exact ⟨pt₂, hyB, (dist_triangle pt pt₁ pt₂).trans ((add_le_add hd01 hd12).trans (by nlinarith only [hσ₁_le, hr0, hr1, hC₃1, hρ0]))⟩
  refine ⟨σ, N_new, G_new, F_new, hMσ, hσσ₁, hσ_exp, hNnew_k, hNnew_nbhd, hGnew0,
    (hGnew_le.trans hGun_norm).trans hqG_le_new, hFnew_sum, ?_⟩
  -- Assemble all 6 error steps!
  set S_adj := 𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj
  let P_un : T.Fam I.split →L[ℂ] T.Fam I.split := compP T I.split (fun x => x ∈ Set.range unW)
  have hcb_ρ := hcb ρ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans g1)
    I B X₀ (fun w => ⟨ζ w, hζ w⟩) hX₀e
  have hSadj_exact : ‖S_adj‖ ≤ 1 + D_cb * ρ ^ (-(P.δ / 4)) := hcb_ρ.norm
  have hx_le1 : ρ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith only [hδ_pos])
  have hSadj_const : ‖S_adj‖ ≤ 1 + D_cb := hSadj_exact.trans (by nlinarith only [hD_cb, hx_le1])
  obtain ⟨huf_sp, -⟩ := huf M (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans g1M)
    rest I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) hadm_r
  set w₀ := S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (𝒞.op ρ B (Z.splitSym ρ I) v)))
  set w₁ := S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) u₁))
  set w₂ := S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split B₁' u₁))
  set w₃ := S_adj y_F
  set w₄ := 𝒞.op ρ R_un (oneS Z ρ I).adj U_un
  rw [h_eq1]
  change ‖w₀ - F_new‖ ≤ _
  -- Step (a): `w₀ → w₁`
  have hw01 : ‖w₀ - w₁‖ ≤ 4 * (1 + D_cb) * D_m * ρ ^ (-(P.δ / 4)) * q := by
    have e : w₀ - w₁ = S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (𝒞.op ρ B (Z.splitSym ρ I) v - u₁))) := by
      simp only [w₀, w₁, uncutVec, ← map_sub]
    rw [e]
    calc ‖S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (𝒞.op ρ B (Z.splitSym ρ I) v - u₁)))‖
        ≤ (1 + D_cb) * ‖P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (𝒞.op ρ B (Z.splitSym ρ I) v - u₁))‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ hSadj_const _
      _ ≤ (1 + D_cb) * (4 * ‖𝒞.op ρ B (Z.splitSym ρ I) v - u₁‖) :=
          mul_le_mul_of_nonneg_left ((norm_compP_le (p := fun x => x ∈ Set.range unW) _).trans (huf_sp _)) (by positivity)
      _ ≤ (1 + D_cb) * (4 * (D_m * ρ ^ (-(P.δ / 4)) * q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu₁_err (by norm_num)) (by positivity)
      _ = _ := by ring
  -- Step (b): `w₁ → w₂`
  have hw12 : ‖w₁ - w₂‖ ≤ 2 * C_mrg * (1 + D_cb) * σ₁ ^ (-(P.δ / 4)) * q := by
    have e : w₁ - w₂ = S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) u₁ - uncutVec 𝒞 Z C₃ rest I.split B₁' u₁)) := by
      simp only [w₁, w₂, ← map_sub]
    rw [e]
    calc ‖S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) u₁ - uncutVec 𝒞 Z C₃ rest I.split B₁' u₁))‖
        ≤ (1 + D_cb) * (C_mrg * σ₁ ^ (-(P.δ / 4)) * q₁) :=
          (ContinuousLinearMap.le_of_opNorm_le _ hSadj_const _).trans
            (mul_le_mul_of_nonneg_left ((norm_compP_le (p := fun x => x ∈ Set.range unW) _).trans hmrg_err) (by positivity))
      _ ≤ (1 + D_cb) * (C_mrg * σ₁ ^ (-(P.δ / 4)) * (2 * q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₁_le_2q (by positivity)) (by positivity)
      _ = _ := by ring
  -- Step (c): `w₂ → w₃` (IH term!)
  have hw23 : ‖w₂ - w₃‖ ≤ E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q := by
    have e : w₂ - w₃ = S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split B₁' u₁ - F_rest)) := by
      simp only [w₂, w₃, y_F, P_un, ← map_sub]
    rw [e]
    have h1 : ‖S_adj (P_un (uncutVec 𝒞 Z C₃ rest I.split B₁' u₁ - F_rest))‖ ≤
        (1 + D_cb * ρ ^ (-(P.δ / 4))) * (E_ih * Real.exp (D_tot * errS (P.δ / 4) rest) * q₁) :=
      (ContinuousLinearMap.le_of_opNorm_le _ hSadj_exact _).trans
        (mul_le_mul_of_nonneg_left ((norm_compP_le (p := fun x => x ∈ Set.range unW) _).trans hIH_err) (by positivity))
    refine h1.trans ?_
    have hexp_prod : (1 + D_cb * ρ ^ (-(P.δ / 4))) * (1 + D_m * ρ ^ (-(P.δ / 4))) * Real.exp (D_tot * errS (P.δ / 4) rest) ≤
        Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) := by
      have c1 : 1 + D_cb * ρ ^ (-(P.δ / 4)) ≤ Real.exp (D_cb * ρ ^ (-(P.δ / 4))) := by
        linarith [Real.add_one_le_exp (D_cb * ρ ^ (-(P.δ / 4)))]
      have c2 : 1 + D_m * ρ ^ (-(P.δ / 4)) ≤ Real.exp (D_err * ρ ^ (-(P.δ / 4))) := by
        have : D_m * ρ ^ (-(P.δ / 4)) ≤ D_err * ρ ^ (-(P.δ / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_right D_sng D_m) (Real.rpow_nonneg hρ0.le _)
        linarith [Real.add_one_le_exp (D_err * ρ ^ (-(P.δ / 4)))]
      calc (1 + D_cb * ρ ^ (-(P.δ / 4))) * (1 + D_m * ρ ^ (-(P.δ / 4))) * Real.exp (D_tot * errS (P.δ / 4) rest)
          ≤ Real.exp (D_cb * ρ ^ (-(P.δ / 4))) * Real.exp (D_err * ρ ^ (-(P.δ / 4))) * Real.exp (D_tot * errS (P.δ / 4) rest) :=
            mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) := by
            simp only [D_tot, errS, List.map_cons, List.sum_cons, ← Real.exp_add]
            congr 1; ring
    calc (1 + D_cb * ρ ^ (-(P.δ / 4))) * (E_ih * Real.exp (D_tot * errS (P.δ / 4) rest) * q₁)
        = E_ih * ((1 + D_cb * ρ ^ (-(P.δ / 4))) * (1 + D_m * ρ ^ (-(P.δ / 4))) * Real.exp (D_tot * errS (P.δ / 4) rest)) * q := by
          simp only [q₁]; ring
      _ ≤ E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_prod hEih0) hq0
  -- Power comparisons to `p20 := ρ ^ (-(P.δ / 20))`
  set p20 : ℝ := ρ ^ (-(P.δ / 20))
  have hp20_0 : 0 ≤ p20 := Real.rpow_nonneg hρ0.le _
  have p_d4 : ρ ^ (-(P.δ / 4)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  have p_12 : ρ ^ (-(1 / 2 : ℝ)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have p_1 : ρ ^ (-(1 : ℝ)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos, hδ1])
  have p_d16 : ρ ^ (-(P.δ / 16)) ≤ p20 := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  have p_gl : ρ ^ (P.δ / 100) * ρ ^ (-(P.δ / 12)) ≤ p20 := by
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith only [hδ_pos])
  have b_w01 : ‖w₀ - w₁‖ ≤ 4 * (1 + D_cb) * D_m * p20 * q :=
    hw01.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p_d4 (by positivity)) hq0)
  have b_w34 : ‖w₃ - w₄‖ ≤ 2 * Real.sqrt A_bes * D_bu * p20 * q := by
    refine herr_bu.trans ?_
    calc D_bu * q_F * ρ ^ (-(1 / 2 : ℝ)) ≤ D_bu * (2 * Real.sqrt A_bes * q) * p20 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqF_le hD_bu) p_12 (Real.rpow_nonneg hρ0.le _) (by positivity)
      _ = 2 * Real.sqrt A_bes * D_bu * p20 * q := by ring
  have b_w45 : ‖w₄ - F_ρ‖ ≤ 2 * Real.sqrt A_bes * Cg * (C_eta + 1) * p20 * q := by
    refine hglue_res.trans ?_
    have m1 : ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(P.δ / 12))) + ρ ^ (-(P.δ / 16)) ≤ (C_eta + 1) * p20 := by
      have ec : ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(P.δ / 12))) = C_eta * (ρ ^ (P.δ / 100) * ρ ^ (-(P.δ / 12))) := by ring
      rw [ec]
      calc C_eta * (ρ ^ (P.δ / 100) * ρ ^ (-(P.δ / 12))) + ρ ^ (-(P.δ / 16))
          ≤ C_eta * p20 + p20 := add_le_add (mul_le_mul_of_nonneg_left p_gl (by positivity)) p_d16
        _ = (C_eta + 1) * p20 := by ring
    calc Cg * (ρ ^ (P.δ / 100) * (C_eta * ρ ^ (-(P.δ / 12))) + ρ ^ (-(P.δ / 16))) * q_F
        ≤ Cg * ((C_eta + 1) * p20) * (2 * Real.sqrt A_bes * q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left m1 hCg) hqF_le hqF0 (by positivity)
      _ = 2 * Real.sqrt A_bes * Cg * (C_eta + 1) * p20 * q := by ring
  have b_w56 : ‖F_ρ - F_new‖ ≤ 2 * p20 * q := by
    refine herr_Fρ_new.trans ?_
    calc Real.exp (ρ ^ (1 / 40 : ℝ) - ρ ^ (1 / 10 : ℝ)) * ‖G_un‖
        ≤ p20 * (2 * q) := mul_le_mul (hexp_40_10.trans p_1) (hGun_norm.trans hqG_le_2q) (norm_nonneg _) hp20_0
      _ = 2 * p20 * q := by ring
  have htri : ‖w₀ - F_new‖ ≤ ‖w₀ - w₁‖ + ‖w₁ - w₂‖ + ‖w₂ - w₃‖ + ‖w₃ - w₄‖ + ‖w₄ - F_ρ‖ + ‖F_ρ - F_new‖ := by
    have t1 := norm_sub_le_norm_sub_add_norm_sub w₀ w₁ F_new
    have t2 := norm_sub_le_norm_sub_add_norm_sub w₁ w₂ F_new
    have t3 := norm_sub_le_norm_sub_add_norm_sub w₂ w₃ F_new
    have t4 := norm_sub_le_norm_sub_add_norm_sub w₃ w₄ F_new
    have t5 := norm_sub_le_norm_sub_add_norm_sub w₄ F_ρ F_new
    linarith only [t1, t2, t3, t4, t5]
  refine htri.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b_w01 hw12) hw23) b_w34) b_w45) b_w56).trans ?_)
  set s20 := p20 * q
  set sσ := σ₁ ^ (-(P.δ / 4)) * q
  have hs20 : 0 ≤ s20 := mul_nonneg hp20_0 hq0
  have hsσ : 0 ≤ sσ := mul_nonneg (Real.rpow_nonneg hσ₁0.le _) hq0
  have hextra1 : 0 ≤ 2 * C_mrg * (1 + D_cb) * s20 + s20 := by positivity
  have hextra2 : 0 ≤ (4 * (1 + D_cb) * D_m + 2 * Real.sqrt A_bes * D_bu + 2 * Real.sqrt A_bes * Cg * (C_eta + 1) + 2 + 1) * sσ := by positivity
  calc 4 * (1 + D_cb) * D_m * p20 * q + 2 * C_mrg * (1 + D_cb) * σ₁ ^ (-(P.δ / 4)) * q +
        E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q +
        2 * Real.sqrt A_bes * D_bu * p20 * q +
        2 * Real.sqrt A_bes * Cg * (C_eta + 1) * p20 * q + 2 * p20 * q
      = (4 * (1 + D_cb) * D_m + 2 * Real.sqrt A_bes * D_bu + 2 * Real.sqrt A_bes * Cg * (C_eta + 1) + 2) * s20 +
        2 * C_mrg * (1 + D_cb) * sσ + 0 + 0 + E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q := by
          simp only [s20, sσ]; ring
    _ ≤ (4 * (1 + D_cb) * D_m + 2 * Real.sqrt A_bes * D_bu + 2 * Real.sqrt A_bes * Cg * (C_eta + 1) + 2) * s20 +
        2 * C_mrg * (1 + D_cb) * sσ + (2 * C_mrg * (1 + D_cb) * s20 + s20) +
        (4 * (1 + D_cb) * D_m + 2 * Real.sqrt A_bes * D_bu + 2 * Real.sqrt A_bes * Cg * (C_eta + 1) + 2 + 1) * sσ +
        E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q :=
          add_le_add (add_le_add (add_le_add le_rfl hextra1) hextra2) le_rfl
    _ = C_st3 * (p20 + σ₁ ^ (-(P.δ / 4))) * q + E_ih * Real.exp (D_tot * errS (P.δ / 4) (ρ :: rest)) * q := by
          simp only [C_st3, s20, sσ]; ring

end

end IsingCompleteness.Fin6
