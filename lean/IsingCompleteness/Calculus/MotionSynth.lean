-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionPerm

/-!
# The parts of a synthesis

Comparison with the limit theory for the parts of a synthesis.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-! ### The distance to the limit theory -/

theorem back_min {ν : Type} [Fintype ν] (W : S.KK ω ν) (z : T.HH ν) : ‖W - Em.emb ν (Em.back ν W)‖ ≤ ‖W - Em.emb ν z‖ := by
  have h1 : ⟪W - Em.emb ν (Em.back ν W), Em.emb ν (Em.back ν W - z)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_right, ← inner_back Em, (Em.emb ν).inner_map_map, sub_self, map_zero]
  have h2 := @norm_add_sq ℂ _ _ _ _ (W - Em.emb ν (Em.back ν W)) (Em.emb ν (Em.back ν W - z))
  rw [h1, map_zero, mul_zero, add_zero, map_sub, sub_add_sub_cancel] at h2
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖Em.emb ν (Em.back ν W) - Em.emb ν z‖]) (norm_nonneg _)

/-- Small times. -/
theorem heat_small (ψ : T.H) : Tendsto (fun n : ℕ => T.heat (1 / ((n : ℝ) + 1)) ψ) atTop (nhds ψ) := by
  have hfin := T.spec_finite ψ
  have h1 : Bd fun _ : Vec3 => (1 : ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have e : ContinuousLinearMap.id ℂ T.H = mulOp T fun _ => 1 := by
    refine eq_mulOp h1 fun ψ => ?_
    have := T.spec_finite ψ
    rw [integral_const, HR.spec_univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp
  have h0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h2 : ∀ n : ℕ, ‖T.heat (1 / ((n : ℝ) + 1)) ψ - ψ‖ ^ 2 = ∫ k, ‖Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) - 1‖ ^ 2 ∂(T.spec ψ) := fun n => by
    have hb : Bd fun k : Vec3 => Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) := bd_heatC (by rw [Complex.ofReal_re]; exact h0 n)
    have e2 : T.heat (1 / ((n : ℝ) + 1)) ψ - ψ = mulOp T (fun k => Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) - 1) ψ := by
      rw [← mulOp_sub hb h1, ← e, ← heatC_real _ (h0 n)]
      rfl
    rw [e2, norm_mulOp_sq (hb.sub h1)]
  have h3 : Tendsto (fun n : ℕ => ∫ k, ‖Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) - 1‖ ^ 2 ∂(T.spec ψ)) atTop (nhds (∫ _, (0 : ℝ) ∂(T.spec ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 4) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun k => ?_) (ae_of_all _ fun k => ?_)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h4 : ‖Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (max k.2.2 0 : ℝ)))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Complex.ofReal_re]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (h0 n) (le_max_right _ _)))
      calc _ ≤ (1 + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) 2
        _ = 4 := by norm_num
    · have h5 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h6 : Continuous fun t : ℝ => ‖Complex.exp (-((t : ℂ) * (max k.2.2 0 : ℝ))) - 1‖ ^ 2 := by fun_prop
      have h7 := (h6.tendsto 0).comp h5
      have h8 : ‖Complex.exp (-(((0 : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) - 1‖ ^ 2 = 0 := by simp
      rw [h8] at h7
      exact h7
  rw [integral_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h8 := h3.sqrt
  rw [Real.sqrt_zero] at h8
  refine h8.congr fun n => ?_
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

theorem heatH_small {ν : Type} [Fintype ν] (v : T.HH ν) : Tendsto (fun n : ℕ => T.heatH (fun _ : ν => 1 / ((n : ℝ) + 1)) v) atTop (nhds v) := by
  have h := HT.tendsto_map_apply (E := fun _ : ν => T.H) (F := fun _ : ν => T.H) (l := atTop) (fun _ (n : ℕ) => T.heat (1 / ((n : ℝ) + 1))) (fun _ => ContinuousLinearMap.id ℂ T.H) 1
    (fun _ n => norm_heat_le _ (by positivity)) (fun _ x => heat_small x) v
  rw [HT.map_id] at h
  exact h

/-! ### Cells with a neighborhood -/

/-- The cells with their neighborhoods of radius `r`. -/
def grow (𝒯 : Cutting) (r : ℝ) : Cutting := { Z := 𝒯.Z, dec := 𝒯.dec, D := fun c => {x | ∃ y, y ∈ 𝒯.D c ∧ dist x y ≤ r}, z := 𝒯.z }

theorem fits_grow {𝒯 : Cutting} {s d r : ℝ} (h : 𝒯.Fits s d) : (grow 𝒯 r).Fits (s + r) (d - 2 * r) := by
  refine ⟨fun c x ⟨y, hy, hxy⟩ => ?_, fun c c' hc x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ => ?_⟩
  · have h1 : dist y (𝒯.z c) ≤ s := h.small c hy
    change dist x (𝒯.z c) ≤ s + r
    linarith [dist_triangle x y (𝒯.z c)]
  · have h1 := h.apart c c' hc a ha b hb
    have h2 : dist a b ≤ dist x a + dist x y + dist y b := by
      calc dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
        _ ≤ dist a x + (dist x y + dist y b) := by gcongr; exact dist_triangle _ _ _
        _ = _ := by rw [dist_comm a x]; ring
    linarith

section synth
variable {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} {C d₀ P d : ℝ}

/-- The synthesis with neighborhoods of the cells. -/
theorem synth_grow (hω : (ω : Filter ℕ) ≤ atTop) {r P' d' : ℝ} (h : PartsOK T ω C d₀ (grow 𝒯 r) ι (𝒩 : Finset (ι × (grow 𝒯 r).Z)) n₀ P' d') (f : ∀ s : Nm 𝒯 ι 𝒩 n₀, S.KK ω (Fin s.1)) (hf : ∀ s, KOcc (f s)) :
    ‖∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • S.Kread ω s.2.fac (nbhd r (ownCells s.2.cell)) (f s)‖ ^ 2 ≤ 2 * ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖f s‖ ^ 2 := h.synth hω f hf

theorem PartsOK.rd_nonneg (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) : 0 ≤ rd T C P d := by
  have := h.C_pos
  have h1 : 1 ≤ P := h.covA.1
  unfold rd; positivity

/-- The adjoint of the synthesis. -/
theorem inner_part (s : Nm 𝒯 ι 𝒩 n₀) (z : T.HH (Fin s.1)) (W : S.KK ω ι) :
    ⟪z, T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω s) W))⟫_ℂ = ⟪Kn S ω s (Em.emb _ (T.occ z)), W⟫_ℂ := by
  rw [← occ_symm, inner_back, ContinuousLinearMap.adjoint_inner_right]

theorem part_apply (s : Nm 𝒯 ι 𝒩 n₀) (v : T.HH ι) : Em.part s.2.fac s.2.cell v = T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω s) (Em.emb ι v))) := by
  unfold ScalingLimit.Embedding.part
  rw [ContinuousLinearMap.comp_apply]
  congr 1
  refine ext_inner_left ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_back, ContinuousLinearMap.adjoint_inner_right, readH_apply, ← inner_conj_symm, inner_back, inner_conj_symm]
  rfl

/-- The square norms of the parts of a vector of the ultraproduct. -/
theorem PartsOK.dual (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (W : S.KK ω ι) :
    ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω s) W))‖ ^ 2 ≤ 2 * ‖W‖ ^ 2 := by
  let y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1) := fun s => T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω s) W))
  have hy : ∀ s, T.occ (y s) = y s := fun s => occupied_occ _
  set A := ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖y s‖ ^ 2 with hA
  set V := ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s)) with hV
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg s) (sq_nonneg _)
  have h1 : ‖V‖ ^ 2 ≤ 2 * A := by
    have := h.synth hω (fun s => Em.emb _ (y s)) fun s => kocc_emb Em hIn hω (hy s)
    simpa only [LinearIsometry.norm_map] using this
  have h2 : ((A : ℝ) : ℂ) = ⟪V, W⟫_ℂ := by
    rw [hA, hV, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 := inner_part Em s (y s) W
    rw [hy s] at h3
    rw [inner_smul_left, Complex.conj_ofReal, ← h3]
    change _ = _ * ⟪y s, y s⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have h3 : A ≤ ‖V‖ * ‖W‖ := by
    have h4 := congrArg norm h2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0] at h4
    rw [h4]
    exact norm_inner_le_norm _ _
  have h5 : A ^ 2 ≤ (2 * A) * ‖W‖ ^ 2 := by
    calc A ^ 2 ≤ (‖V‖ * ‖W‖) ^ 2 := pow_le_pow_left₀ hA0 h3 2
      _ = ‖V‖ ^ 2 * ‖W‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  change A ≤ _
  rcases hA0.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · nlinarith

/-! ### The names of the same cells -/

open Classical in
theorem sum_same_eq (s : Nm 𝒯 ι 𝒩 n₀) : ∑ t : Nm 𝒯 ι 𝒩 n₀, (if SameCells t s then wgt t else 0) = 1 := by
  let Φ : Equiv.Perm (Fin s.1) → Nm 𝒯 ι 𝒩 n₀ := fun π => ⟨s.1, Names.perm s.2 π⟩
  have hinj : Function.Injective Φ := fun π π' h => by
    have h1 : Names.perm s.2 π = Names.perm s.2 π' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    refine Equiv.ext fun i => s.2.2.1 ?_
    exact congrFun (congrArg Subtype.val h1) i
  have himg : (Finset.univ.filter fun t => SameCells t s) = Finset.univ.image Φ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      obtain ⟨π, hπ⟩ := sameCells_perm (show SameCells s t from ht.symm)
      exact ⟨π, hπ.symm⟩
    · rintro ⟨π, rfl⟩
      exact π.surjective.range_comp s.2.1
  rw [← Finset.sum_filter, himg, Finset.sum_image fun π _ π' _ h => hinj h]
  have h1 : ∀ π, wgt (Φ π) = ((s.1 : ℕ).factorial : ℝ)⁻¹ := fun π => rfl
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)

/-- A vector in another order of the cells has the same synthesis. -/
theorem PartsOK.sym (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (s : Nm 𝒯 ι 𝒩 n₀) (π : Equiv.Perm (Fin s.1)) (y : T.HH (Fin s.1)) :
    Kn S ω (⟨s.1, Names.perm s.2 π⟩ : Nm 𝒯 ι 𝒩 n₀) (Em.emb _ (HT.reindex (E := fun _ => T.H) π y)) = Kn S ω s (Em.emb _ y) := by
  let t : Nm 𝒯 ι 𝒩 n₀ := ⟨s.1, Names.perm s.2 π⟩
  have hπ : KRead T ω C π P d (ownCells t.2.cell) := h.reads _ _ π P d _ h.d_ge (h.cov t) (sep_inj π.injective d _) (h.small.trans (by norm_num))
  have h1 := hπ.comp hω (h.kread s) (h.kread t) (fun x hx => hx) (Em.emb _ (HT.reindex (E := fun _ => T.H) π y))
  have h2 : Clus.imgReg π (ownCells t.2.cell) = ownCells s.2.cell := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      change x.2 ∈ s.2.cell x.1
      rw [← hi]
      exact hx
    · intro hx
      refine ⟨π.symm x.1, π.apply_symm_apply _, ?_⟩
      change x.2 ∈ s.2.cell (π (π.symm x.1))
      rw [π.apply_symm_apply]
      exact hx
  rw [(Kread_perm π _ _).2, emb_perm hω Em, h2, (h.kread s).fix] at h1
  exact h1.symm

/-- A product map is almost isometric. -/
theorem PartsOK.diag (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (s : Nm 𝒯 ι 𝒩 n₀) (f : S.KK ω (Fin s.1)) :
    ‖ContinuousLinearMap.adjoint (Kn S ω s) (Kn S ω s f) - S.KE ω (ownCells s.2.cell) f‖ ≤ rd T C P d * ‖f‖ := by
  refine norm_le_of_inner (mul_nonneg h.rd_nonneg (norm_nonneg _)) fun x hx => ?_
  have h1 := (h.kread s).inner x f
  have h2 : ⟪S.KE ω (ownCells s.2.cell) x, S.KE ω (ownCells s.2.cell) f⟫_ℂ = ⟪x, S.KE ω (ownCells s.2.cell) f⟫_ℂ := by rw [KE_symm, KE_idem]
  rw [h2] at h1
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left hx h.rd_nonneg
  nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg f)]

/-- **A synthesis of localized vectors is close to the limit theory.** -/
theorem PartsOK.near (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) {P' d' : ℝ}
    (h' : PartsOK T ω C d₀ (grow 𝒯 (d / 3)) ι (𝒩 : Finset (ι × (grow 𝒯 (d / 3)).Z)) n₀ P' d') (hd : 0 ≤ d) (y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) (hy : ∀ s, T.Occupied (y s)) :
    let V := ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))
    ‖V - Em.emb ι (Em.back ι V)‖ ≤ Real.sqrt (8 * ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ^ 2) + rd T C P d * ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖y s‖ := by
  intro V
  have hlat := hIn.lattice
  set B : ∀ s : Nm 𝒯 ι 𝒩 n₀, Set (Fin s.1 × Plane) := fun s => ownCells s.2.cell with hB
  let f : ∀ s : Nm 𝒯 ι 𝒩 n₀, S.KK ω (Fin s.1) := fun s => Em.emb _ (y s)
  let u : ∀ s : Nm 𝒯 ι 𝒩 n₀, S.KK ω (Fin s.1) := fun s => f s - S.KE ω (B s) (f s)
  let Kp : ∀ s : Nm 𝒯 ι 𝒩 n₀, S.KK ω (Fin s.1) →L[ℂ] S.KK ω ι := fun s => S.Kread ω s.2.fac (nbhd (d / 3) (B s))
  have hfK : ∀ s, KOcc (f s) := fun s => kocc_emb Em hlat hω (hy s)
  have huK : ∀ s, KOcc (u s) := fun s => (hfK s).sub ((hfK s).KE (B s))
  have hKp : ∀ s, KRead T ω C s.2.fac P' d' (nbhd (d / 3) (B s)) := fun s => h'.kread s
  -- the region of the synthesis
  set BV : Set (ι × Plane) := Clus.imgReg (fun x : 𝒩 => x.1.1) (ownCells fun x : 𝒩 => 𝒯.D x.1.2) with hBV
  have hVB : S.KE ω BV V = V := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 1
    refine (h.kread s).img BV ?_ _
    rintro x ⟨i, hi, hx⟩
    exact ⟨Names.sub s.2 i, hi, hx⟩
  have hBb : Bornology.IsBounded (Prod.snd '' BV) := by
    obtain ⟨_, p, _, hp⟩ := h.covA.img fun x : 𝒩 => x.1.1
    exact Covered.bounded hp
  -- one small time
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hτ : ∀ n, 0 < τ n := fun n => by positivity
  have hstep : ∀ n, ‖V - Em.emb ι (Em.back ι V)‖ ≤ ∑ s, wgt s * (2 * ‖T.heatH (fun _ => τ n) (y s) - y s‖) + (Real.sqrt (8 * ∑ s, wgt s * ‖u s‖ ^ 2) + rd T C P d * ∑ s, wgt s * ‖y s‖) := by
    intro n
    obtain ⟨Q, _, hQ, _⟩ := lim_compact Em hIn hω (τ n) (hτ n) BV hBb
    refine (back_min Em V (Q V)).trans ?_
    rw [hQ, hVB]
    -- one name
    have hone : ∀ s, Kn S ω s (f s) - S.Kheat ω (fun _ => τ n) (Kn S ω s (f s)) = Kp s (f s - S.Kheat ω (fun _ => τ n) (f s)) - Kp s (u s - S.Kheat ω (fun _ => τ n) (u s)) -
        (S.Kheat ω (fun _ => τ n) (Kn S ω s (f s)) - Kp s (S.Kheat ω (fun _ => τ n) (S.KE ω (B s) (f s)))) := by
      intro s
      have h1 : Kn S ω s (f s) = Kp s (S.KE ω (B s) (f s)) := ((h.kread s).agree hω (hKp s) (subset_nbhd (by positivity) _) (f s)).symm
      have h2 : S.KE ω (B s) (f s) = f s - u s := by simp only [u]; rw [sub_sub_cancel]
      nth_rewrite 1 [h1]
      rw [h2]
      simp only [map_sub]
      abel
    have hsum : V - S.Kheat ω (fun _ => τ n) V = ∑ s, (wgt s : ℂ) • Kp s (f s - S.Kheat ω (fun _ => τ n) (f s)) - ∑ s, (wgt s : ℂ) • Kp s (u s - S.Kheat ω (fun _ => τ n) (u s)) -
        ∑ s, (wgt s : ℂ) • (S.Kheat ω (fun _ => τ n) (Kn S ω s (f s)) - Kp s (S.Kheat ω (fun _ => τ n) (S.KE ω (B s) (f s)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, ← smul_sub, ← smul_sub, ← smul_sub]
      exact congrArg _ (hone s)
    have hwn : ∀ (s : Nm 𝒯 ι 𝒩 n₀) (x : S.KK ω ι), ‖(wgt s : ℂ) • x‖ = wgt s * ‖x‖ := fun s x => by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg s)]
    have b1 : ‖∑ s, (wgt s : ℂ) • Kp s (f s - S.Kheat ω (fun _ => τ n) (f s))‖ ≤ ∑ s, wgt s * (2 * ‖T.heatH (fun _ => τ n) (y s) - y s‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [hwn]
      refine mul_le_mul_of_nonneg_left (((hKp s).norm _).trans (le_of_eq ?_)) (wgt_nonneg s)
      rw [← Em.emb_heat _ _ _ fun _ => (hτ n).le, ← map_sub, LinearIsometry.norm_map, norm_sub_rev]
    have b2 : ‖∑ s, (wgt s : ℂ) • Kp s (u s - S.Kheat ω (fun _ => τ n) (u s))‖ ≤ Real.sqrt (8 * ∑ s, wgt s * ‖u s‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      refine (synth_grow hω h' (fun s => u s - S.Kheat ω (fun _ => τ n) (u s)) fun s => (huK s).sub ((huK s).heat hlat hω _)).trans ?_
      have h3 : ∀ s, wgt s * ‖u s - S.Kheat ω (fun _ => τ n) (u s)‖ ^ 2 ≤ 4 * (wgt s * ‖u s‖ ^ 2) := fun s => by
        have h4 : ‖u s - S.Kheat ω (fun _ => τ n) (u s)‖ ≤ 2 * ‖u s‖ := (norm_sub_le _ _).trans (by linarith [norm_Kheat_le (S := S) (ω := ω) (fun _ => τ n) (u s)])
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        have h6 := mul_le_mul_of_nonneg_left h5 (wgt_nonneg s)
        rw [mul_pow] at h6
        linarith
      calc 2 * ∑ s, wgt s * ‖u s - S.Kheat ω (fun _ => τ n) (u s)‖ ^ 2 ≤ 2 * ∑ s, 4 * (wgt s * ‖u s‖ ^ 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h3 s) zero_le_two
        _ = _ := by rw [← Finset.mul_sum]; ring
    have b3 : ‖∑ s, (wgt s : ℂ) • (S.Kheat ω (fun _ => τ n) (Kn S ω s (f s)) - Kp s (S.Kheat ω (fun _ => τ n) (S.KE ω (B s) (f s))))‖ ≤ rd T C P d * ∑ s, wgt s * ‖y s‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [hwn]
      have h3 := (h.kread s).heat (fun _ => τ n) (f s)
      have h4 : ‖f s‖ = ‖y s‖ := LinearIsometry.norm_map _ _
      rw [h4] at h3
      calc _ ≤ wgt s * (rd T C P d * ‖y s‖) := mul_le_mul_of_nonneg_left h3 (wgt_nonneg s)
        _ = _ := by ring
    rw [hsum]
    refine (norm_sub_le _ _).trans ?_
    have := (norm_sub_le (∑ s, (wgt s : ℂ) • Kp s (f s - S.Kheat ω (fun _ => τ n) (f s))) (∑ s, (wgt s : ℂ) • Kp s (u s - S.Kheat ω (fun _ => τ n) (u s)))).trans (add_le_add b1 b2)
    linarith
  -- the time tends to zero
  have hlim : Tendsto (fun n : ℕ => ∑ s, wgt s * (2 * ‖T.heatH (fun _ => τ n) (y s) - y s‖) + (Real.sqrt (8 * ∑ s, wgt s * ‖u s‖ ^ 2) + rd T C P d * ∑ s, wgt s * ‖y s‖)) atTop
      (nhds (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * (2 * 0) + (Real.sqrt (8 * ∑ s, wgt s * ‖u s‖ ^ 2) + rd T C P d * ∑ s, wgt s * ‖y s‖))) := by
    refine Tendsto.add_const _ (tendsto_finset_sum _ fun s _ => Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
    exact tendsto_iff_norm_sub_tendsto_zero.1 (heatH_small (y s))
  have h7 := ge_of_tendsto' hlim hstep
  simpa using h7

open Classical in
/-- The names of the cells of `t` count once. -/
theorem split_same {X : Type} [AddCommGroup X] [Module ℂ X] (t : Nm 𝒯 ι 𝒩 n₀) (g : Nm 𝒯 ι 𝒩 n₀ → X) (hg : ∀ s, SameCells s t → g s = g t) :
    ∑ s, (wgt s : ℂ) • g s = g t + ∑ s, (if SameCells s t then (0 : ℂ) else (wgt s : ℂ)) • g s := by
  have h2 : g t = ∑ s : Nm 𝒯 ι 𝒩 n₀, (if SameCells s t then (wgt s : ℂ) else 0) • g t := by
    rw [← Finset.sum_smul]
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) (sum_same_eq t)
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one] at h3
    rw [h3, one_smul]
  nth_rewrite 1 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hst : SameCells s t
  · rw [if_pos hst, if_pos hst, zero_smul, add_zero, hg s hst]
  · rw [if_neg hst, if_neg hst, zero_smul, zero_add]

/-- The part of a synthesis in the ultraproduct. -/
theorem PartsOK.one_part (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (Y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) (hYo : ∀ s, T.Occupied (Y s))
    (hsym : ∀ (t : Nm 𝒯 ι 𝒩 n₀) (π : Equiv.Perm (Fin t.1)), Y ⟨t.1, Names.perm t.2 π⟩ = HT.reindex (E := fun _ => T.H) π (Y t)) (t : Nm 𝒯 ι 𝒩 n₀) :
    ‖T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) (∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (Y s))))) - Y t‖ ≤
      ‖Em.emb _ (Y t) - S.KE ω (ownCells t.2.cell) (Em.emb _ (Y t))‖ + rd T C P d * ‖Y t‖ + 4 * rd T C P d * ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖Y s‖ := by
  classical
  have hρ0 : 0 ≤ rd T C P d := h.rd_nonneg
  let G : S.KK ω ι →L[ℂ] T.HH (Fin t.1) := T.occ.comp ((Em.back _).comp (ContinuousLinearMap.adjoint (Kn S ω t)))
  have hG : ∀ W, G W = T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) W)) := fun W => rfl
  have e2 : ∀ s, SameCells s t → G (Kn S ω s (Em.emb _ (Y s))) = G (Kn S ω t (Em.emb _ (Y t))) := by
    intro s hst
    obtain ⟨π, rfl⟩ := sameCells_perm (show SameCells t s from hst.symm)
    rw [hsym t π, h.sym Em hω t π (Y t)]
  have e3 := split_same t (fun s => G (Kn S ω s (Em.emb _ (Y s)))) e2
  have e4 : G (∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (Y s))) = ∑ s, (wgt s : ℂ) • G (Kn S ω s (Em.emb _ (Y s))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have b1 : ‖∑ s, (if SameCells s t then (0 : ℂ) else (wgt s : ℂ)) • G (Kn S ω s (Em.emb _ (Y s)))‖ ≤ 4 * rd T C P d * ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖Y s‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    by_cases hst : SameCells s t
    · rw [if_pos hst, zero_smul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (wgt_nonneg s) (norm_nonneg _))
    · rw [if_neg hst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg s)]
      have h1 : ‖G (Kn S ω s (Em.emb _ (Y s)))‖ ≤ 4 * rd T C P d * ‖Y s‖ := by
        refine norm_le_of_inner (by positivity) fun z hz => ?_
        rw [hG, inner_part]
        refine (h.pair_off hω t s (fun h1 => hst h1.symm) (kocc_emb Em hIn hω (occupied_occ z)) (kocc_emb Em hIn hω (hYo s))).trans ?_
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ((norm_occ_le z).trans hz)) (by positivity)
      calc wgt s * ‖G (Kn S ω s (Em.emb _ (Y s)))‖ ≤ wgt s * (4 * rd T C P d * ‖Y s‖) := mul_le_mul_of_nonneg_left h1 (wgt_nonneg s)
        _ = _ := by ring
  have b2 : ‖G (Kn S ω t (Em.emb _ (Y t))) - Y t‖ ≤ ‖Em.emb _ (Y t) - S.KE ω (ownCells t.2.cell) (Em.emb _ (Y t))‖ + rd T C P d * ‖Y t‖ := by
    have h1 : Y t = T.occ (Em.back _ (Em.emb _ (Y t))) := by rw [back_emb]; exact (hYo t).symm
    have h2 := h.diag t (Em.emb _ (Y t))
    rw [LinearIsometry.norm_map] at h2
    have h3 : G (Kn S ω t (Em.emb _ (Y t))) - Y t = T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) (Kn S ω t (Em.emb _ (Y t))) - Em.emb _ (Y t))) := by
      rw [map_sub, map_sub, ← h1]
      rfl
    rw [h3]
    refine (norm_occ_le _).trans ((norm_back_le Em _).trans ?_)
    calc _ ≤ ‖ContinuousLinearMap.adjoint (Kn S ω t) (Kn S ω t (Em.emb _ (Y t))) - S.KE ω (ownCells t.2.cell) (Em.emb _ (Y t))‖ + ‖S.KE ω (ownCells t.2.cell) (Em.emb _ (Y t)) - Em.emb _ (Y t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ rd T C P d * ‖Y t‖ + ‖Em.emb _ (Y t) - S.KE ω (ownCells t.2.cell) (Em.emb _ (Y t))‖ := add_le_add h2 (le_of_eq (norm_sub_rev _ _))
      _ = _ := by ring
  rw [← hG, e4, e3]
  calc _ = ‖(G (Kn S ω t (Em.emb _ (Y t))) - Y t) + ∑ s, (if SameCells s t then (0 : ℂ) else (wgt s : ℂ)) • G (Kn S ω s (Em.emb _ (Y s)))‖ := congrArg norm (add_sub_right_comm _ _ _)
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add b2 b1)

end synth

/-- The enlarged cells are still small for the distance `d / 3`. -/
theorem grow_num : ∃ D : ℝ, 1 ≤ D ∧ ∀ d ≥ D, Real.exp (d ^ (1 / 10 : ℝ)) + d / 3 ≤ Real.exp (2 * (d / 3) ^ (1 / 10 : ℝ)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 10 * (Nat.factorial 10 : ℝ) := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by rw [hK]; norm_num [Nat.factorial]
  refine ⟨3 * (4 * K) ^ 10, by nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 * K by linarith) (n := 10)], fun d hd => ?_⟩
  have h1 : (4 * K) ^ 10 ≤ d / 3 := (le_div_iff₀ (by norm_num)).2 (by rw [mul_comm]; exact hd)
  have h2 : 1 ≤ d / 3 := (one_le_pow₀ (by linarith)).trans h1
  obtain ⟨v, hv1, hv, hdv⟩ := exists_v (d / 3) h2
  rw [hdv] at h1
  have hvK : 4 * K ≤ v := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by linarith) h1
  rw [← hv]
  have h3 : d ^ (1 / 10 : ℝ) ≤ 6 / 5 * v := by
    have h4 : d ≤ (6 / 5 * v) ^ 10 := by
      have h5 : d = 3 * v ^ 10 := by linarith
      rw [h5, mul_pow]
      have : 0 ≤ v ^ 10 := by positivity
      nlinarith
    calc d ^ (1 / 10 : ℝ) ≤ ((6 / 5 * v) ^ 10) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h6 : d / 3 ≤ Real.exp (6 / 5 * v) := by
    have h7 := Real.pow_div_factorial_le_exp (v / 2) (by linarith) 10
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h7
    have h8 : K ≤ Real.exp (v / 4) := by have := Real.add_one_le_exp (v / 4); linarith
    calc d / 3 = v ^ 10 := hdv
      _ ≤ Real.exp (v / 2) * K := by rw [hK]; linarith
      _ ≤ Real.exp (v / 2) * Real.exp (v / 4) := by gcongr
      _ = Real.exp (3 / 4 * v) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h9 : (2 : ℝ) ≤ Real.exp (4 / 5 * v) := by have := Real.add_one_le_exp (4 / 5 * v); linarith
  calc Real.exp (d ^ (1 / 10 : ℝ)) + d / 3 ≤ Real.exp (6 / 5 * v) + Real.exp (6 / 5 * v) := add_le_add (Real.exp_le_exp.2 h3) h6
    _ = 2 * Real.exp (6 / 5 * v) := by ring
    _ ≤ Real.exp (4 / 5 * v) * Real.exp (6 / 5 * v) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The numbers in the proof of `part_synthesis`. -/
theorem synth_numbers {F M ρ Y2 E ε Se Sb Sc R2 : ℝ} (hF : 1 ≤ F) (hM : 0 ≤ M) (hY2 : 0 ≤ Y2) (hE : 0 ≤ E) (hρE : ρ ^ 2 * (1 + M) ^ 2 ≤ E) (he : Se ≤ ε ^ 2) (hb : Sb ≤ 16 * (ρ ^ 2 * (M ^ 2 * Y2)))
    (hc : Sc ≤ F * (2 * R2)) (hR : R2 ≤ 16 * ε ^ 2 + 2 * (ρ ^ 2 * (M * Y2))) : 4 * (Se + ρ ^ 2 * Y2 + Sb + Sc) ≤ (4 * (1 + 32 * F) + 4 * (17 + 4 * F)) * (ε ^ 2 + E * Y2) := by
  have hF0 : 0 ≤ F := by linarith
  have h1 : 1 + 16 * M ^ 2 + 4 * F * M ≤ (17 + 4 * F) * (1 + M) ^ 2 := by nlinarith [mul_nonneg hF0 hM, mul_nonneg hF0 (sq_nonneg M)]
  have h2 : (1 + 16 * M ^ 2 + 4 * F * M) * (ρ ^ 2 * Y2) ≤ (17 + 4 * F) * (E * Y2) := by
    calc (1 + 16 * M ^ 2 + 4 * F * M) * (ρ ^ 2 * Y2) ≤ (17 + 4 * F) * (1 + M) ^ 2 * (ρ ^ 2 * Y2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (17 + 4 * F) * ((ρ ^ 2 * (1 + M) ^ 2) * Y2) := by ring
      _ ≤ _ := by gcongr
  have h3 : F * (2 * R2) ≤ F * (2 * (16 * ε ^ 2 + 2 * (ρ ^ 2 * (M * Y2)))) := by gcongr
  have h4 : 0 ≤ E * Y2 := by positivity
  have h5 : 0 ≤ F * (E * Y2) := by positivity
  have h6 : 0 ≤ F * ε ^ 2 := by positivity
  calc 4 * (Se + ρ ^ 2 * Y2 + Sb + Sc) ≤ 4 * (ε ^ 2 + ρ ^ 2 * Y2 + 16 * (ρ ^ 2 * (M ^ 2 * Y2)) + F * (2 * (16 * ε ^ 2 + 2 * (ρ ^ 2 * (M * Y2))))) := by linarith
    _ = 4 * (1 + 32 * F) * ε ^ 2 + 4 * ((1 + 16 * M ^ 2 + 4 * F * M) * (ρ ^ 2 * Y2)) := by ring
    _ ≤ 4 * (1 + 32 * F) * ε ^ 2 + 4 * ((17 + 4 * F) * (E * Y2)) := by linarith
    _ ≤ _ := by nlinarith [sq_nonneg ε]

theorem four_sq (x1 x2 x3 x4 : ℝ) : (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]

/-- Both systems of cells are good. -/
theorem partsOK2 (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ : ℕ) : ∃ C d₁ d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) →
    𝒯.Fits s d → (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) →
      ∃ P P' d' : ℝ, PartsOK T ω C d₁ 𝒯 ι 𝒩 n₀ P d ∧ PartsOK T ω C d₁ (grow 𝒯 (d / 3)) ι (𝒩 : Finset (ι × (grow 𝒯 (d / 3)).Z)) n₀ P' d' ∧
        rd T C P d * (1 + (n₀ + 1) * (𝒩.card + 1) ^ n₀) ^ 2 ≤ Real.exp (-(T.m / 12 * d)) := by
  obtain ⟨C, d₁, d₀, hC, hd₁, hd₁₀, H⟩ := partsOK (S := S) (T := T) (ω := ω) hIn hω n₀
  obtain ⟨D, hD, hnum⟩ := grow_num
  refine ⟨C, d₁, max D (3 * d₀), hC, hD.trans (le_max_left _ _), fun 𝒯 s d ι _ 𝒩 hd hs hfit h𝒩 => ?_⟩
  have hd1 : D ≤ d := (le_max_left _ _).trans hd
  have hd3 : 3 * d₀ ≤ d := (le_max_right _ _).trans hd
  have hd0 : 0 ≤ d := by linarith
  have hn := hnum d hd1
  obtain ⟨h1, h2, _⟩ := H 𝒯 s d ι 𝒩 (by linarith) (exp_two_le d hd0 hs) hfit (exp_two_le d hd0 h𝒩)
  have hfit' : (grow 𝒯 (d / 3)).Fits (s + d / 3) (d / 3) := by
    have := fits_grow (r := d / 3) hfit
    rwa [show d - 2 * (d / 3) = d / 3 by ring] at this
  have hcard : (𝒩.card : ℝ) ≤ Real.exp (2 * (d / 3) ^ (1 / 10 : ℝ)) := by linarith
  obtain ⟨h3, _, _⟩ := H (grow 𝒯 (d / 3)) (s + d / 3) (d / 3) ι 𝒩 (by linarith) (by linarith) hfit' hcard
  exact ⟨_, _, _, h1, h3, h2⟩

set_option maxHeartbeats 1600000 in
-- one long estimate with many constants
/-- **`part_synthesis` of `Calculus/Frame.lean`.** -/
theorem part_synthesis (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ n₁ : ℕ) : ∃ c d₀ C : ℝ, 0 < c ∧ ∀ (𝒯 : Cutting) (s d : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)), d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d →
    (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ → ∀ (ε : ℝ) (y : ∀ n : Fin (n₀ + 1), Names 𝒯 (ι := ι) 𝒩 n → T.HH (Fin n)), (∀ n p, T.Occupied (y n p)) →
      (∀ (n : Fin (n₀ + 1)) (p : Names 𝒯 (ι := ι) 𝒩 n) (π : Equiv.Perm (Fin n)) (q : Names 𝒯 (ι := ι) 𝒩 n), q.1 = p.1 ∘ π → HT.reindex π (y n p) = y n q) →
      (∑ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖Em.emb _ (y n p) - S.KE ω (ownCells p.cell) (Em.emb _ (y n p))‖ ^ 2 ≤ ε ^ 2) →
        ∑ m : Fin (n₀ + 1), ∑ q : Names 𝒯 (ι := ι) 𝒩 m, ‖Em.part q.fac q.cell (∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p, Em.readH p.fac p.cell (y n p)) - y m q‖ ^ 2 ≤
          C * (ε ^ 2 + Real.exp (-(c * d)) * ∑ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖y n p‖ ^ 2) := by
  classical
  have hm := T.m_pos
  obtain ⟨C, d₁, d₀, hC, hd₀, H⟩ := partsOK2 (S := S) (T := T) (ω := ω) hIn.lattice hω n₀
  set F : ℝ := (n₀.factorial : ℝ) with hF
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n₀)
  refine ⟨T.m / 12, d₀, 4 * (1 + 32 * F) + 4 * (17 + 4 * F), by positivity, fun 𝒯 s d ι _ _ 𝒩 hd hs hfit h𝒩 _ ε y hy hsym hε => ?_⟩
  obtain ⟨P, P', d', h, h', hsmall⟩ := H 𝒯 s d ι 𝒩 hd hs hfit h𝒩
  have hd0 : 0 ≤ d := by linarith
  set ρ := rd T C P d with hρ
  have hρ0 : 0 ≤ ρ := h.rd_nonneg
  have hρ1 : ρ ≤ 1 := h.small.trans (by norm_num)
  set M : ℝ := (n₀ + 1) * (𝒩.card + 1) ^ n₀ with hM
  have hM0 : 0 ≤ M := by positivity
  let Y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1) := fun s => y s.1 s.2
  have hYo : ∀ s, T.Occupied (Y s) := fun s => hy s.1 s.2
  let e : Nm 𝒯 ι 𝒩 n₀ → ℝ := fun s => ‖Em.emb _ (Y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (Y s))‖
  have he0 : ∀ s, 0 ≤ e s := fun s => norm_nonneg _
  have he : ∑ s, e s ^ 2 ≤ ε ^ 2 := by rw [Fintype.sum_sigma]; exact hε
  set Y2 := ∑ s, ‖Y s‖ ^ 2 with hY2
  have hY20 : 0 ≤ Y2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  set A := ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖Y s‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg s) (norm_nonneg _)
  have hA2 : A ^ 2 ≤ M * Y2 := by
    have h1 : A ≤ ∑ s, ‖Y s‖ := Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (norm_nonneg _) (wgt_le_one s)
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Nm 𝒯 ι 𝒩 n₀))) (f := fun s => ‖Y s‖)
    rw [Finset.card_univ] at h2
    exact (pow_le_pow_left₀ hA0 h1 2).trans (h2.trans (mul_le_mul_of_nonneg_right card_nm_le hY20))
  set V := ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (Y s)) with hV
  set R := V - Em.emb ι (Em.back ι V) with hR
  -- the synthesis
  have eV : ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (y n p) = Em.back ι V := by
    rw [sum_names fun n p => Em.readH p.fac p.cell (y n p), hV, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; rfl
  rw [eV]
  have hRn : ‖R‖ ^ 2 ≤ 16 * ε ^ 2 + 2 * (ρ ^ 2 * (M * Y2)) := by
    have h1 := h.near Em hIn hω h' hd0 Y hYo
    have h2 : ∑ s, wgt s * e s ^ 2 ≤ ε ^ 2 := (Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (sq_nonneg _) (wgt_le_one s)).trans he
    have h3 : 0 ≤ ∑ s, wgt s * e s ^ 2 := Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg s) (sq_nonneg _)
    have h4 : ‖R‖ ≤ Real.sqrt (8 * ∑ s, wgt s * e s ^ 2) + ρ * A := h1
    calc ‖R‖ ^ 2 ≤ (Real.sqrt (8 * ∑ s, wgt s * e s ^ 2) + ρ * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ 2 * Real.sqrt (8 * ∑ s, wgt s * e s ^ 2) ^ 2 + 2 * (ρ * A) ^ 2 := by nlinarith [sq_nonneg (Real.sqrt (8 * ∑ s, wgt s * e s ^ 2) - ρ * A)]
      _ = 16 * ∑ s, wgt s * e s ^ 2 + 2 * (ρ ^ 2 * A ^ 2) := by rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by gcongr
  let c : Nm 𝒯 ι 𝒩 n₀ → ℝ := fun t => ‖T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) R))‖
  have hcsum : ∑ t, c t ^ 2 ≤ F * (2 * ‖R‖ ^ 2) := by
    have h1 := h.dual Em hIn.lattice hω R
    have h2 : ∀ t : Nm 𝒯 ι 𝒩 n₀, c t ^ 2 ≤ F * (wgt t * c t ^ 2) := fun t => by
      have h3 : 1 ≤ F * wgt t := by
        unfold wgt
        rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast Nat.factorial_pos _), hF]
        exact_mod_cast Nat.factorial_le (Nat.lt_succ_iff.1 t.1.2)
      nlinarith [sq_nonneg (c t)]
    calc ∑ t, c t ^ 2 ≤ ∑ t, F * (wgt t * c t ^ 2) := Finset.sum_le_sum fun t _ => h2 t
      _ = F * ∑ t, wgt t * c t ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  -- one part
  have hone : ∀ t : Nm 𝒯 ι 𝒩 n₀, ‖Em.part t.2.fac t.2.cell (Em.back ι V) - Y t‖ ≤ e t + ρ * ‖Y t‖ + 4 * ρ * A + c t := by
    intro t
    have h1 := h.one_part Em hIn.lattice hω Y hYo (fun t π => (hsym t.1 t.2 π (Names.perm t.2 π) rfl).symm) t
    have h2 : Em.part t.2.fac t.2.cell (Em.back ι V) - Y t =
        (T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) V)) - Y t) - T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) R)) := by
      rw [part_apply, hR, map_sub, map_sub, map_sub]
      abel
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  -- the sum of the squares
  have hsum : ∑ m : Fin (n₀ + 1), ∑ q : Names 𝒯 (ι := ι) 𝒩 m, ‖Em.part q.fac q.cell (Em.back ι V) - y m q‖ ^ 2 = ∑ t : Nm 𝒯 ι 𝒩 n₀, ‖Em.part t.2.fac t.2.cell (Em.back ι V) - Y t‖ ^ 2 := by
    rw [Fintype.sum_sigma]
  have hsum2 : ∑ n : Fin (n₀ + 1), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ‖y n p‖ ^ 2 = Y2 := by rw [hY2, Fintype.sum_sigma]
  rw [hsum, hsum2]
  have hsq : ∀ t : Nm 𝒯 ι 𝒩 n₀, ‖Em.part t.2.fac t.2.cell (Em.back ι V) - Y t‖ ^ 2 ≤ 4 * (e t ^ 2 + ρ ^ 2 * ‖Y t‖ ^ 2 + 16 * (ρ ^ 2 * A ^ 2) + c t ^ 2) := fun t => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hone t) 2).trans ?_
    refine (four_sq (e t) (ρ * ‖Y t‖) (4 * ρ * A) (c t)).trans (le_of_eq ?_)
    ring
  have hcard : (∑ _t : Nm 𝒯 ι 𝒩 n₀, 16 * (ρ ^ 2 * A ^ 2)) ≤ 16 * (ρ ^ 2 * (M ^ 2 * Y2)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card (Nm 𝒯 ι 𝒩 n₀) : ℝ) * (16 * (ρ ^ 2 * A ^ 2)) ≤ M * (16 * (ρ ^ 2 * (M * Y2))) := mul_le_mul card_nm_le (by gcongr) (by positivity) hM0
      _ = _ := by ring
  set E := Real.exp (-(T.m / 12 * d)) with hE
  have hρE : ρ ^ 2 * (1 + M) ^ 2 ≤ E := by
    refine le_trans ?_ hsmall
    have : ρ ^ 2 ≤ ρ := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc ∑ t : Nm 𝒯 ι 𝒩 n₀, ‖Em.part t.2.fac t.2.cell (Em.back ι V) - Y t‖ ^ 2 ≤ ∑ t : Nm 𝒯 ι 𝒩 n₀, 4 * (e t ^ 2 + ρ ^ 2 * ‖Y t‖ ^ 2 + 16 * (ρ ^ 2 * A ^ 2) + c t ^ 2) := Finset.sum_le_sum fun t _ => hsq t
    _ = 4 * (∑ t, e t ^ 2 + ρ ^ 2 * Y2 + ∑ _t : Nm 𝒯 ι 𝒩 n₀, 16 * (ρ ^ 2 * A ^ 2) + ∑ t, c t ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := synth_numbers hF1 hM0 hY20 (Real.exp_pos _).le hρE he hcard hcsum hRn

end

end IsingCompleteness.Mot
