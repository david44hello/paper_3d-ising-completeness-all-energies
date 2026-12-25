-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInnerMix
public import IsingCompleteness.Velocity.MainRows
public import IsingCompleteness.Limit.EmbeddingMain
public import IsingCompleteness.Proofs.PropTraceclass

/-!
# Scalar products of products of local functionals over distant regions

The scalar product of two products of local functionals over the regions `t V c` is, up to an error that tends to zero, the product of the scalar products of the factors.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutInner
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter Emb

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence}

/-! ### Values on the lattice -/

/-- A local functional as a function of polynomial growth. -/
noncomputable def lv (A : LocalFunctional) : TraceclassAux.LV := ⟨A.d, A.f, A.F, A.test, TraceclassAux.growth_bdd A.continuous A.bounded⟩

lemma lv_val (A : LocalFunctional) (k : ℕ) (σ : Spins) : (lv A).val S k σ = A.F fun i => S.field k (A.f i) σ := rfl

lemma rval_eq (A : LocalFunctional) (k : ℕ) (σ : Spins) : (lv A).rval S k σ = (lv A).val S k (Localtrace.reflS σ) := by
  change A.F _ = A.F _
  congr 1
  funext i
  exact (field_refl (A.f i) σ).symm

lemma val_product {n : ℕ} (A : Fin n → LocalFunctional) (k : ℕ) (σ : Spins) :
    (lv (LocalFunctional.product A)).val S k σ = ∏ i, (lv (A i)).val S k σ := by
  let val : (i : Fin n) × Fin (A i).d → ℝ := fun p => S.field k ((A p.1).f p.2) σ
  change ∏ i, (A i).F (fun j => val (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩))) = ∏ i, (A i).F fun j => val ⟨i, j⟩
  simp only [Equiv.symm_apply_apply]

lemma val_one (k : ℕ) (σ : Spins) : (lv oneL).val S k σ = 1 := rfl

lemma sq_rval (A : LocalFunctional) (k : ℕ) (hR : 0 < S.R k) : ∫ σ, ‖(lv A).rval S k σ‖ ^ 2 ∂(S.μ k) = ∫ σ, ‖(lv A).val S k σ‖ ^ 2 ∂(S.μ k) := by
  have h := Localtrace.bulk_refl (S.β_mem k).1.le (S.bulk k)
  have hm : Measurable fun σ => ‖(lv A).val S k σ‖ ^ 2 := ((lv A).val_bdd S k hR).1.norm.pow_const 2
  simp only [rval_eq]
  have h1 := integral_map (μ := S.μ k) h.measurable.aemeasurable (f := fun σ => ‖(lv A).val S k σ‖ ^ 2) hm.aestronglyMeasurable
  rw [h.map_eq] at h1
  exact h1.symm

/-! ### Regions -/

/-- The sites over the region `E` at the times in `[-h, h]`. -/
noncomputable def boxOf (R : ℕ) (E : Set (ℝ × ℝ)) (h : ℝ) (m : ℕ) : Finset Site := by
  classical exact (cube (m * R)).filter fun x => ((x.1 : ℝ) / R, (x.2.1 : ℝ) / R) ∈ E ∧ |(x.2.2 : ℝ) / R| ≤ h

lemma mem_boxOf {R : ℕ} {E : Set (ℝ × ℝ)} {h : ℝ} {m : ℕ} {x : Site} :
    x ∈ boxOf R E h m ↔ x ∈ cube (m * R) ∧ ((x.1 : ℝ) / R, (x.2.1 : ℝ) / R) ∈ E ∧ |(x.2.2 : ℝ) / R| ≤ h := by
  classical exact Finset.mem_filter

lemma boxOf_covered {R : ℕ} (hR : 0 < R) (E : Set (ℝ × ℝ)) (h : ℝ) (m : ℕ) : CoveredBy R ((2 * m + 1) ^ 3) (boxOf R E h m : Set Site) := by
  obtain ⟨p, hp, z, hz⟩ := cube_covered R m hR
  subst hp
  exact ⟨z, fun x hx => hz x (Finset.mem_coe.2 (mem_boxOf.1 (Finset.mem_coe.1 hx)).1)⟩

lemma boxOf_dist {R : ℕ} (hR : 0 < R) {E E' : Set (ℝ × ℝ)} {h : ℝ} {m : ℕ} {d : ℝ} (hd : ∀ a ∈ E, ∀ b ∈ E', d ≤ dist a b) :
    ∀ x ∈ boxOf R E h m, ∀ y ∈ boxOf R E' h m, d * R ≤ (siteDist x y : ℝ) := by
  intro x hx y hy
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := hd _ (mem_boxOf.1 hx).2.1 _ (mem_boxOf.1 hy).2.1
  have h2 : ∀ a b : ℤ, dist ((a : ℝ) / R) ((b : ℝ) / R) * R = ((|a - b| : ℤ) : ℝ) := fun a b => by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR', div_mul_cancel₀ _ hR'.ne']
    push_cast; rfl
  refine (mul_le_mul_of_nonneg_right h1 hR'.le).trans ?_
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ hR'.le, h2, h2]
  unfold siteDist
  exact max_le (by exact_mod_cast le_max_left _ _) (by exact_mod_cast (le_max_left |x.2.1 - y.2.1| |x.2.2 - y.2.2|).trans (le_max_right _ _))

/-- A field with a test over `E` depends on the spins over `E`. -/
lemma field_boxOf {k : ℕ} (hR : 0 < S.R k) {E : Set (ℝ × ℝ)} {h : ℝ} {m : ℕ} (hE : E ⊆ Metric.closedBall 0 m) (hh : h ≤ m) {f : Vec3 → ℝ}
    (hf : ∀ x, f x ≠ 0 → (x.1, x.2.1) ∈ E ∧ |x.2.2| ≤ h) : LocalOn (boxOf (S.R k) E h m) (S.field k f) := by
  intro σ τ hστ
  unfold ScalingSequence.field
  congr 1
  refine finsum_congr fun i => ?_
  by_cases h0 : f ((i.1 : ℝ) / S.R k, (i.2.1 : ℝ) / S.R k, (i.2.2 : ℝ) / S.R k) = 0
  · rw [h0, zero_mul, zero_mul]
  · have h1 := hf _ h0
    have hR' : (0 : ℝ) < S.R k := by exact_mod_cast hR
    have h2 : ∀ n : ℤ, |(n : ℝ) / S.R k| ≤ m → n ∈ Finset.Icc (-((m * S.R k : ℕ) : ℤ)) ((m * S.R k : ℕ) : ℤ) := by
      intro n hn
      rw [abs_div, abs_of_pos hR', div_le_iff₀ hR'] at hn
      have h4 : |n| ≤ ((m * S.R k : ℕ) : ℤ) := by exact_mod_cast hn
      exact Finset.mem_Icc.2 (abs_le.1 h4)
    have h3 := hE h1.1
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    rw [hστ i (mem_boxOf.2 ⟨Finset.mem_product.2 ⟨h2 _ h3.1, Finset.mem_product.2 ⟨h2 _ h3.2, h2 _ (h1.2.trans hh)⟩⟩, h1⟩)]

/-- The functional has its tests over `E` and at times at most `h`. -/
def Within (A : LocalFunctional) (E : Set (ℝ × ℝ)) (h : ℝ) : Prop := A.Over E ∧ ∀ j, ∀ x ∈ tsupport (A.f j), x.2.2 ≤ h

lemma val_loc {k : ℕ} (hR : 0 < S.R k) {E : Set (ℝ × ℝ)} {h : ℝ} {m : ℕ} (hE : E ⊆ Metric.closedBall 0 m) (hh : h ≤ m) {A : LocalFunctional} (hA : Within A E h) :
    LocalOn (boxOf (S.R k) E h m) ((lv A).val S k) ∧ LocalOn (boxOf (S.R k) E h m) ((lv A).rval S k) := by
  have key : ∀ j, ∀ x, A.f j x ≠ 0 → (x.1, x.2.1) ∈ E ∧ |x.2.2| ≤ h := fun j x hx => by
    have h1 := subset_tsupport _ hx
    have h2 : 0 < x.2.2 := (A.test j).2 h1
    exact ⟨hA.1 j x h1, by rw [abs_of_pos h2]; exact hA.2 j x h1⟩
  constructor
  · intro σ τ hστ
    change A.F _ = A.F _
    congr 1
    funext j
    exact field_boxOf hR hE hh (key j) σ τ hστ
  · intro σ τ hστ
    change A.F _ = A.F _
    congr 1
    funext j
    refine field_boxOf hR hE hh (f := fun x => A.f j (reflectTime x)) (fun x hx => ?_) σ τ hστ
    have h1 := key j _ hx
    simpa [reflectTime] using h1

lemma within_one (E : Set (ℝ × ℝ)) (h : ℝ) : Within oneL E h := ⟨fun i => i.elim0, fun i => i.elim0⟩

lemma moment_one : oneL.MomentLE S 1 := Eventually.of_forall fun k => by
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  simp [oneL]

/-! ### The estimate at one time -/

variable {T : ScalingLimit S}

/-- The scalar product of two products over distant regions. -/
lemma cluster_bound {C ν d₀ : ℝ} {k₀ : ℕ} (hC : 0 < C) (hB : ∀ k ≥ k₀, ∀ d ≥ d₀, S.PinsBulk k d C ν) {κ : Type} [Fintype κ] (E : κ → Set (ℝ × ℝ)) {h : ℝ} {m : ℕ}
    (hE : ∀ c, E c ⊆ Metric.closedBall 0 m) (hh : h ≤ m) {d : ℝ} (hd0 : 0 < d) (hd : d₀ ≤ d) (hsep : ∀ c c', c ≠ c' → ∀ a ∈ E c, ∀ b ∈ E c', d ≤ dist a b)
    {A B : κ → LocalFunctional} (hA : ∀ c, Within (A c) (E c) h) (hB' : ∀ c, Within (B c) (E c) h) {M : ℝ} (hMA : ∀ c, (A c).MomentLE S M) (hMB : ∀ c, (B c).MomentLE S M)
    {PA PB : LocalFunctional} (hPA : ∀ k σ, (lv PA).val S k σ = ∏ c, (lv (A c)).val S k σ) (hPB : ∀ k σ, (lv PB).val S k σ = ∏ c, (lv (B c)).val S k σ) :
    ‖⟪T.vecOf PA, T.vecOf PB⟫_ℂ - ∏ c, ⟪T.vecOf (A c), T.vecOf (B c)⟫_ℂ‖ ≤
      (Real.exp (C * ((2 * m + 1) ^ 3 : ℕ) * Real.exp (-(ν * d))) ^ Fintype.card κ - 1) * M ^ Fintype.card κ := by
  let φ : ℕ → κ → Spins → ℂ := fun k c σ => star ((lv (A c)).rval S k σ) * (lv (B c)).val S k σ
  have h1 : Tendsto (fun k => ∫ σ, ∏ c, φ k c σ ∂(S.μ k)) atTop (nhds ⟪T.vecOf PA, T.vecOf PB⟫_ℂ) := by
    refine (TraceclassAux.LV.tendsto T (lv PA) (lv PB)).congr fun k => ?_
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [φ, rval_eq, hPA, hPB, Finset.prod_mul_distrib, star_prod]
  have h2 : Tendsto (fun k => ∏ c, ∫ σ, φ k c σ ∂(S.μ k)) atTop (nhds (∏ c, ⟪T.vecOf (A c), T.vecOf (B c)⟫_ℂ)) :=
    tendsto_finsetProd _ fun c _ => TraceclassAux.LV.tendsto T (lv (A c)) (lv (B c))
  refine le_of_tendsto (h1.sub h2).norm ?_
  filter_upwards [eventually_ge_atTop k₀, TraceclassAux.eventually_R T, eventually_all.2 hMA, eventually_all.2 hMB] with k hk hR hkA hkB
  have hp : IsProbabilityMeasure (S.μ k) := (S.bulk k).1
  have hloc : ∀ c, LocalOn (boxOf (S.R k) (E c) h m) (φ k c) := fun c σ τ hστ => by
    simp only [φ]
    rw [(val_loc hR (hE c) hh (hA c)).2 σ τ hστ, (val_loc hR (hE c) hh (hB' c)).1 σ τ hστ]
  have h3 := (mix_prod (hB k hk d hd) hC.le hd0 hR Finset.univ (fun c => boxOf (S.R k) (E c) h m) (fun c => boxOf_covered hR (E c) h m)
    (fun c c' hc => boxOf_dist hR (hsep c c' hc)) (φ k) hloc).1
  refine h3.trans ?_
  rw [Finset.card_univ]
  have h4 : ∀ c, ∫ σ, ‖φ k c σ‖ ∂(S.μ k) ≤ M := fun c => by
    have i1 : ∀ u : Spins → ℂ, (Measurable u ∧ ∃ N, ∀ σ, ‖u σ‖ ≤ N) → Integrable (fun σ => ‖u σ‖ ^ 2) (S.μ k) := fun u ⟨hu, N, hN⟩ =>
      Integrable.of_bound (hu.norm.pow_const 2).aestronglyMeasurable (N ^ 2) (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN σ) 2)
    have i2 := i1 _ ((lv (A c)).rval_bdd S k hR)
    have i3 := i1 _ ((lv (B c)).val_bdd S k hR)
    have i4 : ∫ σ, ‖φ k c σ‖ ∂(S.μ k) ≤ ∫ σ, (1 / 2) * (‖(lv (A c)).rval S k σ‖ ^ 2 + ‖(lv (B c)).val S k σ‖ ^ 2) ∂(S.μ k) := by
      refine integral_mono (TraceclassAux.integrable_pair (lv (A c)) (lv (B c)) S k hR).norm ((i2.add i3).const_mul _) fun σ => ?_
      simp only [φ, norm_mul, norm_star]
      nlinarith [sq_nonneg (‖(lv (A c)).rval S k σ‖ - ‖(lv (B c)).val S k σ‖)]
    rw [integral_const_mul, integral_add i2 i3, sq_rval _ k hR] at i4
    have i5 := hkA c
    have i6 := hkB c
    simp only [lv_val] at i4
    linarith
  have hq : 1 ≤ Real.exp (C * ((2 * m + 1) ^ 3 : ℕ) * Real.exp (-(ν * d))) := Real.one_le_exp (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (one_le_pow₀ hq))
  calc ∏ c, ∫ σ, ‖φ k c σ‖ ∂(S.μ k) ≤ ∏ _c : κ, M := Finset.prod_le_prod₀ (fun c _ => integral_nonneg fun _ => norm_nonneg _) fun c _ => h4 c
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-! ### Large times -/

lemma error_tendsto {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (C : ℝ) (ρ N : ℕ) (M : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (C * ((2 * (⌈t⌉₊ * ρ) + 1) ^ 3 : ℕ) * Real.exp (-(ν * (t * δ)))) ^ N - 1) * M) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => (((2 * (⌈t⌉₊ * ρ) + 1) ^ 3 : ℕ) : ℝ) * Real.exp (-(ν * (t * δ)))) atTop (nhds 0) := by
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (ν * δ) (mul_pos hν hδ)).const_mul ((4 * ρ + 1 : ℝ) ^ 3)
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h3 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht)]
    have h4 : (((2 * (⌈t⌉₊ * ρ) + 1) ^ 3 : ℕ) : ℝ) ≤ (4 * ρ + 1 : ℝ) ^ 3 * t ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have h5 : (⌈t⌉₊ : ℝ) * ρ ≤ 2 * t * ρ := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      nlinarith
    exact (mul_le_mul h4 (le_of_eq (congrArg Real.exp (show -(ν * (t * δ)) = -(ν * δ) * t by ring))) (Real.exp_pos _).le (by positivity)).trans (le_of_eq (mul_assoc _ _ _))
  have h6 := ((((Real.continuous_exp.tendsto _).comp (h1.const_mul C)).pow N).sub_const 1).mul_const M
  simp only [mul_zero, Real.exp_zero, one_pow, sub_self, zero_mul] at h6
  refine h6.congr fun t => ?_
  simp only [Function.comp, mul_assoc]

/-- **Products of local functionals over the regions `t V c` are independent** in the limit of large times. -/
theorem cluster_tendsto (hIn : LatticeInputs T) {κ : Type} [Fintype κ] (V : κ → Set (ℝ × ℝ)) (hV : ∀ c, Bornology.IsBounded (V c)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ c c', c ≠ c' → ∀ a ∈ V c, ∀ b ∈ V c', δ ≤ dist a b) (A B : ℝ → κ → LocalFunctional) {h M : ℝ}
    (hA : ∀ᶠ t in atTop, ∀ c, Within (A t c) (t • V c) h ∧ (A t c).MomentLE S M) (hB : ∀ᶠ t in atTop, ∀ c, Within (B t c) (t • V c) h ∧ (B t c).MomentLE S M)
    (PA PB : ℝ → LocalFunctional) (hPA : ∀ t k σ, (lv (PA t)).val S k σ = ∏ c, (lv (A t c)).val S k σ) (hPB : ∀ t k σ, (lv (PB t)).val S k σ = ∏ c, (lv (B t c)).val S k σ) :
    Tendsto (fun t => ⟪T.vecOf (PA t), T.vecOf (PB t)⟫_ℂ - ∏ c, ⟪T.vecOf (A t c), T.vecOf (B t c)⟫_ℂ) atTop (nhds 0) := by
  have hm0 := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, hp⟩ := lem_pins_proof T hIn.extremal hIn.exterior (T.m / 2) (half_pos hm0) (half_lt_self hm0)
  choose r hr using fun c => (hV c).subset_closedBall 0
  obtain ⟨ρ, hρ⟩ := exists_nat_ge (max h (∑ c, |r c|))
  have hρ1 : h ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : ∀ c, V c ⊆ Metric.closedBall 0 ρ := fun c => (hr c).trans (Metric.closedBall_subset_closedBall
    (((le_abs_self _).trans (Finset.single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))).trans ((le_max_right _ _).trans hρ)))
  refine squeeze_zero_norm' ?_ (error_tendsto (half_pos hm0) hδ C ρ (Fintype.card κ) (M ^ Fintype.card κ))
  filter_upwards [hA, hB, eventually_ge_atTop 1, (tendsto_id.atTop_mul_const hδ).eventually_ge_atTop d₀] with t hAt hBt ht hd
  have ht0 : 0 < t := by linarith
  have hc : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hball : ∀ c, t • V c ⊆ Metric.closedBall 0 ((⌈t⌉₊ * ρ : ℕ) : ℝ) := fun c => by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 (hρ2 c hx)
    rw [mem_closedBall_zero_iff]
    change ‖t • x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    push_cast
    exact mul_le_mul hc h1 (norm_nonneg _) (Nat.cast_nonneg _)
  have hh : h ≤ ((⌈t⌉₊ * ρ : ℕ) : ℝ) := by
    push_cast
    exact hρ1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (ht.trans hc))
  refine cluster_bound (T := T) hC (fun k hk d hd => (hp k d hk hd).1) (fun c => t • V c) hball hh (mul_pos ht0 hδ) hd (fun c c' hcc => ?_)
    (fun c => (hAt c).1) (fun c => (hBt c).1) (fun c => (hAt c).2) (fun c => (hBt c).2) (hPA t) (hPB t)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  change t * δ ≤ dist (t • a) (t • b)
  rw [dist_smul₀, Real.norm_of_nonneg ht0.le]
  exact mul_le_mul_of_nonneg_left (hsep c c' hcc a ha b hb) ht0.le

end IsingCompleteness.VelMain.OutInner
