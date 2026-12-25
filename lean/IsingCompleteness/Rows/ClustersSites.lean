-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersMeas

/-!
# Clusters: sets of sites in the copies, and locality
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

section alg
variable {ι : Type}

theorem copyAlg_mono {A B : Set (ι × Site)} (h : A ⊆ B) : copyAlg A ≤ copyAlg B :=
  iSup₂_le fun z hz => le_iSup₂_of_le (f := fun (z : ι × Site) (_ : z ∈ B) => MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤) z (h hz) le_rfl

theorem copyAlg_union (A B : Set (ι × Site)) : copyAlg (A ∪ B) = copyAlg A ⊔ copyAlg B := by
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rcases hz with hz | hz
    · exact le_trans (le_iSup₂_of_le (f := fun (z : ι × Site) (_ : z ∈ A) => MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤) z hz le_rfl) le_sup_left
    · exact le_trans (le_iSup₂_of_le (f := fun (z : ι × Site) (_ : z ∈ B) => MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤) z hz le_rfl) le_sup_right
  · exact sup_le (copyAlg_mono Set.subset_union_left) (copyAlg_mono Set.subset_union_right)

theorem copyAlg_empty : copyAlg (∅ : Set (ι × Site)) = ⊥ := by simp [copyAlg]

/-- The spins on `A`, as a configuration on `A`. -/
def restr (A : Set (ι × Site)) (σ : ι → Spins) : A → Bool := fun z => σ z.1.1 z.1.2

theorem copyAlg_eq_comap (A : Set (ι × Site)) : copyAlg A = MeasurableSpace.comap (restr A) MeasurableSpace.pi := by
  have : (MeasurableSpace.pi : MeasurableSpace (A → Bool)) = ⨆ z : A, MeasurableSpace.comap (fun u : A → Bool => u z) ⊤ := rfl
  rw [this, MeasurableSpace.comap_iSup, copyAlg, iSup_subtype']
  refine iSup_congr fun z => ?_
  rw [MeasurableSpace.comap_comp]; rfl

theorem measurable_restr (A : Set (ι × Site)) : Measurable[copyAlg A] (restr A) := by
  rw [copyAlg_eq_comap]; exact comap_measurable _

/-- A measurable function for `copyAlg A` depends on the spins in `A` only. -/
theorem dep_of_measurable {A : Set (ι × Site)} {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] {f : (ι → Spins) → Z}
    (hf : Measurable[copyAlg A] f) {σ τ : ι → Spins} (h : ∀ z ∈ A, σ z.1 z.2 = τ z.1 z.2) : f σ = f τ := by
  rw [copyAlg_eq_comap] at hf
  exact Measurable.factorsThrough hf (funext fun z => h z.1 z.2)

theorem mem_iff_of_measurable {A : Set (ι × Site)} {s : Set (ι → Spins)} (hs : MeasurableSet[copyAlg A] s) {σ τ : ι → Spins}
    (h : ∀ z ∈ A, σ z.1 z.2 = τ z.1 z.2) : σ ∈ s ↔ τ ∈ s := by
  rw [copyAlg_eq_comap] at hs
  obtain ⟨t, _, rfl⟩ := hs
  have : restr A σ = restr A τ := funext fun z => h z.1 z.2
  simp only [Set.mem_preimage, this]

/-- A map of configurations is measurable for `copyAlg` if every spin of the image over `A` is a spin over `B`. -/
theorem measurable_copyAlg_of {κ : Type} {A : Set (ι × Site)} {B : Set (κ × Site)} {Φ : (κ → Spins) → ι → Spins}
    (h : ∀ z ∈ A, ∃ w ∈ B, ∀ σ, Φ σ z.1 z.2 = σ w.1 w.2) : Measurable[copyAlg B, copyAlg A] Φ := by
  rw [measurable_iff_comap_le, copyAlg, MeasurableSpace.comap_iSup]
  refine iSup_le fun z => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hz => ?_
  obtain ⟨w, hw, hΦ⟩ := h z hz
  rw [MeasurableSpace.comap_comp]
  have : (fun σ : ι → Spins => σ z.1 z.2) ∘ Φ = fun σ : κ → Spins => σ w.1 w.2 := funext hΦ
  rw [this]
  exact le_iSup₂_of_le (f := fun (z : κ × Site) (_ : z ∈ B) => MeasurableSpace.comap (fun σ : κ → Spins => σ z.1 z.2) ⊤) w hw le_rfl

end alg

/-! ### Patches and distances -/

section geom
variable {ι : Type}

/-- The set of sites is covered by `p` patches of radius `R`, each in one copy. -/
def Patched (R p : ℕ) (U : Set (ι × Site)) : Prop :=
  ∃ z : Fin p → ι × Site, ∀ x ∈ U, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ R

/-- Sites of the same copy in `U` and `V` have distance at least `d R`. -/
def Apart (R : ℕ) (d : ℝ) (U V : Set (ι × Site)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, x.1 = y.1 → d * R ≤ (siteDist x.2 y.2 : ℝ)

theorem Patched.mono {R p : ℕ} {U V : Set (ι × Site)} (h : Patched R p V) (hUV : U ⊆ V) : Patched R p U :=
  let ⟨z, hz⟩ := h; ⟨z, fun x hx => hz x (hUV hx)⟩

theorem Patched.union {R p q : ℕ} {U V : Set (ι × Site)} (hU : Patched R p U) (hV : Patched R q V) : Patched R (p + q) (U ∪ V) := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨w, hw⟩ := hV
  refine ⟨Fin.append z w, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨j, hj⟩ := hz x hx
    exact ⟨Fin.castAdd q j, by simpa using hj⟩
  · obtain ⟨j, hj⟩ := hw x hx
    exact ⟨Fin.natAdd p j, by simpa using hj⟩

theorem ball_finite (R : ℕ) (y : Site) : {x : Site | siteDist x y ≤ R}.Finite := by
  refine ((Set.finite_Icc (y.1 - R) (y.1 + R)).prod ((Set.finite_Icc (y.2.1 - R) (y.2.1 + R)).prod
    (Set.finite_Icc (y.2.2 - R) (y.2.2 + R)))).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq, siteDist, max_le_iff, abs_le] at hx
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

theorem Patched.finite {R p : ℕ} {U : Set (ι × Site)} (h : Patched R p U) : U.Finite := by
  obtain ⟨z, hz⟩ := h
  have : U ⊆ ⋃ j : Fin p, (fun x : Site => ((z j).1, x)) '' {x : Site | siteDist x (z j).2 ≤ R} := by
    intro x hx
    obtain ⟨j, h1, h2⟩ := hz x hx
    exact Set.mem_iUnion.2 ⟨j, x.2, h2, by rw [h1]⟩
  exact (Set.finite_iUnion fun j => (ball_finite R _).image _).subset this

/-- The point of the plane of a site. -/
noncomputable def pos (R : ℕ) (x : Site) : Plane := ((x.1 : ℝ) / R, (x.2.1 : ℝ) / R)

theorem dist_pos_le {R : ℕ} (hR : 0 < R) (x y : Site) : dist (pos R x) (pos R y) * R ≤ (siteDist x y : ℝ) := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have e : ∀ a b : ℤ, dist ((a : ℝ) / R) ((b : ℝ) / R) * R = ((|a - b| : ℤ) : ℝ) := by
    intro a b
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR', div_mul_cancel₀ _ hR'.ne']; push_cast; rfl
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ hR'.le]
  simp only [pos]
  rw [e, e, ← Int.cast_max]
  exact_mod_cast max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

/-- The sites of `W` moved by the times `t i`. -/
def shiftSites (t : ι → ℕ) (W : Set (ι × Site)) : Set (ι × Site) := {z | (z.1, (z.2.1, z.2.2.1, z.2.2.2 - t z.1)) ∈ W}

theorem shiftSites_zero (W : Set (ι × Site)) : shiftSites (fun _ => 0) W = W := by
  ext z; simp [shiftSites]

/-- A region that is covered by `p` balls has `p` patches, at any times. -/
theorem Covered.patched {R p : ℕ} (hR : 0 < R) {A : Set (ι × Plane)} (hA : Covered p A) (t : ι → ℕ) :
    Patched R p (shiftSites t (onRow R A)) := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  obtain ⟨z, hz⟩ := hA
  refine ⟨fun j => ((z j).1, (round ((z j).2.1 * R), round ((z j).2.2 * R), (t (z j).1 : ℤ))), fun x hx => ?_⟩
  obtain ⟨h0, hx⟩ := hx
  obtain ⟨j, h1, h2⟩ := hz _ hx
  refine ⟨j, h1, ?_⟩
  simp only at h0 h1 h2 hx ⊢
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h2
  have key : ∀ (a : ℤ) (b : ℝ), |(a : ℝ) / R - b| ≤ 1 → |a - round (b * R)| ≤ (R : ℤ) := by
    intro a b h
    have e : |(a : ℝ) - b * R| ≤ R := by
      have : (a : ℝ) - b * R = ((a : ℝ) / R - b) * R := by field_simp
      rw [this, abs_mul, abs_of_pos hR']; nlinarith
    have h3 := abs_sub_round (b * (R : ℝ))
    have h4 : |(a : ℝ) - (round (b * R) : ℤ)| < R + 1 := by
      calc |(a : ℝ) - (round (b * R) : ℤ)| ≤ |(a : ℝ) - b * R| + |b * R - (round (b * R) : ℤ)| := abs_sub_le _ _ _
        _ < R + 1 := by linarith
    have h5 : ((|a - round (b * R)| : ℤ) : ℝ) < ((R + 1 : ℤ) : ℝ) := by push_cast; exact h4
    exact Int.lt_add_one_iff.1 (Int.cast_lt.1 h5)
  simp only [siteDist, max_le_iff]
  refine ⟨key _ _ h2.1, key _ _ h2.2, ?_⟩
  rw [h1]
  have : x.2.2.2 - (t x.1 : ℤ) = 0 := h0
  rw [this]; simp

/-- Points at distance at least `s` give sites at distance at least `s R`. -/
theorem apart_of_dist {R : ℕ} (hR : 0 < R) {s : ℝ} {U V : Set (ι × Site)}
    (h : ∀ x ∈ U, ∀ y ∈ V, x.1 = y.1 → s ≤ dist (pos R x.2) (pos R y.2)) : Apart R s U V := fun x hx y hy hxy =>
  (mul_le_mul_of_nonneg_right (h x hx y hy hxy) (Nat.cast_nonneg R)).trans (dist_pos_le hR _ _)

theorem shiftSites_pos {R : ℕ} {t : ι → ℕ} {A : Set (ι × Plane)} {x : ι × Site} (hx : x ∈ shiftSites t (onRow R A)) : (x.1, pos R x.2) ∈ A := hx.2

theorem onRow_mono {R : ℕ} {A B : Set (ι × Plane)} (h : A ⊆ B) : onRow R A ⊆ onRow R B := fun _ hz => ⟨hz.1, h hz.2⟩

theorem subset_nbhd {s : ℝ} (hs : 0 ≤ s) (A : Set (ι × Plane)) : A ⊆ nbhd s A := fun z hz => ⟨z.2, hz, by simpa using hs⟩

end geom

/-! ### The operators -/

section ops
variable (S : ScalingSequence) {ι : Type} [Fintype ι]

/-- The conditional expectation given the spins at the sites `W`. -/
noncomputable def SE (k : ℕ) (W : Set (ι × Site)) : S.L2 ι k →L[ℂ] S.L2 ι k := EE (copyAlg W) (copyAlg_le W) (S.lawN ι k)

theorem EB_eq (k : ℕ) (B : Set (ι × Plane)) : S.EB k B = SE S k (onRow (S.R k) B) := rfl

variable (k : ℕ)

theorem SE_norm_le (W : Set (ι × Site)) : ‖SE S k W‖ ≤ 1 := EE_norm_le _ _

theorem SE_apply_norm_le (W : Set (ι × Site)) (f : S.L2 ι k) : ‖SE S k W f‖ ≤ ‖f‖ := EE_apply_norm_le _ _ f

theorem SE_inner (W : Set (ι × Site)) (f g : S.L2 ι k) : ⟪SE S k W f, g⟫_ℂ = ⟪f, SE S k W g⟫_ℂ := EE_inner _ _ f g

theorem SE_eq_self_iff (W : Set (ι × Site)) (f : S.L2 ι k) : SE S k W f = f ↔ AEStronglyMeasurable[copyAlg W] f (S.lawN ι k) := EE_eq_self_iff _ _ f

theorem SE_idem (W : Set (ι × Site)) (f : S.L2 ι k) : SE S k W (SE S k W f) = SE S k W f := EE_idem _ _ f

theorem SE_mono {W W' : Set (ι × Site)} (h : W ⊆ W') (f : S.L2 ι k) : SE S k W' (SE S k W f) = SE S k W f :=
  EE_mono _ _ _ (copyAlg_mono h) f

theorem SE_mono' {W W' : Set (ι × Site)} (h : W ⊆ W') (f : S.L2 ι k) : SE S k W (SE S k W' f) = SE S k W f :=
  EE_mono' _ _ _ (copyAlg_mono h) f

theorem SE_fix_mono {W W' : Set (ι × Site)} (h : W ⊆ W') {f : S.L2 ι k} (hf : SE S k W f = f) : SE S k W' f = f := by
  rw [← hf, SE_mono S k h]

theorem EB_apply_norm_le (B : Set (ι × Plane)) (f : S.L2 ι k) : ‖S.EB k B f‖ ≤ ‖f‖ := SE_apply_norm_le S k _ f

theorem EB_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.L2 ι k) : S.EB k B (S.EB k A f) = S.EB k A f := SE_mono S k (onRow_mono h) f

theorem EB_mono' {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.L2 ι k) : S.EB k A (S.EB k B f) = S.EB k A f := SE_mono' S k (onRow_mono h) f

theorem EB_idem (A : Set (ι × Plane)) (f : S.L2 ι k) : S.EB k A (S.EB k A f) = S.EB k A f := SE_idem S k _ f

theorem EB_inner (A : Set (ι × Plane)) (f g : S.L2 ι k) : ⟪S.EB k A f, g⟫_ℂ = ⟪f, S.EB k A g⟫_ℂ := SE_inner S k _ f g

/-- `1 - E_W` does not increase the norm. -/
theorem SE_sub_norm_le (W : Set (ι × Site)) (f : S.L2 ι k) : ‖f - SE S k W f‖ ≤ ‖f‖ := by
  have h : ⟪SE S k W f, f - SE S k W f⟫_ℂ = 0 := by
    rw [inner_sub_right, SE_inner, SE_inner, SE_idem]; simp
  have h2 := norm_add_sq (𝕜 := ℂ) (SE S k W f) (f - SE S k W f)
  rw [h, show SE S k W f + (f - SE S k W f) = f by abel] at h2
  simp only [map_zero, mul_zero, add_zero] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  nlinarith [sq_nonneg ‖SE S k W f‖]

theorem EB_sub_norm_le (B : Set (ι × Plane)) (f : S.L2 ι k) : ‖f - S.EB k B f‖ ≤ ‖f‖ := SE_sub_norm_le S k _ f

theorem compL2_norm_le (g : (ι → Spins) → ι → Spins) (f : S.L2 ι k) : ‖S.compL2 k g f‖ ≤ ‖f‖ := by
  unfold ScalingSequence.compL2
  split_ifs with h
  · exact (Lp.norm_compMeasurePreserving (E := ℂ) (p := 2) f h).le
  · simp

theorem compL2_ae {g : (ι → Spins) → ι → Spins} (h : MeasurePreserving g (S.lawN ι k) (S.lawN ι k)) (f : S.L2 ι k) :
    S.compL2 k g f =ᵐ[S.lawN ι k] fun σ => f (g σ) := by
  unfold ScalingSequence.compL2
  rw [dite_eq_left h]
  exact Lp.coeFn_compMeasurePreserving f h

omit [Fintype ι] in
theorem measurable_shiftTime (t : ι → ℕ) (W : Set (ι × Site)) : Measurable[copyAlg (shiftSites t W), copyAlg W] (shiftTime t : (ι → Spins) → ι → Spins) :=
  measurable_copyAlg_of fun z hz => ⟨(z.1, (z.2.1, z.2.2.1, z.2.2.2 + t z.1)), by simpa [shiftSites] using hz, fun _ => rfl⟩

/-- The shift in time maps functions of the spins on `W` to functions of the spins on the shifted set. -/
theorem SE_shift (t : ι → ℕ) (W : Set (ι × Site)) {f : S.L2 ι k} (hf : SE S k W f = f) :
    SE S k (shiftSites t W) (S.compL2 k (shiftTime t) f) = S.compL2 k (shiftTime t) f := by
  by_cases h : MeasurePreserving (shiftTime t) (S.lawN ι k) (S.lawN ι k)
  · rw [SE_eq_self_iff] at hf ⊢
    have h1 : AEStronglyMeasurable[copyAlg (shiftSites t W)] (fun σ => hf.mk f (shiftTime t σ)) (S.lawN ι k) :=
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_shiftTime t W)).aestronglyMeasurable
    refine h1.congr ?_
    refine EventuallyEq.trans ?_ (compL2_ae S k h f).symm
    exact (h.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk).symm
  · have : S.compL2 k (shiftTime t) f = 0 := by unfold ScalingSequence.compL2; rw [dite_eq_right h]; rfl
    rw [this, map_zero]

end ops

/-! ### Mixing with pinned spins, for conditional expectations -/

section mixing
variable {S : ScalingSequence} (T : ScalingLimit S)

include T in
theorem R_pos_eventually : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < S.R k := by
  obtain ⟨k₀, h⟩ := (tendsto_atTop.1 T.R_tendsto 1).exists_forall_of_atTop
  exact ⟨k₀, fun k hk => h k hk⟩

theorem mix_sites (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, 0 < S.R k ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (d : ℝ) (U V N : Set (ι × Site)), d₀ ≤ d → Patched (S.R k) p U → Apart (S.R k) d U V →
      Mix (S.lawN ι k) (copyAlg U) (copyAlg V) (copyAlg N) (Real.exp (C * p * Real.exp (-(ν * d)))) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := pinsN T hIn ν hν hνm
  obtain ⟨k₁, h₁⟩ := R_pos_eventually T
  refine ⟨C, d₀, max k₀ k₁, hC, hd₀, fun k hk => ⟨h₁ k ((le_max_right _ _).trans hk), ?_⟩⟩
  intro ι _ p d U V N hd hU hUV
  have hN := copyAlg_le N
  have hδ : 0 ≤ C * p * Real.exp (-(ν * d)) := by positivity
  have key := h k ((le_max_left _ _).trans hk) ι p d U V N hd hU.finite hU hUV
  have b1 : ∀ s : Set (ι → Spins), ∀ σ, 0 ≤ ind s σ ∧ ind s σ ≤ 1 := fun s σ => ⟨ind_nonneg s σ, ind_le_one s σ⟩
  have cond : ∀ {A B n : Set (ι → Spins)}, MeasurableSet[copyAlg U] A → MeasurableSet[copyAlg V] B → MeasurableSet[copyAlg N] n →
      ∫ x, ind n x * (ind A x * ind B x) ∂(S.lawN ι k) = ∫ x, ind n x * ((S.lawN ι k)[fun x => ind A x * ind B x|copyAlg N]) x ∂(S.lawN ι k) := by
    intro A B n hA hB hn
    have mA : MeasurableSet A := copyAlg_le U _ hA
    have mB : MeasurableSet B := copyAlg_le V _ hB
    have i1 : MemLp (fun x => ind A x * ind B x) 2 (S.lawN ι k) := memLp_ind_mul mA (memLp_ind _ mB 2)
    have := integral_mul_condExp hN i1 (memLp_ind (S.lawN ι k) (hN _ hn) 2) (ind_sm hn)
    rw [show ∫ x, ind n x * (ind A x * ind B x) ∂(S.lawN ι k) = ∫ x, (ind A x * ind B x) * ind n x ∂(S.lawN ι k) from
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _), this]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have intg : ∀ {A B n : Set (ι → Spins)}, MeasurableSet[copyAlg U] A → MeasurableSet[copyAlg V] B → MeasurableSet[copyAlg N] n →
      Integrable (fun x => ind n x * (((S.lawN ι k)[ind A|copyAlg N]) x * ((S.lawN ι k)[ind B|copyAlg N]) x)) (S.lawN ι k) ∧
      Integrable (fun x => ind n x * ((S.lawN ι k)[fun x => ind A x * ind B x|copyAlg N]) x) (S.lawN ι k) := by
    intro A B n hA hB hn
    have mA := memLp_ind (S.lawN ι k) (copyAlg_le U _ hA) 2
    have mB := memLp_ind (S.lawN ι k) (copyAlg_le V _ hB) 2
    have mn := memLp_ind (S.lawN ι k) (hN _ hn) 2
    refine ⟨?_, mn.integrable_mul (MemLp.condExp one_le_two (memLp_ind_mul (copyAlg_le U _ hA) mB))⟩
    have : Integrable (fun x => ((S.lawN ι k)[ind A|copyAlg N]) x * (ind n x * ((S.lawN ι k)[ind B|copyAlg N]) x)) (S.lawN ι k) :=
      (mA.condExp one_le_two).integrable_mul (memLp_ind_mul (hN _ hn) (mB.condExp one_le_two))
    exact this.congr (Eventually.of_forall fun x => by ring)
  refine ⟨copyAlg_le U, copyAlg_le V, hN, Real.one_le_exp hδ, ?_, ?_⟩
  · intro A B n hA hB hn
    obtain ⟨k1, -⟩ := key (ind A) (ind B) (ind_sm hA).measurable (ind_sm hB).measurable (b1 A) (b1 B)
    rw [cond hA hB hn, ← integral_const_mul]
    refine integral_mono_ae (intg hA hB hn).2 ((intg hA hB hn).1.const_mul _) ?_
    filter_upwards [k1] with x hx
    calc _ ≤ ind n x * (Real.exp (C * p * Real.exp (-(ν * d))) * (((S.lawN ι k)[ind A|copyAlg N]) x * ((S.lawN ι k)[ind B|copyAlg N]) x)) :=
          mul_le_mul_of_nonneg_left hx (ind_nonneg n x)
      _ = _ := by ring
  · intro A B n hA hB hn
    obtain ⟨-, k2⟩ := key (ind A) (ind B) (ind_sm hA).measurable (ind_sm hB).measurable (b1 A) (b1 B)
    rw [cond hA hB hn, ← integral_const_mul]
    refine integral_mono_ae (intg hA hB hn).1 ((intg hA hB hn).2.const_mul _) ?_
    filter_upwards [k2] with x hx
    have h3 := mul_le_mul_of_nonneg_left hx (ind_nonneg n x)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (C * p * Real.exp (-(ν * d)))).le
    refine le_trans (le_of_eq ?_) h4
    have e : Real.exp (C * p * Real.exp (-(ν * d))) * Real.exp (-(C * p * Real.exp (-(ν * d)))) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(ind n x * (((S.lawN ι k)[ind A|copyAlg N]) x * ((S.lawN ι k)[ind B|copyAlg N]) x))) * e

theorem exp_sub_one_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ - 1 ≤ 2 * δ := by
  have := Real.abs_exp_sub_one_le (x := δ) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at this
  exact (le_abs_self _).trans this

/-- **The product of two conditional expectations.** -/
theorem ce_sites (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, 0 < S.R k ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (d : ℝ) (U V N : Set (ι × Site)), d₀ ≤ d → Patched (S.R k) p U → Apart (S.R k) d U V →
      ‖(SE S k (V ∪ N)).comp (SE S k (U ∪ N)) - SE S k N‖ ≤ C * p * Real.exp (-(ν * d)) ∧
      ‖(SE S k (U ∪ N)).comp (SE S k (V ∪ N)) - SE S k N‖ ≤ C * p * Real.exp (-(ν * d)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := mix_sites T hIn ν hν hνm
  refine ⟨8 * C, d₀, k₀, by positivity, hd₀, fun k hk => ⟨(h k hk).1, ?_⟩⟩
  intro ι _ p d U V N hd hU hUV
  have hm := (h k hk).2 ι p d U V N hd hU hUV
  set δ := C * p * Real.exp (-(ν * d)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have e8 : 8 * C * p * Real.exp (-(ν * d)) = 8 * δ := by rw [hδ]; ring
  have first : ‖(SE S k (V ∪ N)).comp (SE S k (U ∪ N)) - SE S k N‖ ≤ 8 * δ := by
    by_cases h1 : δ ≤ 1
    · have hUN : copyAlg U ⊔ copyAlg N ≤ (inferInstance : MeasurableSpace (ι → Spins)) := sup_le (copyAlg_le U) (copyAlg_le N)
      have hVN : copyAlg V ⊔ copyAlg N ≤ (inferInstance : MeasurableSpace (ι → Spins)) := sup_le (copyAlg_le V) (copyAlg_le N)
      have key := hm.opNorm (S.lawN ι k) hUN hVN
      have e1 : EE (copyAlg V ⊔ copyAlg N) hVN (S.lawN ι k) = SE S k (V ∪ N) := by
        unfold SE; congr 1; exact (copyAlg_union V N).symm
      have e2 : EE (copyAlg U ⊔ copyAlg N) hUN (S.lawN ι k) = SE S k (U ∪ N) := by
        unfold SE; congr 1; exact (copyAlg_union U N).symm
      rw [e1, e2] at key
      refine key.trans ?_
      have := exp_sub_one_le hδ0 h1
      linarith
    · push Not at h1
      refine (norm_sub_le _ _).trans ?_
      have a1 := SE_norm_le S k (V ∪ N)
      have a2 := SE_norm_le S k (U ∪ N)
      have a3 := SE_norm_le S k N
      have a4 := (ContinuousLinearMap.opNorm_comp_le (SE S k (V ∪ N)) (SE S k (U ∪ N))).trans ((mul_le_mul a1 a2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      linarith
  rw [e8]
  refine ⟨first, ?_⟩
  -- the adjoint
  refine opNorm_le_of_inner _ (by positivity) fun f g => ?_
  have e : ⟪g, ((SE S k (U ∪ N)).comp (SE S k (V ∪ N)) - SE S k N) f⟫_ℂ = ⟪((SE S k (V ∪ N)).comp (SE S k (U ∪ N)) - SE S k N) g, f⟫_ℂ := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right, SE_inner]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have := ((SE S k (V ∪ N)).comp (SE S k (U ∪ N)) - SE S k N).le_of_opNorm_le first g
  nlinarith [norm_nonneg f]

end mixing

end Clus

end IsingCompleteness
