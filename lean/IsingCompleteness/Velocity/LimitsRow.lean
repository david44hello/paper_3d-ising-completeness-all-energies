-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Statements

/-!
# Vectors of the limit theory are localized on the row, up to small parts

`‖(1 - E_{B(0,ρ)}) v‖ → 0` as `ρ → ∞`, for every vector `v` of the limit theory. For the vectors of local functionals this is the mixing with pinned spins, as in `LimB.lattice_local`, with tests at arbitrary positive times.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory LimB

section
variable {ι : Type} [Fintype ι]

/-- A bound for the supports of all tests of a functional. -/
theorem exists_support_bound (A : CopyFunctional ι) : ∃ K : ℕ, 1 ≤ K ∧ ∀ l, ∀ x ∈ tsupport (A.f l), |x.1| ≤ K ∧ |x.2.1| ≤ K ∧ |x.2.2| ≤ K := by
  have h1 : IsCompact (⋃ l, tsupport (A.f l)) := isCompact_iUnion fun l => (A.test l).1.2.isCompact
  obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
  refine ⟨⌈C⌉₊ + 1, by omega, fun l x hx => ?_⟩
  have h2 : ‖x‖ ≤ C := hC x (mem_iUnion.2 ⟨l, hx⟩)
  have h3 : C ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil C]
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h2
  exact ⟨h2.1.trans h3, h2.2.1.trans h3, h2.2.2.trans h3⟩

/-- An integer with `|n| ≤ K R` is near one of the numbers `j R`, `|j| ≤ K`. -/
theorem near_multiple {R K : ℕ} (hR : 0 < R) (n : ℤ) (h : |(n : ℝ) / R| ≤ K) : ∃ a : Fin (2 * K + 1), |n - ((a : ℕ) - (K : ℤ)) * R| ≤ R := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hRz : (0 : ℤ) < R := by exact_mod_cast hR
  rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr] at h
  have h1 : |n| ≤ K * R := by exact_mod_cast h
  have h2 := abs_le.1 h1
  have h7 := Int.emod_add_mul_ediv n R
  have h8 := Int.emod_nonneg n hRz.ne'
  have h9 := Int.emod_lt_of_pos n hRz
  set q := n / (R : ℤ)
  have h10 : -(K : ℤ) ≤ q := by
    by_contra hq
    push Not at hq
    have : (R : ℤ) * q ≤ R * (-K - 1) := mul_le_mul_of_nonneg_left (by omega) hRz.le
    nlinarith
  have h11 : q ≤ K := by
    by_contra hq
    push Not at hq
    have : (R : ℤ) * (K + 1) ≤ R * q := mul_le_mul_of_nonneg_left (by omega) hRz.le
    nlinarith
  refine ⟨⟨(q + K).toNat, by omega⟩, ?_⟩
  have h12 : (((q + K).toNat : ℕ) : ℤ) = q + K := Int.toNat_of_nonneg (by omega)
  simp only
  rw [h12, abs_le]
  have h13 : n - (q + K - K) * R = n % R := by linarith [mul_comm (R : ℤ) q]
  rw [h13]
  constructor <;> linarith

/-- The sites that a functional reads are covered by a number of patches that does not depend on the scale. -/
theorem cover_sites {S : ScalingSequence} (A : CopyFunctional ι) {K : ℕ} (hK : ∀ l, ∀ x ∈ tsupport (A.f l), |x.1| ≤ K ∧ |x.2.1| ≤ K ∧ |x.2.2| ≤ K) {k : ℕ} (hk : 0 < S.R k) :
    ∃ z : Fin (Fintype.card (ι × Fin (2 * K + 1) × Fin (2 * K + 1) × Fin (2 * K + 1))) → ι × Site, ∀ x ∈ readSites S A k, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ S.R k := by
  classical
  let e := (Fintype.equivFin (ι × Fin (2 * K + 1) × Fin (2 * K + 1) × Fin (2 * K + 1))).symm
  let g : Fin (2 * K + 1) → ℤ := fun a => ((a : ℕ) - (K : ℤ)) * S.R k
  refine ⟨fun j => ((e j).1, g (e j).2.1, g (e j).2.2.1, g (e j).2.2.2), ?_⟩
  rintro ⟨i, x⟩ ⟨l, h1, h2⟩
  obtain ⟨b1, b2, b3⟩ := hK l _ h2
  obtain ⟨a1, ha1⟩ := near_multiple hk x.1 b1
  obtain ⟨a2, ha2⟩ := near_multiple hk x.2.1 b2
  obtain ⟨a3, ha3⟩ := near_multiple hk x.2.2 b3
  refine ⟨e.symm (i, a1, a2, a3), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
  · simp only [Equiv.apply_symm_apply]
    exact max_le ha1 (max_le ha2 ha3)

/-- The balls about the origin in all copies. -/
abbrev ball0 (ι : Type) (r : ℝ) : Set (ι × Plane) := balls (fun _ : ι => (0 : Plane)) fun _ => r

variable {S : ScalingSequence} {T : ScalingLimit S}

/-- A functional is localized on the row, on the lattice, uniformly in the scale. -/
theorem lattice_local_gen (hIn : LimitInputs T) (A : CopyFunctional ι) (ε : ℝ) (hε : 0 < ε) : ∃ (ρ₀ : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ ρ ≥ ρ₀, ‖A.rowVec S k - S.EB k (ball0 ι ρ) (A.rowVec S k)‖ ≤ ε := by
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := pinsN T hIn.lattice (T.m / 2) (by linarith [T.m_pos]) (by linarith [T.m_pos])
  obtain ⟨k₁, hk₁⟩ := (R_pos_ev T).exists_forall_of_atTop
  obtain ⟨K, hK1, hK⟩ := exists_support_bound A
  obtain ⟨M, hM⟩ := A.bounded
  let p := Fintype.card (ι × Fin (2 * K + 1) × Fin (2 * K + 1) × Fin (2 * K + 1))
  -- the error tends to zero
  have hlim : Tendsto (fun ρ : ℝ => C * p * Real.exp (-(T.m / 2 * (ρ - K)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun ρ : ℝ => T.m / 2 * (ρ - K)) atTop atTop := (tendsto_atTop_add_const_right atTop (-(K : ℝ)) tendsto_id).const_mul_atTop (by linarith [T.m_pos])
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (C * p)
    rwa [mul_zero] at this
  obtain ⟨ρ₁, hρ₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show 0 < min 1 (ε / (8 * (|M| + 1))) by positivity)))
  refine ⟨max ρ₁ (d₀ + K), max k₀ k₁, fun k hk ρ hρ => ?_⟩
  have hR := hk₁ k ((le_max_right _ _).trans hk)
  have hRr : (0 : ℝ) < S.R k := by exact_mod_cast hR
  set F := (memLp_onLattice (S := S) A k).toLp _ with hF
  have hrow : A.rowVec S k = S.EB k Set.univ F := rowVec_eq A k
  have hproj : S.EB k (ball0 ι ρ) (S.EB k Set.univ F) = S.EB k (ball0 ι ρ) F :=
    congrArg (fun P : S.L2 ι k →L[ℂ] S.L2 ι k => P F) (EB_comp_of_subset S k (ball0 ι ρ) Set.univ (Set.subset_univ _)).1
  rw [hrow, hproj]
  set δ := C * p * Real.exp (-(T.m / 2 * (ρ - K))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδs := hρ₁ ρ ((le_max_left _ _).trans hρ)
  have hδ1 : δ ≤ 1 := hδs.le.trans (min_le_left _ _)
  have hδ2 : δ ≤ ε / (8 * (|M| + 1)) := hδs.le.trans (min_le_right _ _)
  set N := onRow (S.R k) (ball0 ι ρ) with hN
  set V := onRow (S.R k) (Set.univ : Set (ι × Plane)) \ N with hV
  have hNV : N ∪ V = onRow (S.R k) (Set.univ : Set (ι × Plane)) := by
    rw [hV, Set.union_sdiff_self]
    exact Set.union_eq_self_of_subset_left fun x hx => ⟨hx.1, trivial⟩
  have hsep : ∀ x ∈ readSites S A k, ∀ y ∈ V, x.1 = y.1 → (ρ - K) * S.R k ≤ (siteDist x.2 y.2 : ℝ) := by
    rintro ⟨i, x⟩ ⟨l, h1, h2⟩ ⟨i', y⟩ ⟨hy1, hy2⟩ (hii : i = i')
    subst hii
    obtain ⟨b1, b2, -⟩ := hK l _ h2
    have h3 : ρ < dist (((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) : Plane) 0 := by
      by_contra hcon
      push Not at hcon
      exact hy2 ⟨hy1.1, hcon⟩
    have h6 : dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) 0 ≤ K := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_le b1 b2
    have h4 : ρ - K < dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) ((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) := by
      have h5 := dist_triangle_left (((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) : Plane) 0 ((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k)
      linarith
    have h7 : dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) ((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) * S.R k ≤ (siteDist x y : ℝ) := by
      have e : ∀ a b : ℤ, |(a : ℝ) / S.R k - (b : ℝ) / S.R k| * S.R k = ((|a - b| : ℤ) : ℝ) := fun a b => by
        rw [← sub_div, abs_div, abs_of_pos hRr, div_mul_cancel₀ _ hRr.ne']; push_cast; rfl
      rw [Prod.dist_eq, max_mul_of_nonneg _ _ hRr.le, Real.dist_eq, Real.dist_eq, e, e]
      refine max_le ?_ ?_
      · exact_mod_cast le_max_left _ _
      · exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right h4.le hRr.le).trans h7
  have hd' : d₀ ≤ ρ - K := by linarith [(le_max_right ρ₁ (d₀ + K)).trans hρ]
  have hpins := h k ((le_max_left _ _).trans hk) ι p (ρ - K) (readSites S A k) V N hd' (finite_readSites A hR) (cover_sites A hK hR) hsep
  have hη : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ0]
  have h8 := EB_close (S := S) (k := k) (B := ball0 ι ρ) (U := readSites S A k) hη (fun H hH h01 => ?_) (measurable_onLattice A hR) M (fun σ => hM _) (memLp_onLattice A k)
  · have h9 := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hδ0] : |δ| ≤ 1)
    rw [abs_of_nonneg hδ0, abs_of_nonneg hη] at h9
    have h10 : ‖F‖ ≤ |M| := by
      have h11 := Emb.norm_vec_le (S := S) (k := k) (X := A.onLattice S k) (M := |M|) fun σ => (hM _).trans (le_abs_self M)
      rwa [Emb.vec_of (memLp_onLattice (S := S) A k)] at h11
    refine h8.trans ?_
    calc 4 * (Real.exp δ - 1) * ‖F‖ ≤ 4 * (2 * (ε / (8 * (|M| + 1)))) * |M| := by gcongr; linarith
      _ = ε * (|M| / (|M| + 1)) := by field_simp; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  · rw [← hNV, copyAlg_union]
    refine condExp_sup_close (copyAlg_le N) (copyAlg_le V) (hH.mono (copyAlg_le _) le_rfl) h01 δ hδ0 fun D hD => ?_
    exact hpins H (D.indicator 1) hH ((measurable_const (a := (1 : ℝ))).indicator hD) h01 fun σ => by by_cases hσ : σ ∈ D <;> simp [hσ]

variable {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Vectors of the limit theory are localized up to small parts.** -/
theorem emb_local (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (v : T.HH ι) (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ‖Em.emb ι v - S.KE ω (ball0 ι ρ) (Em.emb ι v)‖ ≤ ε := by
  -- the closed subspace of the vectors with this property
  let L : Submodule ℂ (T.HH ι) :=
    { carrier := {v | ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ‖Em.emb ι v - S.KE ω (ball0 ι ρ) (Em.emb ι v)‖ ≤ ε}
      zero_mem' := fun ε hε => ⟨0, fun ρ _ => by simp [hε.le]⟩
      add_mem' := fun {x y} hx hy ε hε => by
        obtain ⟨a, ha⟩ := hx (ε / 2) (by positivity)
        obtain ⟨b, hb⟩ := hy (ε / 2) (by positivity)
        refine ⟨max a b, fun ρ hρ => ?_⟩
        have h1 := ha ρ ((le_max_left _ _).trans hρ)
        have h2 := hb ρ ((le_max_right _ _).trans hρ)
        rw [map_add, map_add, add_sub_add_comm]
        exact (norm_add_le _ _).trans (by linarith)
      smul_mem' := fun c x hx ε hε => by
        obtain ⟨a, ha⟩ := hx (ε / (‖c‖ + 1)) (by positivity)
        refine ⟨a, fun ρ hρ => ?_⟩
        rw [map_smul, map_smul, ← smul_sub, norm_smul]
        calc ‖c‖ * _ ≤ ‖c‖ * (ε / (‖c‖ + 1)) := mul_le_mul_of_nonneg_left (ha ρ hρ) (norm_nonneg c)
          _ = ε * (‖c‖ / (‖c‖ + 1)) := by ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
          _ = ε := mul_one ε }
  have hcl : IsClosed (L : Set (T.HH ι)) := by
    refine isClosed_of_closure_subset fun x hx ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
    obtain ⟨a, ha⟩ := hy (ε / 2) (by positivity)
    refine ⟨a, fun ρ hρ => ?_⟩
    have h1 : Em.emb ι x - S.KE ω (ball0 ι ρ) (Em.emb ι x) = (Em.emb ι (x - y) - S.KE ω (ball0 ι ρ) (Em.emb ι (x - y))) + (Em.emb ι y - S.KE ω (ball0 ι ρ) (Em.emb ι y)) := by
      rw [map_sub, map_sub]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_sub_KE_le S (ω := ω) (ball0 ι ρ) (Em.emb ι (x - y))
    have h3 : ‖Em.emb ι (x - y)‖ = dist x y := by rw [LinearIsometry.norm_map, dist_eq_norm]
    linarith [ha ρ hρ]
  have htop : L = ⊤ := by
    rw [eq_top_iff, ← Emb.tp_total (T := T) ι]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hcl
    rintro _ ⟨B, rfl⟩ ε hε
    have hemb := Em.emb_product ι (Emb.cop B) _ B rfl fun k σ => congrFun (Emb.cop_onLattice B k) σ
    obtain ⟨ρ₀, k₀, h⟩ := lattice_local_gen hIn (Emb.cop B) ε hε
    refine ⟨ρ₀, fun ρ hρ => ?_⟩
    change ‖Em.emb ι (HT.tp fun i => T.vecOf (B i)) - _‖ ≤ ε
    rw [hemb]
    have hb : Ultra.Bdd ((Emb.cop B).rowVec S) := Emb.rowVec_bdd _
    have hb' : Ultra.Bdd fun k => S.EB k (ball0 ι ρ) ((Emb.cop B).rowVec S k) := (opBdd_EB S (ball0 ι ρ)).apply hb
    have h1 : S.KE ω (ball0 ι ρ) (Ultra.mk ω ((Emb.cop B).rowVec S)) = Ultra.mk ω fun k => S.EB k (ball0 ι ρ) ((Emb.cop B).rowVec S k) := Ultra.map_mk _ (opBdd_EB S _) _ hb
    rw [h1, ← Ultra.mk_sub _ _ hb hb']
    refine le_of_tendsto (Ultra.norm_mk _ (hb.sub hb')) ?_
    filter_upwards [hω (eventually_ge_atTop k₀)] with k hk using h k hk ρ hρ
  have : v ∈ L := by rw [htop]; exact Submodule.mem_top
  exact this ε hε

end

end IsingCompleteness.Vel
