-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsCond
public import IsingCompleteness.Limit.BoostsLat

/-!
# Functionals with tests at positive times are localized on the row

The conditional mean of a functional over the region `B` given the whole row is close to the conditional mean given the row in a neighborhood of `B`.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

section
variable {S : ScalingSequence} {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma copyAlg_union (A B : Set (ι × Site)) : copyAlg (A ∪ B) = copyAlg A ⊔ copyAlg B := iSup_union

omit [Fintype ι] in
lemma copyAlg_mono {A B : Set (ι × Site)} (h : A ⊆ B) : copyAlg A ≤ copyAlg B := biSup_mono fun _ hx => h hx

/-- The conditional expectation of a real function, as an element of the complex space. -/
lemma EB_real (k : ℕ) (B : Set (ι × Plane)) {H : (ι → Spins) → ℝ} (hH : MemLp (fun σ => ((H σ : ℝ) : ℂ)) 2 (S.lawN ι k)) (hHi : Integrable H (S.lawN ι k)) :
    S.EB k B (hH.toLp _) =ᵐ[S.lawN ι k] fun σ => (((S.lawN ι k)[H|copyAlg (onRow (S.R k) B)] σ : ℝ) : ℂ) := by
  have h1 : S.EB k B (hH.toLp _) =ᵐ[S.lawN ι k] (S.lawN ι k)[fun σ => ((H σ : ℝ) : ℂ)|copyAlg (onRow (S.R k) B)] := hH.condExpL2_ae_eq_condExp (𝕜 := ℂ) (copyAlg_le _)
  have h2 := ContinuousLinearMap.comp_condExp_comm (m := copyAlg (onRow (S.R k) B)) hHi Complex.ofRealCLM
  exact h1.trans h2.symm

/-- The bound for functions with values in the unit interval. -/
lemma EB_close_real (k : ℕ) (B : Set (ι × Plane)) {H : (ι → Spins) → ℝ} (hH : MemLp (fun σ => ((H σ : ℝ) : ℂ)) 2 (S.lawN ι k)) (hHi : Integrable H (S.lawN ι k)) {η : ℝ}
    (h : ∀ᵐ σ ∂(S.lawN ι k), |(S.lawN ι k)[H|copyAlg (onRow (S.R k) Set.univ)] σ - (S.lawN ι k)[H|copyAlg (onRow (S.R k) B)] σ| ≤
      η * (S.lawN ι k)[H|copyAlg (onRow (S.R k) B)] σ) (hη : 0 ≤ η) :
    ‖S.EB k Set.univ (hH.toLp _) - S.EB k B (hH.toLp _)‖ ≤ η * ‖hH.toLp _‖ := by
  have h1 : ‖S.EB k Set.univ (hH.toLp _) - S.EB k B (hH.toLp _)‖ ≤ η * ‖S.EB k B (hH.toLp _)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (S.EB k Set.univ (hH.toLp _)) (S.EB k B (hH.toLp _)), EB_real k Set.univ hH hHi, EB_real k B hH hHi, h] with σ a b c d
    rw [a, Pi.sub_apply, b, c, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact d.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hη)
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_EB_apply_le k B _) hη)

/-- **The bound for bounded complex functions** of the spins on `U`. -/
lemma EB_close {k : ℕ} {B : Set (ι × Plane)} {U : Set (ι × Site)} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ H : (ι → Spins) → ℝ, Measurable[copyAlg U] H → (∀ σ, 0 ≤ H σ ∧ H σ ≤ 1) →
      ∀ᵐ σ ∂(S.lawN ι k), |(S.lawN ι k)[H|copyAlg (onRow (S.R k) Set.univ)] σ - (S.lawN ι k)[H|copyAlg (onRow (S.R k) B)] σ| ≤ η * (S.lawN ι k)[H|copyAlg (onRow (S.R k) B)] σ)
    {G : (ι → Spins) → ℂ} (hG : Measurable[copyAlg U] G) (M : ℝ) (hM : ∀ σ, ‖G σ‖ ≤ M) (hG2 : MemLp G 2 (S.lawN ι k)) :
    ‖S.EB k Set.univ (hG2.toLp _) - S.EB k B (hG2.toLp _)‖ ≤ 4 * η * ‖hG2.toLp _‖ := by
  have hM1 : 0 < |M| + 1 := by positivity
  set N := |M| + 1
  -- the four parts
  have part : ∀ (g : ℂ →L[ℝ] ℝ), (∀ w, |g w| ≤ ‖w‖) → ∃ (hg : MemLp (fun σ => ((max (g (G σ)) 0 : ℝ) : ℂ)) 2 (S.lawN ι k)),
      ‖S.EB k Set.univ (hg.toLp _) - S.EB k B (hg.toLp _)‖ ≤ η * ‖hG2.toLp _‖ := by
    intro g hg1
    let H : (ι → Spins) → ℝ := fun σ => max (g (G σ)) 0 / N
    have hb : ∀ σ, 0 ≤ max (g (G σ)) 0 ∧ max (g (G σ)) 0 ≤ ‖G σ‖ := fun σ => ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hg1 _)) (norm_nonneg _)⟩
    have hHm : Measurable[copyAlg U] H := ((g.continuous.measurable.comp hG).max measurable_const).div_const N
    have hHm0 : Measurable H := hHm.mono (copyAlg_le U) le_rfl
    have hH01 : ∀ σ, 0 ≤ H σ ∧ H σ ≤ 1 := fun σ => by
      refine ⟨div_nonneg (hb σ).1 hM1.le, (div_le_one hM1).2 ((hb σ).2.trans ((hM σ).trans ?_))⟩
      linarith [le_abs_self M, show N = |M| + 1 from rfl]
    have hH2 : MemLp (fun σ => ((H σ : ℝ) : ℂ)) 2 (S.lawN ι k) := MemLp.of_bound (Complex.measurable_ofReal.comp hHm0).aestronglyMeasurable 1
      (Eventually.of_forall fun σ => by rw [Complex.norm_real, Real.norm_of_nonneg (hH01 σ).1]; exact (hH01 σ).2)
    have hHi : Integrable H (S.lawN ι k) := (integrable_const (1 : ℝ)).mono' hHm0.aestronglyMeasurable (Eventually.of_forall fun σ => by
      rw [Real.norm_of_nonneg (hH01 σ).1]; exact (hH01 σ).2)
    have hfun : (fun σ => ((max (g (G σ)) 0 : ℝ) : ℂ)) = (N : ℂ) • fun σ => ((H σ : ℝ) : ℂ) := by
      funext σ
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hM1.ne'
      simp only [H, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
      rw [mul_div_cancel₀ _ hN0]
    have hg2 : MemLp (fun σ => ((max (g (G σ)) 0 : ℝ) : ℂ)) 2 (S.lawN ι k) := by rw [hfun]; exact hH2.const_smul _
    refine ⟨hg2, ?_⟩
    have e1 : hg2.toLp _ = (N : ℂ) • hH2.toLp _ := by
      rw [← MemLp.toLp_const_smul]
      exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun σ => congrFun hfun σ)
    have e2 := EB_close_real k B hH2 hHi (h H hHm hH01) hη
    have e3 : ‖S.EB k Set.univ (hg2.toLp _) - S.EB k B (hg2.toLp _)‖ ≤ η * ‖hg2.toLp _‖ := by
      rw [e1, map_smul, map_smul, ← smul_sub, norm_smul, norm_smul]
      calc ‖(N : ℂ)‖ * _ ≤ ‖(N : ℂ)‖ * (η * ‖hH2.toLp _‖) := mul_le_mul_of_nonneg_left e2 (norm_nonneg _)
        _ = _ := by ring
    refine e3.trans (mul_le_mul_of_nonneg_left ?_ hη)
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg2.coeFn_toLp, hG2.coeFn_toLp] with σ a b
    rw [a, b, Complex.norm_real, Real.norm_of_nonneg (hb σ).1]
    exact (hb σ).2
  obtain ⟨m1, p1⟩ := part Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨m2, p2⟩ := part (-Complex.reCLM) fun w => by
    change |-w.re| ≤ _; rw [abs_neg]; exact Complex.abs_re_le_norm w
  obtain ⟨m3, p3⟩ := part Complex.imCLM Complex.abs_im_le_norm
  obtain ⟨m4, p4⟩ := part (-Complex.imCLM) fun w => by
    change |-w.im| ≤ _; rw [abs_neg]; exact Complex.abs_im_le_norm w
  have hmax : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hsum : hG2.toLp _ = (m1.toLp _ - m2.toLp _) + Complex.I • (m3.toLp _ - m4.toLp _) := by
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun σ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change G σ = (((max (G σ).re 0 : ℝ) : ℂ) - ((max (-(G σ).re) 0 : ℝ) : ℂ)) + Complex.I * (((max (G σ).im 0 : ℝ) : ℂ) - ((max (-(G σ).im) 0 : ℝ) : ℂ))
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hmax, hmax, mul_comm]
    exact (Complex.re_add_im _).symm
  set E := S.EB k (Set.univ : Set (ι × Plane)) - S.EB k B with hE
  have hEa : ∀ v, S.EB k Set.univ v - S.EB k B v = E v := fun v => rfl
  rw [hEa] at p1 p2 p3 p4 ⊢
  have e5 : E (hG2.toLp _) = (E (m1.toLp _) - E (m2.toLp _)) + Complex.I • (E (m3.toLp _) - E (m4.toLp _)) := by
    conv_lhs => rw [hsum]
    rw [map_add, map_smul, map_sub, map_sub]
  rw [e5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  have q1 := norm_sub_le (E (m1.toLp _)) (E (m2.toLp _))
  have q2 := norm_sub_le (E (m3.toLp _)) (E (m4.toLp _))
  linarith

/-- The functional has its tests near the region `B` at times in `(0, 3)`. -/
def Near (A : CopyFunctional ι) (B : Set (ι × Plane)) : Prop := ∀ l, ∀ x ∈ tsupport (A.f l), (∃ y, (A.c l, y) ∈ B ∧ dist ((x.1, x.2.1) : Plane) y ≤ 1) ∧ x.2.2 < 3

/-- The sites that the functional reads. -/
def readSites (S : ScalingSequence) (A : CopyFunctional ι) (k : ℕ) : Set (ι × Site) := {x | ∃ l, A.c l = x.1 ∧ pt S k x.2 ∈ tsupport (A.f l)}

omit [Fintype ι] in
lemma finite_tsites {k : ℕ} (hk : 0 < S.R k) {f : Vec3 → ℝ} (hf : IsTest f) : {i : Site | pt S k i ∈ tsupport f}.Finite := by
  obtain ⟨b, _, h2, _, _, h5⟩ := exists_bump (K := tsupport f) (U := Set.univ) hf.2.isCompact isOpen_univ (Set.subset_univ _)
  refine (finite_sites S k hk h2).subset fun i hi => ?_
  rw [Function.mem_support, h5 _ hi]
  exact one_ne_zero

omit [Fintype ι] in
lemma finite_readSites (A : CopyFunctional ι) {k : ℕ} (hk : 0 < S.R k) : (readSites S A k).Finite := by
  have h1 : readSites S A k ⊆ ⋃ l, (fun i : Site => (A.c l, i)) '' {i : Site | pt S k i ∈ tsupport (A.f l)} := by
    rintro ⟨i, x⟩ ⟨l, h1, h2⟩
    exact Set.mem_iUnion.2 ⟨l, x, h2, by rw [h1]⟩
  exact (Set.finite_iUnion fun l => (finite_tsites hk (A.test l).1).image _).subset h1

omit [Fintype ι] in
lemma measurable_onLattice (A : CopyFunctional ι) {k : ℕ} (hk : 0 < S.R k) : Measurable[copyAlg (readSites S A k)] (A.onLattice S k) := by
  have h1 : Measurable[copyAlg (readSites S A k)] (CF S A k) := by
    refine @measurable_pi_iff _ _ _ (copyAlg (readSites S A k)) _ _ |>.2 fun l => ?_
    have h2 : (fun σ => CF S A k σ l) = fun σ => ∑ i ∈ (finite_sites S k hk (A.test l).1.2).toFinset, (S.fieldScale k)⁻¹ * A.f l (pt S k i) * spin (σ (A.c l) i) :=
      funext fun σ => field_eq_sum S k _ (by rw [Set.Finite.coe_toFinset]) _
    rw [h2]
    refine Finset.measurable_sum _ fun i hi => ?_
    have h3 : i ∈ (Function.support fun i : Site => A.f l (pt S k i)) := by simpa using hi
    have h4 : (A.c l, i) ∈ readSites S A k := ⟨l, rfl, subset_tsupport _ h3⟩
    have h5 : Measurable[copyAlg (readSites S A k)] fun σ : ι → Spins => σ (A.c l) i := by
      have h6 : MeasurableSpace.comap (fun σ : ι → Spins => σ (A.c l) i) ⊤ ≤ copyAlg (readSites S A k) :=
        le_iSup₂_of_le (f := fun (z : ι × Site) (_ : z ∈ readSites S A k) => MeasurableSpace.comap (fun σ : ι → Spins => σ z.1 z.2) ⊤) (A.c l, i) h4 le_rfl
      exact (comap_measurable _).mono h6 le_rfl
    exact ((measurable_of_countable spin).comp h5).const_mul _
  exact A.continuous.measurable.comp h1

omit [Fintype ι] in
/-- The sites are covered by few patches. -/
lemma cover_readSites (A : CopyFunctional ι) {B : Set (ι × Plane)} (hA : Near A B) {p : ℕ} (hp : Covered p B) {k : ℕ} (hk : 0 < S.R k) :
    ∃ z : Fin (p * 125) → ι × Site, ∀ x ∈ readSites S A k, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ S.R k := by
  obtain ⟨z, hz⟩ := hp
  have hR : (0 : ℝ) < S.R k := by exact_mod_cast hk
  have hRz : (0 : ℤ) < S.R k := by exact_mod_cast hk
  let e : Fin (p * 125) ≃ Fin p × (Fin 5 × Fin 5 × Fin 5) := Fintype.equivOfCardEq (by simp)
  let g : ℝ → Fin 5 → ℤ := fun c a => ⌊c * S.R k⌋ + ((a : ℕ) - 2 : ℤ) * S.R k
  have key : ∀ (c : ℝ) (n : ℤ), |(n : ℝ) / S.R k - c| ≤ 2 → ∃ a : Fin 5, |n - g c a| ≤ S.R k := by
    intro c n h
    have h1 := abs_le.1 h
    have h2 : (n : ℝ) / S.R k * S.R k = n := div_mul_cancel₀ _ hR.ne'
    have h3 : (n : ℝ) ≤ c * S.R k + 2 * S.R k := by
      have := mul_le_mul_of_nonneg_right h1.2 hR.le
      rw [sub_mul, h2] at this; linarith
    have h4 : c * S.R k - 2 * S.R k ≤ n := by
      have := mul_le_mul_of_nonneg_right h1.1 hR.le
      rw [sub_mul, h2] at this; linarith
    have f1 := Int.floor_le (c * S.R k)
    have f2 := Int.lt_floor_add_one (c * S.R k)
    set F := ⌊c * (S.R k : ℝ)⌋
    have h5 : n - F < 2 * S.R k + 1 := by
      have : (n : ℝ) - F < 2 * S.R k + 1 := by linarith
      exact_mod_cast this
    have h6 : -(2 * S.R k : ℤ) ≤ n - F := by
      have : -(2 * (S.R k : ℝ)) ≤ (n : ℝ) - F := by linarith
      exact_mod_cast this
    have h7 := Int.emod_add_mul_ediv (n - F) (S.R k)
    have h8 := Int.emod_nonneg (n - F) hRz.ne'
    have h9 := Int.emod_lt_of_pos (n - F) hRz
    set q := (n - F) / (S.R k : ℤ)
    have h10 : -2 ≤ q := by
      by_contra hq
      push Not at hq
      have : (S.R k : ℤ) * q ≤ S.R k * (-3) := mul_le_mul_of_nonneg_left (by omega) hRz.le
      linarith
    have h11 : q ≤ 2 := by
      by_contra hq
      push Not at hq
      have : (S.R k : ℤ) * 3 ≤ S.R k * q := mul_le_mul_of_nonneg_left (by omega) hRz.le
      linarith
    refine ⟨⟨(q + 2).toNat, by omega⟩, ?_⟩
    have h12 : (((q + 2).toNat : ℕ) : ℤ) = q + 2 := Int.toNat_of_nonneg (by omega)
    simp only [g]
    rw [h12, abs_le]
    have h13 : n - (F + (q + 2 - 2) * S.R k) = (n - F) % S.R k := by linarith [mul_comm (S.R k : ℤ) q]
    rw [h13]
    constructor <;> linarith
  refine ⟨fun j => ((z (e j).1).1, g (z (e j).1).2.1 (e j).2.1, g (z (e j).1).2.2 (e j).2.2.1, g 1 (e j).2.2.2), ?_⟩
  rintro ⟨i, x⟩ ⟨l, h1, h2⟩
  obtain ⟨⟨y, hy, hxy⟩, h3⟩ := hA l _ h2
  have h0 : 0 < (pt S k x).2.2 := (A.test l).2 h2
  obtain ⟨m, hm, hmy⟩ := hz _ hy
  have h4 : dist ((pt S k x).1, (pt S k x).2.1) (z m).2 ≤ 2 := (dist_triangle _ y _).trans (by linarith)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h4
  obtain ⟨a, ha⟩ := key _ _ h4.1
  obtain ⟨b, hb⟩ := key _ _ h4.2
  obtain ⟨c, hc⟩ := key 1 x.2.2 (by
    have e1 : (0 : ℝ) < (x.2.2 : ℝ) / S.R k := h0
    have e2 : (x.2.2 : ℝ) / S.R k < 3 := h3
    rw [abs_le]; constructor <;> linarith)
  refine ⟨e.symm (m, a, b, c), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]; exact hm.trans h1
  · simp only [Equiv.apply_symm_apply]
    exact max_le ha (max_le hb hc)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- **Functionals are localized on the row**, on the lattice. -/
theorem lattice_local (hIn : LimitInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, 0 < S.R k ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (ς : ℝ) (B : Set (ι × Plane)) (A : CopyFunctional ι), d₀ ≤ ς → Covered p B → Near A B →
      ‖A.rowVec S k - S.EB k (nbhd ς B) (A.rowVec S k)‖ ≤ C * p * Real.exp (-(ν * ς)) * ‖(memLp_onLattice (S := S) A k).toLp _‖ := by
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := pinsN T hIn.lattice ν hν hνm
  obtain ⟨k₁, hk₁⟩ := (R_pos_ev T).exists_forall_of_atTop
  refine ⟨1000 * C * Real.exp ν, d₀ + 1, max k₀ k₁, by positivity, by linarith, fun k hk => ⟨hk₁ k ((le_max_right _ _).trans hk), fun ι _ p ς B A hς hp hA => ?_⟩⟩
  have hR := hk₁ k ((le_max_right _ _).trans hk)
  have hRr : (0 : ℝ) < S.R k := by exact_mod_cast hR
  set F := (memLp_onLattice (S := S) A k).toLp _ with hF
  have hrow : A.rowVec S k = S.EB k Set.univ F := rowVec_eq A k
  have hproj : S.EB k (nbhd ς B) (S.EB k Set.univ F) = S.EB k (nbhd ς B) F :=
    congrArg (fun P : S.L2 ι k →L[ℂ] S.L2 ι k => P F) (EB_comp_of_subset S k (nbhd ς B) Set.univ (Set.subset_univ _)).1
  rw [hrow, hproj]
  set δ := C * ((p * 125 : ℕ) : ℝ) * Real.exp (-(ν * (ς - 1))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδe : 8 * δ = 1000 * C * Real.exp ν * p * Real.exp (-(ν * ς)) := by
    have : Real.exp (-(ν * (ς - 1))) = Real.exp ν * Real.exp (-(ν * ς)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hδ, this]; push_cast; ring
  rw [← hδe]
  by_cases hδ1 : δ ≤ 1
  · -- the bound of the lemma on pinned spins
    set N := onRow (S.R k) (nbhd ς B) with hN
    set V := onRow (S.R k) (Set.univ : Set (ι × Plane)) \ N with hV
    have hNV : N ∪ V = onRow (S.R k) (Set.univ : Set (ι × Plane)) := by
      rw [hV, Set.union_sdiff_self]
      exact Set.union_eq_self_of_subset_left fun x hx => ⟨hx.1, trivial⟩
    have hsep : ∀ x ∈ readSites S A k, ∀ y ∈ V, x.1 = y.1 → (ς - 1) * S.R k ≤ (siteDist x.2 y.2 : ℝ) := by
      rintro ⟨i, x⟩ ⟨l, h1, h2⟩ ⟨i', y⟩ ⟨hy1, hy2⟩ (hii : i = i')
      subst hii
      obtain ⟨⟨b, hb, hxb⟩, -⟩ := hA l _ h2
      have h1' : A.c l = i := h1
      rw [h1'] at hb
      have h3 : ς < dist (((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) : Plane) b := by
        by_contra hcon
        push Not at hcon
        exact hy2 ⟨hy1.1, b, hb, hcon⟩
      have h4 : ς - 1 < dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) ((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) := by
        have h5 := dist_triangle_left (((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) : Plane) b ((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k)
        have h6 : dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) b ≤ 1 := hxb
        linarith
      have h7 : dist (((x.1 : ℝ) / S.R k, (x.2.1 : ℝ) / S.R k) : Plane) ((y.1 : ℝ) / S.R k, (y.2.1 : ℝ) / S.R k) * S.R k ≤ (siteDist x y : ℝ) := by
        have e : ∀ a b : ℤ, |(a : ℝ) / S.R k - (b : ℝ) / S.R k| * S.R k = ((|a - b| : ℤ) : ℝ) := fun a b => by
          rw [← sub_div, abs_div, abs_of_pos hRr, div_mul_cancel₀ _ hRr.ne']; push_cast; rfl
        rw [Prod.dist_eq, max_mul_of_nonneg _ _ hRr.le, Real.dist_eq, Real.dist_eq, e, e]
        refine max_le ?_ ?_
        · exact_mod_cast le_max_left _ _
        · exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right h4.le hRr.le).trans h7
    have hpins := h k ((le_max_left _ _).trans hk) ι (p * 125) (ς - 1) (readSites S A k) V N (by linarith) (finite_readSites A hR) (cover_readSites A hA hp hR) hsep
    obtain ⟨M, hM⟩ := A.bounded
    have hη : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ0]
    have h8 := EB_close (S := S) (k := k) (B := nbhd ς B) (U := readSites S A k) hη (fun H hH h01 => ?_) (measurable_onLattice A hR) M (fun σ => hM _) (memLp_onLattice A k)
    · refine h8.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h9 := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hδ0] : |δ| ≤ 1)
      rw [abs_of_nonneg hδ0, abs_of_nonneg hη] at h9
      linarith
    · rw [← hNV, copyAlg_union]
      refine condExp_sup_close (copyAlg_le N) (copyAlg_le V) (hH.mono (copyAlg_le _) le_rfl) h01 δ hδ0 fun D hD => ?_
      have h10 := hpins H (D.indicator 1) hH ((measurable_const (a := (1 : ℝ))).indicator hD) h01 fun σ => by by_cases hσ : σ ∈ D <;> simp [hσ]
      exact h10
  · push Not at hδ1
    have h1 : ‖S.EB k Set.univ F - S.EB k (nbhd ς B) F‖ ≤ ‖F‖ + ‖F‖ := (norm_sub_le _ _).trans (add_le_add (norm_EB_apply_le k _ _) (norm_EB_apply_le k _ _))
    nlinarith [norm_nonneg F]

/-- **Functionals are localized on the row**, on the ultraproduct. -/
theorem Kv_local (hIn : LimitInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ atTop →
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (ς : ℝ) (B : Set (ι × Plane)) (A : CopyFunctional ι) (a : ℝ), d₀ ≤ ς → Covered p B → Near A B → 0 ≤ a →
      (∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ a ^ 2) →
      ‖Kv S ω A - S.KE ω (nbhd ς B) (Kv S ω A)‖ ≤ C * p * Real.exp (-(ν * ς)) * a := by
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := lattice_local (T := T) hIn ν hν hνm
  refine ⟨C, d₀, hC, hd, fun ω hω ι _ p ς B A a hς hp hA ha hm => ?_⟩
  have h1 : Kv S ω A - S.KE ω (nbhd ς B) (Kv S ω A) = Ultra.mk ω fun k => A.rowVec S k - S.EB k (nbhd ς B) (A.rowVec S k) := by
    unfold Kv ScalingSequence.KE
    rw [Ultra.map_mk _ (opBdd_EB S _) _ (bdd_rowVec A), ← Ultra.mk_sub _ _ (bdd_rowVec A) ((opBdd_EB S _).apply (bdd_rowVec A))]
  rw [h1]
  refine le_of_tendsto (Ultra.norm_mk _ ((bdd_rowVec A).sub ((opBdd_EB S _).apply (bdd_rowVec A)))) ?_
  filter_upwards [hω (eventually_ge_atTop k₀), hm] with k hk hmk
  refine ((h k hk).2 ι p ς B A hς hp hA).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_of_sq_le_sq ?_ ha
  rw [norm_toLp_sq]; exact hmk

end

end IsingCompleteness.LimB
