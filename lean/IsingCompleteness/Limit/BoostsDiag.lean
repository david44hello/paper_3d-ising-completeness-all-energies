-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsPins

/-!
# Functionals of separated pieces in one copy and in independent copies

A functional of the copies `ι` is read in the copies `κ`. Its vector is close to the reading of the vector of the functional. The proof follows the one of the products of
rows in `Rows/ClustersProd.lean`; the sites that the functional reads take the place of the row at a later time.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Clus

section
variable {S : ScalingSequence} {ι κ : Type}

/-- The functional with the copy `β i` in place of the copy `i`. -/
def relA (β : ι → κ) (A : CopyFunctional ι) : CopyFunctional κ :=
  { d := A.d, c := fun l => β (A.c l), f := A.f, F := A.F, test := A.test, continuous := A.continuous, bounded := A.bounded }

lemma near_relA {β : ι → κ} {A : CopyFunctional ι} {B : Set (ι × Plane)} (h : Near A B) : Near (relA β A) (imgReg β B) := fun l x hx => by
  obtain ⟨⟨y, hy, hxy⟩, h2⟩ := h l x hx
  exact ⟨⟨y, ⟨A.c l, rfl, hy⟩, hxy⟩, h2⟩

lemma nbhd_imgReg (β : ι → κ) (s : ℝ) (B : Set (ι × Plane)) : nbhd s (imgReg β B) = imgReg β (nbhd s B) := by
  ext ⟨j, x⟩
  constructor
  · rintro ⟨y, ⟨i, hi, hy⟩, hxy⟩; exact ⟨i, hi, y, hy, hxy⟩
  · rintro ⟨i, hi, y, hy, hxy⟩; exact ⟨y, ⟨i, hi, hy⟩, hxy⟩

variable [Fintype ι] [Fintype κ]

/-- **Functionals of separated pieces**, on the lattice. -/
theorem lattice_diag {T : ScalingLimit S} (hIn : LimitInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      (∀ f : S.L2 ι k, S.EB k (imgReg β B) (S.readN k β B f) = S.readN k β B f) ∧
      ∀ A : CopyFunctional ι, Near A B → ‖(relA β A).rowVec S k - S.readN k β (nbhd (D / 3) B) (A.rowVec S k)‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖(memLp_onLattice (S := S) A k).toLp _‖ := by
  obtain ⟨ν', hν1, hν2⟩ := exists_between hνm
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := mix_sites T hIn.lattice ν' (hν.trans hν1) hν2
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, h₂⟩ := lattice_local (T := T) hIn ν hν hνm
  obtain ⟨K, hK, hKb⟩ := sq_mul_exp_le (sub_pos.2 hν1) 4
  set C₃ := 2 * C₁ * (4 * K + 125) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨16 * C₃ + 2 * C₂, 3 * max d₁ d₂, max k₁ k₂, by positivity, by linarith [le_max_left d₁ d₂], ?_⟩
  intro k hk ι κ _ _ β p D B hD hB hsep hsmall
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : k₂ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨hR, hM⟩ := h₁ k hk₁
  have hMix : MixAt S k C₁ d₁ ν' := hM
  have hD₁ : d₁ ≤ D / 3 := by linarith [le_max_left d₁ d₂]
  have hD₂ : d₂ ≤ D / 3 := by linarith [le_max_right d₁ d₂]
  have hD0 : 0 ≤ D / 3 := by linarith
  set E := Real.exp (-(ν * (D / 3))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hpE : 0 ≤ p * E := by positivity
  have hsm : C₃ * (p * E) ≤ 1 / 2 := by nlinarith
  set B' := nbhd (D / 3) B with hB'
  have hBB' : B ⊆ B' := subset_nbhd hD0 B
  set m := ⌈D / 3⌉₊ with hm
  have hmD : D / 3 ≤ m := Nat.le_ceil _
  have hmD' : (m : ℝ) ≤ D / 3 + 1 := (Nat.ceil_lt_add_one hD0).le
  have hB'c : Covered (p * (2 * m + 1) ^ 2) B' := Covered.nbhd' hB hmD
  set q := p * 125 + p * (2 * m + 1) ^ 2 with hq
  have hqb : 2 * (C₁ * q * Real.exp (-(ν' * (D / 3)))) ≤ C₃ * (p * E) := by
    have e1 : Real.exp (-(ν' * (D / 3))) = E * Real.exp (-((ν' - ν) * (D / 3))) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have e2 : ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 + D / 3) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have e3 := hKb (D / 3) hD0
    have e4 : Real.exp (-((ν' - ν) * (D / 3))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e5 : (125 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3))) ≤ 4 * K + 125 := by
      have := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-((ν' - ν) * (D / 3)))).le
      nlinarith
    have e6 : (q : ℝ) = p * (125 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by rw [hq]; push_cast; ring
    rw [e1, e6, hC₃]
    calc 2 * (C₁ * (p * (125 + ((2 * m + 1 : ℕ) : ℝ) ^ 2)) * (E * Real.exp (-((ν' - ν) * (D / 3))))) =
        2 * C₁ * (p * E) * ((125 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3)))) := by ring
      _ ≤ 2 * C₁ * (p * E) * (4 * K + 125) := mul_le_mul_of_nonneg_left e5 (by positivity)
      _ = _ := by ring
  set δ := C₃ * (p * E) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have sep' : ∀ x ∈ B', ∀ y ∈ B', x.1 ≠ y.1 → β x.1 = β y.1 → D / 3 ≤ dist x.2 y.2 := by
    rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hne hβ
    have h1 := hsep _ ha _ hb hne hβ
    simp only at h1
    have h2 : dist a b ≤ dist x.2 a + dist x.2 y.2 + dist y.2 b := by
      calc dist a b ≤ dist a x.2 + dist x.2 b := dist_triangle _ _ _
        _ ≤ dist a x.2 + (dist x.2 y.2 + dist y.2 b) := by gcongr; exact dist_triangle _ _ _
        _ = _ := by rw [dist_comm a x.2]; ring
    linarith
  -- a set of sites near the region with few patches
  have close : ∀ U : Set (ι × Site), Patched (S.R k) (p * 125) U → (∀ x ∈ U, (x.1, pos (S.R k) x.2) ∈ B') →
      CloseOn (copyAlg (U ∪ onRow (S.R k) B')) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := by
    intro U hU hUB
    refine (closeOn_sites hMix hC₁.le β (d := D / 3) hD₁ (p := q) ?_ ?_).mono hqb
    · have hpos : ∀ x ∈ U ∪ onRow (S.R k) B', (x.1, pos (S.R k) x.2) ∈ B' := by
        rintro x (hx | hx)
        · exact hUB x hx
        · exact hx.2
      intro x hx y hy hne hβ
      exact (mul_le_mul_of_nonneg_right (sep' _ (hpos x hx) _ (hpos y hy) hne hβ) (Nat.cast_nonneg _)).trans (dist_pos_le hR _ _)
    · refine hU.union ?_
      have := Covered.patched hR hB'c (fun _ => 0)
      rwa [shiftSites_zero] at this
  have close' : CloseOn (copyAlg (onRow (S.R k) B')) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := by
    have h0 : Patched (S.R k) (p * 125) (∅ : Set (ι × Site)) := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp; exact ⟨fun j => (Fin.cast (by simp) j : Fin 0).elim0, fun x hx => absurd hx (Set.notMem_empty x)⟩
      · obtain ⟨z, _⟩ := hB
        exact ⟨fun _ => ((z ⟨0, hp⟩).1, 0), fun x hx => absurd hx (Set.notMem_empty x)⟩
    exact (close ∅ h0 fun x hx => absurd hx (Set.notMem_empty x)).anti (copyAlg_mono Set.subset_union_right)
  have closeB : CloseOn (copyAlg (onRow (S.R k) B)) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := close'.anti (copyAlg_mono (onRow_mono hBB'))
  obtain ⟨J, hJ⟩ := exists_sread hδ0 closeB
  obtain ⟨J', hJ'⟩ := exists_sread hδ0 close'
  have eJ : S.readN k β B = J := readN_eq hJ.isReading
  have eJ' : S.readN k β B' = J' := readN_eq hJ'.isReading
  have hexp : Real.exp (δ / 2) ≤ 2 := by
    have := exp_sub_one_le (δ := δ / 2) (by linarith) (by linarith)
    linarith
  rw [eJ, eJ']
  refine ⟨fun f => ?_, fun A hA => ?_⟩
  · have h1 : J f = J (S.EB k B f) := (hJ.fix f).symm
    rw [h1, EB_eq, ← imgSites_onRow]
    exact hJ.img (le_refl _) (SE_idem S k _ f)
  · set F := (memLp_onLattice (S := S) A k).toLp _ with hF
    have hUP : Patched (S.R k) (p * 125) (readSites S A k) := cover_readSites A hA hB hR
    have hUB : ∀ x ∈ readSites S A k, (x.1, pos (S.R k) x.2) ∈ B' := by
      rintro ⟨i, x⟩ ⟨l, h3, h4⟩
      obtain ⟨⟨y, hy, hxy⟩, -⟩ := hA l _ h4
      have h3' : A.c l = i := h3
      rw [h3'] at hy
      exact ⟨y, hy, hxy.trans (by linarith)⟩
    have hcl := close _ hUP hUB
    obtain ⟨JW, hJW⟩ := exists_sread hδ0 hcl
    have hFm : F =ᵐ[S.lawN ι k] A.onLattice S k := (memLp_onLattice A k).coeFn_toLp
    have hFU : SE S k (readSites S A k) F = F := (SE_eq_self_iff S k _ F).2 ((measurable_onLattice A hR).stronglyMeasurable.aestronglyMeasurable.congr hFm.symm)
    have hFW : SE S k (readSites S A k ∪ onRow (S.R k) B') F = F := SE_fix_mono S k Set.subset_union_left hFU
    -- the functional in the copies `κ` is the reading of the functional
    have s2 : (memLp_onLattice (S := S) (relA β A) k).toLp _ = JW F := by
      have a3 := hJW.ae F (A.onLattice S k) ((measurable_onLattice A hR).stronglyMeasurable.mono (copyAlg_mono Set.subset_union_left)) hFm
      exact Lp.ext ((memLp_onLattice (S := S) (relA β A) k).coeFn_toLp.trans a3.symm)
    have s1 := (h₂ k hk₂).2 κ p (D / 3) (imgReg β B) (relA β A) hD₂ (Covered.img hB β) (near_relA hA)
    rw [nbhd_imgReg, s2] at s1
    have s3 := hJW.ce (N := onRow (S.R k) B') Set.subset_union_right hcl hδ0 (by linarith) hFW
    have s4 : JW (SE S k (onRow (S.R k) B') F) = J' (A.rowVec S k) := by
      rw [hJW.agree hJ' Set.subset_union_right (SE_idem S k _ _), ← hJ'.fix (A.rowVec S k), rowVec_eq A k]
      congr 1
      rw [← EB_eq, EB_mono' S k (Set.subset_univ B')]
    have e0 : S.EB k (imgReg β B') ((relA β A).rowVec S k) = S.EB k (imgReg β B') (JW F) := by
      rw [rowVec_eq, s2, EB_mono' S k (Set.subset_univ _)]
    rw [imgSites_onRow, ← EB_eq, s4] at s3
    rw [e0] at s1
    have hJWn : ‖JW F‖ ≤ 2 * ‖F‖ := (hJW.norm F).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg F))
    calc _ ≤ ‖(relA β A).rowVec S k - S.EB k (imgReg β B') (JW F)‖ + ‖S.EB k (imgReg β B') (JW F) - J' (A.rowVec S k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₂ * p * E * ‖JW F‖ + 16 * δ * ‖F‖ := add_le_add s1 s3
      _ ≤ C₂ * p * E * (2 * ‖F‖) + 16 * δ * ‖F‖ := by gcongr
      _ = (16 * C₃ + 2 * C₂) * p * E * ‖F‖ := by rw [hδ]; ring

end

/-! ### The same on the ultraproduct -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

lemma opBdd_of_ev {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    {A : ∀ k, E k →L[ℂ] F k} (k₀ : ℕ) (C : ℝ) (h : ∀ k ≥ k₀, ‖A k‖ ≤ C) : Ultra.OpBdd A := by
  refine ⟨|C| + ∑ k ∈ Finset.range k₀, ‖A k‖, fun k => ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range k₀, ‖A k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  by_cases hk : k < k₀
  · have := Finset.single_le_sum (f := fun k => ‖A k‖) (fun k _ => norm_nonneg _) (Finset.mem_range.2 hk)
    linarith [abs_nonneg C]
  · linarith [h k (not_lt.1 hk), le_abs_self C]

/-- **Readings on the ultraproduct**: norms, the region of a reading, the semigroup, and functionals. -/
theorem K_read (hIn : LimitInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ atTop →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      (∀ f, ‖S.Kread ω β B f‖ ≤ 2 * ‖f‖) ∧ (∀ f, ‖S.Kread ω β (nbhd (D / 3) B) f‖ ≤ 2 * ‖f‖) ∧
      (∀ f, S.KE ω (imgReg β B) (S.Kread ω β B f) = S.Kread ω β B f) ∧
      (∀ (s : ℝ) (f : S.KK ω ι), ‖S.Kheat ω (fun _ => s) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.Kheat ω (fun _ => s) (S.KE ω B f))‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖f‖) ∧
      ∀ (A : CopyFunctional ι) (a : ℝ), Near A B → 0 ≤ a → (∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ a ^ 2) →
        ‖Kv S ω (relA β A) - S.Kread ω β (nbhd (D / 3) B) (Kv S ω A)‖ ≤ C * p * Real.exp (-(ν * (D / 3))) * a := by
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := prop_products' T hIn.lattice ν hν hνm
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, h₂⟩ := lattice_diag (T := T) hIn ν hν hνm
  refine ⟨C₁ + C₂, max d₁ d₂, by positivity, hd₁.trans (le_max_left _ _), fun ω hω ι κ _ _ β p D B hD hB hsep hsmall => ?_⟩
  set E := Real.exp (-(ν * (D / 3))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : 0 ≤ C₁ * p * E := by positivity
  have e2 : 0 ≤ C₂ * p * E := by positivity
  have e3 : (C₁ + C₂) * p * E = C₁ * p * E + C₂ * p * E := by ring
  rw [e3] at hsmall ⊢
  have q1 := fun k hk => h₁ k hk ι κ β p D B ((le_max_left _ _).trans hD) hB hsep (by linarith)
  have q2 := fun k hk => h₂ k hk ι κ β p D B ((le_max_right _ _).trans hD) hB hsep (by linarith)
  have b1 : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_ev k₁ 2 fun k hk => (q1 k hk).2.1
  have b2 : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := opBdd_of_ev k₁ 2 fun k hk => (q1 k hk).2.2.2.2.2
  have ev1 : ∀ᶠ k in (ω : Filter ℕ), k₁ ≤ k := hω (eventually_ge_atTop k₁)
  have ev2 : ∀ᶠ k in (ω : Filter ℕ), k₂ ≤ k := hω (eventually_ge_atTop k₂)
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, fun s f => ?_, fun A a hA ha hm => ?_⟩
  · exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right (Ultra.norm_map_le _ b1 2 (ev1.mono fun k hk => (q1 k hk).2.1)) (norm_nonneg f))
  · exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right (Ultra.norm_map_le _ b2 2 (ev1.mono fun k hk => (q1 k hk).2.2.2.2.2)) (norm_nonneg f))
  · have h1 : (S.KE ω (imgReg β B)).comp (S.Kread ω β B) = S.Kread ω β B := by
      unfold ScalingSequence.KE ScalingSequence.Kread
      rw [Ultra.map_comp _ _ (opBdd_EB S _) b1]
      refine Ultra.map_congr _ _ ((opBdd_EB S _).comp b1) b1 ?_
      refine tendsto_const_nhds.congr' (ev2.mono fun k hk => ?_)
      have : (S.EB k (imgReg β B)).comp (S.readN k β B) = S.readN k β B := ContinuousLinearMap.ext fun f => (q2 k hk).1 f
      simp only [this, sub_self, norm_zero]
    exact congrArg (fun P : S.KK ω ι →L[ℂ] S.KK ω κ => P f) h1
  · have hh : ∀ (ι : Type) [Fintype ι], Ultra.OpBdd fun k => S.heatN (ι := ι) k fun _ => ⌈s * S.R k⌉₊ := fun ι _ => opBdd_heat S _
    have h1 : S.Kheat ω (fun _ => s) (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.Kheat ω (fun _ => s) (S.KE ω B f)) =
        Ultra.map ω (fun k => (S.heatN k fun _ => ⌈s * S.R k⌉₊).comp (S.readN k β B) -
          (S.readN k β (nbhd (D / 3) B)).comp ((S.heatN k fun _ => ⌈s * S.R k⌉₊).comp (S.EB k B))) f := by
      rw [Ultra.map_sub _ _ ((hh κ).comp b1) (b2.comp ((hh ι).comp (opBdd_EB S _))), ← Ultra.map_comp _ _ (hh κ) b1, ← Ultra.map_comp _ _ b2 ((hh ι).comp (opBdd_EB S _)),
        ← Ultra.map_comp _ _ (hh ι) (opBdd_EB S _)]
      rfl
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    refine (Ultra.norm_map_le _ (((hh κ).comp b1).sub (b2.comp ((hh ι).comp (opBdd_EB S _)))) (C₁ * p * E) (ev1.mono fun k hk => ?_)).trans (by linarith)
    exact ContinuousLinearMap.opNorm_le_bound _ e1 fun g => (q1 k hk).2.2.2.1 (fun _ => ⌈s * S.R k⌉₊) g
  · have h1 : Kv S ω (relA β A) - S.Kread ω β (nbhd (D / 3) B) (Kv S ω A) = Ultra.mk ω fun k => (relA β A).rowVec S k - S.readN k β (nbhd (D / 3) B) (A.rowVec S k) := by
      unfold Kv ScalingSequence.Kread
      rw [Ultra.map_mk _ b2 _ (bdd_rowVec A), ← Ultra.mk_sub _ _ (bdd_rowVec (relA β A)) (b2.apply (bdd_rowVec A))]
    rw [h1]
    refine (le_of_tendsto (Ultra.norm_mk _ ((bdd_rowVec (relA β A)).sub (b2.apply (bdd_rowVec A)))) (b := C₂ * p * E * a) ?_).trans (mul_le_mul_of_nonneg_right (by linarith) ha)
    filter_upwards [ev2, hm] with k hk hmk
    refine ((q2 k hk).2 A hA).trans (mul_le_mul_of_nonneg_left ?_ e2)
    refine le_of_sq_le_sq ?_ ha
    rw [norm_toLp_sq]; exact hmk

end

end IsingCompleteness.LimB
