-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsDiag

/-!
# Functionals at bounded Euclidean times, in one copy and in independent copies

`Limit/BoostsPins.lean` and `Limit/BoostsDiag.lean` treat functionals at times below three. Here the bound of the times is any number `h`; only the number of the patches that cover the tests changes. The proofs are the same.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Clus IsingCompleteness.Span IsingCompleteness.LimB

section
variable {S : ScalingSequence} {ι κ : Type}

/-- The functional has its tests near the region `B` at times in `(0, h)`. -/
def NearT (h : ℕ) (A : CopyFunctional ι) (B : Set (ι × Plane)) : Prop := ∀ l, ∀ x ∈ tsupport (A.f l), (∃ y, (A.c l, y) ∈ B ∧ dist ((x.1, x.2.1) : Plane) y ≤ 1) ∧ x.2.2 < h

lemma nearT_relA {h : ℕ} {β : ι → κ} {A : CopyFunctional ι} {B : Set (ι × Plane)} (hA : NearT h A B) : NearT h (relA β A) (imgReg β B) := fun l x hx => by
  obtain ⟨⟨y, hy, hxy⟩, h2⟩ := hA l x hx
  exact ⟨⟨y, ⟨A.c l, rfl, hy⟩, hxy⟩, h2⟩

/-- The number of patches for one ball of the region. -/
@[irreducible] def patchNo (h : ℕ) : ℕ := 125 * (h + 1)

lemma patchNo_eq (h : ℕ) : patchNo h = 125 * (h + 1) := by unfold patchNo; rfl

lemma patchNo_pos (h : ℕ) : (0 : ℝ) < patchNo h := by rw [patchNo_eq]; positivity

/-- The sites are covered by few patches. -/
lemma cover_readSites_time (h : ℕ) (A : CopyFunctional ι) {B : Set (ι × Plane)} (hA : NearT h A B) {p : ℕ} (hp : Covered p B) {k : ℕ} (hk : 0 < S.R k) :
    ∃ z : Fin (p * patchNo h) → ι × Site, ∀ x ∈ readSites S A k, ∃ j, (z j).1 = x.1 ∧ siteDist x.2 (z j).2 ≤ S.R k := by
  obtain ⟨z, hz⟩ := hp
  have hR : (0 : ℝ) < S.R k := by exact_mod_cast hk
  have hRz : (0 : ℤ) < S.R k := by exact_mod_cast hk
  let e : Fin (p * patchNo h) ≃ Fin p × (Fin 5 × Fin 5 × (Fin 5 × Fin (h + 1))) := Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, patchNo_eq]; ring)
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
  refine ⟨fun j => ((z (e j).1).1, g (z (e j).1).2.1 (e j).2.1, g (z (e j).1).2.2 (e j).2.2.1, g ((e j).2.2.2.2 : ℕ) (e j).2.2.2.1), ?_⟩
  rintro ⟨i, x⟩ ⟨l, h1, h2⟩
  obtain ⟨⟨y, hy, hxy⟩, h3⟩ := hA l _ h2
  have h0 : 0 < (pt S k x).2.2 := (A.test l).2 h2
  obtain ⟨m, hm, hmy⟩ := hz _ hy
  have h4 : dist ((pt S k x).1, (pt S k x).2.1) (z m).2 ≤ 2 := (dist_triangle _ y _).trans (by linarith)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h4
  obtain ⟨a, ha⟩ := key _ _ h4.1
  obtain ⟨b, hb⟩ := key _ _ h4.2
  have e1 : (0 : ℝ) < (x.2.2 : ℝ) / S.R k := h0
  have e2 : (x.2.2 : ℝ) / S.R k < h := h3
  have hf : ⌊(x.2.2 : ℝ) / S.R k⌋₊ < h + 1 := by
    have := (Nat.floor_lt e1.le).2 e2
    omega
  obtain ⟨c, hc⟩ := key (⌊(x.2.2 : ℝ) / S.R k⌋₊ : ℕ) x.2.2 (by
    have f1 := Nat.floor_le e1.le
    have f2 := Nat.lt_floor_add_one ((x.2.2 : ℝ) / S.R k)
    rw [abs_le]; constructor <;> linarith)
  refine ⟨e.symm (m, a, b, c, ⟨_, hf⟩), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]; exact hm.trans h1
  · simp only [Equiv.apply_symm_apply]
    exact max_le ha (max_le hb hc)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- **Functionals are localized on the row**, on the lattice, at times below `h`. -/
theorem lattice_local_time (hIn : LimitInputs T) (h : ℕ) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, 0 < S.R k ∧
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (ς : ℝ) (B : Set (ι × Plane)) (A : CopyFunctional ι), d₀ ≤ ς → Covered p B → NearT h A B →
      ‖A.rowVec S k - S.EB k (nbhd ς B) (A.rowVec S k)‖ ≤ C * p * Real.exp (-(ν * ς)) * ‖(LimB.memLp_onLattice (S := S) A k).toLp _‖ := by
  obtain ⟨C, d₀, k₀, hC, hd, h'⟩ := pinsN T hIn.lattice ν hν hνm
  obtain ⟨k₁, hk₁⟩ := (R_pos_ev T).exists_forall_of_atTop
  have hQ : (0 : ℝ) < patchNo h := patchNo_pos h
  refine ⟨8 * patchNo h * C * Real.exp ν, d₀ + 1, max k₀ k₁, by positivity, by linarith, fun k hk => ⟨hk₁ k ((le_max_right _ _).trans hk), fun ι _ p ς B A hς hp hA => ?_⟩⟩
  have hR := hk₁ k ((le_max_right _ _).trans hk)
  have hRr : (0 : ℝ) < S.R k := by exact_mod_cast hR
  set F := (LimB.memLp_onLattice (S := S) A k).toLp _ with hF
  have hrow : A.rowVec S k = S.EB k Set.univ F := LimB.rowVec_eq A k
  have hproj : S.EB k (nbhd ς B) (S.EB k Set.univ F) = S.EB k (nbhd ς B) F :=
    congrArg (fun P : S.L2 ι k →L[ℂ] S.L2 ι k => P F) (EB_comp_of_subset S k (nbhd ς B) Set.univ (Set.subset_univ _)).1
  rw [hrow, hproj]
  set δ := C * ((p * patchNo h : ℕ) : ℝ) * Real.exp (-(ν * (ς - 1))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδe : 8 * δ = 8 * patchNo h * C * Real.exp ν * p * Real.exp (-(ν * ς)) := by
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
    have hpins := h' k ((le_max_left _ _).trans hk) ι (p * patchNo h) (ς - 1) (readSites S A k) V N (by linarith) (finite_readSites A hR) (cover_readSites_time h A hA hp hR) hsep
    obtain ⟨M, hM⟩ := A.bounded
    have hη : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ0]
    have h8 := EB_close (S := S) (k := k) (B := nbhd ς B) (U := readSites S A k) hη (fun H hH h01 => ?_) (LimB.measurable_onLattice A hR) M (fun σ => hM _) (LimB.memLp_onLattice A k)
    · refine h8.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h9 := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hδ0] : |δ| ≤ 1)
      rw [abs_of_nonneg hδ0, abs_of_nonneg hη] at h9
      linarith
    · rw [← hNV, LimB.copyAlg_union]
      refine condExp_sup_close (copyAlg_le N) (copyAlg_le V) (hH.mono (copyAlg_le _) le_rfl) h01 δ hδ0 fun D hD => ?_
      have h10 := hpins H (D.indicator 1) hH ((measurable_const (a := (1 : ℝ))).indicator hD) h01 fun σ => by by_cases hσ : σ ∈ D <;> simp [hσ]
      exact h10
  · push Not at hδ1
    have h1 : ‖S.EB k Set.univ F - S.EB k (nbhd ς B) F‖ ≤ ‖F‖ + ‖F‖ := (norm_sub_le _ _).trans (add_le_add (LimB.norm_EB_apply_le k _ _) (LimB.norm_EB_apply_le k _ _))
    nlinarith [norm_nonneg F]

/-- **Functionals of separated pieces**, on the lattice, at times below `h`. -/
theorem lattice_diag_time (hIn : LimitInputs T) (h : ℕ) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      ∀ A : CopyFunctional ι, NearT h A B → ‖(relA β A).rowVec S k - S.readN k β (nbhd (D / 3) B) (A.rowVec S k)‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖(LimB.memLp_onLattice (S := S) A k).toLp _‖ := by
  obtain ⟨ν', hν1, hν2⟩ := exists_between hνm
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := mix_sites T hIn.lattice ν' (hν.trans hν1) hν2
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, h₂⟩ := lattice_local_time (T := T) hIn h ν hν hνm
  obtain ⟨K, hK, hKb⟩ := sq_mul_exp_le (sub_pos.2 hν1) 4
  set Q := patchNo h with hQ
  have hQ0 : (0 : ℝ) < Q := patchNo_pos h
  set C₃ := 2 * C₁ * (4 * K + Q) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨16 * C₃ + 2 * C₂, 3 * max d₁ d₂, max k₁ k₂, by positivity, by linarith [le_max_left d₁ d₂], ?_⟩
  intro k hk ι κ _ _ β p D B hD hB hsep hsmall A hA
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
  set q := p * Q + p * (2 * m + 1) ^ 2 with hq
  have hqb : 2 * (C₁ * q * Real.exp (-(ν' * (D / 3)))) ≤ C₃ * (p * E) := by
    have e1 : Real.exp (-(ν' * (D / 3))) = E * Real.exp (-((ν' - ν) * (D / 3))) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have e2 : ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 + D / 3) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have e3 := hKb (D / 3) hD0
    have e4 : Real.exp (-((ν' - ν) * (D / 3))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e5 : (Q + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3))) ≤ 4 * K + Q := by
      have := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-((ν' - ν) * (D / 3)))).le
      nlinarith
    have e6 : (q : ℝ) = p * (Q + ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by rw [hq]; push_cast; ring
    rw [e1, e6, hC₃]
    calc 2 * (C₁ * (p * (Q + ((2 * m + 1 : ℕ) : ℝ) ^ 2)) * (E * Real.exp (-((ν' - ν) * (D / 3))))) =
        2 * C₁ * (p * E) * ((Q + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3)))) := by ring
      _ ≤ 2 * C₁ * (p * E) * (4 * K + Q) := mul_le_mul_of_nonneg_left e5 (by positivity)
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
  have close : ∀ U : Set (ι × Site), Patched (S.R k) (p * Q) U → (∀ x ∈ U, (x.1, pos (S.R k) x.2) ∈ B') →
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
  have hUP : Patched (S.R k) (p * Q) (readSites S A k) := cover_readSites_time h A hA hB hR
  have hUB : ∀ x ∈ readSites S A k, (x.1, pos (S.R k) x.2) ∈ B' := by
    rintro ⟨i, x⟩ ⟨l, h3, h4⟩
    obtain ⟨⟨y, hy, hxy⟩, -⟩ := hA l _ h4
    have h3' : A.c l = i := h3
    rw [h3'] at hy
    exact ⟨y, hy, hxy.trans (by linarith)⟩
  have hcl := close _ hUP hUB
  have close' : CloseOn (copyAlg (onRow (S.R k) B')) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := hcl.anti (Clus.copyAlg_mono Set.subset_union_right)
  obtain ⟨J', hJ'⟩ := exists_sread hδ0 close'
  have eJ' : S.readN k β B' = J' := readN_eq hJ'.isReading
  have hexp : Real.exp (δ / 2) ≤ 2 := by
    have := exp_sub_one_le (δ := δ / 2) (by linarith) (by linarith)
    linarith
  rw [eJ']
  set F := (LimB.memLp_onLattice (S := S) A k).toLp _ with hF
  obtain ⟨JW, hJW⟩ := exists_sread hδ0 hcl
  have hFm : F =ᵐ[S.lawN ι k] A.onLattice S k := (LimB.memLp_onLattice A k).coeFn_toLp
  have hFU : SE S k (readSites S A k) F = F := (SE_eq_self_iff S k _ F).2 ((LimB.measurable_onLattice A hR).stronglyMeasurable.aestronglyMeasurable.congr hFm.symm)
  have hFW : SE S k (readSites S A k ∪ onRow (S.R k) B') F = F := SE_fix_mono S k Set.subset_union_left hFU
  -- the functional in the copies `κ` is the reading of the functional
  have s2 : (LimB.memLp_onLattice (S := S) (relA β A) k).toLp _ = JW F := by
    have a3 := hJW.ae F (A.onLattice S k) ((LimB.measurable_onLattice A hR).stronglyMeasurable.mono (Clus.copyAlg_mono Set.subset_union_left)) hFm
    exact Lp.ext ((LimB.memLp_onLattice (S := S) (relA β A) k).coeFn_toLp.trans a3.symm)
  have s1 := (h₂ k hk₂).2 κ p (D / 3) (imgReg β B) (relA β A) hD₂ (Covered.img hB β) (nearT_relA hA)
  rw [nbhd_imgReg, s2] at s1
  have s3 := hJW.ce (N := onRow (S.R k) B') Set.subset_union_right hcl hδ0 (by linarith) hFW
  have s4 : JW (SE S k (onRow (S.R k) B') F) = J' (A.rowVec S k) := by
    rw [hJW.agree hJ' Set.subset_union_right (SE_idem S k _ _), ← hJ'.fix (A.rowVec S k), LimB.rowVec_eq A k]
    congr 1
    rw [← EB_eq, EB_mono' S k (Set.subset_univ B')]
  have e0 : S.EB k (imgReg β B') ((relA β A).rowVec S k) = S.EB k (imgReg β B') (JW F) := by
    rw [LimB.rowVec_eq, s2, EB_mono' S k (Set.subset_univ _)]
  rw [imgSites_onRow, ← EB_eq, s4] at s3
  rw [e0] at s1
  have hJWn : ‖JW F‖ ≤ 2 * ‖F‖ := (hJW.norm F).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg F))
  calc _ ≤ ‖(relA β A).rowVec S k - S.EB k (imgReg β B') (JW F)‖ + ‖S.EB k (imgReg β B') (JW F) - J' (A.rowVec S k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₂ * p * E * ‖JW F‖ + 16 * δ * ‖F‖ := add_le_add s1 s3
    _ ≤ C₂ * p * E * (2 * ‖F‖) + 16 * δ * ‖F‖ := by gcongr
    _ = (16 * C₃ + 2 * C₂) * p * E * ‖F‖ := by rw [hδ]; ring

end

end IsingCompleteness.VelMain
