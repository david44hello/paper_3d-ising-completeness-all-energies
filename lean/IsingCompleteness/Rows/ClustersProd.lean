-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersCalc
public import IsingCompleteness.Rows.ClustersQl

/-!
# Clusters: products and independent dynamics (Proposition 3.4)
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-! ### Geometry of regions -/

section geom
variable {ι κ : Type}

theorem covered_of_fintype {J : Type*} [Fintype J] {B : Set (ι × Plane)} (z : J → ι × Plane)
    (h : ∀ x ∈ B, ∃ j, (z j).1 = x.1 ∧ dist x.2 (z j).2 ≤ 1) : Covered (Fintype.card J) B := by
  refine ⟨fun j => z ((Fintype.equivFin J).symm j), fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := h x hx
  exact ⟨Fintype.equivFin J j, by simpa using hj⟩

/-- A number of absolute value at most `m + 1` has distance at most one from an integer of absolute value at most `m`. -/
theorem near_grid (m : ℕ) (t : ℝ) (ht : |t| ≤ m + 1) : ∃ a : Fin (2 * m + 1), |t - ((a : ℝ) - m)| ≤ 1 := by
  rw [abs_le] at ht
  obtain ⟨h1, h2⟩ := ht
  have h0 : 0 ≤ t + m + 1 := by linarith
  by_cases h : t ≤ m
  · by_cases h' : t + m < 0
    · exact ⟨⟨0, by omega⟩, by simp only [Nat.cast_zero, abs_le]; constructor <;> linarith⟩
    · push Not at h'
      have f1 := Nat.floor_le h'
      have f2 := Nat.lt_floor_add_one (t + m)
      have f3 : ⌊t + m⌋₊ ≤ 2 * m := by
        apply Nat.floor_le_of_le; push_cast; linarith
      exact ⟨⟨⌊t + m⌋₊, by omega⟩, by simp only [abs_le]; constructor <;> linarith⟩
  · push Not at h
    exact ⟨⟨2 * m, by omega⟩, by simp only [Nat.cast_mul, Nat.cast_ofNat, abs_le]; constructor <;> linarith⟩

/-- The number of balls for an enlarged region. -/
theorem Covered.nbhd' {p : ℕ} {B : Set (ι × Plane)} (hB : Covered p B) {r : ℝ} {m : ℕ} (hm : r ≤ m) :
    Covered (p * (2 * m + 1) ^ 2) (nbhd r B) := by
  obtain ⟨z, hz⟩ := hB
  have key : ∀ x ∈ nbhd r B, ∃ j : Fin p × Fin (2 * m + 1) × Fin (2 * m + 1),
      ((fun j : Fin p × Fin (2 * m + 1) × Fin (2 * m + 1) => ((z j.1).1, ((z j.1).2.1 + ((j.2.1 : ℝ) - m), (z j.1).2.2 + ((j.2.2 : ℝ) - m)))) j).1 = x.1 ∧
      dist x.2 ((fun j : Fin p × Fin (2 * m + 1) × Fin (2 * m + 1) => ((z j.1).1, ((z j.1).2.1 + ((j.2.1 : ℝ) - m), (z j.1).2.2 + ((j.2.2 : ℝ) - m)))) j).2 ≤ 1 := by
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨j, h1, h2⟩ := hz _ hy
    simp only at h1 h2
    have h3 : dist x.2 (z j).2 ≤ m + 1 := (dist_triangle _ y _).trans (by linarith)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h3
    obtain ⟨a, ha⟩ := near_grid m _ h3.1
    obtain ⟨b, hb⟩ := near_grid m _ h3.2
    refine ⟨(j, a, b), h1, ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
    constructor
    · rw [show x.2.1 - ((z j).2.1 + ((a : ℝ) - m)) = x.2.1 - (z j).2.1 - ((a : ℝ) - m) by ring]; exact ha
    · rw [show x.2.2 - ((z j).2.2 + ((b : ℝ) - m)) = x.2.2 - (z j).2.2 - ((b : ℝ) - m) by ring]; exact hb
  have := covered_of_fintype _ key
  have e : Fintype.card (Fin p × Fin (2 * m + 1) × Fin (2 * m + 1)) = p * (2 * m + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rwa [e] at this

/-- The region `B` in the copies `κ`. -/
def imgReg (β : ι → κ) (B : Set (ι × Plane)) : Set (κ × Plane) := {z | ∃ i, β i = z.1 ∧ (i, z.2) ∈ B}

theorem imgSites_onRow (R : ℕ) (β : ι → κ) (B : Set (ι × Plane)) : imgSites β (onRow R B) = onRow R (imgReg β B) := by
  ext z
  constructor
  · rintro ⟨i, hi, h0, hz⟩; exact ⟨h0, i, hi, hz⟩
  · rintro ⟨h0, i, hi, hz⟩; exact ⟨i, hi, h0, hz⟩

theorem Covered.img {p : ℕ} {B : Set (ι × Plane)} (hB : Covered p B) (β : ι → κ) : Covered p (imgReg β B) := by
  obtain ⟨z, hz⟩ := hB
  refine ⟨fun j => (β (z j).1, (z j).2), ?_⟩
  rintro x ⟨i, hi, hx⟩
  obtain ⟨j, h1, h2⟩ := hz _ hx
  exact ⟨j, by simp only at h1 ⊢; rw [h1, hi], h2⟩

theorem imgReg_nbhd_far {β : ι → κ} {B : Set (ι × Plane)} {s : ℝ} {x : κ × Plane} (hx : x ∉ imgReg β (nbhd s B)) :
    ∀ y, (x.1, y) ∈ imgReg β B → s ≤ dist x.2 y := by
  rintro y ⟨i, hi, hy⟩
  by_contra hc
  exact hx ⟨i, hi, y, hy, (not_le.1 hc).le⟩

theorem imgReg_lift (β : ι → κ) (X : Set (κ × Plane)) (B : Set (ι × Plane)) : imgReg β (liftReg β X ∩ B) = X ∩ imgReg β B := by
  ext z
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have h1' : (β i, z.2) ∈ X := h1
    rw [hi] at h1'
    exact ⟨h1', i, hi, h2⟩
  · rintro ⟨h1, i, hi, h2⟩
    refine ⟨i, hi, ?_, h2⟩
    show (β i, z.2) ∈ X
    rw [hi]; exact h1

end geom

/-! ### Constants -/

/-- A square times a decaying exponential is bounded. -/
theorem sq_mul_exp_le {c : ℝ} (hc : 0 < c) (a : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (a + x) ^ 2 * Real.exp (-(c * x)) ≤ K := by
  refine ⟨2 * a ^ 2 + 4 / c ^ 2, by positivity, fun x hx => ?_⟩
  have h1 : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have := Real.pow_div_factorial_le_exp (c * x) (by positivity) 2
    simpa using this
  have h2 : Real.exp (c * x) * Real.exp (-(c * x)) = 1 := by rw [← Real.exp_add]; simp
  have h3 : x ^ 2 * Real.exp (-(c * x)) ≤ 2 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c * x))).le
    rw [h2] at this
    nlinarith
  have h4 : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h5 : (a + x) ^ 2 ≤ 2 * a ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (a - x)]
  calc (a + x) ^ 2 * Real.exp (-(c * x)) ≤ (2 * a ^ 2 + 2 * x ^ 2) * Real.exp (-(c * x)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = 2 * a ^ 2 * Real.exp (-(c * x)) + 2 * (x ^ 2 * Real.exp (-(c * x))) := by ring
    _ ≤ 2 * a ^ 2 * 1 + 2 * (2 / c ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith)
    _ = _ := by ring

section main
variable {S : ScalingSequence} (T : ScalingLimit S)

set_option maxHeartbeats 1600000 in
-- one long estimate with many constants
theorem prop_products' (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      S.IsReading k β B (S.readN k β B) ∧ ‖S.readN k β B‖ ≤ 2 ∧
      (∀ f g : S.L2 ι k, ‖⟪S.readN k β B f, S.readN k β B g⟫_ℂ - ⟪S.EB k B f, S.EB k B g⟫_ℂ‖ ≤ C * p * Real.exp (-(ν * (D / 3))) * ‖f‖ * ‖g‖) ∧
      (∀ (t : κ → ℕ) (f : S.L2 ι k), ‖S.heatN k t (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (S.heatN k (t ∘ β) (S.EB k B f))‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖f‖) ∧
      (∀ (X : Set (κ × Plane)) (f : S.L2 ι k), ‖S.EB k X (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (S.EB k (liftReg β X) (S.EB k B f))‖ ≤
        C * p * Real.exp (-(ν * (D / 3))) * ‖f‖) ∧ ‖S.readN k β (nbhd (D / 3) B)‖ ≤ 2 := by
  -- constants
  obtain ⟨ν', hν1, hν2⟩ := exists_between hνm
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := mix_sites T hIn ν' (hν.trans hν1) hν2
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, h₂⟩ := ql T hIn ν hν hνm
  obtain ⟨k₃, h₃⟩ := row_facts T hIn
  obtain ⟨K, hK, hKb⟩ := sq_mul_exp_le (sub_pos.2 hν1) 4
  set C₃ := 2 * C₁ * (4 * K + 1) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨20 * C₃ + 6 * C₂, 3 * max d₁ d₂, max k₁ (max k₂ k₃), by positivity, by linarith [le_max_left d₁ d₂], ?_⟩
  intro k hk ι κ _ _ β p D B hD hB hsep hsmall
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : k₂ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₃ : k₃ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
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
  -- the number of patches
  set m := ⌈D / 3⌉₊ with hm
  have hmD : D / 3 ≤ m := Nat.le_ceil _
  have hmD' : (m : ℝ) ≤ D / 3 + 1 := (Nat.ceil_lt_add_one hD0).le
  have hB'c : Covered (p * (2 * m + 1) ^ 2) B' := Covered.nbhd' hB hmD
  set q := p + p * (2 * m + 1) ^ 2 with hq
  have hqb : 2 * (C₁ * q * Real.exp (-(ν' * (D / 3)))) ≤ C₃ * (p * E) := by
    have e1 : Real.exp (-(ν' * (D / 3))) = E * Real.exp (-((ν' - ν) * (D / 3))) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have e2 : ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 + D / 3) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have e3 := hKb (D / 3) hD0
    have e4 : Real.exp (-((ν' - ν) * (D / 3))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e5 : (1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3))) ≤ 4 * K + 1 := by
      have := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-((ν' - ν) * (D / 3)))).le
      nlinarith
    have e6 : (q : ℝ) = p * (1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by rw [hq]; push_cast; ring
    rw [e1, e6, hC₃]
    calc 2 * (C₁ * (p * (1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2)) * (E * Real.exp (-((ν' - ν) * (D / 3))))) =
        2 * C₁ * (p * E) * ((1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((ν' - ν) * (D / 3)))) := by ring
      _ ≤ 2 * C₁ * (p * E) * (4 * K + 1) := mul_le_mul_of_nonneg_left e5 (by positivity)
      _ = _ := by ring
  set δ := C₃ * (p * E) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the reading of a set of sites that stays near `B`
  have sep' : ∀ x ∈ B', ∀ y ∈ B', x.1 ≠ y.1 → β x.1 = β y.1 → D / 3 ≤ dist x.2 y.2 := by
    rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hne hβ
    have h1 := hsep _ ha _ hb hne hβ
    simp only at h1
    have h2 : dist a b ≤ dist x.2 a + dist x.2 y.2 + dist y.2 b := by
      calc dist a b ≤ dist a x.2 + dist x.2 b := dist_triangle _ _ _
        _ ≤ dist a x.2 + (dist x.2 y.2 + dist y.2 b) := by gcongr; exact dist_triangle _ _ _
        _ = _ := by rw [dist_comm a x.2]; ring
    linarith
  have close : ∀ t : ι → ℕ, CloseOn (copyAlg (shiftSites t (onRow (S.R k) B) ∪ onRow (S.R k) B')) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := by
    intro t
    refine (closeOn_sites hMix hC₁.le β (d := D / 3) hD₁ (p := q) ?_ ?_).mono hqb
    · have hpos : ∀ x ∈ shiftSites t (onRow (S.R k) B) ∪ onRow (S.R k) B', (x.1, pos (S.R k) x.2) ∈ B' := by
        rintro x (hx | hx)
        · exact hBB' (shiftSites_pos hx)
        · exact hx.2
      intro x hx y hy hne hβ
      exact (mul_le_mul_of_nonneg_right (sep' _ (hpos x hx) _ (hpos y hy) hne hβ) (Nat.cast_nonneg _)).trans (dist_pos_le hR _ _)
    · refine (Covered.patched hR hB t).union ?_
      have := Covered.patched hR hB'c (fun _ => 0)
      rwa [shiftSites_zero] at this
  have close' : CloseOn (copyAlg (onRow (S.R k) B')) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ :=
    (close fun _ => 0).anti (copyAlg_mono Set.subset_union_right)
  have closeB : CloseOn (copyAlg (onRow (S.R k) B)) ((S.lawN κ k).map (pull β)) (S.lawN ι k) δ := close'.anti (copyAlg_mono (onRow_mono hBB'))
  obtain ⟨J, hJ⟩ := exists_sread hδ0 closeB
  obtain ⟨J', hJ'⟩ := exists_sread hδ0 close'
  have eJ : S.readN k β B = J := readN_eq hJ.isReading
  have eJ' : S.readN k β B' = J' := readN_eq hJ'.isReading
  have hexp : Real.exp (δ / 2) ≤ 2 := by
    have := exp_sub_one_le (δ := δ / 2) (by linarith) (by linarith)
    linarith
  have nJ : ∀ f, ‖J f‖ ≤ 2 * ‖f‖ := fun f => (hJ.norm f).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg f))
  have nJ' : ∀ f, ‖J' f‖ ≤ 2 * ‖f‖ := fun f => (hJ'.norm f).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg f))
  rw [eJ, eJ']
  have hCE : (20 * C₃ + 6 * C₂) * p * E = 20 * δ + 6 * C₂ * (p * E) := by rw [hδ]; ring
  rw [hCE]
  have hC₂E : 0 ≤ C₂ * (p * E) := by positivity
  refine ⟨hJ.isReading, J.opNorm_le_bound (by norm_num) nJ, ?_, ?_, ?_, J'.opNorm_le_bound (by norm_num) nJ'⟩
  · intro f g
    refine (hJ.inner f g).trans ?_
    have h5 := exp_sub_one_le hδ0 (by linarith)
    have h6 : 4 * (Real.exp δ - 1) ≤ 20 * δ + 6 * C₂ * (p * E) := by nlinarith
    exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq (by ring)
  · -- the dynamics
    intro t f
    set h := S.EB k B f with hh
    have hhB : SE S k (onRow (S.R k) B) h = h := SE_idem S k _ f
    have hhn : ‖h‖ ≤ ‖f‖ := EB_apply_norm_le S k B f
    have eu : J f = J h := (hJ.fix f).symm
    set u := J h with hu
    have huB : S.EB k (imgReg β B) u = u := by
      rw [EB_eq, ← imgSites_onRow]; exact hJ.img (le_refl _) hhB
    set W := shiftSites (t ∘ β) (onRow (S.R k) B) ∪ onRow (S.R k) B' with hW
    obtain ⟨JW, hJW⟩ := exists_sread hδ0 (close (t ∘ β))
    set h₂' := S.compL2 k (shiftTime (t ∘ β)) h with hh₂
    have h₂W : SE S k W h₂' = h₂' := SE_fix_mono S k Set.subset_union_left (SE_shift S k (t ∘ β) _ hhB)
    have mpκ := (h₃ k hk₃ κ).shift t
    have mpι := (h₃ k hk₃ ι).shift (t ∘ β)
    -- step 2
    have s2 : S.compL2 k (shiftTime t) u = JW h₂' := by
      have h0 := (SE_eq_self_iff S k _ h).1 hhB
      have g1 := h0.stronglyMeasurable_mk
      have a1 := hJ.ae h _ g1 h0.ae_eq_mk
      have a2 : h₂' =ᵐ[S.lawN ι k] fun σ => h0.mk h (shiftTime (t ∘ β) σ) :=
        (compL2_ae S k mpι h).trans (mpι.quasiMeasurePreserving.ae_eq_comp h0.ae_eq_mk)
      have a3 := hJW.ae h₂' _ ((g1.comp_measurable (measurable_shiftTime (t ∘ β) _)).mono (copyAlg_mono Set.subset_union_left)) a2
      refine Lp.ext (EventuallyEq.trans ?_ a3.symm)
      refine (compL2_ae S k mpκ u).trans ?_
      exact mpκ.quasiMeasurePreserving.ae_eq_comp a1
    -- step 1
    have s1 := ((h₂ k hk₂).2 κ p (D / 3) (imgReg β B) hD₂ (Covered.img hB β)).2 t Set.univ (imgReg β B') (Set.subset_univ _)
      (fun x _ hx => imgReg_nbhd_far hx) u huB
    -- step 3
    have s3 := hJW.ce (N := onRow (S.R k) B') Set.subset_union_right (close (t ∘ β)) hδ0 (by linarith) h₂W
    -- step 4
    have s4 : JW (SE S k (onRow (S.R k) B') h₂') = J' (S.heatN k (t ∘ β) h) := by
      rw [hJW.agree hJ' Set.subset_union_right (SE_idem S k _ _), ← hJ'.fix (S.heatN k (t ∘ β) h)]
      congr 1
      simp only [ScalingSequence.heatN, ContinuousLinearMap.comp_apply]
      have e1 : S.EB k Set.univ h = h := SE_fix_mono S k (onRow_mono (Set.subset_univ B)) hhB
      rw [e1, ← EB_eq, EB_mono' S k (Set.subset_univ B')]
    have e0 : S.heatN k t (J f) = S.EB k Set.univ (S.compL2 k (shiftTime t) u) := by
      simp only [ScalingSequence.heatN, ContinuousLinearMap.comp_apply]
      rw [eu]
      have : S.EB k Set.univ u = u := SE_fix_mono S k (onRow_mono (Set.subset_univ _)) huB
      rw [this]
    rw [e0]
    rw [imgSites_onRow, ← EB_eq, ← s2, s4] at s3
    have hun : ‖u‖ ≤ 2 * ‖f‖ := (nJ h).trans (by linarith)
    have hh2n : ‖h₂'‖ ≤ ‖f‖ := (compL2_norm_le S k _ h).trans hhn
    calc _ ≤ ‖S.EB k Set.univ (S.compL2 k (shiftTime t) u) - S.EB k (imgReg β B') (S.compL2 k (shiftTime t) u)‖ +
          ‖S.EB k (imgReg β B') (S.compL2 k (shiftTime t) u) - J' (S.heatN k (t ∘ β) h)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₂ * p * E * ‖u‖ + 16 * δ * ‖h₂'‖ := add_le_add s1 s3
      _ ≤ C₂ * p * E * (2 * ‖f‖) + 16 * δ * ‖f‖ := by gcongr
      _ ≤ _ := by
        have a1 := mul_nonneg hδ0 (norm_nonneg f)
        have a2 := mul_nonneg hC₂E (norm_nonneg f)
        linarith
  · intro X f
    set h := S.EB k B f with hh
    have hhB : SE S k (onRow (S.R k) B) h = h := SE_idem S k _ f
    have hhn : ‖h‖ ≤ ‖f‖ := EB_apply_norm_le S k B f
    have eu : J f = J h := (hJ.fix f).symm
    set u := J h with hu
    have huB : S.EB k (imgReg β B) u = u := by
      rw [EB_eq, ← imgSites_onRow]; exact hJ.img (le_refl _) hhB
    have hhB' : SE S k (onRow (S.R k) B') h = h := SE_fix_mono S k (onRow_mono hBB') hhB
    have s2 : u = J' h := (hJ'.agree hJ (onRow_mono hBB') hhB).symm
    have s1 := ((h₂ k hk₂).2 κ p (D / 3) (imgReg β B) hD₂ (Covered.img hB β)).1 X (X ∩ imgReg β B') Set.inter_subset_left
      (fun x hx hx' => imgReg_nbhd_far fun hc => hx' ⟨hx, hc⟩) u huB
    have s3 := hJ'.ce (N := onRow (S.R k) (liftReg β X ∩ B')) (onRow_mono Set.inter_subset_right) close' hδ0 (by linarith) hhB'
    rw [imgSites_onRow, imgReg_lift, ← EB_eq, ← EB_eq, ← s2] at s3
    have s4 := ((h₂ k hk₂).2 ι p (D / 3) B hD₂ hB).1 (liftReg β X) (liftReg β X ∩ B') Set.inter_subset_left
      (fun x hx hx' => not_mem_nbhd fun hc => hx' ⟨hx, hc⟩) h hhB
    have s5 : ‖J' (S.EB k (liftReg β X ∩ B') h) - J' (S.EB k (liftReg β X) h)‖ ≤ 2 * (C₂ * p * E * ‖h‖) := by
      rw [← map_sub]
      refine (nJ' _).trans ?_
      rw [norm_sub_rev]; linarith
    have hun : ‖u‖ ≤ 2 * ‖f‖ := (nJ h).trans (by linarith)
    rw [eu]
    calc _ ≤ ‖S.EB k X u - S.EB k (X ∩ imgReg β B') u‖ + ‖S.EB k (X ∩ imgReg β B') u - J' (S.EB k (liftReg β X) h)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖S.EB k X u - S.EB k (X ∩ imgReg β B') u‖ + (‖S.EB k (X ∩ imgReg β B') u - J' (S.EB k (liftReg β X ∩ B') h)‖ +
          ‖J' (S.EB k (liftReg β X ∩ B') h) - J' (S.EB k (liftReg β X) h)‖) := by gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₂ * p * E * ‖u‖ + (16 * δ * ‖h‖ + 2 * (C₂ * p * E * ‖h‖)) := add_le_add s1 (add_le_add s3 s5)
      _ ≤ C₂ * p * E * (2 * ‖f‖) + (16 * δ * ‖f‖ + 2 * (C₂ * p * E * ‖f‖)) := by gcongr
      _ ≤ _ := by
        have a1 := mul_nonneg hδ0 (norm_nonneg f)
        have a2 := mul_nonneg hC₂E (norm_nonneg f)
        linarith

end main

end Clus

end IsingCompleteness
