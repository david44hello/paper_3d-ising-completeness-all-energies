-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import IsingCompleteness.Rows.ClustersProd
public import IsingCompleteness.Rows.ClustersFilter

/-!
# Clusters: functions of the energy
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-! ### Polynomials of a positive contraction -/

section calculus
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem rsmul {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (B : X →L[ℂ] Y) (r : ℝ) (w : X) : B (r • w) = r • B w :=
  B.toLinearMap.map_smul_of_tower r w

omit [CompleteSpace X] in
theorem poly_ap (s : Finset ℕ) (q : ℕ → ℝ) (A : X →L[ℂ] X) (v : X) : (∑ j ∈ s, q j • A ^ j) v = ∑ j ∈ s, q j • (A ^ j) v := by
  rw [sum_apply]; rfl

omit [CompleteSpace X] in
theorem poly_comp (s : Finset ℕ) (q : ℕ → ℝ) (A G P Q : X →L[ℂ] X) :
    Q.comp (G.comp P) = Q.comp ((G - ∑ j ∈ s, q j • A ^ j).comp P) + ∑ j ∈ s, q j • (Q.comp ((A ^ j).comp P)) := by
  ext1 v
  rw [add_apply, sum_apply]
  change Q (G (P v)) = Q (G (P v) - (∑ j ∈ s, q j • A ^ j) (P v)) + ∑ j ∈ s, q j • Q ((A ^ j) (P v))
  rw [poly_ap, map_sub, map_sum]
  simp only [rsmul]
  abel

theorem spectrum_unit {A : X →L[ℂ] X} (hA : A.IsPositive) (hA1 : ‖A‖ ≤ 1) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 ≤ x ∧ x ≤ 1 := by
  rcases subsingleton_or_nontrivial X with h | h
  · have : Subsingleton (X →L[ℂ] X) := ⟨fun a b => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
    rw [spectrum.of_subsingleton] at hx
    exact absurd hx (Set.notMem_empty x)
  · refine ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) hx, ?_⟩
    have := spectrum.norm_le_norm_of_mem hx
    exact (le_abs_self x).trans (this.trans hA1)

theorem continuous_ofEnergy {Λ a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) : Continuous (ofEnergy F) := by
  obtain ⟨hs, ht, -⟩ := hF
  have h0 : ∀ E, E ∉ Set.Icc a b → F E = 0 := by
    intro E hE; by_contra hne
    exact hE (ht (subset_tsupport F (Function.mem_support.2 hne)))
  rw [continuous_iff_continuousAt]
  intro x
  rcases le_or_gt x 0 with hx | hx
  · have hev : ofEnergy F =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hx (Real.exp_pos (-b)))] with z hz
      unfold ofEnergy
      split_ifs with h
      · rfl
      · refine h0 _ fun hc => ?_
        push Not at h
        have := (Real.log_lt_iff_lt_exp h).2 hz
        linarith [hc.2]
    exact continuousAt_const.congr hev.symm
  · have hev : ofEnergy F =ᶠ[nhds x] fun z => F (-Real.log z) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      unfold ofEnergy; rw [ite_eq_right (not_le.2 hz)]
    exact ContinuousAt.congr (hs.continuous.continuousAt.comp (Real.continuousAt_log hx.ne').neg) hev.symm

/-- A polynomial that approximates the function of the energy gives an approximation of the operators. -/
theorem funOf_approx {A : X →L[ℂ] X} (hA : A.IsPositive) (hA1 : ‖A‖ ≤ 1) {Λ a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b)
    {N : ℕ} {q : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ E : ℝ, 0 ≤ E → |∑ j ∈ Finset.Icc 1 (1 + N), q j * Real.exp (-(j * E)) - F E| ≤ ε) :
    ‖funOf F A - ∑ j ∈ Finset.Icc 1 (1 + N), q j • A ^ j‖ ≤ ε := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  set P : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 (1 + N), Polynomial.monomial j (q j) with hP
  have e1 : ∑ j ∈ Finset.Icc 1 (1 + N), q j • A ^ j = cfc P.eval A := by
    rw [cfc_polynomial P A hsa, hP, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def]
  have hc1 := (continuous_ofEnergy ha hF).continuousOn (s := spectrum ℝ A)
  have hc2 := P.continuous.continuousOn (s := spectrum ℝ A)
  rw [e1, funOf, ← cfc_sub (ofEnergy F) P.eval A hc1 hc2]
  refine norm_cfc_le hε fun x hx => ?_
  obtain ⟨h0, h1⟩ := spectrum_unit hA hA1 hx
  have eP : P.eval x = ∑ j ∈ Finset.Icc 1 (1 + N), q j * x ^ j := by
    rw [hP, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial
  rcases h0.eq_or_lt with h | h
  · have hx0 : x = 0 := h.symm
    subst hx0
    rw [Real.norm_eq_abs]
    have e2 : ∑ j ∈ Finset.Icc 1 (1 + N), q j * (0 : ℝ) ^ j = 0 := Finset.sum_eq_zero fun j hj => by
      have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
      simp [this]
    rw [eP, e2]
    simpa [ofEnergy] using hε
  · have hE : 0 ≤ -Real.log x := by linarith [Real.log_nonpos h0 h1]
    have h2 := hq _ hE
    have e3 : ∀ j : ℕ, Real.exp (-(j * -Real.log x)) = x ^ j := by
      intro j
      rw [show -((j : ℝ) * -Real.log x) = j * Real.log x by ring, Real.exp_nat_mul, Real.exp_log h]
    simp only [e3] at h2
    rw [Real.norm_eq_abs, abs_sub_comm, eP]
    unfold ofEnergy
    rwa [ite_eq_right (not_le.2 h)]

end calculus

/-! ### The powers of `e^{-H}` -/

section powers
variable {S : ScalingSequence} {ι : Type} [Fintype ι] {k : ℕ}

theorem step1_pow (h : RowFacts S ι k) {j : ℕ} (hj : 1 ≤ j) : (S.step1 ι k) ^ j = S.heatN k fun _ : ι => j * S.R k := by
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one]; unfold ScalingSequence.step1; congr 1; funext i; simp
  | succ j hj ih =>
    rw [pow_succ, ih]
    have := h.heat_add (fun _ => j * S.R k) (fun _ => S.R k)
    unfold ScalingSequence.step1
    refine Eq.trans this ?_
    congr 1; funext i; simp only [Pi.add_apply]; ring

end powers

/-! ### Numbers -/

/-- The choice of the degree of the polynomial. -/
theorem choose_degree {C₂ c₂ ν : ℝ} (hC₂ : 1 ≤ C₂) (hc₂ : 0 < c₂) (hν : 0 < ν) : ∃ c d₀ : ℝ, 0 < c ∧ c ≤ ν / 2 ∧ 1 ≤ d₀ ∧ ∀ s Λ : ℝ, d₀ ≤ s → 1 ≤ Λ →
    ∃ N : ℕ, Real.exp (-(c₂ * Real.sqrt (N / Λ))) ≤ Real.exp (-(c * Real.sqrt (s / Λ))) ∧
      C₂ ^ N * Real.exp (-(ν * s)) ≤ Real.exp (-(c * Real.sqrt (s / Λ))) := by
  set L := Real.log C₂ + 1 with hL
  have hL0 : 0 < L := by have := Real.log_nonneg hC₂; linarith
  set e := ν / (2 * L) with he
  have he0 : 0 < e := by positivity
  refine ⟨min (c₂ * Real.sqrt (e / 2)) (ν / 2), max 1 (2 / e), by positivity, min_le_right _ _, le_max_left _ _, ?_⟩
  intro s Λ hs hΛ
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ≤ e * s := by
    have := (le_max_right 1 (2 / e)).trans hs
    rw [div_le_iff₀ he0] at this; linarith
  have hs0 : 0 ≤ s := by linarith
  have hq0 : 0 ≤ Real.sqrt (s / Λ) := Real.sqrt_nonneg _
  refine ⟨⌊e * s⌋₊, ?_, ?_⟩
  · rw [Real.exp_le_exp, neg_le_neg_iff]
    have h1 : e / 2 * s ≤ (⌊e * s⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (e * s); nlinarith
    calc min (c₂ * Real.sqrt (e / 2)) (ν / 2) * Real.sqrt (s / Λ) ≤ (c₂ * Real.sqrt (e / 2)) * Real.sqrt (s / Λ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hq0
      _ = c₂ * Real.sqrt (e / 2 * (s / Λ)) := by rw [Real.sqrt_mul (by positivity : 0 ≤ e / 2)]; ring
      _ ≤ c₂ * Real.sqrt ((⌊e * s⌋₊ : ℝ) / Λ) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc₂.le
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (by linarith)
  · have hC0 : 0 < C₂ := by linarith
    have h1 : C₂ ^ ⌊e * s⌋₊ = Real.exp (⌊e * s⌋₊ * Real.log C₂) := by rw [Real.exp_nat_mul, Real.exp_log hC0]
    rw [h1, ← Real.exp_add, Real.exp_le_exp]
    have h2 : (⌊e * s⌋₊ : ℝ) ≤ e * s := Nat.floor_le (by positivity)
    have h3 : (⌊e * s⌋₊ : ℝ) * Real.log C₂ ≤ e * s * L :=
      mul_le_mul h2 (by linarith) (Real.log_nonneg hC₂) (by positivity)
    have h4 : e * s * L = ν * s / 2 := by rw [he]; field_simp
    have h5 : Real.sqrt (s / Λ) ≤ s := by
      rw [Real.sqrt_le_left hs0]
      have : s / Λ ≤ s := div_le_self hs0 hΛ
      nlinarith
    have h6 : min (c₂ * Real.sqrt (e / 2)) (ν / 2) * Real.sqrt (s / Λ) ≤ ν / 2 * s :=
      mul_le_mul (min_le_right _ _) h5 hq0 (by positivity)
    linarith

/-- The final estimate; for `p = 0` the degree tends to infinity. -/
theorem final_bound {C₂ c₂ ν c d₀ K₁ K₂ : ℝ} (hc₂ : 0 < c₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hdeg : ∀ s Λ : ℝ, d₀ ≤ s → 1 ≤ Λ → ∃ N : ℕ, Real.exp (-(c₂ * Real.sqrt (N / Λ))) ≤ Real.exp (-(c * Real.sqrt (s / Λ))) ∧
      C₂ ^ N * Real.exp (-(ν * s)) ≤ Real.exp (-(c * Real.sqrt (s / Λ)))) {s Λ x : ℝ} {p : ℕ} (hs : d₀ ≤ s) (hΛ : 1 ≤ Λ)
    (hx : ∀ N : ℕ, x ≤ K₁ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) + K₂ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(ν * s))))) :
    x ≤ (K₁ + K₂) * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have h1 : ∀ N : ℕ, x ≤ K₁ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) := fun N => by simpa using hx N
    have h2 : Tendsto (fun N : ℕ => K₁ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ)))) atTop (nhds (K₁ * Λ ^ 3 * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      refine Tendsto.const_mul_atTop hc₂ (Real.tendsto_sqrt_atTop.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_div_const (by linarith)
    rw [mul_zero] at h2
    have := ge_of_tendsto' h2 h1
    simpa using this
  · obtain ⟨N, h1, h2⟩ := hdeg s Λ hs hΛ
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast h0
    set e := Real.exp (-(c * Real.sqrt (s / Λ))) with he
    have he0 : 0 < e := Real.exp_pos _
    have hΛ0 : 0 < Λ := by linarith
    calc x ≤ K₁ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) + K₂ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(ν * s)))) := hx N
      _ = K₁ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) + K₂ * Λ ^ 3 * (p * (C₂ ^ N * Real.exp (-(ν * s)))) := by ring
      _ ≤ K₁ * Λ ^ 3 * (p * e) + K₂ * Λ ^ 3 * (p * e) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)) (by gcongr)
          exact le_mul_of_one_le_left he0.le hp
      _ = _ := by ring

section main
variable {S : ScalingSequence} (T : ScalingLimit S)

include T in
theorem m_half : 0 < T.m / 2 ∧ T.m / 2 < T.m := ⟨by linarith [T.m_pos], by linarith [T.m_pos]⟩

theorem lem_ql_fun' (hIn : LatticeInputs T) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ (C c d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
    ∀ (ι : Type) [Fintype ι] (p : ℕ) (s Λ : ℝ) (F : ℝ → ℝ) (A : Set (ι × Plane)), d₀ ≤ s → 1 ≤ Λ → F ∈ Gevrey Λ a b → Covered p A →
      ‖(1 - S.EB k (nbhd s A)).comp ((funOf F (S.step1 ι k)).comp (S.EB k A))‖ ≤ C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := lem_ql' T hIn (T.m / 2) (m_half T).1 (m_half T).2
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := filter_dep a b ha hab
  obtain ⟨k₃, h₃⟩ := row_facts T hIn
  obtain ⟨c, d₂, hc, -, hd₂, hdeg⟩ := choose_degree hC₂ hc₂ (m_half T).1
  refine ⟨C₂ + C₂ * C₁, c, max d₁ d₂, max k₁ k₃, by positivity, hc, ?_⟩
  intro k hk ι _ p s Λ F A hs hΛ hF hA
  have hf := h₃ k ((le_max_right _ _).trans hk) ι
  obtain ⟨hh, -⟩ := h₁ k ((le_max_left _ _).trans hk) ι p s A ((le_max_left _ _).trans hs) hA
  have hΛ0 : 0 < Λ := by linarith
  refine final_bound hc₂ (by linarith) (by positivity) hdeg ((le_max_right _ _).trans hs) hΛ fun N => ?_
  obtain ⟨q, hq1, hq2⟩ := h₂ Λ hΛ F hF N
  have hap := funOf_approx (hf.heat_pos fun _ => S.R k) (hf.heat_norm fun _ => S.R k) ha hF (by positivity) hq1
  set A₀ := S.step1 ι k with hA₀
  set Q := S.EB k (nbhd s A) with hQ
  set P := S.EB k A with hP
  have e : (1 - Q).comp ((funOf F A₀).comp P) = (1 - Q).comp ((funOf F A₀ - ∑ j ∈ Finset.Icc 1 (1 + N), q j • A₀ ^ j).comp P) +
      ∑ j ∈ Finset.Icc 1 (1 + N), q j • ((1 - Q).comp ((A₀ ^ j).comp P)) := poly_comp _ q A₀ _ P (1 - Q)
  rw [e]
  have b1 : ‖(1 - Q).comp ((funOf F A₀ - ∑ j ∈ Finset.Icc 1 (1 + N), q j • A₀ ^ j).comp P)‖ ≤ C₂ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.comp_apply, one_sub_ap]
    refine (EB_sub_norm_le S k _ _).trans ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ hap (P v)).trans ?_
    exact mul_le_mul_of_nonneg_left (EB_apply_norm_le S k A v) (by positivity)
  have b2 : ‖∑ j ∈ Finset.Icc 1 (1 + N), q j • ((1 - Q).comp ((A₀ ^ j).comp P))‖ ≤ C₂ * C₁ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(T.m / 2 * s)))) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (1 + N), |q j| * (C₁ * p * Real.exp (-(T.m / 2 * s))) := by
          refine norm_sum_le_of_le _ fun j hj => ?_
          rw [norm_smul, Real.norm_eq_abs, step1_pow hf (Finset.mem_Icc.1 hj).1]
          exact mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)
      _ = (∑ j ∈ Finset.Icc 1 (1 + N), |q j|) * (C₁ * p * Real.exp (-(T.m / 2 * s))) := by rw [Finset.sum_mul]
      _ ≤ (C₂ * Λ ^ 3 * C₂ ^ N) * (C₁ * p * Real.exp (-(T.m / 2 * s))) := mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add b1 b2)

theorem prop_products_fun' (hIn : LatticeInputs T) (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ (C c d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D Λ : ℝ) (F : ℝ → ℝ) (B : Set (ι × Plane)), d₀ ≤ D → 1 ≤ Λ → F ∈ Gevrey Λ a b →
      Covered p B → SeparatedBy β D B → C * p * Real.exp (-(c * D)) ≤ 1 → ∀ f : S.L2 ι k,
        ‖funOf F (S.step1 κ k) (S.readN k β B f) - S.readN k β (nbhd (D / 3) B) (funOf F (S.step1 ι k) (S.EB k B f))‖ ≤
          C * p * Λ ^ 3 * Real.exp (-(c * Real.sqrt (D / Λ))) * ‖f‖ := by
  set ν := T.m / 2 with hν
  have hν0 : 0 < ν := (m_half T).1
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := prop_products' T hIn ν hν0 (m_half T).2
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := filter_dep a b ha hab
  obtain ⟨k₃, h₃⟩ := row_facts T hIn
  obtain ⟨c, d₂, hc, hcν, hd₂, hdeg⟩ := choose_degree hC₂ hc₂ (by positivity : 0 < ν / 3)
  refine ⟨4 * C₂ + (C₂ * C₁ + 2 * C₁), c, max d₁ d₂, max k₁ k₃, by positivity, hc, ?_⟩
  intro k hk ι κ _ _ β p D Λ F B hD hΛ hF hB hsep hsm f
  have hfι := h₃ k ((le_max_right _ _).trans hk) ι
  have hfκ := h₃ k ((le_max_right _ _).trans hk) κ
  have hD1 : 1 ≤ D := hd₁.trans ((le_max_left _ _).trans hD)
  have eE : Real.exp (-(ν * (D / 3))) = Real.exp (-(ν / 3 * D)) := by congr 1; ring
  have hsm' : C₁ * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 := by
    have h1 : Real.exp (-(ν * (D / 3))) ≤ Real.exp (-(c * D)) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : C₁ * p * Real.exp (-(ν * (D / 3))) ≤ C₁ * p * Real.exp (-(c * D)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 0 ≤ (4 * C₂ + C₂ * C₁) * p * Real.exp (-(c * D)) := by positivity
    have h4 : (4 * C₂ + (C₂ * C₁ + 2 * C₁)) * p * Real.exp (-(c * D)) =
      (4 * C₂ + C₂ * C₁) * p * Real.exp (-(c * D)) + 2 * (C₁ * p * Real.exp (-(c * D))) := by ring
    linarith
  obtain ⟨-, nJ, -, hh, -, nJ'⟩ := h₁ k ((le_max_left _ _).trans hk) ι κ β p D B ((le_max_left _ _).trans hD) hB hsep hsm'
  set J := S.readN k β B with hJ
  set J' := S.readN k β (nbhd (D / 3) B) with hJ'
  have hΛ0 : 0 < Λ := by linarith
  set h := S.EB k B f with hhdef
  have hhn : ‖h‖ ≤ ‖f‖ := EB_apply_norm_le S k B f
  set x := ‖funOf F (S.step1 κ k) (J f) - J' (funOf F (S.step1 ι k) h)‖ with hx
  have key : ∀ N : ℕ, x ≤ 4 * C₂ * ‖f‖ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) +
      (C₂ * C₁ + 2 * C₁) * ‖f‖ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(ν / 3 * D)))) := by
    intro N
    obtain ⟨q, hq1, hq2⟩ := h₂ Λ hΛ F hF N
    set ε := C₂ * Λ ^ 3 * Real.exp (-(c₂ * Real.sqrt (N / Λ))) with hε
    have hε0 : 0 ≤ ε := by positivity
    have a1 := funOf_approx (hfι.heat_pos fun _ => S.R k) (hfι.heat_norm fun _ => S.R k) ha hF hε0 hq1
    have a2 := funOf_approx (hfκ.heat_pos fun _ => S.R k) (hfκ.heat_norm fun _ => S.R k) ha hF hε0 hq1
    set u := ∑ j ∈ Finset.Icc 1 (1 + N), q j • (S.step1 κ k ^ j) (J f) with hu
    set v := ∑ j ∈ Finset.Icc 1 (1 + N), q j • J' ((S.step1 ι k ^ j) h) with hv
    have b1 : ‖funOf F (S.step1 κ k) (J f) - u‖ ≤ ε * (2 * ‖f‖) := by
      have := ContinuousLinearMap.le_of_opNorm_le _ a2 (J f)
      rw [sub_apply, poly_ap] at this
      exact this.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ nJ f) hε0)
    have b2 : ‖v - J' (funOf F (S.step1 ι k) h)‖ ≤ 2 * (ε * ‖f‖) := by
      have h1 := ContinuousLinearMap.le_of_opNorm_le _ a1 h
      rw [sub_apply, poly_ap] at h1
      have e : v = J' (∑ j ∈ Finset.Icc 1 (1 + N), q j • (S.step1 ι k ^ j) h) := by
        rw [map_sum, hv]; exact Finset.sum_congr rfl fun j _ => (rsmul J' _ _).symm
      rw [e, ← map_sub]
      refine (ContinuousLinearMap.le_of_opNorm_le _ nJ' _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hhn hε0)) (by norm_num)
    have b3 : ‖u - v‖ ≤ C₂ * Λ ^ 3 * C₂ ^ N * (C₁ * p * Real.exp (-(ν * (D / 3))) * ‖f‖) := by
      rw [hu, hv, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j ∈ Finset.Icc 1 (1 + N), |q j| * (C₁ * p * Real.exp (-(ν * (D / 3))) * ‖f‖) := by
            refine norm_sum_le_of_le _ fun j hj => ?_
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, step1_pow hfκ (Finset.mem_Icc.1 hj).1, step1_pow hfι (Finset.mem_Icc.1 hj).1]
            exact mul_le_mul_of_nonneg_left (hh (fun _ => j * S.R k) f) (abs_nonneg _)
        _ = (∑ j ∈ Finset.Icc 1 (1 + N), |q j|) * (C₁ * p * Real.exp (-(ν * (D / 3))) * ‖f‖) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hq2 (by positivity)
    have b4 : x ≤ ‖funOf F (S.step1 κ k) (J f) - u‖ + ‖u - v‖ + ‖v - J' (funOf F (S.step1 ι k) h)‖ := by
      rw [hx]
      calc _ = ‖(funOf F (S.step1 κ k) (J f) - u) + (u - v) + (v - J' (funOf F (S.step1 ι k) h))‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    rw [eE] at b3
    have b5 : 0 ≤ 2 * C₁ * ‖f‖ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(ν / 3 * D)))) := by positivity
    calc x ≤ ε * (2 * ‖f‖) + C₂ * Λ ^ 3 * C₂ ^ N * (C₁ * p * Real.exp (-(ν / 3 * D)) * ‖f‖) + 2 * (ε * ‖f‖) := by linarith
      _ ≤ ε * (2 * ‖f‖) + C₂ * Λ ^ 3 * C₂ ^ N * (C₁ * p * Real.exp (-(ν / 3 * D)) * ‖f‖) + 2 * (ε * ‖f‖) +
          2 * C₁ * ‖f‖ * Λ ^ 3 * (C₂ ^ N * (p * Real.exp (-(ν / 3 * D)))) := le_add_of_nonneg_right b5
      _ = _ := by rw [hε]; ring
  refine (final_bound hc₂ (by positivity) (by positivity) hdeg ((le_max_right _ _).trans hD) hΛ key).trans_eq ?_
  ring

end main

end Clus

end IsingCompleteness
