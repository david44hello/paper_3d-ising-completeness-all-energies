-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Statements

/-!
# Localized vectors of the ultraproduct

`Loc c q w`: the vector `w` has norm at most `q`, and outside of the ball of radius `s` it is at most `q e^{-c √s}`. Functions of the energy in the Gevrey class map localized vectors to localized vectors.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Exponentials of the square root -/

/-- Polynomials are bounded by `e^{c √s}`. -/
lemma pow_mul_exp_le (N : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ N * Real.exp (-(c * Real.sqrt s)) ≤ C := by
  have hM : ((2 * N).factorial : ℝ) / c ^ (2 * N) ≥ 0 := by positivity
  refine ⟨2 ^ N * (1 + ((2 * N).factorial : ℝ) / c ^ (2 * N)), by positivity, fun s hs => ?_⟩
  have h1 : (c * Real.sqrt s) ^ (2 * N) / ((2 * N).factorial : ℝ) ≤ Real.exp (c * Real.sqrt s) := Real.pow_div_factorial_le_exp _ (by positivity) _
  have h2 : (c * Real.sqrt s) ^ (2 * N) = c ^ (2 * N) * s ^ N := by rw [mul_pow, pow_mul (Real.sqrt s), Real.sq_sqrt hs]
  have h3 : s ^ N ≤ (2 * N).factorial / c ^ (2 * N) * Real.exp (c * Real.sqrt s) := by
    rw [h2, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 : 1 ≤ Real.exp (c * Real.sqrt s) := Real.one_le_exp (by positivity)
  have h5 : (1 + s) ^ N ≤ 2 ^ N * (1 + s ^ N) := by
    rcases le_total s 1 with h | h
    · calc (1 + s) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + s ^ N) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hs N])
    · calc (1 + s) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * s ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + s ^ N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc (1 + s) ^ N ≤ 2 ^ N * (1 + s ^ N) := h5
    _ ≤ 2 ^ N * (Real.exp (c * Real.sqrt s) + (2 * N).factorial / c ^ (2 * N) * Real.exp (c * Real.sqrt s)) := mul_le_mul_of_nonneg_left (add_le_add h4 h3) (by positivity)
    _ = _ := by ring

/-- A half of the rate absorbs the polynomial. -/
lemma pow_mul_exp_half (N : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ N * Real.exp (-(c * Real.sqrt s)) ≤ C * Real.exp (-(c / 2 * Real.sqrt s)) := by
  obtain ⟨C, hC, h⟩ := pow_mul_exp_le N (half_pos hc)
  refine ⟨C, hC, fun s hs => ?_⟩
  have h1 : Real.exp (-(c * Real.sqrt s)) = Real.exp (-(c / 2 * Real.sqrt s)) * Real.exp (-(c / 2 * Real.sqrt s)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h s hs) (Real.exp_pos _).le

/-! ### Balls -/

/-- The ball of radius `r` about the origin. -/
def dsk (r : ℝ) : Set (Unit × Plane) := {y | dist y.2 0 ≤ r}

lemma dsk_mono {r s : ℝ} (h : r ≤ s) : dsk r ⊆ dsk s := fun _ hy => le_trans hy h

lemma nbhd_dsk (s r : ℝ) : nbhd s (dsk r) ⊆ dsk (r + s) := by
  rintro z ⟨y, hy, hz⟩
  have hy : dist y 0 ≤ r := hy
  change dist z.2 0 ≤ r + s
  linarith [dist_triangle z.2 y 0]

/-- The number of the unit balls that cover the ball of radius `r`. -/
noncomputable def cnt (r : ℝ) : ℕ := (2 * ⌈r⌉₊ + 1) * (2 * ⌈r⌉₊ + 1)

lemma cnt_le {r : ℝ} (hr : 0 ≤ r) : (cnt r : ℝ) ≤ 9 * (1 + r) ^ 2 := by
  have h := (Nat.ceil_lt_add_one hr).le
  unfold cnt
  push_cast
  have h0 : (0 : ℝ) ≤ ⌈r⌉₊ := Nat.cast_nonneg _
  nlinarith

lemma one_le_cnt (r : ℝ) : (1 : ℝ) ≤ cnt r := by
  have : 1 ≤ cnt r := by unfold cnt; exact Nat.mul_pos (by omega) (by omega)
  exact_mod_cast this

lemma covered_dsk (r : ℝ) : Covered (cnt r) (dsk r) := by
  set N := ⌈r⌉₊ with hN
  let e : Fin (cnt r) ≃ Fin (2 * N + 1) × Fin (2 * N + 1) := finProdFinEquiv.symm
  refine ⟨fun j => ((), (((e j).1 : ℕ) - (N : ℝ), ((e j).2 : ℕ) - (N : ℝ))), fun x hx => ?_⟩
  have hx : dist x.2 0 ≤ r := hx
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hx
  have key : ∀ a : ℝ, |a| ≤ r → ∃ i : Fin (2 * N + 1), |a - ((i : ℕ) - (N : ℝ))| ≤ 1 := by
    intro a ha
    have hr : r ≤ N := Nat.le_ceil r
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    have h3 : 0 ≤ a + N := by linarith
    have h4 : ⌊a + N⌋₊ ≤ 2 * N := by
      have : (⌊a + N⌋₊ : ℝ) ≤ (2 * N : ℕ) := (Nat.floor_le h3).trans (by push_cast; linarith)
      exact_mod_cast this
    refine ⟨⟨⌊a + N⌋₊, by omega⟩, ?_⟩
    have h5 := Nat.floor_le h3
    have h6 := Nat.lt_floor_add_one (a + N)
    rw [abs_le]
    constructor <;> simp only <;> linarith
  obtain ⟨i, hi⟩ := key x.2.1 hx.1
  obtain ⟨i', hi'⟩ := key x.2.2 hx.2
  refine ⟨e.symm (i, i'), rfl, ?_⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  simpa using ⟨hi, hi'⟩

/-! ### Operators on the ultraproduct -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ}

lemma opBdd_of_ev {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    {A : ∀ k, E k →L[ℂ] F k} {C : ℝ} {k₀ : ℕ} (h : ∀ k ≥ k₀, ‖A k‖ ≤ C) : Ultra.OpBdd A := by
  refine ⟨|C| + ∑ k ∈ Finset.range k₀, ‖A k‖, fun k => ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range k₀, ‖A k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : k₀ ≤ k
  · linarith [h k hk, le_abs_self C]
  · have := Finset.single_le_sum (f := fun k => ‖A k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (not_le.1 hk))
    linarith [abs_nonneg C]

lemma ev_of (hω : (ω : Filter ℕ) ≤ atTop) (k₀ : ℕ) : ∀ᶠ k in (ω : Filter ℕ), k₀ ≤ k := hω (eventually_ge_atTop k₀)

lemma map_eq_of_ev (hω : (ω : Filter ℕ) ≤ atTop) {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    {A B : ∀ k, E k →L[ℂ] F k} (hA : Ultra.OpBdd A) (hB : Ultra.OpBdd B) {k₀ : ℕ} (h : ∀ k ≥ k₀, A k = B k) : Ultra.map ω A = Ultra.map ω B := by
  refine Ultra.map_congr A B hA hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_of hω k₀] with k hk
  rw [h k hk, sub_self, norm_zero]

lemma opBdd_EB (B : Set (Unit × Plane)) : Ultra.OpBdd fun k => S.EB (ι := Unit) k B := ⟨1, fun k => norm_EB_le S k B⟩

lemma KE_comp {A B : Set (Unit × Plane)} (h : A ⊆ B) (w : S.KK ω Unit) : S.KE ω A (S.KE ω B w) = S.KE ω A w ∧ S.KE ω B (S.KE ω A w) = S.KE ω A w := by
  have h1 : (S.KE ω A).comp (S.KE ω B) = S.KE ω A := by
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ (opBdd_EB A) (opBdd_EB B)]
    congr 1; funext k; exact (EB_comp_of_subset S k A B h).1
  have h2 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
    unfold ScalingSequence.KE
    rw [Ultra.map_comp _ _ (opBdd_EB B) (opBdd_EB A)]
    congr 1; funext k; exact (EB_comp_of_subset S k A B h).2
  exact ⟨congrArg (fun L => L w) h1, congrArg (fun L => L w) h2⟩

lemma KE_symm (B : Set (Unit × Plane)) (v w : S.KK ω Unit) : ⟪S.KE ω B v, w⟫_ℂ = ⟪v, S.KE ω B w⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
    unfold ScalingSequence.KE
    rw [Ultra.adjoint_map _ (opBdd_EB B)]
    congr 1; funext k; exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (EB_isSelfAdjoint S k B)
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

lemma KE_norm (B : Set (Unit × Plane)) (w : S.KK ω Unit) : ‖S.KE ω B w‖ ≤ ‖w‖ := by
  have h : ‖S.KE (ι := Unit) ω B‖ ≤ 1 := Ultra.norm_map_le _ (opBdd_EB B) 1 (Eventually.of_forall fun k => norm_EB_le S k B)
  simpa using (S.KE ω B).le_of_opNorm_le h w

lemma KE_compl_norm (B : Set (Unit × Plane)) (w : S.KK ω Unit) : ‖w - S.KE ω B w‖ ≤ ‖w‖ := by
  have h1 : ⟪S.KE ω B w, w - S.KE ω B w⟫_ℂ = 0 := by
    rw [KE_symm, map_sub, (KE_comp (subset_refl B) w).1, sub_self, inner_zero_right]
  have h2 := norm_add_sq (𝕜 := ℂ) (S.KE ω B w) (w - S.KE ω B w)
  rw [h1, add_sub_cancel] at h2
  simp only [map_zero, mul_zero, add_zero] at h2
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖S.KE ω B w‖]) (norm_nonneg _)

/-- A larger region cuts off less. -/
lemma KE_compl_mono {A B : Set (Unit × Plane)} (h : A ⊆ B) (w : S.KK ω Unit) : ‖w - S.KE ω B w‖ ≤ ‖w - S.KE ω A w‖ := by
  have h1 : w - S.KE ω B w = (w - S.KE ω A w) - S.KE ω B (w - S.KE ω A w) := by
    rw [map_sub, (KE_comp h w).2]; abel
  rw [h1]; exact KE_compl_norm B _

/-- `e^{-H}` on the ultraproduct. -/
noncomputable def KH (S : ScalingSequence) (ω : Ultrafilter ℕ) : S.KK ω Unit →L[ℂ] S.KK ω Unit := S.Kheat ω fun _ : Unit => 1

lemma KH_eq : KH S ω = Ultra.map ω fun k => S.step1 Unit k := by
  unfold KH ScalingSequence.Kheat ScalingSequence.step1
  congr 1; funext k; congr 1; funext _; simp

/-! ### Localized vectors -/

/-- `w` has norm at most `q`, and outside of the ball of radius `s` it is at most `q e^{-c √s}`. -/
def Loc (c q : ℝ) (w : S.KK ω Unit) : Prop := ‖w‖ ≤ q ∧ ∀ s : ℝ, 0 ≤ s → ‖w - S.KE ω (dsk s) w‖ ≤ q * Real.exp (-(c * Real.sqrt s))

lemma Loc.nonneg {c q : ℝ} {w : S.KK ω Unit} (h : Loc c q w) : 0 ≤ q := (norm_nonneg _).trans h.1

/-- A vector of a ball is localized. -/
lemma loc_of_ball {ρ : ℝ} (w : S.KK ω Unit) (h : S.KE ω (dsk ρ) w = w) : Loc 1 (Real.exp (Real.sqrt ρ) * ‖w‖) w := by
  have h1 : 1 ≤ Real.exp (Real.sqrt ρ) := Real.one_le_exp (Real.sqrt_nonneg _)
  refine ⟨le_mul_of_one_le_left (norm_nonneg _) h1, fun s hs => ?_⟩
  by_cases hsρ : ρ ≤ s
  · have h2 := KE_compl_mono (dsk_mono hsρ) w
    rw [h, sub_self, norm_zero] at h2
    exact h2.trans (by positivity)
  · refine (KE_compl_norm _ w).trans ?_
    have h3 : Real.sqrt s ≤ Real.sqrt ρ := Real.sqrt_le_sqrt (not_le.1 hsρ).le
    have h4 : 1 ≤ Real.exp (Real.sqrt ρ) * Real.exp (-(1 * Real.sqrt s)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖w‖ = 1 * ‖w‖ := (one_mul _).symm
      _ ≤ (Real.exp (Real.sqrt ρ) * Real.exp (-(1 * Real.sqrt s))) * ‖w‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = _ := by ring

end

/-! ### Functions of the energy -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- The function of `e^{-E}` that belongs to a function with bounded support is continuous. -/
lemma ofEnergy_continuous {F : ℝ → ℝ} (hF : Continuous F) {b : ℝ} (hb : ∀ x, b < x → F x = 0) : Continuous (ofEnergy F) := by
  have h : ofEnergy F = fun x => F (-Real.log (max x (Real.exp (-(b + 1))))) := by
    funext x
    unfold ofEnergy
    have h0 := Real.exp_pos (-(b + 1))
    have h1 : F (b + 1) = 0 := hb _ (by linarith)
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx, max_eq_right (hx.trans h0.le), Real.log_exp, neg_neg, h1]
    · rw [ite_eq_right hx]
      by_cases hx2 : Real.exp (-(b + 1)) ≤ x
      · rw [max_eq_left hx2]
      · have h2 := Real.log_lt_log (not_le.1 hx) (not_le.1 hx2)
        rw [Real.log_exp] at h2
        rw [max_eq_right (not_le.1 hx2).le, Real.log_exp, neg_neg, h1, hb _ (by linarith)]
  rw [h]
  refine hF.comp (Continuous.neg (Continuous.log (by fun_prop) fun x => ?_))
  exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'

lemma gevrey_zero {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {x : ℝ} (hx : x ∉ Set.Icc a b) : F x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hF.2.1 h)

lemma gevrey_ofEnergy {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) : Continuous (ofEnergy F) :=
  ofEnergy_continuous hF.1.continuous (b := b) fun _ hx => gevrey_zero hF fun h => absurd h.2 (not_le.2 hx)

lemma gevrey_mono {Λ Λ' a b a' b' : ℝ} (hΛ : |Λ| ≤ Λ') (ha : a' ≤ a) (hb : b ≤ b') {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) : F ∈ Gevrey Λ' a' b' := by
  refine ⟨hF.1, hF.2.1.trans (Set.Icc_subset_Icc ha hb), fun k x => (hF.2.2 k x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  calc Λ ^ (k + 1) ≤ |Λ ^ (k + 1)| := le_abs_self _
    _ = |Λ| ^ (k + 1) := abs_pow _ _
    _ ≤ Λ' ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hΛ _

lemma opBdd_step (hIn : LatticeInputs T) : Ultra.OpBdd fun k => S.step1 Unit k := by
  obtain ⟨k₀, h⟩ := row_facts T hIn
  exact opBdd_of_ev (C := 1) (k₀ := k₀) fun k hk => (h k hk Unit).heat_norm _

/-- Functions of the energy are the ultraproducts of the functions of the energies of the rows. -/
lemma funOf_KH (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : ℝ → ℝ} (hF : Continuous (ofEnergy F)) :
    IsSelfAdjoint (KH S ω) ∧ (Ultra.OpBdd fun k => funOf F (S.step1 Unit k)) ∧ funOf F (KH S ω) = Ultra.map ω fun k => funOf F (S.step1 Unit k) := by
  classical
  obtain ⟨k₀, h⟩ := row_facts T hIn
  let A : ∀ k, S.L2 Unit k →L[ℂ] S.L2 Unit k := fun k => if k₀ ≤ k then S.step1 Unit k else 0
  have hAk : ∀ k ≥ k₀, A k = S.step1 Unit k := fun k hk => ite_eq_left hk
  have hA1 : ∀ k, ‖A k‖ ≤ 1 := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact (h k hk Unit).heat_norm _
    · have : A k = 0 := ite_eq_right hk
      rw [this, norm_zero]; exact zero_le_one
  have hAs : ∀ k, IsSelfAdjoint (A k) := fun k => by
    by_cases hk : k₀ ≤ k
    · rw [hAk k hk]; exact ((h k hk Unit).heat_pos _).isSelfAdjoint
    · have : A k = 0 := ite_eq_right hk
      rw [this, ContinuousLinearMap.isSelfAdjoint_iff', map_zero]
  have hAB : Ultra.OpBdd A := ⟨1, hA1⟩
  have e1 : KH S ω = Ultra.map ω A := by
    rw [KH_eq]; exact map_eq_of_ev hω (opBdd_step hIn) hAB fun k hk => (hAk k hk).symm
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy F) hF 1
  have hF1 : Ultra.OpBdd fun k => funOf F (A k) := ⟨D, fun k => hD _ (A k) (hA1 k)⟩
  have hF2 : Ultra.OpBdd fun k => funOf F (S.step1 Unit k) := opBdd_of_ev (C := D) (k₀ := k₀) fun k hk => by rw [← hAk k hk]; exact hD _ (A k) (hA1 k)
  refine ⟨?_, hF2, ?_⟩
  · rw [e1, ContinuousLinearMap.isSelfAdjoint_iff', Ultra.adjoint_map A hAB]
    congr 1; funext k; exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (hAs k)
  · rw [e1]
    unfold funOf
    rw [Ultra.map_cfc A hAB hAs 1 hA1 (ofEnergy F) hF]
    exact map_eq_of_ev hω hF1 hF2 fun k hk => by change cfc _ (A k) = cfc _ _; rw [hAk k hk]

/-- **Locality** of the functions of the energy, on the ultraproduct. -/
lemma funOf_local (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) :
    ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ r s : ℝ, d₀ ≤ s → ∀ w : S.KK ω Unit,
      ‖funOf F (KH S ω) (S.KE ω (dsk r) w) - S.KE ω (dsk (r + s)) (funOf F (KH S ω) (S.KE ω (dsk r) w))‖ ≤ C * cnt r * Real.exp (-(c * Real.sqrt s)) * ‖w‖ := by
  obtain ⟨C, c, d₀, k₀, hC, hc, h⟩ := lem_ql_fun T hIn a b ha hab
  obtain ⟨-, hB, e1⟩ := funOf_KH (ω := ω) hIn hω (gevrey_ofEnergy hF)
  refine ⟨C * Λ ^ 3, c / Real.sqrt Λ, d₀, by positivity, by positivity, fun r s hs w => ?_⟩
  refine (KE_compl_mono (nbhd_dsk s r) _).trans ?_
  have hid : Ultra.OpBdd fun k => (1 : S.L2 Unit k →L[ℂ] S.L2 Unit k) := Ultra.opBdd_id
  have h1 : (1 - S.KE ω (nbhd s (dsk r))).comp ((funOf F (KH S ω)).comp (S.KE ω (dsk r))) =
      Ultra.map ω fun k => (1 - S.EB k (nbhd s (dsk r))).comp ((funOf F (S.step1 Unit k)).comp (S.EB k (dsk r))) := by
    rw [← Ultra.map_comp _ _ (hid.sub (opBdd_EB _)) (hB.comp (opBdd_EB _)), ← Ultra.map_comp _ _ hB (opBdd_EB _), Ultra.map_sub _ _ hid (opBdd_EB _), e1]
    have h2 : Ultra.map ω (fun k => (1 : S.L2 Unit k →L[ℂ] S.L2 Unit k)) = 1 := Ultra.map_id
    rw [h2]; rfl
  have h2 : ‖(1 - S.KE ω (nbhd s (dsk r))).comp ((funOf F (KH S ω)).comp (S.KE ω (dsk r)))‖ ≤ C * cnt r * Λ ^ 3 * Real.exp (-(c * Real.sqrt (s / Λ))) := by
    rw [h1]
    refine Ultra.norm_map_le _ ((hid.sub (opBdd_EB _)).comp (hB.comp (opBdd_EB _))) _ ?_
    filter_upwards [ev_of hω k₀] with k hk
    exact h k hk Unit (cnt r) s Λ F (dsk r) hs hΛ hF (covered_dsk r)
  have h3 := ((1 - S.KE ω (nbhd s (dsk r))).comp ((funOf F (KH S ω)).comp (S.KE ω (dsk r)))).le_of_opNorm_le h2 w
  have h4 : c * Real.sqrt (s / Λ) = c / Real.sqrt Λ * Real.sqrt s := by rw [Real.sqrt_div' _ (by linarith)]; ring
  rw [h4] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- **Functions of the energy map localized vectors to localized vectors.** -/
lemma funOf_loc (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) (hΛ : 1 ≤ Λ) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ (q : ℝ) (w : S.KK ω Unit), Loc c q w → Loc c' (C * q) (funOf F (KH S ω) w) := by
  obtain ⟨C₁, c₁, d₀, hC₁, hc₁, h⟩ := funOf_local (ω := ω) hIn hω ha hab hΛ hF
  set B := ‖funOf F (KH S ω)‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  obtain ⟨C₂, hC₂, h2⟩ := pow_mul_exp_half 2 hc₁
  -- the rates for the radius `s / 2`
  set c' := min c (c₁ / 2) / 2 with hc'
  have hc'0 : 0 < c' := by positivity
  have hsq : ∀ s : ℝ, 0 ≤ s → Real.sqrt s ≤ 2 * Real.sqrt (s / 2) := fun s hs => by
    rw [show (2 : ℝ) * Real.sqrt (s / 2) = Real.sqrt (4 * (s / 2)) by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr1 : ∀ s : ℝ, 0 ≤ s → Real.exp (-(c * Real.sqrt (s / 2))) ≤ Real.exp (-(c' * Real.sqrt s)) := fun s hs => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : c' * 2 ≤ c := by rw [hc']; linarith [min_le_left c (c₁ / 2)]
    nlinarith [hsq s hs, Real.sqrt_nonneg (s / 2)]
  have hr2 : ∀ s : ℝ, 0 ≤ s → Real.exp (-(c₁ / 2 * Real.sqrt (s / 2))) ≤ Real.exp (-(c' * Real.sqrt s)) := fun s hs => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : c' * 2 ≤ c₁ / 2 := by rw [hc']; linarith [min_le_right c (c₁ / 2)]
    nlinarith [hsq s hs, Real.sqrt_nonneg (s / 2)]
  set D := Real.exp (c' * Real.sqrt (2 * |d₀|)) with hD
  have hD1 : 1 ≤ D := Real.one_le_exp (by positivity)
  refine ⟨B * D + C₁ * 9 * C₂ + B + 1, c', by positivity, hc'0, fun q w hw => ⟨?_, fun s hs => ?_⟩⟩
  · have hq := hw.nonneg
    calc ‖funOf F (KH S ω) w‖ ≤ B * ‖w‖ := (funOf F (KH S ω)).le_opNorm w
      _ ≤ B * q := mul_le_mul_of_nonneg_left hw.1 hB0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB0 (zero_le_one.trans hD1), mul_pos (mul_pos hC₁ (by norm_num : (0 : ℝ) < 9)) hC₂]) hq
  · have hq := hw.nonneg
    set e := Real.exp (-(c' * Real.sqrt s)) with he
    have he0 : 0 < e := Real.exp_pos _
    by_cases hsd : d₀ ≤ s / 2
    · -- the part inside of the ball of radius `s / 2` and the rest
      set w₁ := S.KE ω (dsk (s / 2)) w with hw₁
      have h3 : funOf F (KH S ω) w = funOf F (KH S ω) w₁ + funOf F (KH S ω) (w - w₁) := by rw [← map_add, add_sub_cancel]
      have h4 := h (s / 2) (s / 2) hsd w
      rw [add_halves] at h4
      have h5 : ‖funOf F (KH S ω) (w - w₁) - S.KE ω (dsk s) (funOf F (KH S ω) (w - w₁))‖ ≤ B * (q * e) := by
        refine (KE_compl_norm _ _).trans (((funOf F (KH S ω)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hB0))
        exact (hw.2 (s / 2) (by linarith)).trans (mul_le_mul_of_nonneg_left (hr1 s hs) hq)
      have h6 : C₁ * cnt (s / 2) * Real.exp (-(c₁ * Real.sqrt (s / 2))) * ‖w‖ ≤ C₁ * 9 * C₂ * e * q := by
        have h7 := h2 (s / 2) (by linarith)
        have h8 := cnt_le (r := s / 2) (by linarith)
        have h9 : (cnt (s / 2) : ℝ) * Real.exp (-(c₁ * Real.sqrt (s / 2))) ≤ 9 * (C₂ * e) :=
          calc (cnt (s / 2) : ℝ) * Real.exp (-(c₁ * Real.sqrt (s / 2))) ≤ 9 * (1 + s / 2) ^ 2 * Real.exp (-(c₁ * Real.sqrt (s / 2))) := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
            _ = 9 * ((1 + s / 2) ^ 2 * Real.exp (-(c₁ * Real.sqrt (s / 2)))) := by ring
            _ ≤ 9 * (C₂ * e) := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left (hr2 s hs) hC₂.le)) (by norm_num)
        calc C₁ * cnt (s / 2) * Real.exp (-(c₁ * Real.sqrt (s / 2))) * ‖w‖ = C₁ * (cnt (s / 2) * Real.exp (-(c₁ * Real.sqrt (s / 2)))) * ‖w‖ := by ring
          _ ≤ C₁ * (9 * (C₂ * e)) * q := mul_le_mul (mul_le_mul_of_nonneg_left h9 hC₁.le) hw.1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖funOf F (KH S ω) w - S.KE ω (dsk s) (funOf F (KH S ω) w)‖
          = ‖(funOf F (KH S ω) w₁ - S.KE ω (dsk s) (funOf F (KH S ω) w₁)) + (funOf F (KH S ω) (w - w₁) - S.KE ω (dsk s) (funOf F (KH S ω) (w - w₁)))‖ := by
            rw [h3, map_add]; congr 1; abel
        _ ≤ C₁ * 9 * C₂ * e * q + B * (q * e) := (norm_add_le _ _).trans (add_le_add (h4.trans h6) h5)
        _ ≤ _ := by nlinarith [mul_nonneg hq he0.le, mul_nonneg (mul_nonneg hB0 (zero_le_one.trans hD1)) (mul_nonneg hq he0.le)]
    · -- small radii
      have h3 : 1 ≤ D * e := by
        rw [hD, he, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : Real.sqrt s ≤ Real.sqrt (2 * |d₀|) := Real.sqrt_le_sqrt (by linarith [not_le.1 hsd, le_abs_self d₀])
        nlinarith
      calc ‖funOf F (KH S ω) w - S.KE ω (dsk s) (funOf F (KH S ω) w)‖ ≤ B * ‖w‖ := (KE_compl_norm _ _).trans ((funOf F (KH S ω)).le_opNorm w)
        _ ≤ B * q := mul_le_mul_of_nonneg_left hw.1 hB0
        _ ≤ B * q * (D * e) := le_mul_of_one_le_right (by positivity) h3
        _ ≤ _ := by nlinarith [mul_nonneg hq he0.le, mul_nonneg hB0 (mul_nonneg hq he0.le), mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (by norm_num : (0 : ℝ) ≤ 9)) hC₂.le) (mul_nonneg hq he0.le)]

end

end IsingCompleteness.Fib
