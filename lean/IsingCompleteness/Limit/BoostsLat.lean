-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsEx
public import IsingCompleteness.Limit.BoostsK

/-!
# Functionals of several copies as vectors of the ultraproduct
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

lemma norm_toLp_sq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
    rw [L2.inner_def] at h2
    rw [← integral_complex_ofReal]
    push_cast
    refine h2.symm.trans (integral_congr_ae ?_)
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact Complex.ofReal_injective h1

section
variable {S : ScalingSequence} {ι : Type} [Fintype ι]

lemma field_R0 {k : ℕ} (hk : S.R k = 0) {f : Vec3 → ℝ} (hf : IsPosTest f) (σ : Spins) : S.field k f σ = 0 := by
  have h0 : f (0, 0, 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (hf.2 h)
  simp [ScalingSequence.field, hk, h0]

lemma measurable_field' (k : ℕ) {f : Vec3 → ℝ} (hf : IsPosTest f) : Measurable (S.field k f) := by
  rcases Nat.eq_zero_or_pos (S.R k) with hk | hk
  · have : S.field k f = fun _ => 0 := funext fun σ => field_R0 hk hf σ
    rw [this]; exact measurable_const
  · exact measurable_field hk hf.1.2

/-- The fields of a functional. -/
noncomputable def CF (S : ScalingSequence) (A : CopyFunctional ι) (k : ℕ) (σ : ι → Spins) : Fin A.d → ℝ := fun l => S.field k (A.f l) (σ (A.c l))

lemma measurable_CF (A : CopyFunctional ι) (k : ℕ) : Measurable (CF S A k) :=
  measurable_pi_iff.2 fun l => (measurable_field' k (A.test l)).comp (measurable_pi_apply (A.c l))

/-- The functional with another function of the same fields. -/
def wF (A : CopyFunctional ι) (F : (Fin A.d → ℝ) → ℂ) (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : CopyFunctional ι := { A with F := F, continuous := hF, bounded := hb }

/-- The functional with trigonometric polynomials. -/
def wT (A : CopyFunctional ι) {p : (Fin A.d → ℝ) → ℂ} (hp : p ∈ trig A.d) : CopyFunctional ι := wF A p (trig_continuous hp) (trig_bounded hp)

lemma memLp_onLattice (A : CopyFunctional ι) (k : ℕ) : MemLp (A.onLattice S k) 2 (S.lawN ι k) := by
  obtain ⟨C, hC⟩ := A.bounded
  exact MemLp.of_bound (A.continuous.measurable.comp (measurable_CF A k)).aestronglyMeasurable C (Eventually.of_forall fun σ => hC _)

lemma rowVec_eq (A : CopyFunctional ι) (k : ℕ) : A.rowVec S k = S.EB k Set.univ ((memLp_onLattice A k).toLp _) := by
  unfold CopyFunctional.rowVec
  exact dite_eq_left (memLp_onLattice A k)

lemma norm_EB_apply_le (k : ℕ) (B : Set (ι × Plane)) (v : S.L2 ι k) : ‖S.EB k B v‖ ≤ ‖v‖ :=
  ((S.EB k B).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (norm_EB_le S k B))

lemma norm_rowVec_sq_le (A : CopyFunctional ι) (k : ℕ) : ‖A.rowVec S k‖ ^ 2 ≤ ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) := by
  rw [rowVec_eq, ← norm_toLp_sq (memLp_onLattice A k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_EB_apply_le k _ _) 2

lemma bdd_rowVec (A : CopyFunctional ι) : Ultra.Bdd (A.rowVec S) := by
  obtain ⟨C, hC⟩ := A.bounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun k => ?_⟩
  have h1 := norm_rowVec_sq_le (S := S) A k
  have h2 : ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ C ^ 2 := by
    have h3 : ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ ∫ _σ, C ^ 2 ∂(S.lawN ι k) :=
      integral_mono_of_nonneg (Eventually.of_forall fun σ => sq_nonneg _) (integrable_const _) (Eventually.of_forall fun σ => pow_le_pow_left₀ (norm_nonneg _) (hC _) 2)
    simpa using h3
  exact le_of_sq_le_sq (h1.trans h2) hC0

variable {ω : Ultrafilter ℕ}

/-- The vector of a functional. -/
noncomputable def Kv (S : ScalingSequence) (ω : Ultrafilter ℕ) (A : CopyFunctional ι) : S.KK ω ι := Ultra.mk ω (A.rowVec S)

lemma norm_Kv_sq_le (A : CopyFunctional ι) (C : ℝ) (h : ∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ C) : ‖Kv S ω A‖ ^ 2 ≤ C := by
  have h1 := (Ultra.norm_mk (ω := ω) (A.rowVec S) (bdd_rowVec A)).pow 2
  exact le_of_tendsto h1 (h.mono fun k hk => (norm_rowVec_sq_le A k).trans hk)

lemma rowVec_linear (A : CopyFunctional ι) {F G : (Fin A.d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hG : Continuous G) (hb' : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C)
    (c : ℂ) (hs : Continuous fun x => F x + c * G x) (hbs : ∃ C : ℝ, ∀ x, ‖F x + c * G x‖ ≤ C) (k : ℕ) :
    (wF A (fun x => F x + c * G x) hs hbs).rowVec S k = (wF A F hF hb).rowVec S k + c • (wF A G hG hb').rowVec S k := by
  rw [rowVec_eq, rowVec_eq, rowVec_eq, ← map_smul, ← map_add]
  rfl

lemma Kv_linear (A : CopyFunctional ι) {F G : (Fin A.d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hG : Continuous G) (hb' : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C)
    (c : ℂ) (hs : Continuous fun x => F x + c * G x) (hbs : ∃ C : ℝ, ∀ x, ‖F x + c * G x‖ ≤ C) :
    Kv S ω (wF A (fun x => F x + c * G x) hs hbs) = Kv S ω (wF A F hF hb) + c • Kv S ω (wF A G hG hb') := by
  unfold Kv
  rw [← Ultra.mk_smul c _ (bdd_rowVec _), ← Ultra.mk_add _ _ (bdd_rowVec _) ((bdd_rowVec _).smul c)]
  congr 1
  funext k
  exact rowVec_linear A hF hb hG hb' c hs hbs k

lemma Kv_dist (A : CopyFunctional ι) {F G : (Fin A.d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hG : Continuous G) (hb' : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) (C : ℝ)
    (h : ∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖F (CF S A k σ) - G (CF S A k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ C) : ‖Kv S ω (wF A F hF hb) - Kv S ω (wF A G hG hb')‖ ^ 2 ≤ C := by
  have hs : Continuous fun x => F x + (-1) * G x := by fun_prop
  have hbs : ∃ C : ℝ, ∀ x, ‖F x + (-1) * G x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨C', hC'⟩ := hb'
    exact ⟨C + C', fun x => (norm_add_le _ _).trans (add_le_add (hC x) (by rw [neg_one_mul, norm_neg]; exact hC' x))⟩
  have h1 := Kv_linear (S := S) (ω := ω) A hF hb hG hb' (-1) hs hbs
  rw [neg_one_smul, ← sub_eq_add_neg] at h1
  rw [← h1]
  refine norm_Kv_sq_le _ C (h.mono fun k hk => (le_of_eq ?_).trans hk)
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change ‖F (CF S A k σ) + (-1) * G (CF S A k σ)‖ ^ 2 = _
  rw [neg_one_mul, ← sub_eq_add_neg]

/-- One field of one copy has the law of the field. -/
lemma integral_copy (k : ℕ) (i : ι) {g : Spins → ℝ} (hg : Measurable g) : ∫ σ, g (σ i) ∂(S.lawN ι k) = ∫ σ, g σ ∂(S.μ k) := by
  have h1 : MeasurePreserving (fun σ : ι → Spins => σ i) (S.lawN ι k) (S.μ k) := measurePreserving_eval (fun _ : ι => S.μ k) i
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hg.aestronglyMeasurable]

end

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ι : Type} [Fintype ι]

include T in
/-- The second moments of the fields of a functional are bounded for large scales. -/
lemma moments_CF (A : CopyFunctional ι) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∫ σ, ∑ l, CF S A k σ l ^ 2 ∂(S.lawN ι k) ≤ B := by
  choose B hB0 hB using fun l => second_moment T (A.test l)
  refine ⟨∑ l, B l, Finset.sum_nonneg fun l _ => hB0 l, ?_⟩
  filter_upwards [eventually_all.2 hB, R_pos_ev T] with k hk hR
  have hi : ∀ l, Integrable (fun σ : ι → Spins => CF S A k σ l ^ 2) (S.lawN ι k) := fun l => by
    obtain ⟨C, hC⟩ := bounded_field hR (A.test l).1.2
    refine (integrable_const (C ^ 2)).mono' (((measurable_pi_apply l).comp (measurable_CF A k)).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
  rw [integral_finsetSum _ fun l _ => hi l]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := integral_copy (S := S) k (A.c l) (g := fun σ => S.field k (A.f l) σ ^ 2) ((measurable_field' k (A.test l)).pow_const 2)
  exact h1.trans_le (hk l).1

lemma integrable_sum_CF (A : CopyFunctional ι) {k : ℕ} (hR : 0 < S.R k) : Integrable (fun σ : ι → Spins => ∑ l, CF S A k σ l ^ 2) (S.lawN ι k) := by
  refine integrable_finsetSum _ fun l _ => ?_
  obtain ⟨C, hC⟩ := bounded_field hR (A.test l).1.2
  refine (integrable_const (C ^ 2)).mono' (((measurable_pi_apply l).comp (measurable_CF A k)).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2

lemma sq_norm_le_sum {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ l, x l ^ 2 := by
  have h0 : 0 ≤ ∑ l, x l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h1 : ‖x‖ ≤ Real.sqrt (∑ l, x l ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun l => x l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ l, x l ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

/-- **Trigonometric polynomials approximate a bounded continuous function**, uniformly on the cube of radius `n + 1`, with the same bound outside. -/
lemma exists_trig_seq {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : ∃ (p : ℕ → (Fin d → ℝ) → ℂ) (M : ℝ), 0 ≤ M ∧ (∀ n, p n ∈ trig d) ∧
    ∀ n x, ‖p n x - F x‖ ≤ 1 / ((n : ℝ) + 1) * (1 + M * ∑ l, x l ^ 2) ∧ ‖p n x - F x‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * (1 + M * ∑ l, x l ^ 2) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hn1 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hn2 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose p hp h1 h2 using fun n : ℕ => exists_trig_approx F hF C hC ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) (by positivity) (hn1 n)
  refine ⟨p, (2 * C + 1) ^ 2, by positivity, hp, fun n x => ?_⟩
  have hs : 0 ≤ ∑ l, x l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  by_cases hx : ‖x‖ ≤ (n : ℝ) + 1
  · have h3 := h2 n x hx
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) * (1 + (2 * C + 1) ^ 2 * ∑ l, x l ^ 2) := le_mul_of_one_le_right (hn1 n).le (by nlinarith [mul_nonneg (sq_nonneg (2 * C + 1)) hs])
    refine ⟨h3.trans h4, ?_⟩
    have h5 : ‖p n x - F x‖ ^ 2 ≤ ‖p n x - F x‖ := by nlinarith [norm_nonneg (p n x - F x), hn2 n]
    exact h5.trans (h3.trans h4)
  · push Not at hx
    have hb1 : ‖p n x - F x‖ ≤ 2 * C + 1 := (norm_sub_le _ _).trans (by linarith [h1 n x, hC x, hn2 n])
    have hsum := sq_norm_le_sum x
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h6 : 1 ≤ 1 / ((n : ℝ) + 1) * ∑ l, x l ^ 2 := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn0]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h7 : (2 * C + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) * (1 + (2 * C + 1) ^ 2 * ∑ l, x l ^ 2) := by
      have := mul_le_mul_of_nonneg_left h6 (sq_nonneg (2 * C + 1))
      nlinarith [hn1 n]
    refine ⟨?_, (pow_le_pow_left₀ (norm_nonneg _) hb1 2).trans h7⟩
    exact (hb1.trans (by nlinarith)).trans h7

end

end IsingCompleteness.LimB
