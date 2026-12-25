-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsLat
public import IsingCompleteness.Limit.BoostsShift

/-!
# Boosts of imaginary rapidity rotate the functionals of several copies
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

section
variable {S : ScalingSequence} {ι : Type} [Fintype ι]

/-- The functional with rotated tests: the angle `α i` about the point `z i` in the copy `i`. -/
noncomputable def rotA (A : CopyFunctional ι) (j : Fin 2) (z : ι → Plane) (α : ι → ℝ) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) : CopyFunctional ι :=
  { A with f := fun l => rz j (z (A.c l)) (α (A.c l)) (A.f l), test := fun l => (h l).pos_rz }

lemma field_sum' (k : ℕ) {d : ℕ} {f : Fin d → Vec3 → ℝ} (hf : ∀ l, IsPosTest (f l)) (t : Fin d → ℝ) (σ : Spins) :
    S.field k (fun x => ∑ l, t l * f l x) σ = ∑ l, t l * S.field k (f l) σ := by
  rcases Nat.eq_zero_or_pos (S.R k) with hk | hk
  · rw [field_R0 hk (isPosTest_sum hf t)]
    exact (Finset.sum_eq_zero fun l _ => by rw [field_R0 hk (hf l), mul_zero]).symm
  · exact field_sum hk (fun l => (hf l).1) t σ

/-- The part of a combination of fields in the copy `i`. -/
noncomputable def part (A : CopyFunctional ι) (t : Fin A.d → ℝ) (i : ι) : Vec3 → ℝ := by
  classical exact fun x => ∑ l, (if A.c l = i then t l else 0) * A.f l x

lemma part_pos (A : CopyFunctional ι) (t : Fin A.d → ℝ) (i : ι) : IsPosTest (part A t i) := by
  classical exact isPosTest_sum A.test _

lemma chr_CF (A : CopyFunctional ι) (t : Fin A.d → ℝ) (k : ℕ) (σ : ι → Spins) :
    chr t (CF S A k σ) = ∏ i, Complex.exp (Complex.I * (S.field k (part A t i) (σ i) : ℂ)) := by
  classical
  rw [← Complex.exp_sum, ← Finset.mul_sum, chr]
  congr 2
  rw [← Complex.ofReal_sum]
  congr 1
  have h1 : ∀ i, S.field k (part A t i) (σ i) = ∑ l, (if A.c l = i then t l else 0) * S.field k (A.f l) (σ i) := fun i => field_sum' k A.test _ (σ i)
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (A.c l)]
  · simp [CF]
  · intro i _ hi; rw [ite_eq_right (fun h => hi h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma part_rot (A : CopyFunctional ι) (j : Fin 2) (z : ι → Plane) (α : ι → ℝ) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) (t : Fin A.d → ℝ) (i : ι) :
    part (rotA A j z α h) t i = rz j (z i) (α i) (part A t i) := by
  classical
  funext x
  change ∑ l : Fin A.d, (if A.c l = i then t l else 0) * rz j (z (A.c l)) (α (A.c l)) (A.f l) x = ∑ l, (if A.c l = i then t l else 0) * A.f l _
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : A.c l = i
  · subst hl; rfl
  · rw [ite_eq_right hl, zero_mul, zero_mul]

lemma part_good (A : CopyFunctional ι) (j : Fin 2) (z : ι → Plane) (α : ι → ℝ) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) (t : Fin A.d → ℝ) (i : ι) :
    Good j (z i) (α i) (part A t i) := by
  classical
  refine Good.sum fun l hl => ?_
  by_cases h1 : A.c l = i
  · subst h1; exact h l
  · rw [ite_eq_right h1] at hl; exact absurd rfl hl

lemma integral_chr_CF (A : CopyFunctional ι) (t : Fin A.d → ℝ) (k : ℕ) :
    ∫ σ, chr t (CF S A k σ) ∂(S.lawN ι k) = ∏ i, ∫ σ, Complex.exp (Complex.I * (S.field k (part A t i) σ : ℂ)) ∂(S.μ k) := by
  simp only [chr_CF]
  exact integral_fintype_prod_eq_prod (μ := fun _ : ι => S.μ k) fun i σ => Complex.exp (Complex.I * (S.field k (part A t i) σ : ℂ))

lemma integrable_CF (A : CopyFunctional ι) (k : ℕ) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {F : (Fin A.d → ℝ) → E} (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun σ => F (CF S A k σ)) (S.lawN ι k) := by
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' (hF.comp_aestronglyMeasurable (measurable_CF A k).aestronglyMeasurable) (Eventually.of_forall fun σ => hC _)

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι] {j : Fin 2} {z : ι → Plane} {α : ι → ℝ}

lemma trig_law (hIn : LimitInputs T) (A : CopyFunctional ι) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) {p : (Fin A.d → ℝ) → ℂ} (hp : p ∈ trig A.d) :
    ∃ L : ℂ, Tendsto (fun k => ∫ σ, p (CF S A k σ) ∂(S.lawN ι k)) atTop (𝓝 L) ∧ Tendsto (fun k => ∫ σ, p (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k)) atTop (𝓝 L) := by
  refine Submodule.span_induction (p := fun p _ => ∃ L : ℂ, Tendsto (fun k => ∫ σ, p (CF S A k σ) ∂(S.lawN ι k)) atTop (𝓝 L) ∧
    Tendsto (fun k => ∫ σ, p (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k)) atTop (𝓝 L)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩
    refine ⟨∏ i, ⟪T.vac, ex T (part A t i)⟫_ℂ, ?_, ?_⟩
    · simp only [integral_chr_CF]
      exact tendsto_finsetProd _ fun i _ => tendsto_char T (part_pos A t i)
    · have h1 : ∀ k, ∫ σ, chr t (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k) = _ := fun k => integral_chr_CF (rotA A j z α h) t k
      simp only [h1]
      refine tendsto_finsetProd _ fun i _ => ?_
      have h2 := tendsto_char T (part_pos (rotA A j z α h) t i)
      rwa [part_rot A j z α h t i, char_rz T hIn (z i) (part_good A j z α h t i), ← part_rot A j z α h t i] at h2
  · exact ⟨0, tendsto_const_nhds.congr fun k => (integral_zero _ _).symm, tendsto_const_nhds.congr fun k => (integral_zero _ _).symm⟩
  · rintro p q hp hq ⟨L, h1, h2⟩ ⟨L', h3, h4⟩
    refine ⟨L + L', (h1.add h3).congr fun k => ?_, (h2.add h4).congr fun k => ?_⟩
    · exact (integral_add (integrable_CF A k (trig_continuous hp) (trig_bounded hp)) (integrable_CF A k (trig_continuous hq) (trig_bounded hq))).symm
    · exact (integral_add (integrable_CF (rotA A j z α h) k (trig_continuous hp) (trig_bounded hp)) (integrable_CF (rotA A j z α h) k (trig_continuous hq) (trig_bounded hq))).symm
  · rintro c p _ ⟨L, h1, h2⟩
    exact ⟨c * L, (h1.const_mul c).congr fun k => (integral_const_mul _ _).symm, (h2.const_mul c).congr fun k => (integral_const_mul _ _).symm⟩

omit T in
lemma approx_int (A : CopyFunctional ι) {p G : (Fin A.d → ℝ) → ℂ} (hp : p ∈ trig A.d) (hG : Continuous G) (hb : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) {r M B : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : ∀ x, ‖p x - G x‖ ≤ r * (1 + M * ∑ l, x l ^ 2)) {k : ℕ} (hR : 0 < S.R k) (hB : ∫ σ, ∑ l, CF S A k σ l ^ 2 ∂(S.lawN ι k) ≤ B) :
    ‖∫ σ, p (CF S A k σ) ∂(S.lawN ι k) - ∫ σ, G (CF S A k σ) ∂(S.lawN ι k)‖ ≤ r * (1 + M * B) := by
  rw [← integral_sub (integrable_CF A k (trig_continuous hp) (trig_bounded hp)) (integrable_CF A k hG hb)]
  have hi := integrable_sum_CF (S := S) A hR
  have hi2 : Integrable (fun σ : ι → Spins => r * (1 + M * ∑ l, CF S A k σ l ^ 2)) (S.lawN ι k) := ((integrable_const (1 : ℝ)).add (hi.const_mul M)).const_mul r
  refine (norm_integral_le_of_norm_le hi2 (Eventually.of_forall fun σ => h _)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul M), integral_const_mul]
  have h3 : ∫ _σ : ι → Spins, (1 : ℝ) ∂(S.lawN ι k) = 1 := by simp
  rw [h3]
  gcongr

omit T in
lemma approx_sq (A : CopyFunctional ι) {p G : (Fin A.d → ℝ) → ℂ} {r M B : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : ∀ x, ‖p x - G x‖ ^ 2 ≤ r * (1 + M * ∑ l, x l ^ 2)) {k : ℕ} (hR : 0 < S.R k) (hB : ∫ σ, ∑ l, CF S A k σ l ^ 2 ∂(S.lawN ι k) ≤ B) :
    ∫ σ, ‖p (CF S A k σ) - G (CF S A k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ r * (1 + M * B) := by
  have hi := integrable_sum_CF (S := S) A hR
  have hi2 : Integrable (fun σ : ι → Spins => r * (1 + M * ∑ l, CF S A k σ l ^ 2)) (S.lawN ι k) := ((integrable_const (1 : ℝ)).add (hi.const_mul M)).const_mul r
  refine (integral_mono_of_nonneg (Eventually.of_forall fun σ => sq_nonneg _) hi2 (Eventually.of_forall fun σ => h _)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul M), integral_const_mul]
  have h3 : ∫ _σ : ι → Spins, (1 : ℝ) ∂(S.lawN ι k) = 1 := by simp
  rw [h3]
  gcongr

/-- **The law of several copies does not change in the limit**, if every copy is rotated by its own angle. -/
theorem law_rot (hIn : LimitInputs T) (A : CopyFunctional ι) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) {G : (Fin A.d → ℝ) → ℂ} (hG : Continuous G)
    (hb : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun k => ∫ σ, G (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k) - ∫ σ, G (CF S A k σ) ∂(S.lawN ι k)) atTop (𝓝 0) := by
  obtain ⟨p, M, hM, hp, hpG⟩ := exists_trig_seq hG hb
  obtain ⟨B, hB0, hB⟩ := moments_CF T A
  obtain ⟨B', hB0', hB'⟩ := moments_CF T (rotA A j z α h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 / ((n : ℝ) + 1) * (1 + M * (B + B')) < ε / 3 := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 + M * (B + B'))
    rw [zero_mul] at h1
    exact (h1.eventually_lt_const (by positivity)).exists
  obtain ⟨L, hL, hL'⟩ := trig_law (z := z) (α := α) hIn A h (hp n)
  have hd := hL'.sub hL
  rw [sub_self] at hd
  filter_upwards [(Metric.tendsto_nhds.1 hd) (ε / 3) (by positivity), hB, hB', R_pos_ev T] with k h1 h2 h3 hR
  rw [dist_zero_right] at h1 ⊢
  have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have e3 : 1 / ((n : ℝ) + 1) * (1 + M * B) ≤ 1 / ((n : ℝ) + 1) * (1 + M * (B + B')) := by gcongr; linarith
  have e4 : 1 / ((n : ℝ) + 1) * (1 + M * B') ≤ 1 / ((n : ℝ) + 1) * (1 + M * (B + B')) := by gcongr; linarith
  set a := ∫ σ, G (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k)
  set b := ∫ σ, G (CF S A k σ) ∂(S.lawN ι k)
  set a' := ∫ σ, p n (CF S (rotA A j z α h) k σ) ∂(S.lawN ι k)
  set b' := ∫ σ, p n (CF S A k σ) ∂(S.lawN ι k)
  have e5 : a - b = (a' - b') - (a' - a) + (b' - b) := by ring
  rw [e5]
  have e1' : ‖b' - b‖ ≤ 1 / ((n : ℝ) + 1) * (1 + M * B) := approx_int A (hp n) hG hb hn1.le hM (fun x => (hpG n x).1) hR h2
  have e2' : ‖a' - a‖ ≤ 1 / ((n : ℝ) + 1) * (1 + M * B') := approx_int (rotA A j z α h) (hp n) hG hb hn1.le hM (fun x => (hpG n x).1) hR h3
  linarith [norm_add_le ((a' - b') - (a' - a)) (b' - b), norm_sub_le (a' - b') (a' - a)]

/-- Imaginary boosts of a product vector. -/
lemma tensor_expAt (hIn : LimitInputs T) (hα : ∀ i, |α i| ≤ Real.pi / 4) (V : UGroup (T.HH ι)) (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i) (f : ι → Vec3 → ℝ)
    (hf : ∀ i, Good j (z i) (α i) (f i)) : V.ExpAt 1 (HT.tp fun i => ex T (f i)) (HT.tp fun i => ex T (rz j (z i) (α i) (f i))) := by
  classical
  choose F h1 h2 h3 h4 h5 using fun i => one_copy_z T hIn (hα i) (z i) (hf i)
  choose C hC using h3
  refine ⟨fun w => HT.tp fun i => F i w, ?_, ?_, ⟨∏ i, |C i|, fun w hw => ?_⟩, fun t => ?_, ?_⟩
  · exact HT.continuous_tp.comp_continuousOn (continuousOn_pi.2 h1)
  · intro w hw
    have e1 : DifferentiableWithinAt ℂ (fun w => fun i => F i w) {w | w.re ∈ Set.Ioo (min 0 1) (max 0 1)} w := differentiableWithinAt_pi.2 fun i => h2 i w hw
    have e2 : DifferentiableAt ℂ (HT.tpL fun _ : ι => T.H) (fun i => F i w) := ((HT.tpL fun _ : ι => T.H).hasFDerivAt (fun i => F i w)).differentiableAt
    exact DifferentiableAt.comp_differentiableWithinAt (g := HT.tpL fun _ : ι => T.H) (f := fun w i => F i w) w e2 e1
  · rw [HT.norm_tp]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i w hw).trans (le_abs_self _)
  · simp only [h4]
    rw [hV, ScalingLimit.boostH, HT.map_tp]
  · simp only [Complex.ofReal_one, h5]

variable {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The functional of a character belongs to a product vector. -/
lemma Kv_chr (A : CopyFunctional ι) (t : Fin A.d → ℝ) : Em.emb ι (HT.tp fun i => ex T (part A t i)) = Kv S ω (wT A (chr_mem t)) := by
  let B : ι → LocalFunctional := fun i => ⟨1, fun _ => part A t i, chr fun _ => 1, fun _ => part_pos A t i, continuous_chr _, 1, fun x => (norm_chr _ x).le⟩
  refine Em.emb_product ι (wT A (chr_mem t)) _ B rfl fun k σ => ?_
  change chr t (CF S A k σ) = ∏ i, chr (fun _ : Fin 1 => (1 : ℝ)) fun _ => S.field k (part A t i) (σ i)
  rw [chr_CF]
  exact Finset.prod_congr rfl fun i _ => (chr_one_apply _).symm

omit [Fintype ι] in
lemma wF_congr (A : CopyFunctional ι) {F G : (Fin A.d → ℝ) → ℂ} (h : F = G) (hF : Continuous F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hG : Continuous G) (hb' : ∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) :
    wF A F hF hb = wF A G hG hb' := by subst h; rfl

lemma Kv_trig_linear (A : CopyFunctional ι) {p q : (Fin A.d → ℝ) → ℂ} (hp : p ∈ trig A.d) (hq : q ∈ trig A.d) (c : ℂ) (h : p + c • q ∈ trig A.d) :
    Kv S ω (wT A h) = Kv S ω (wT A hp) + c • Kv S ω (wT A hq) :=
  Kv_linear A (trig_continuous hp) (trig_bounded hp) (trig_continuous hq) (trig_bounded hq) c (trig_continuous h) (trig_bounded h)

/-- Pairs of vectors for trigonometric polynomials. -/
lemma trig_pair (hIn : LimitInputs T) (hα : ∀ i, |α i| ≤ Real.pi / 4) (V : UGroup (T.HH ι)) (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i) (A : CopyFunctional ι)
    (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) {p : (Fin A.d → ℝ) → ℂ} (hp : p ∈ trig A.d) :
    ∃ u v : T.HH ι, Em.emb ι u = Kv S ω (wT A hp) ∧ Em.emb ι v = Kv S ω (wT (rotA A j z α h) hp) ∧ V.ExpAt 1 u v := by
  have hz : ∀ (A' : CopyFunctional ι) (h0 : (0 : (Fin A'.d → ℝ) → ℂ) ∈ trig A'.d), Kv S ω (wT A' h0) = 0 := fun A' h0 => by
    have h1 := Kv_trig_linear (S := S) (ω := ω) A' h0 h0 (-1) (by simp)
    have h2 : wT A' (show (0 : (Fin A'.d → ℝ) → ℂ) + (-1 : ℂ) • 0 ∈ trig A'.d by simp) = wT A' h0 := wF_congr A' (by simp) _ _ _ _
    rw [h2, neg_one_smul, add_neg_cancel] at h1
    exact h1
  refine Submodule.span_induction (p := fun p hp => ∃ u v : T.HH ι, Em.emb ι u = Kv S ω (wT A hp) ∧ Em.emb ι v = Kv S ω (wT (rotA A j z α h) hp) ∧ V.ExpAt 1 u v)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨t, rfl⟩
    refine ⟨_, _, Kv_chr Em A t, ?_, tensor_expAt hIn hα V hV _ fun i => part_good A j z α h t i⟩
    have h1 := Kv_chr Em (rotA A j z α h) t
    simp only [part_rot] at h1
    exact h1
  · refine ⟨0, 0, by rw [map_zero]; exact (hz A _).symm, by rw [map_zero]; exact (hz (rotA A j z α h) _).symm, fun _ => 0, continuousOn_const, differentiableOn_const _,
      ⟨0, fun _ _ => by rw [norm_zero]⟩, fun t => by rw [map_zero], rfl⟩
  · rintro p q hp hq ⟨u, v, h1, h2, h3⟩ ⟨u', v', h1', h2', h3'⟩
    have e : ∀ (A' : CopyFunctional ι) {p q : (Fin A'.d → ℝ) → ℂ} (hp : p ∈ trig A'.d) (hq : q ∈ trig A'.d), Kv S ω (wT A' (add_mem hp hq)) = Kv S ω (wT A' hp) + Kv S ω (wT A' hq) :=
      fun A' p q hp hq => by
        have e1 := Kv_trig_linear (S := S) (ω := ω) A' hp hq 1 (by rw [one_smul]; exact add_mem hp hq)
        have e2 : wT A' (show p + (1 : ℂ) • q ∈ trig A'.d by rw [one_smul]; exact add_mem hp hq) = wT A' (add_mem hp hq) := wF_congr A' (by rw [one_smul]) _ _ _ _
        rwa [e2, one_smul] at e1
    exact ⟨u + u', v + v', by rw [map_add, h1, h1']; exact (e A hp hq).symm, by rw [map_add, h2, h2']; exact (e (rotA A j z α h) hp hq).symm, V.expAt_add 1 _ _ _ _ h3 h3'⟩
  · rintro c p hp ⟨u, v, h1, h2, h3⟩
    have e : ∀ (A' : CopyFunctional ι) {p : (Fin A'.d → ℝ) → ℂ} (hp : p ∈ trig A'.d), Kv S ω (wT A' (Submodule.smul_mem _ c hp)) = c • Kv S ω (wT A' hp) := fun A' p hp => by
        have h0 := (trig A'.d).zero_mem
        have e1 := Kv_trig_linear (S := S) (ω := ω) A' h0 hp c (by rw [zero_add]; exact Submodule.smul_mem _ c hp)
        have e2 : wT A' (show 0 + c • p ∈ trig A'.d by rw [zero_add]; exact Submodule.smul_mem _ c hp) = wT A' (Submodule.smul_mem _ c hp) := wF_congr A' (by rw [zero_add]) _ _ _ _
        rwa [e2, hz A' h0, zero_add] at e1
    exact ⟨c • u, c • v, by rw [map_smul, h1]; exact (e A hp).symm, by rw [map_smul, h2]; exact (e (rotA A j z α h) hp).symm, V.expAt_smul 1 c _ _ h3⟩

/-- The norm after the rotation. -/
lemma norm_rot_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (A : CopyFunctional ι) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) {F : (Fin A.d → ℝ) → ℂ} (hF : Continuous F)
    (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (C : ℝ) (hC : ∀ᶠ k in atTop, ∫ σ, ‖F (CF S A k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ C) : ‖Kv S ω (wF (rotA A j z α h) F hF hb)‖ ^ 2 ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => norm_Kv_sq_le _ _ (hω ?_)
  have hG : Continuous fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  have hGb : ∃ C : ℝ, ∀ x, ‖((‖F x‖ ^ 2 : ℝ) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C ^ 2, fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  filter_upwards [hC, (Metric.tendsto_nhds.1 (law_rot (z := z) (α := α) hIn A h hG hGb)) ε hε] with k h1 h2
  rw [dist_zero_right, integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := (abs_lt.1 h2).2
  change ∫ σ, ‖F (CF S (rotA A j z α h) k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ C + ε
  linarith

/-- The vectors of the approximations converge. -/
lemma tendsto_approx (hω : (ω : Filter ℕ) ≤ atTop) (A : CopyFunctional ι) {p : ℕ → (Fin A.d → ℝ) → ℂ} (hp : ∀ n, p n ∈ trig A.d) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (n : ℕ) x, ‖p n x - A.F x‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * (1 + M * ∑ l, x l ^ 2)) {w : T.HH ι} {wn : ℕ → T.HH ι} (hw : Em.emb ι w = Kv S ω A)
    (hwn : ∀ n, Em.emb ι (wn n) = Kv S ω (wT A (hp n))) : Tendsto wn atTop (𝓝 w) := by
  obtain ⟨B, hB0, hB⟩ := moments_CF T A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖wn n - w‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) * (1 + M * B) := fun n => by
    rw [← (Em.emb ι).norm_map, map_sub, hw, hwn n]
    refine Kv_dist A (trig_continuous (hp n)) (trig_bounded (hp n)) A.continuous A.bounded _ (hω ?_)
    filter_upwards [hB, R_pos_ev T] with k hk hR
    exact approx_sq A (by positivity) hM (h n) hR hk
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1) * (1 + M * B))) atTop (𝓝 0) := by
    have h3 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 + M * B)).sqrt
    rwa [zero_mul, Real.sqrt_zero] at h3
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (h1 n)) h2

/-- **Imaginary boosts rotate the functionals of several copies.** -/
theorem rot_pair (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hα : ∀ i, |α i| ≤ Real.pi / 4) (V : UGroup (T.HH ι)) (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i)
    (A : CopyFunctional ι) (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) :
    ∃ u v : T.HH ι, Em.emb ι u = Kv S ω A ∧ Em.emb ι v = Kv S ω (rotA A j z α h) ∧ V.ExpAt 1 u v := by
  obtain ⟨u, hu⟩ := Em.emb_functional ι A
  obtain ⟨v, hv⟩ := Em.emb_functional ι (rotA A j z α h)
  refine ⟨u, v, hu, hv, ?_⟩
  obtain ⟨p, M, hM, hp, hpG⟩ := exists_trig_seq A.continuous A.bounded
  choose un vn hun hvn hE using fun n => trig_pair Em hIn hα V hV A h (hp n)
  exact expAt_closed_strong V 1 un vn u v hE (tendsto_approx Em hω A hp hM (fun n x => (hpG n x).2) hu hun)
    (tendsto_approx Em hω (rotA A j z α h) hp hM (fun n x => (hpG n x).2) hv hvn)

end

end IsingCompleteness.LimB
