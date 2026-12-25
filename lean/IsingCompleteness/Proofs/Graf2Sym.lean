-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Graf2Base
public import IsingCompleteness.Proofs.Graf2Cut

/-!
# Tools for `Graf2`: weights and `R` as smooth functions of the cut spreads, for one type of points

A partition with a cluster of large spread never wins against the partition into single points, so the spreads may be cut off.
-/

@[expose] public section
namespace IsingCompleteness.Graf.G2
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset
attribute [local instance] pne lpr

noncomputable section
local notation "O" => (⊤ : ℕ∞)

section compare
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The value of a partition with the noise `h` and the spreads `w`, in units of `ε²`. -/
def gv (σ : ℝ) (w h : Finset I → ℝ) (b : Part I) : ℝ := lin 1 σ b (h + fun C => -(w C / σ))

lemma gv_eq {σ : ℝ} (hσ : 0 < σ) (w h : Finset I → ℝ) (b : Part I) :
    gv σ w h b = ∑ C ∈ b.parts, (σ * h C - w C - 1) := by
  have h1 : ∑ C ∈ b.parts, (σ * h C - w C - 1) = ∑ C ∈ b.parts, σ * (h C + -(w C / σ)) - b.parts.card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine sum_congr rfl fun C _ => ?_
    field_simp
    ring
  rw [h1, ← mul_sum]
  simp only [gv, lin, Pi.add_apply]
  ring

lemma card_le (b : Part I) : (b.parts.card : ℝ) ≤ Fintype.card I := by
  have h := b.card_parts_le_card
  rw [card_univ] at h
  exact_mod_cast h

lemma gv_hi {σ : ℝ} (hσ : 0 < σ) {w h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) (hw : ∀ C, 0 ≤ w C) {M : ℝ} {b : Part I}
    {C : Finset I} (hC : C ∈ b.parts) (hM : M ≤ w C) : gv σ w h b ≤ σ * Fintype.card I - M := by
  rw [gv_eq hσ]
  have h1 : ∑ C ∈ b.parts, (σ * h C - w C - 1) ≤ ∑ C ∈ b.parts, (σ - w C) := sum_le_sum fun D _ => by
    have := mul_le_mul_of_nonneg_left (abs_lt.1 (hh D)).2.le hσ.le
    linarith
  have h4 : ∑ C ∈ b.parts, (σ - w C) = b.parts.card * σ - ∑ C ∈ b.parts, w C := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h2 := single_le_sum (f := w) (fun D _ => hw D) hC
  have h3 := mul_le_mul_of_nonneg_left (card_le b) hσ.le
  linarith

lemma gv_lo {σ : ℝ} (hσ : 0 < σ) {w h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) (hs : ∀ c, w {c} = 0) :
    -((σ + 1) * Fintype.card I) ≤ gv σ w h ⊥ := by
  rw [gv_eq hσ]
  have h1 : ∑ C ∈ (⊥ : Part I).parts, -(σ + 1) ≤ ∑ C ∈ (⊥ : Part I).parts, (σ * h C - w C - 1) :=
    sum_le_sum fun D hD => by
      obtain ⟨c, -, rfl⟩ := Finpartition.mem_bot_iff.1 hD
      have := mul_le_mul_of_nonneg_left (abs_lt.1 (hh {c})).1.le hσ.le
      rw [hs c]
      linarith
  rw [sum_const, nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left (card_le (⊥ : Part I)) (by linarith : 0 ≤ σ + 1)
  linarith

/-- Two families of spreads that agree where one of them is below `M`. -/
structure Agree (M : ℝ) (w w' : Finset I → ℝ) : Prop where
  nn : ∀ C, 0 ≤ w C
  nn' : ∀ C, 0 ≤ w' C
  single : ∀ c, w {c} = 0
  single' : ∀ c, w' {c} = 0
  eq_or : ∀ C, w C = w' C ∨ (M ≤ w C ∧ M ≤ w' C)

omit [Fintype I] [DecidableEq I] in
lemma Agree.symm {M : ℝ} {w w' : Finset I → ℝ} (h : Agree M w w') : Agree M w' w :=
  ⟨h.nn', h.nn, h.single', h.single, fun C => (h.eq_or C).imp Eq.symm And.symm⟩

lemma gv_bot {M σ : ℝ} (hσ : 0 < σ) {w w' : Finset I → ℝ} (H : Agree M w w') (h : Finset I → ℝ) :
    gv σ w h ⊥ = gv σ w' h ⊥ := by
  rw [gv_eq hσ, gv_eq hσ]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨c, -, rfl⟩ := Finpartition.mem_bot_iff.1 hD
  rw [H.single, H.single']

lemma gv_or {M σ : ℝ} (hσ : 0 < σ) (hM : (2 * σ + 1) * Fintype.card I < M) {w w' : Finset I → ℝ} (H : Agree M w w')
    {h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) (b : Part I) :
    gv σ w h b = gv σ w' h b ∨ (gv σ w h b < gv σ w h ⊥ ∧ gv σ w' h b < gv σ w h ⊥) := by
  by_cases hb : ∀ C ∈ b.parts, w C = w' C
  · left
    rw [gv_eq hσ, gv_eq hσ]
    exact sum_congr rfl fun C hC => by rw [hb C hC]
  · right
    push Not at hb
    obtain ⟨C, hC, hne⟩ := hb
    obtain ⟨h1, h2⟩ := (H.eq_or C).resolve_left hne
    have h3 := gv_lo hσ hh H.single
    have h4 := gv_hi hσ hh H.nn hC h1
    have h5 := gv_hi hσ hh H.nn' hC h2
    constructor <;> linarith

lemma gv_win {M σ : ℝ} (hσ : 0 < σ) (hM : (2 * σ + 1) * Fintype.card I < M) {w w' : Finset I → ℝ} (H : Agree M w w')
    {h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) (a : Part I) (ha : ∀ b, b ≠ a → gv σ w h b < gv σ w h a) :
    ∀ b, b ≠ a → gv σ w' h b < gv σ w' h a := by
  have h0 : gv σ w h ⊥ ≤ gv σ w h a := by
    by_cases h1 : (⊥ : Part I) = a
    · rw [h1]
    · exact (ha _ h1).le
  have h1 : gv σ w h a = gv σ w' h a := (gv_or hσ hM H hh a).resolve_right fun h2 => absurd h2.1 (not_lt.2 h0)
  intro b hb
  rw [← h1]
  rcases gv_or hσ hM H hh b with h2 | h2
  · rw [← h2]
    exact ha b hb
  · exact h2.2.trans_le h0

lemma gv_sup_le {M σ : ℝ} (hσ : 0 < σ) (hM : (2 * σ + 1) * Fintype.card I < M) {w w' : Finset I → ℝ} (H : Agree M w w')
    {h : Finset I → ℝ} (hh : ∀ C, |h C| < 1) : ⨆ b, gv σ w h b ≤ ⨆ b, gv σ w' h b := by
  have hle := le_ciSup (f := fun b => gv σ w' h b) (Set.finite_range _).bddAbove
  refine ciSup_le fun b => ?_
  rcases gv_or hσ hM H hh b with h2 | h2
  · rw [h2]
    exact hle b
  · refine h2.1.le.trans ?_
    rw [gv_bot hσ H]
    exact hle ⊥

variable (T : Noise)

/-- The mean over the noise only sees the shift through the winner. -/
lemma cv_win {M σ : ℝ} (hσ : 0 < σ) (hM : (2 * σ + 1) * Fintype.card I < M) {w w' : Finset I → ℝ} (H : Agree M w w') (a : Part I) :
    cv T _ ((win (lin 1 σ) a).indicator 1) (fun C => -(w C / σ)) =
      cv T _ ((win (lin 1 σ) a).indicator 1) (fun C => -(w' C / σ)) := by
  rw [← ipi, ← ipi]
  refine integral_congr_ae ?_
  filter_upwards [aes T (Finset I)] with h hh
  have e : (h + fun C => -(w C / σ)) ∈ win (lin 1 σ) a ↔ (h + fun C => -(w' C / σ)) ∈ win (lin 1 σ) a :=
    ⟨gv_win hσ hM H hh a, gv_win hσ hM H.symm hh a⟩
  by_cases h1 : (h + fun C => -(w C / σ)) ∈ win (lin 1 σ) a
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (e.1 h1)]
    rfl
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (e.2 h2)]

lemma cv_sup {M σ : ℝ} (hσ : 0 < σ) (hM : (2 * σ + 1) * Fintype.card I < M) {w w' : Finset I → ℝ} (H : Agree M w w') :
    cv T _ (fun u => ⨆ b : Part I, lin 1 σ b u) (fun C => -(w C / σ)) =
      cv T _ (fun u => ⨆ b : Part I, lin 1 σ b u) (fun C => -(w' C / σ)) := by
  rw [← ipi, ← ipi]
  refine integral_congr_ae ?_
  filter_upwards [aes T (Finset I)] with h hh
  exact le_antisymm (gv_sup_le hσ hM H hh) (gv_sup_le hσ hM H.symm hh)

lemma sup_aff {A : Type} [Finite A] [Nonempty A] (f : A → ℝ) {p : ℝ} (hp : 0 < p) (q : ℝ) :
    ⨆ a, p * (q + f a) = p * (q + ⨆ a, f a) := by
  obtain ⟨a, ha, hm⟩ := seq f
  refine le_antisymm (ciSup_le fun b => ?_) ?_
  · rw [ha]
    exact mul_le_mul_of_nonneg_left (by linarith [hm b]) hp.le
  · rw [ha]
    exact le_ciSup (f := fun a => p * (q + f a)) (Set.finite_range _).bddAbove a

/-- The largest of finitely many continuous functions is integrable over the noise. -/
lemma isi {A J : Type} [Fintype J] [Fintype A] [Nonempty A] (f : A → (J → ℝ) → ℝ) (hf : ∀ a, Continuous (f a)) :
    Integrable (fun h => ⨆ a, f a h) (pm T J) := by
  have hc : Continuous fun u : J → ℝ => ∑ a : A, |f a u| := continuous_finsetSum _ fun a _ => (hf a).abs
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : J → ℝ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound (Measurable.iSup fun a => (hf a).measurable).aestronglyMeasurable D ?_
  filter_upwards [aes T J] with h hh
  refine (sab fun a : A => f a h).trans ((le_abs_self _).trans (hD h ?_))
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun C => (hh C).le
end compare

section values
variable {I : Type} [Fintype I] [DecidableEq I] (T : Noise)

omit [Fintype I] [DecidableEq I] in
lemma part_ww (ε : ℝ) (E : I → ℝ) (ξ : I → V2) (C : Finset I) :
    part E (fun c => E c • ε • ξ c) C = ε ^ 2 * (∑ c ∈ C, E c * ‖ξ c‖ ^ 2 - ww C (E, ξ)) := by
  have h1 : ∑ c ∈ C, E c • ε • ξ c = ε • ∑ c ∈ C, E c • ξ c := by
    rw [smul_sum]
    exact sum_congr rfl fun c _ => smul_comm _ _ _
  unfold part ww
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma sum_parts (b : Part I) (f : I → ℝ) : ∑ C ∈ b.parts, ∑ c ∈ C, f c = ∑ c, f c := by
  conv_rhs => rw [← b.biUnion_parts]
  exact (sum_biUnion b.disjoint).symm

lemma noisy_gv {ε σ : ℝ} (hσ : 0 < σ) (E : I → ℝ) (ξ : I → V2) (h : Finset I → ℝ) (b : Part I) :
    noisy ε σ E (fun c => E c • ε • ξ c) h b =
      ε ^ 2 * (∑ c, E c * ‖ξ c‖ ^ 2 + gv σ (fun C => ww C (E, ξ)) h b) := by
  rw [gv_eq hσ, ← sum_parts b, ← sum_add_distrib, mul_sum]
  have h1 : ∀ C, ε ^ 2 * (∑ c ∈ C, E c * ‖ξ c‖ ^ 2 + (σ * h C - ww C (E, ξ) - 1)) =
      part E (fun c => E c • ε • ξ c) C + σ * ε ^ 2 * h C - ε ^ 2 := fun C => by
    rw [part_ww]
    ring
  simp only [h1]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  unfold noisy val
  ring

lemma weight_ww {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (E : I → ℝ) (ξ : I → V2) (a : Part I) :
    weight T ε σ E (fun c => E c • ε • ξ c) a =
      cv T _ ((win (lin 1 σ) a).indicator 1) (fun C => -(ww C (E, ξ) / σ)) := by
  rw [← ipi, wit]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have e : h ∈ win (nz ε σ E fun c => E c • ε • ξ c) a ↔ (h + fun C => -(ww C (E, ξ) / σ)) ∈ win (lin 1 σ) a := by
    change (∀ b, b ≠ a → noisy ε σ E (fun c => E c • ε • ξ c) h b < noisy ε σ E (fun c => E c • ε • ξ c) h a) ↔
      ∀ b, b ≠ a → gv σ (fun C => ww C (E, ξ)) h b < gv σ (fun C => ww C (E, ξ)) h a
    simp only [noisy_gv hσ, mul_lt_mul_iff_right₀ (pow_pos hε 2), add_lt_add_iff_left]
  by_cases h1 : h ∈ win (nz ε σ E fun c => E c • ε • ξ c) a
  · exact (Set.indicator_of_mem h1 1).trans (Set.indicator_of_mem (e.1 h1) 1).symm
  · exact (Set.indicator_of_notMem h1 1).trans (Set.indicator_of_notMem (fun h2 => h1 (e.2 h2)) 1).symm

lemma R_ww {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (E : I → ℝ) (ξ : I → V2) :
    (ε ^ 2)⁻¹ * (R T ε σ E (fun c => E c • ε • ξ c) - ∑ c, E c * ‖ε • ξ c‖ ^ 2) =
      cv T _ (fun u => ⨆ b : Part I, lin 1 σ b u) (fun C => -(ww C (E, ξ) / σ)) := by
  rw [← ipi]
  have h1 : R T ε σ E (fun c => E c • ε • ξ c) =
      ε ^ 2 * (∑ c, E c * ‖ξ c‖ ^ 2 + ∫ h, ⨆ b : Part I, gv σ (fun C => ww C (E, ξ)) h b ∂(pm T (Finset I))) := by
    have hi : Integrable (fun h => ⨆ b : Part I, gv σ (fun C => ww C (E, ξ)) h b) (pm T (Finset I)) :=
      isi T (fun b h => gv σ (fun C => ww C (E, ξ)) h b) fun b => (lct 1 σ b).comp (continuous_id.add continuous_const)
    unfold R
    simp only [noisy_gv hσ, sup_aff _ (pow_pos hε 2)]
    rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const]
    simp
  have h2 : ∑ c, E c * ‖ε • ξ c‖ ^ 2 = ε ^ 2 * ∑ c, E c * ‖ξ c‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2, ← mul_sub, add_sub_cancel_left, inv_mul_cancel_left₀ (pow_pos hε 2).ne']
  rfl

/-- The bound for the cut. -/
def Mc (I : Type) [Fintype I] (σ : ℝ) : ℝ := (2 * σ + 1) * Fintype.card I + 1

omit [DecidableEq I] in
lemma agree_cut {σ : ℝ} (hσ : 0 < σ) {E : I → ℝ} (hE : ∀ c, 0 < E c) (ξ : I → V2) :
    Agree (Mc I σ) (fun C => ww C (E, ξ)) (fun C => cut (Mc I σ) (ww C (E, ξ))) := by
  have hM : 0 ≤ Mc I σ := by unfold Mc; positivity
  have h1 : ∀ c, ww {c} (E, ξ) = 0 := fun c => ww_single c E ξ hE
  refine ⟨fun C => ww_nonneg C E ξ hE, fun C => cut_nonneg hM (ww_nonneg C E ξ hE), h1, fun c => ?_, fun C => ?_⟩
  · change cut _ (ww {c} (E, ξ)) = 0
    rw [h1, cut_lo hM]
  · rcases le_total (ww C (E, ξ)) (Mc I σ) with h | h
    · exact Or.inl (cut_lo h).symm
    · exact Or.inr ⟨h, cut_ge h⟩

omit [Fintype I] [DecidableEq I] in
/-- The configuration in units of `ε`. -/
lemma resc {ε : ℝ} (hε : 0 < ε) (E : I → ℝ) (x y : I → V2) :
    (fun c => E c • (x c + ε • y c)) = fun c => E c • ε • (ε⁻¹ • x + y) c := by
  funext c
  rw [Pi.add_apply, Pi.smul_apply, smul_add ε, smul_smul ε, mul_inv_cancel₀ hε.ne', one_smul]

omit [DecidableEq I] in
/-- The derivatives of a function that is a smooth function of the cut spreads. -/
lemma der_of_cut {m Y σ ε : ℝ} (hm : 0 < m) {G : (Finset I → ℝ) → ℝ} {n : ℕ} {D : ℝ}
    (hD : ∀ x, box m Y x → ‖iteratedFDeriv ℝ n (fun x => G (cs (I := I) (Mc I σ) σ x)) x‖ ≤ D)
    (f : (I → ℝ) × (I → V2) → ℝ) (x : I → V2)
    (hf : ∀ z ∈ posE I, f z = G (cs (Mc I σ) σ (z.1, ε⁻¹ • x + z.2))) {E : I → ℝ} (hE : Admissible m Y E) :
    ‖iteratedFDeriv ℝ n f (E, 0)‖ ≤ D := by
  have hE0 : ∀ c, 0 < E c := fun c => hm.trans_le (hE.1 c)
  have hU : ((E, 0) : (I → ℝ) × (I → V2)) ∈ posE I := hE0
  have e : f =ᶠ[nhds ((E, 0) : (I → ℝ) × (I → V2))]
      fun z => G (cs (Mc I σ) σ (z + ((0 : I → ℝ), ε⁻¹ • x))) := by
    filter_upwards [posE_open.mem_nhds hU] with z hz
    rw [hf z hz]
    have e2 : z + ((0 : I → ℝ), ε⁻¹ • x) = (z.1, ε⁻¹ • x + z.2) := by
      refine Prod.ext (add_zero _) (add_comm _ _)
    rw [e2]
  rw [(e.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_comp_add_right (f := fun z => G (cs (Mc I σ) σ z)) n ((0 : I → ℝ), ε⁻¹ • x)]
  refine hD _ fun c => ?_
  have e3 : (((E, 0) : (I → ℝ) × (I → V2)) + ((0 : I → ℝ), ε⁻¹ • x)).1 = E := add_zero _
  rw [e3]
  exact ⟨hE.1 c, (single_le_sum (f := E) (fun c _ => (hE0 c).le) (mem_univ c)).trans hE.2⟩

/-- The bound for the weights, for one type of points. -/
lemma weight_one {m : ℝ} (hm : 0 < m) (Y : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (a : Part I) : ∃ D : ℝ,
    ∀ (ε : ℝ) (E : I → ℝ) (x : I → V2), 0 < ε → Admissible m Y E →
      ‖iteratedFDeriv ℝ n (fun z : (I → ℝ) × (I → V2) => weight T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) a) (E, 0)‖ ≤ D := by
  obtain ⟨D, hD⟩ := der_comp (I := I) hm Y (Mc I σ) σ (cv T _ ((win (lin 1 σ) a).indicator 1))
    (cvs T _ _ (liw (lin 1 σ) (fun b => lct 1 σ b) a)) n
  refine ⟨D, fun ε E x hε hE => der_of_cut (ε := ε) hm hD _ x (fun z hz => ?_) hE⟩
  rw [resc hε, weight_ww T hε hσ, cv_win T hσ (lt_add_one _) (agree_cut hσ hz _)]
  rfl

/-- The bound for `R`, for one type of points. -/
lemma R_one {m : ℝ} (hm : 0 < m) (Y : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : ∃ D : ℝ,
    ∀ (ε : ℝ) (E : I → ℝ) (x : I → V2), 0 < ε → Admissible m Y E →
      ‖iteratedFDeriv ℝ n (fun z : (I → ℝ) × (I → V2) => (ε ^ 2)⁻¹ * (R T ε σ z.1 (fun c => z.1 c • (x c + ε • z.2 c)) -
        ∑ c, z.1 c * ‖x c + ε • z.2 c‖ ^ 2)) (E, 0)‖ ≤ D := by
  obtain ⟨D, hD⟩ := der_comp (I := I) hm Y (Mc I σ) σ (cv T _ (fun u => ⨆ b : Part I, lin 1 σ b u))
    (cvs T _ _ (lis (lin 1 σ) (fun b => lct 1 σ b))) n
  refine ⟨D, fun ε E x hε hE => der_of_cut (ε := ε) hm hD _ x (fun z hz => ?_) hE⟩
  have e : ∀ c, x c + ε • z.2 c = ε • (ε⁻¹ • x + z.2) c := fun c => by
    rw [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul ε, mul_inv_cancel₀ hε.ne', one_smul]
  simp only [e]
  rw [R_ww T hε hσ, cv_sup T hσ (lt_add_one _) (agree_cut hσ hz _)]
  rfl
end values
end
end IsingCompleteness.Graf.G2
