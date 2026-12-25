-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalNorms

/-!
# Two thresholds: the second tower continues the first one, and the number of the factors

`tower_append`: the tower over `ρs ++ σs` is the tower over `σs` after the tower over `ρs`. `upper_split`: the list of the scales above a smaller threshold continues the list above a larger one.
`count_cuts`: a map of cut type that nearly keeps norms can only increase the number of the factors, and the increase bounds the part of the vector in which some factor is split.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### Lists -/

theorem takeWhile_split {α : Type*} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) : ∀ l : List α, ∃ σs, l.takeWhile q = l.takeWhile p ++ σs
  | [] => ⟨[], by simp⟩
  | a :: l => by
    by_cases hp : p a = true
    · obtain ⟨σs, hσ⟩ := takeWhile_split h l
      exact ⟨σs, by rw [List.takeWhile_cons_of_pos (h a hp), List.takeWhile_cons_of_pos hp, hσ, List.cons_append]⟩
    · exact ⟨(a :: l).takeWhile q, by rw [List.takeWhile_cons_of_neg hp, List.nil_append]⟩

/-- The scales above a smaller threshold continue the scales above a larger one. -/
theorem upper_split (P : CalcParam) (C₃ : ℝ) {L : ℝ} (hL : 0 ≤ L) {k' k : ℕ} (hk : k' ≤ k) (t : ℝ) : ∃ σs, upper P C₃ L k' t = upper P C₃ L k t ++ σs := by
  classical
  refine takeWhile_split (fun ρ hρ => ?_) _
  simp only [decide_eq_true_eq] at hρ ⊢
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ 3) hρ
  gcongr
  exact one_le_two

/-- The two parts of an admissible list. -/
theorem adm_split {C₃ M : ℝ} (hM : 1 ≤ M) {σs : List ℝ} : ∀ {ρs : List ℝ} {X : ℝ}, Adm C₃ M (ρs ++ σs) X → Adm C₃ (topS M σs) ρs X ∧ Adm C₃ M σs (endX C₃ ρs X)
  | [], X, h => by
    refine ⟨?_, h⟩
    rcases σs with _ | ⟨σ, r⟩
    · exact h
    · obtain ⟨h1, -, h3, -⟩ := h
      have hσ : 1 ≤ σ := by nlinarith
      change X ≤ Real.exp (σ ^ (1 / 100 : ℝ))
      exact h3.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hσ (by norm_num)))
  | ρ :: rest, X, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := adm_split hM (ρs := rest) h4
    refine ⟨⟨?_, fun σ hσ => h2 σ (List.mem_append_left _ hσ), h3, h5⟩, h6⟩
    rcases σs with _ | ⟨σ, r⟩
    · exact h1
    · exact h2 σ (List.mem_append_right _ List.mem_cons_self)

theorem topS_append (M : ℝ) (ρs σs : List ℝ) : topS M (ρs ++ σs) = topS (topS M σs) ρs := by
  rcases ρs with _ | ⟨ρ, r⟩ <;> rfl

theorem logS_append (ρs σs : List ℝ) : logS (ρs ++ σs) = logS ρs + logS σs := by unfold logS; rw [List.map_append, List.sum_append]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

theorem tower_append (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) (σs : List ℝ) : ∀ (ρs : List ℝ) (I : Idx) (B : Reg I), 𝒞.tower Z C₃ (ρs ++ σs) I B =
    ⟨(𝒞.tower Z C₃ σs (𝒞.tower Z C₃ ρs I B).J (𝒞.tower Z C₃ ρs I B).reg).J, (𝒞.tower Z C₃ σs (𝒞.tower Z C₃ ρs I B).J (𝒞.tower Z C₃ ρs I B).reg).reg,
      (𝒞.tower Z C₃ σs (𝒞.tower Z C₃ ρs I B).J (𝒞.tower Z C₃ ρs I B).reg).map.comp (𝒞.tower Z C₃ ρs I B).map⟩
  | [], I, B => rfl
  | ρ :: rest, I, B => by
    have ih := tower_append 𝒞 Z C₃ σs rest I.split (splitReg C₃ ρ I)
    have h : 𝒞.tower Z C₃ (ρ :: rest ++ σs) I B = ⟨(𝒞.tower Z C₃ (rest ++ σs) I.split (splitReg C₃ ρ I)).J, (𝒞.tower Z C₃ (rest ++ σs) I.split (splitReg C₃ ρ I)).reg,
      (𝒞.tower Z C₃ (rest ++ σs) I.split (splitReg C₃ ρ I)).map.comp (𝒞.op ρ B (Z.splitSym ρ I))⟩ := rfl
    rw [h, ih]
    rfl

/-! ### The origin of the components -/

/-- The component from which a component of the image of the tower comes. -/
noncomputable def _root_.IsingCompleteness.Calculus.orig (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) : ∀ (ρs : List ℝ) (I : Idx) (B : Reg I), (𝒞.tower Z C₃ ρs I B).J.W → I.W
  | [], _, _ => fun j => j
  | ρ :: rest, I, _ => fun j => (Calculus.orig 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) j).1

/-- Towers are of cut type, with the map `orig`. -/
theorem tower_orig (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) (C₃ : ℝ) : ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
    ∃ par : ∀ j, (𝒞.tower Z C₃ ρs I B).J.ι j → I.ι (𝒞.orig Z C₃ ρs I B j), CutLike (𝒞.tower Z C₃ ρs I B).map (𝒞.orig Z C₃ ρs I B) par := by
  obtain ⟨L₀, h3, hcut⟩ := split_cutLike 𝒞 h
  refine ⟨L₀, h3, fun M hM ρs => ?_⟩
  induction ρs with
  | nil => exact fun I B X _ _ => ⟨fun _ i => i, CutLike.id I⟩
  | cons ρ rest ih =>
    intro I B X hB hadm
    obtain ⟨h1, -, h4, h5⟩ := hadm
    obtain ⟨par, h6⟩ := ih I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) h5
    have hρ : L₀ ≤ ρ := by nlinarith
    exact ⟨fun j i => (par j i).1, h6.comp (hcut ρ hρ I B X hB h4)⟩

/-! ### Projections to a part of the components -/

open Classical in
/-- The components of `compP`. -/
noncomputable def compC (T : ScalingLimit S) (J : Idx) (p : J.W → Prop) (j : J.W) : T.HH (J.ι j) →L[ℂ] T.HH (J.ι j) := if p j then ContinuousLinearMap.id ℂ _ else 0

theorem norm_compC_le (J : Idx) (p : J.W → Prop) (j : J.W) : ‖compC T J p j‖ ≤ 1 := by
  unfold compC
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · rw [norm_zero]; exact zero_le_one

/-- The projection to the components that satisfy `p`. -/
noncomputable def compP (T : ScalingLimit S) (J : Idx) (p : J.W → Prop) : T.Fam J →L[ℂ] T.Fam J := lp.mapCLM 2 (compC T J p) zero_le_one (norm_compC_le J p)

section
variable {J : Idx} {p : J.W → Prop}

theorem compP_pos {j : J.W} (h : p j) (v : T.Fam J) : compP T J p v j = v j := by
  change compC T J p j (v j) = v j
  unfold compC; rw [if_pos h]; rfl

theorem compP_neg {j : J.W} (h : ¬ p j) (v : T.Fam J) : compP T J p v j = 0 := by
  change compC T J p j (v j) = 0
  unfold compC; rw [if_neg h]; rfl

theorem norm_compP_apply_le (v : T.Fam J) (j : J.W) : ‖compP T J p v j‖ ≤ ‖v j‖ := by
  by_cases h : p j
  · rw [compP_pos h]
  · rw [compP_neg h, norm_zero]; exact norm_nonneg _

theorem norm_compP_le (v : T.Fam J) : ‖compP T J p v‖ ≤ ‖v‖ := norm_le_of_apply fun j => norm_compP_apply_le v j
where
  norm_le_of_apply {v w : T.Fam J} (h : ∀ j, ‖v j‖ ≤ ‖w j‖) : ‖v‖ ≤ ‖w‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hasSum_le (fun j => pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (fam_norm_sq v) (fam_norm_sq w))

theorem compP_add (v : T.Fam J) : compP T J p v + compP T J (fun j => ¬ p j) v = v := lp.ext (funext fun j => by
  change compP T J p v j + compP T J (fun j => ¬ p j) v j = v j
  by_cases h : p j
  · rw [compP_pos h, compP_neg (p := fun j => ¬ p j) (not_not.2 h), add_zero]
  · rw [compP_neg h, compP_pos (p := fun j => ¬ p j) h, zero_add])

theorem compP_hasSum [DecidablePred p] (v : T.Fam J) : HasSum (fun j => if p j then ‖v j‖ ^ 2 else 0) (‖compP T J p v‖ ^ 2) := by
  refine (fam_norm_sq (compP T J p v)).congr_fun fun j => ?_
  split_ifs with h
  · rw [compP_pos h]
  · rw [compP_neg h, norm_zero]; norm_num

theorem cardProj_eq (n : ℕ) : cardProj T J n = compP T J fun j => Fintype.card (J.ι j) = n := by
  ext v j
  change cardProjC T J n j (v j) = compC T J _ j (v j)
  unfold cardProjC compC
  split_ifs <;> rfl

/-- A part of a state is a state. -/
theorem IsState.compP {c L Y' q : ℝ} {B : Reg J} {v : T.Fam J} (hv : IsState Em c L Y' q B v) (p : J.W → Prop) : IsState Em c L Y' q B (compP T J p v) := by
  obtain ⟨u, hu, hu'⟩ := hv.energy
  have h1 : ∀ j, ‖Em.emb _ (Fin6.compP T J p v j) - S.KE ω (B j) (Em.emb _ (Fin6.compP T J p v j))‖ ^ 2 ≤ ‖Em.emb _ (v j) - S.KE ω (B j) (Em.emb _ (v j))‖ ^ 2 := fun j => by
    by_cases h : p j
    · rw [compP_pos h]
    · rw [compP_neg h, map_zero, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have h2 := Summable.of_nonneg_of_le (fun j => sq_nonneg _) h1 hv.summable
  refine ⟨fun j => ?_, ⟨Fin6.compP T J p u, fun j => ?_, ?_⟩, (norm_compP_le v).trans hv.norm, h2, (h2.tsum_le_tsum h1 hv.summable).trans hv.tail⟩
  · by_cases h : p j
    · rw [compP_pos h]; exact hv.occupied j
    · rw [compP_neg h]; exact map_zero _
  · by_cases h : p j
    · rw [compP_pos h]; exact hu j
    · rw [compP_neg h]; exact fun g _ _ => map_zero _
  · rw [← map_sub]; exact (norm_compP_le _).trans hu'

theorem compP_zero {v : T.Fam J} (h : ∀ j, p j → v j = 0) : compP T J p v = 0 := lp.ext (funext fun j => by
  by_cases hj : p j
  · rw [compP_pos hj, h j hj]; rfl
  · rw [compP_neg hj]; rfl)

end

/-! ### The number of the factors -/

theorem numF_hasSum {J : Idx} (k₀ : ℕ) (v : T.Fam J) : HasSum (fun j => if Fintype.card (J.ι j) ≤ k₀ then (Fintype.card (J.ι j) : ℝ) * ‖v j‖ ^ 2 else 0) (numF k₀ v) := by
  refine (factorRep_hasSum J k₀ (ContinuousLinearMap.id ℂ T.H) v).congr_fun fun j => ?_
  unfold famSum
  split_ifs with h
  · rw [qf_sumAt]
    simp only [atF_id, qf_id, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simp [qf]

/-- The part of the image in which some factor is split. -/
def isCut {I J : Idx} (orig : J.W → I.W) (j : J.W) : Prop := Fintype.card (J.ι j) ≠ Fintype.card (I.ι (orig j))

/-- The inequality for one component with `c` factors that comes from a component with `n` factors. -/
theorem count_one {a : ℝ} (ha : 0 ≤ a) {c n k₀ : ℕ} (hc : a ≠ 0 → n ≤ c) {p : Prop} [Decidable p] (hp : p ↔ c ≠ n) :
    (∑ m ∈ Finset.range (k₀ + 1), (m : ℝ) * (if n = m then a else 0)) + (if p then a else 0) ≤ (if c ≤ k₀ then (c : ℝ) * a else 0) + ((k₀ : ℝ) + 1) * (if k₀ < c then a else 0) := by
  have e1 : (∑ m ∈ Finset.range (k₀ + 1), (m : ℝ) * (if n = m then a else 0)) = if n ≤ k₀ then (n : ℝ) * a else 0 := by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [e1]
  rcases eq_or_ne a 0 with h0 | h0
  · simp [h0]
  have hcn := hc h0
  by_cases hck : c ≤ k₀
  · rw [if_pos (hcn.trans hck), if_pos hck, if_neg (not_lt.2 hck), mul_zero, add_zero]
    by_cases h : c = n
    · rw [if_neg (by rw [hp]; exact not_not.2 h), h, add_zero]
    · rw [if_pos (hp.2 h)]
      have : (n : ℝ) + 1 ≤ c := by exact_mod_cast lt_of_le_of_ne hcn (Ne.symm h)
      nlinarith
  · rw [if_neg hck, if_pos (not_le.1 hck), zero_add]
    have e2 : (if n ≤ k₀ then (n : ℝ) * a else 0) ≤ k₀ * a := by
      split_ifs with hn
      · have : (n : ℝ) ≤ k₀ := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_right this ha
      · positivity
    have e3 : (if p then a else 0) ≤ a := by split_ifs <;> linarith
    linarith

/-- The number of the factors as a sum over the parts with `n` factors. -/
theorem numF_eq {I : Idx} (k₀ : ℕ) (v : T.Fam I) : numF k₀ v = ∑ n ∈ Finset.range (k₀ + 1), (n : ℝ) * ‖cardProj T I n v‖ ^ 2 := by
  have h2 : HasSum (fun i => ∑ n ∈ Finset.range (k₀ + 1), (n : ℝ) * (if Fintype.card (I.ι i) = n then ‖v i‖ ^ 2 else 0)) (∑ n ∈ Finset.range (k₀ + 1), (n : ℝ) * ‖cardProj T I n v‖ ^ 2) :=
    hasSum_sum fun n _ => by rw [cardProj_eq]; exact (compP_hasSum v).mul_left _
  refine (numF_hasSum k₀ v).unique (h2.congr_fun fun i => ?_)
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The image of the part with `n` factors consists of the components that come from components with `n` factors. -/
theorem cutLike_card {I J : Idx} {W : T.Fam I →L[ℂ] T.Fam J} {orig : J.W → I.W} {par : ∀ j, J.ι j → I.ι (orig j)} (hW : CutLike W orig par) (v : T.Fam I) (n : ℕ) :
    HasSum (fun j => if Fintype.card (I.ι (orig j)) = n then ‖W v j‖ ^ 2 else 0) (‖W (cardProj T I n v)‖ ^ 2) := by
  refine (fam_norm_sq (W (cardProj T I n v))).congr_fun fun j => ?_
  rw [cardProj_eq]
  split_ifs with h
  · rw [hW.loc (compP T I (fun i => Fintype.card (I.ι i) = n) v) v j (compP_pos (p := fun i => Fintype.card (I.ι i) = n) h v)]
  · rw [hW.zero _ j (compP_neg (p := fun i => Fintype.card (I.ι i) = n) h v), norm_zero, zero_pow two_ne_zero]

/-- **Counting.** Every cut increases the number of the factors. `y'` is a vector near the image without components with more than `k₀` factors. -/
theorem count_cuts {I J : Idx} {W : T.Fam I →L[ℂ] T.Fam J} {orig : J.W → I.W} {par : ∀ j, J.ι j → I.ι (orig j)} (hW : CutLike W orig par) (k₀ : ℕ) {v : T.Fam I} {e : ℝ} (he : 0 ≤ e)
    (hlow : ∀ n, ‖cardProj T I n v‖ ^ 2 - e ≤ ‖W (cardProj T I n v)‖ ^ 2) {y' : T.Fam J} (hy : ∀ j, k₀ < Fintype.card (J.ι j) → y' j = 0) :
    numF k₀ v + ‖compP T J (isCut orig) (W v)‖ ^ 2 ≤ numF k₀ (W v) + (k₀ + 1) * k₀ * e + (k₀ + 1) * ‖W v - y'‖ ^ 2 := by
  classical
  have h4 := (hasSum_sum (s := Finset.range (k₀ + 1)) fun n _ => (cutLike_card hW v n).mul_left (n : ℝ)).add (compP_hasSum (p := isCut orig) (W v))
  have h5 := compP_hasSum (p := fun j => k₀ < Fintype.card (J.ι j)) (W v)
  have h6 : ‖compP T J (fun j => k₀ < Fintype.card (J.ι j)) (W v)‖ ≤ ‖W v - y'‖ := by
    have e1 : compP T J (fun j => k₀ < Fintype.card (J.ι j)) (W v) = compP T J (fun j => k₀ < Fintype.card (J.ι j)) (W v - y') := by rw [map_sub, compP_zero (v := y') hy, sub_zero]
    rw [e1]; exact norm_compP_le _
  have h7 := hasSum_le (fun j => count_one (a := ‖W v j‖ ^ 2) (sq_nonneg _) (c := Fintype.card (J.ι j)) (n := Fintype.card (I.ι (orig j))) (k₀ := k₀)
    (fun h => Fintype.card_le_of_surjective _ (hW.surj v j fun h0 => h (by rw [h0, norm_zero, zero_pow two_ne_zero]))) (p := isCut orig j) Iff.rfl) h4 ((numF_hasSum k₀ (W v)).add (h5.mul_left ((k₀ : ℝ) + 1)))
  have h8 : numF k₀ v ≤ ∑ n ∈ Finset.range (k₀ + 1), (n : ℝ) * ‖W (cardProj T I n v)‖ ^ 2 + (k₀ + 1) * k₀ * e := by
    rw [numF_eq]
    have h9 : ∑ n ∈ Finset.range (k₀ + 1), (n : ℝ) * ‖cardProj T I n v‖ ^ 2 ≤ ∑ n ∈ Finset.range (k₀ + 1), ((n : ℝ) * ‖W (cardProj T I n v)‖ ^ 2 + k₀ * e) := Finset.sum_le_sum fun n hn => by
      have hnk : (n : ℝ) ≤ k₀ := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := mul_le_mul_of_nonneg_left (hlow n) hn0
      have := mul_le_mul_of_nonneg_right hnk he
      linarith
    refine h9.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have h10 : ((k₀ : ℝ) + 1) * ‖compP T J (fun j => k₀ < Fintype.card (J.ι j)) (W v)‖ ^ 2 ≤ (k₀ + 1) * ‖W v - y'‖ ^ 2 := by gcongr
  linarith

end

end IsingCompleteness.Fin6
