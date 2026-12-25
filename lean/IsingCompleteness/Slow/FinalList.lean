-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Steps

/-!
# Lists of scales for towers

`Adm C₃ M ρs X`: the list `ρs` of scales begins with regions in balls of radius `X`, decreases faster than by square roots, stays above `M²`, and the regions fit to the scales. The scales of the towers of the paper above a threshold are of this kind (`adm_upper`).
Sums of `ρ^{-a}` and of `1 / log ρ` over such a list are bounded by their values at the end.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-- Admissible lists of scales. -/
def Adm (C₃ M : ℝ) : List ℝ → ℝ → Prop
  | [], X => X ≤ Real.exp (M ^ (1 / 100 : ℝ))
  | ρ :: rest, X => M ^ 2 ≤ ρ ∧ (∀ σ ∈ rest, σ ^ 2 ≤ ρ) ∧ X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) ∧ Adm C₃ M rest (C₃ * ρ)

theorem Adm.ge {C₃ M : ℝ} : ∀ {ρs : List ℝ} {X : ℝ}, Adm C₃ M ρs X → ∀ ρ ∈ ρs, M ^ 2 ≤ ρ
  | [], _, _, _, h => absurd h (List.not_mem_nil)
  | σ :: rest, _, h, ρ, hρ => by
    rcases List.mem_cons.1 hρ with rfl | h'
    · exact h.1
    · exact h.2.2.2.ge ρ h'

/-- Sums over an admissible list of a weight that halves if the scale is squared. -/
theorem Adm.sum_le {C₃ M : ℝ} (hM : 1 ≤ M) {wt : ℝ → ℝ} (h0 : ∀ ρ ≥ M ^ 2, 0 ≤ wt ρ) (hanti : ∀ ρ σ, M ^ 2 ≤ σ → σ ≤ ρ → wt ρ ≤ wt σ) (hhalf : ∀ σ ≥ M ^ 2, 2 * wt (σ ^ 2) ≤ wt σ) :
    ∀ {ρs : List ℝ} {X : ℝ}, Adm C₃ M ρs X → (ρs.map wt).sum ≤ 2 * wt (M ^ 2) ∧ ∀ ρ rest, ρs = ρ :: rest → (ρs.map wt).sum ≤ 2 * wt (M ^ 2) - wt ρ
  | [], _, _ => ⟨by simpa using h0 _ le_rfl, fun _ _ h => by simp at h⟩
  | ρ :: rest, X, h => by
    have key : ((ρ :: rest).map wt).sum ≤ 2 * wt (M ^ 2) - wt ρ := by
      rw [List.map_cons, List.sum_cons]
      rcases rest with _ | ⟨σ, r⟩
      · have := hanti ρ (M ^ 2) le_rfl h.1
        simp only [List.map_nil, List.sum_nil]; linarith
      · have h1 := (Adm.sum_le hM h0 hanti hhalf h.2.2.2).2 σ r rfl
        have hσ : M ^ 2 ≤ σ := h.2.2.2.1
        have h2 : σ ^ 2 ≤ ρ := h.2.1 σ List.mem_cons_self
        have h4 : σ ≤ σ ^ 2 := le_self_pow₀ ((one_le_pow₀ hM).trans hσ) (by norm_num)
        have h3 := hanti ρ (σ ^ 2) (hσ.trans h4) h2
        have h5 := hhalf σ hσ
        linarith
    refine ⟨by linarith [h0 ρ h.1], fun ρ' rest' heq => ?_⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact key

/-- The sum of the errors `ρ^{-a}`. -/
noncomputable def errS (a : ℝ) (ρs : List ℝ) : ℝ := (ρs.map fun ρ => ρ ^ (-a)).sum

/-- The sum of `1 / log ρ`. -/
noncomputable def logS (ρs : List ℝ) : ℝ := (ρs.map fun ρ => 1 / Real.log ρ).sum

theorem errS_nonneg {C₃ M a : ℝ} (hM : 1 ≤ M) {ρs : List ℝ} {X : ℝ} (h : Adm C₃ M ρs X) : 0 ≤ errS a ρs :=
  List.sum_nonneg fun x hx => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_nonneg (by nlinarith [h.ge ρ hρ]) _

theorem errS_le {a : ℝ} (ha : 0 < a) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ {C₃ M : ℝ}, M₀ ≤ M → ∀ {ρs : List ℝ} {X : ℝ}, Adm C₃ M ρs X → errS a ρs ≤ 2 * M ^ (-a) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((tendsto_rpow_atTop ha).eventually_ge_atTop 2)
  refine ⟨max 1 M₀, le_max_left _ _, fun {C₃ M} hM {ρs X} h => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have h2 : ∀ σ ≥ M ^ 2, 2 ≤ σ ^ a := fun σ hσ => hM₀ σ ((le_max_right _ _).trans (hM.trans ((le_self_pow₀ hM1 (by norm_num)).trans hσ)))
  have hpos : ∀ σ ≥ M ^ 2, 0 < σ := fun σ hσ => by nlinarith
  refine ((Adm.sum_le hM1 (wt := fun ρ => ρ ^ (-a)) (fun ρ hρ => Real.rpow_nonneg (hpos ρ hρ).le _)
    (fun ρ σ hσ hρ => Real.rpow_le_rpow_of_nonpos (hpos σ hσ) hρ (by linarith)) (fun σ hσ => ?_) h).1).trans ?_
  · have h3 := hpos σ hσ
    have h4 : (σ ^ 2) ^ (-a) = (σ ^ a)⁻¹ * σ ^ (-a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_neg h3.le, ← Real.rpow_add h3]; congr 1; push_cast; ring
    have h5 : 0 ≤ σ ^ (-a) := Real.rpow_nonneg h3.le _
    have h6 : (σ ^ a)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (h2 σ hσ)
    rw [h4]; nlinarith
  · have hMM : M ≤ M ^ 2 := le_self_pow₀ hM1 two_ne_zero
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hMM (by linarith)) two_pos.le

theorem logS_le : ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ {C₃ M : ℝ}, M₀ ≤ M → ∀ {ρs : List ℝ} {X : ℝ}, Adm C₃ M ρs X → 0 ≤ logS ρs ∧ logS ρs ≤ 1 / 2 := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop 4)
  refine ⟨max 3 M₀, le_max_left _ _, fun {C₃ M} hM {ρs X} h => ?_⟩
  have hM1 : 1 ≤ M := by linarith [(le_max_left (3 : ℝ) M₀).trans hM]
  have h2 : ∀ σ ≥ M ^ 2, 4 ≤ Real.log σ := fun σ hσ => hM₀ σ ((le_max_right _ _).trans (hM.trans ((le_self_pow₀ hM1 (by norm_num)).trans hσ)))
  constructor
  · refine List.sum_nonneg fun x hx => ?_
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
    have := h2 ρ (h.ge ρ hρ); positivity
  · refine ((Adm.sum_le hM1 (wt := fun ρ => 1 / Real.log ρ) (fun ρ hρ => by have := h2 ρ hρ; positivity) (fun ρ σ hσ hρ => ?_) (fun σ hσ => ?_) h).1).trans ?_
    · exact one_div_le_one_div_of_le (by linarith [h2 σ hσ]) (Real.log_le_log (by nlinarith) hρ)
    · rw [Real.log_pow]
      have := h2 σ hσ
      apply le_of_eq; push_cast; field_simp
    · have := h2 _ le_rfl
      rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]; linarith

/-! ### The scales of the paper -/

theorem nextScale_spec {L : ℝ} (hL : 1 ≤ L) (X : ℝ) : ∃ j : ℕ, nextScale L X = 2 ^ j * L ∧ X ≤ Real.exp ((2 ^ j * L) ^ (1 / 100 : ℝ)) ∧ ∀ i : ℕ, X ≤ Real.exp ((2 ^ i * L) ^ (1 / 100 : ℝ)) → j ≤ i := by
  have hne : {k : ℕ | X ≤ Real.exp ((2 ^ k * L) ^ (1 / 100 : ℝ))}.Nonempty := by
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * L) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
    exact ((Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (y := (1 / 100 : ℝ)) (by norm_num)).comp h1)).eventually_ge_atTop X).exists
  exact ⟨_, rfl, Nat.sInf_mem hne, fun i hi => Nat.sInf_le hi⟩

theorem le_nextScale {L : ℝ} (hL : 1 ≤ L) (X : ℝ) : L ≤ nextScale L X := by
  obtain ⟨j, hj, -, -⟩ := nextScale_spec hL X
  rw [hj]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)

theorem nextScale_ge {L : ℝ} (hL : 1 ≤ L) (X : ℝ) : X ≤ Real.exp (nextScale L X ^ (1 / 100 : ℝ)) := by
  obtain ⟨j, hj, h, -⟩ := nextScale_spec hL X
  rw [hj]; exact h

/-- The next scale is much smaller than the last one. -/
theorem nextScale_sq (C₃ : ℝ) : ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ x ≥ L, L < nextScale L (C₃ * x ^ 3) → nextScale L (C₃ * x ^ 3) ^ 2 ≤ x := by
  -- `C₃ x³ ≤ exp ((√x / 2)^{1/100})` for large `x`
  have h1 : ∀ᶠ x : ℝ in atTop, C₃ * x ^ 3 ≤ Real.exp ((Real.sqrt x / 2) ^ (1 / 100 : ℝ)) := by
    have h2 : Tendsto (fun x : ℝ => (Real.sqrt x / 2) ^ (1 / 100 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_sqrt_atTop.atTop_div_const two_pos)
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 600).comp h2
    have h4 : ∀ᶠ x : ℝ in atTop, ((Real.sqrt x / 2) ^ (1 / 100 : ℝ)) ^ 600 * Real.exp (-((Real.sqrt x / 2) ^ (1 / 100 : ℝ))) < 1 / (64 * (|C₃| + 1)) := h3.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h4, eventually_gt_atTop 0] with x hx hx0
    have h5 : ((Real.sqrt x / 2) ^ (1 / 100 : ℝ)) ^ 600 = x ^ 3 / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h6 : (1 / 100 : ℝ) * ((600 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h6, Real.rpow_natCast, div_pow]
      have h7 : Real.sqrt x ^ 6 = x ^ 3 := by
        calc Real.sqrt x ^ 6 = (Real.sqrt x ^ 2) ^ 3 := by ring
          _ = x ^ 3 := by rw [Real.sq_sqrt hx0.le]
      rw [h7]; norm_num
    rw [h5, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)] at hx
    have h8 : C₃ * x ^ 3 ≤ (|C₃| + 1) * x ^ 3 := by gcongr; linarith [le_abs_self C₃]
    have h9 : (|C₃| + 1) * x ^ 3 = x ^ 3 / 64 * (64 * (|C₃| + 1)) := by ring
    linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 h1
  refine ⟨max 4 L₀, le_max_left _ _, fun L hL x hx hlt => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have h2 := hL₀ x (((le_max_right _ _).trans hL).trans hx)
  obtain ⟨j, hj, -, hmin⟩ := nextScale_spec hL1 (C₃ * x ^ 3)
  rw [hj] at hlt ⊢
  rcases j with _ | j
  · simp at hlt
  -- the number before does not have the property
  have h3 : ¬ C₃ * x ^ 3 ≤ Real.exp ((2 ^ j * L) ^ (1 / 100 : ℝ)) := fun h => absurd (hmin j h) (by omega)
  have h4 : 2 ^ j * L < Real.sqrt x / 2 := by
    by_contra h5
    refine h3 (h2.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by positivity) (not_lt.1 h5) (by norm_num))))
  have h6 : 2 ^ (j + 1) * L ≤ Real.sqrt x := by rw [pow_succ]; linarith
  calc (2 ^ (j + 1) * L) ^ 2 ≤ Real.sqrt x ^ 2 := by gcongr
    _ = x := Real.sq_sqrt (by linarith)

/-- The scales of a tower are at most the first one. -/
theorem scales_le {C₃ L : ℝ} (hL : 1 ≤ L) (hstep : ∀ x ≥ L, L < nextScale L (C₃ * x ^ 3) → nextScale L (C₃ * x ^ 3) ^ 2 ≤ x) : ∀ (n : ℕ) (X : ℝ), ∀ σ ∈ scales C₃ L n X, σ ≤ nextScale L X ^ 3
  | 0, _, _, h => by simp [scales] at h
  | n + 1, X, σ, h => by
    unfold scales at h
    split_ifs at h with h1
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h2
      · exact le_rfl
      · have h3 := scales_le hL hstep n _ σ h2
        have hx := le_nextScale hL X
        have hx' := le_nextScale hL (C₃ * nextScale L X ^ 3)
        refine h3.trans (pow_le_pow_left₀ (by linarith) ?_ 3)
        rcases hx'.eq_or_lt with h4 | h4
        · rw [← h4]; exact hx
        · exact (le_self_pow₀ (by linarith) (by norm_num)).trans (hstep _ hx h4)

open Classical in
/-- **The scales of the paper above a threshold are admissible.** -/
theorem adm_scales (C₃ : ℝ) : ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (k n : ℕ) (X : ℝ), nextScale L X ≤ 2 ^ n * L → Adm C₃ (2 ^ k * L) ((scales C₃ L n X).takeWhile fun ρ => decide ((2 ^ k * L) ^ 3 < ρ)) X := by
  obtain ⟨L₀, h4, hstep⟩ := nextScale_sq C₃
  refine ⟨L₀, h4, fun L hL k n => ?_⟩
  have hL1 : 1 ≤ L := by linarith
  have hM : L ≤ 2 ^ k * L := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hnil : ∀ X, nextScale L X ≤ 2 ^ k * L → X ≤ Real.exp ((2 ^ k * L) ^ (1 / 100 : ℝ)) := fun X h =>
    (nextScale_ge hL1 X).trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by linarith [le_nextScale hL1 X]) h (by norm_num)))
  induction n with
  | zero =>
    intro X hX
    rw [pow_zero, one_mul] at hX
    simpa [scales, Adm] using hnil X (hX.trans hM)
  | succ n ih =>
    intro X hX
    by_cases h1 : nextScale L X ≤ L
    · have : scales C₃ L (n + 1) X = [] := by unfold scales; rw [if_pos h1]
      rw [this]; exact hnil X (h1.trans hM)
    · have h2 : scales C₃ L (n + 1) X = nextScale L X ^ 3 :: scales C₃ L n (C₃ * nextScale L X ^ 3) := by
        conv_lhs => unfold scales
        rw [if_neg h1]
      rw [h2]
      have hx := le_nextScale hL1 X
      by_cases h3 : (2 ^ k * L) ^ 3 < nextScale L X ^ 3
      · rw [List.takeWhile_cons_of_pos (by simpa using h3)]
        have hx' := le_nextScale hL1 (C₃ * nextScale L X ^ 3)
        have hsq := hstep L hL (nextScale L X) hx
        refine ⟨?_, fun σ hσ => ?_, ?_, ih _ ?_⟩
        · exact (pow_le_pow_right₀ (hL1.trans hM) (by norm_num)).trans h3.le
        · -- the later scales
          have h5 := (List.takeWhile_sublist _).subset hσ
          have h6 := scales_le hL1 (hstep L hL) n _ σ h5
          have h7 : 0 ≤ σ := by
            have := List.mem_takeWhile_imp hσ
            have h8 : (2 ^ k * L) ^ 3 < σ := by simpa using this
            exact (by positivity : (0 : ℝ) ≤ (2 ^ k * L) ^ 3).trans h8.le
          -- there is a later scale, so the next one is above `L`
          have h8 : L < nextScale L (C₃ * nextScale L X ^ 3) := by
            by_contra h9
            have : scales C₃ L n (C₃ * nextScale L X ^ 3) = [] := by
              cases n with
              | zero => rfl
              | succ n => unfold scales; rw [if_pos (not_lt.1 h9)]
            rw [this] at h5; simp at h5
          calc σ ^ 2 ≤ (nextScale L (C₃ * nextScale L X ^ 3) ^ 3) ^ 2 := pow_le_pow_left₀ h7 h6 2
            _ = (nextScale L (C₃ * nextScale L X ^ 3) ^ 2) ^ 3 := by ring
            _ ≤ nextScale L X ^ 3 := pow_le_pow_left₀ (by positivity) (hsq h8) 3
        · have h5 : (nextScale L X ^ 3) ^ (1 / 300 : ℝ) = nextScale L X ^ (1 / 100 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          rw [h5]; exact nextScale_ge hL1 X
        · -- enough steps are left
          rcases hx'.eq_or_lt with h5 | h5
          · rw [← h5]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
          · have h6 := hsq h5
            have h7 : 2 * nextScale L (C₃ * nextScale L X ^ 3) ≤ nextScale L (C₃ * nextScale L X ^ 3) ^ 2 := by nlinarith
            rw [pow_succ] at hX; linarith
      · rw [List.takeWhile_cons_of_neg (by simpa using h3)]
        refine hnil X ?_
        by_contra h5
        exact h3 (pow_lt_pow_left₀ (not_le.1 h5) (by positivity) (by norm_num))

/-- **The upper part of the tower for late times is admissible.** -/
theorem adm_upper (P : CalcParam) (C₃ : ℝ) : ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ k : ℕ, ∀ᶠ t : ℝ in atTop, Adm C₃ (2 ^ k * L) (upper P C₃ L k t) (4 * t ^ (1 + P.δ)) := by
  obtain ⟨L₀, h4, h⟩ := adm_scales C₃
  refine ⟨L₀, h4, fun L hL k => ?_⟩
  have hL1 : 1 ≤ L := by linarith
  -- `4 t^{1+δ} ≤ exp ((2^n L)^{1/100})` for `n = ⌈t⌉ + 1`
  have h1 : ∀ᶠ t : ℝ in atTop, 4 * t ^ (1 + P.δ) ≤ Real.exp (t ^ (1 / 100 : ℝ)) := by
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (100 * (1 + P.δ)) 1 one_pos).comp (tendsto_rpow_atTop (y := (1 / 100 : ℝ)) (by norm_num))
    filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)), eventually_gt_atTop 0] with t ht ht0
    simp only [Function.comp_apply] at ht
    rw [← Real.rpow_mul ht0.le, show (1 / 100 : ℝ) * (100 * (1 + P.δ)) = 1 + P.δ by ring, neg_mul, one_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)] at ht
    linarith
  filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
  refine h L hL k _ _ ?_
  obtain ⟨j, hj, -, hmin⟩ := nextScale_spec hL1 (4 * t ^ (1 + P.δ))
  rw [hj]
  gcongr
  · exact one_le_two
  · refine hmin _ (ht.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by linarith) ?_ (by norm_num))))
    have h5 : t ≤ (⌈t⌉₊ + 1 : ℕ) := (Nat.le_ceil t).trans (by push_cast; linarith)
    have h6 : ((⌈t⌉₊ + 1 : ℕ) : ℝ) ≤ 2 ^ (⌈t⌉₊ + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h5.trans (h6.trans (le_mul_of_one_le_right (by positivity) hL1))

end IsingCompleteness.Fin6
