-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionKql

/-!
# Functions of a positive contraction `A = e^{-H}`, and vectors of bounded energy
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X}

theorem spec_unit (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {x : ℝ} (hx : x ∈ spectrum ℝ A) : x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) hx, ?_⟩
  have h := spectrum.norm_le_norm_mul_of_mem hx
  have h2 : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (le_abs_self x).trans (h.trans ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

theorem fc_mul {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (v : X) : fc g A (fc h A v) = fc (fun x => g x * h x) A v := by
  have e : fc (fun x => g x * h x) A = fc g A * fc h A := cfc_mul g h A hg.continuousOn hh.continuousOn
  rw [e]
  rfl

theorem fc_sub {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (v : X) : fc (fun x => g x - h x) A v = fc g A v - fc h A v := by
  have e : fc (fun x => g x - h x) A = fc g A - fc h A := cfc_sub g h A hg.continuousOn hh.continuousOn
  rw [e]
  rfl

theorem fc_one (hA : A.IsPositive) (v : X) : fc (fun _ => 1) A v = v := by
  have e : fc (fun _ => (1 : ℝ)) A = 1 := cfc_const_one ℝ A hA.isSelfAdjoint
  rw [e]
  rfl

theorem fc_id (hA : A.IsPositive) : fc (fun x => x) A = A := cfc_id' ℝ A hA.isSelfAdjoint

theorem fc_pow (hA : A.IsPositive) (n : ℕ) : fc (fun x => x ^ n) A = A ^ n := by
  have := cfc_pow_id (R := ℝ) A n hA.isSelfAdjoint
  exact this

theorem fc_symm (g : ℝ → ℝ) (v w : X) : ⟪fc g A v, w⟫_ℂ = ⟪v, fc g A w⟫_ℂ := by
  have h : IsSelfAdjoint (fc g A) := cfc_predicate g A
  exact h.isSymmetric v w

theorem norm_fc_le (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C) (v : X) : ‖fc g A v‖ ≤ C * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_unit_le hA h1 hC hg) v

theorem fc_congr (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {g h : ℝ → ℝ} (hgh : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = h x) : fc g A = fc h A :=
  cfc_congr fun _ hx => hgh _ (spec_unit hA h1 hx)

theorem fc_commute {B : X →L[ℂ] X} (hB : ∀ v, A (B v) = B (A v)) (g : ℝ → ℝ) (v : X) : fc g A (B v) = B (fc g A v) := by
  have h : Commute A B := ContinuousLinearMap.ext hB
  exact congrArg (fun L : X →L[ℂ] X => L v) (Commute.cfc_real h g)

/-- An eigenvector of `A` is an eigenvector of every function of `A`. -/
theorem fc_eigen (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) {x : X} (hx : A x = x) : fc g A x = (g 1 : ℂ) • x := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hδ : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn _ hδ
  have hpx : ∀ q : Polynomial ℝ, fc (fun y => q.eval y) A x = ((q.eval 1 : ℝ) : ℂ) • x := by
    intro q
    have e : fc (fun y => q.eval y) A = Polynomial.aeval A q := cfc_polynomial q A hA.isSelfAdjoint
    rw [e]
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, _root_.add_apply, hp (cfc_polynomial p A hA.isSelfAdjoint), hq (cfc_polynomial q A hA.isSelfAdjoint), Polynomial.eval_add, Complex.ofReal_add, add_smul]
    | monomial n c =>
      have hn : ∀ n : ℕ, (A ^ n) x = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ]; change (A ^ n) (A x) = x; rw [hx, ih]
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Polynomial.eval_monomial, one_pow, mul_one]
      change c • (A ^ n) x = _
      rw [hn, Complex.coe_smul]
  have h2 : ‖fc g A x - fc (fun y => p.eval y) A x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ := by
    rw [← fc_sub hg p.continuous]
    refine norm_fc_le hA h1 hδ.le (fun y hy => ?_) x
    rw [abs_sub_comm]
    exact (hp y hy).le
  have h3 : ‖((p.eval 1 : ℝ) : ℂ) • x - (g 1 : ℂ) • x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ := by
    rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hp 1 ⟨zero_le_one, le_rfl⟩).le (norm_nonneg _)
  rw [dist_eq_norm]
  rw [hpx] at h2
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (((p.eval 1 : ℝ) : ℂ) • x) _
    _ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ + ε / (2 * (‖x‖ + 1)) * ‖x‖ := add_le_add h2 h3
    _ = ε * (‖x‖ / (‖x‖ + 1)) := by field_simp; ring
    _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

/-! ### Vectors of bounded energy -/

/-- A function that is one on the energies of `v` acts as the identity. -/
theorem fc_eq_self (hA : A.IsPositive) {s : Set ℝ} {v : X} (hv : EnergiesIn A s v) {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ E ∈ s, g (Real.exp (-E)) = 1) :
    fc g A v = v := by
  have h0 : fc (fun x => g x - 1) A v = 0 := hv _ (hg.sub continuous_const) fun E hE => by rw [h E hE, sub_self]
  rw [fc_sub hg continuous_const, fc_one hA] at h0
  exact sub_eq_zero.1 h0

theorem EnergiesIn.mono {s t : Set ℝ} {v : X} (hv : EnergiesIn A s v) (h : s ⊆ t) : EnergiesIn A t v := fun g hg hz => hv g hg fun E hE => hz E (h hE)

theorem EnergiesIn.map {s : Set ℝ} {v : X} (hv : EnergiesIn A s v) {B : X →L[ℂ] X} (hB : ∀ v, A (B v) = B (A v)) : EnergiesIn A s (B v) := by
  intro g hg hz
  have h := fc_commute hB g v
  have h1 : fc g A v = 0 := hv g hg hz
  rw [h1, map_zero] at h
  exact h

/-- The image of a function that vanishes outside of the energies `s`. -/
theorem energiesIn_fc (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {s : Set ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (hz : ∀ E, 0 ≤ E → E ∉ s → g (Real.exp (-E)) = 0) (v : X) :
    EnergiesIn A s (fc g A v) := by
  intro f hf hfz
  change Mot.fc f A (Mot.fc g A v) = 0
  rw [fc_mul hf hg]
  have h : Mot.fc (fun x => f x * g x) A = Mot.fc (fun _ => 0) A := by
    refine fc_congr hA h1 fun x hx => ?_
    rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2, h0, mul_zero]
    · have h3 : Real.exp (-(-Real.log x)) = x := by rw [neg_neg, Real.exp_log h2]
      by_cases h4 : -Real.log x ∈ s
      · have := hfz _ h4
        rw [h3] at this
        rw [this, zero_mul]
      · have := hz _ (by linarith [Real.log_nonpos hx.1 hx.2]) h4
        rw [h3] at this
        rw [this, mul_zero]
  rw [h]
  have e : Mot.fc (fun _ => (0 : ℝ)) A = 0 := cfc_const_zero ℝ A
  rw [e]
  rfl

/-- `v = A^n w` with `‖w‖ ≤ e^{n Y} ‖v‖` for a vector of energies at most `Y`. -/
theorem exists_pow (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {Y : ℝ} {v : X} (hv : EnergiesIn A (Set.Iic Y) v) (n : ℕ) :
    ∃ w, (A ^ n) w = v ∧ ‖w‖ ≤ Real.exp (n * Y) * ‖v‖ := by
  have hp : ∀ x : ℝ, 0 < max x (Real.exp (-Y)) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  have hc : Continuous fun x : ℝ => ((max x (Real.exp (-Y))) ^ n)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (pow_pos (hp x) n).ne'
  refine ⟨Mot.fc (fun x => ((max x (Real.exp (-Y))) ^ n)⁻¹) A v, ?_, ?_⟩
  · rw [← fc_pow hA n, fc_mul (by fun_prop) hc]
    refine fc_eq_self hA hv ((continuous_pow n).mul hc) fun E hE => ?_
    have h2 : max (Real.exp (-E)) (Real.exp (-Y)) = Real.exp (-E) := max_eq_left (Real.exp_le_exp.2 (neg_le_neg hE))
    rw [h2, mul_inv_cancel₀ (pow_pos (Real.exp_pos _) n).ne']
  · refine norm_fc_le hA h1 (Real.exp_pos _).le (fun x _ => ?_) v
    rw [abs_of_pos (inv_pos.2 (pow_pos (hp x) n)), show Real.exp (n * Y) = ((Real.exp (-Y)) ^ n)⁻¹ by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
    exact inv_anti₀ (pow_pos (Real.exp_pos _) n) (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n)

/-- The energies are at most `Y` if they are at most `Y'` for every `Y' > Y`. -/
theorem energiesIn_of_forall_gt (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {Y : ℝ} {v : X} (hv : ∀ Y' > Y, EnergiesIn A (Set.Iic Y') v) : EnergiesIn A (Set.Iic Y) v := by
  intro g hg hz
  change Mot.fc g A v = 0
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hδ : 0 < ε / (‖v‖ + 1) := by positivity
  have hu : UniformContinuousOn g (Set.Icc 0 (Real.exp 1)) := isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 hu _ hδ
  have hcont : Tendsto (fun d : ℝ => Real.exp d - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous fun d : ℝ => Real.exp d - 1 := by fun_prop
    have h2 := this.tendsto 0
    rw [Real.exp_zero, sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨d, ⟨hd1, hd2⟩, hd0⟩ := (((hcont.eventually_lt_const hη).and (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos)))).and self_mem_nhdsWithin).exists
  have hd0' : (0 : ℝ) < d := hd0
  have hgd : Continuous fun x => g (Real.exp d * x) := by fun_prop
  have h0 : Mot.fc (fun x => g (Real.exp d * x)) A v = 0 := by
    refine hv (Y + d) (by linarith) _ hgd fun E hE => ?_
    rw [← Real.exp_add, show d + -E = -(E - d) by ring]
    exact hz _ (by have : E ≤ Y + d := hE; simp only [Set.mem_Iic]; linarith)
  have e : Mot.fc g A v = Mot.fc (fun x => g x - g (Real.exp d * x)) A v := by rw [fc_sub hg hgd, h0, sub_zero]
  rw [e]
  refine (norm_fc_le hA h1 hδ.le (fun x hx => ?_) v).trans ?_
  · have h3 : (1 : ℝ) ≤ Real.exp d := Real.one_le_exp hd0'.le
    have h4 : Real.exp d ≤ Real.exp 1 := Real.exp_le_exp.2 (le_of_lt hd2)
    refine (hη' x ⟨hx.1, hx.2.trans (h3.trans h4)⟩ (Real.exp d * x) ⟨mul_nonneg (Real.exp_pos _).le hx.1, ?_⟩ ?_).le
    · exact (mul_le_of_le_one_right (Real.exp_pos _).le hx.2).trans h4
    · rw [Real.dist_eq, show x - Real.exp d * x = -((Real.exp d - 1) * x) by ring, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hx.1)]
      exact (mul_le_of_le_one_right (by linarith) hx.2).trans_lt hd1
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]

/-- A vector that is `A^{n q}` of a vector of norm at most `C e^{n p Y}` for all `n` has energies at most `p Y / q`. -/
theorem energiesIn_of_growth (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {Y C : ℝ} {p q : ℕ} (hq : 0 < q) {v : X} (h : ∀ n : ℕ, ∃ w, (A ^ (n * q)) w = v ∧ ‖w‖ ≤ C * Real.exp (n * p * Y)) :
    EnergiesIn A (Set.Iic (p * Y / q)) v := by
  refine energiesIn_of_forall_gt hA h1 fun Y' hY' g hg hz => ?_
  change Mot.fc g A v = 0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hgap : 0 < q * Y' - p * Y := by
    rw [gt_iff_lt, div_lt_iff₀ hq'] at hY'
    linarith
  have hb : ∀ n : ℕ, ‖Mot.fc g A v‖ ≤ M * C * Real.exp (-(q * Y' - p * Y)) ^ n := fun n => by
    obtain ⟨w, hw, hwn⟩ := h n
    rw [← hw, ← fc_pow hA, fc_mul hg (continuous_pow _)]
    refine (norm_fc_le hA h1 (C := M * Real.exp (-(n * q * Y'))) (by positivity) (fun x hx => ?_) w).trans ?_
    · by_cases hx' : Real.exp (-Y') ≤ x
      · have h2 := hz (-Real.log x) (by
          have := Real.log_le_log (Real.exp_pos _) hx'
          rw [Real.log_exp] at this
          simp only [Set.mem_Iic]; linarith)
        rw [neg_neg, Real.exp_log ((Real.exp_pos _).trans_le hx')] at h2
        rw [h2, zero_mul, abs_zero]
        positivity
      · rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
        refine mul_le_mul (hM x hx) ?_ (pow_nonneg hx.1 _) hM0
        calc x ^ (n * q) ≤ Real.exp (-Y') ^ (n * q) := pow_le_pow_left₀ hx.1 (not_le.1 hx').le _
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    · calc M * Real.exp (-(n * q * Y')) * ‖w‖ ≤ M * Real.exp (-(n * q * Y')) * (C * Real.exp (n * p * Y)) := by gcongr
        _ = M * C * (Real.exp (-(n * q * Y')) * Real.exp (n * p * Y)) := by ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
  have hlim : Tendsto (fun n : ℕ => M * C * Real.exp (-(q * Y' - p * Y)) ^ n) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(q * Y' - p * Y))).le (Real.exp_lt_one_iff.2 (by linarith))).const_mul (M * C)
    rwa [mul_zero] at this
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hb)

/-- **The lower edge.** If `A` is at most `e^{-γ}` on a subspace that contains all functions of `A` of `v`, then the energies of `v` are at least `γ'` for `γ' < γ`. -/
theorem energiesIn_Icc (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) {γ γ' Y : ℝ} (hγ : γ' < γ) {v : X} (hv : EnergiesIn A (Set.Iic Y) v)
    (hgap : ∀ g : ℝ → ℝ, Continuous g → ‖A (Mot.fc g A v)‖ ≤ Real.exp (-γ) * ‖Mot.fc g A v‖) : EnergiesIn A (Set.Icc γ' Y) v := by
  by_cases hY : Y < γ'
  · -- then all energies are at least `γ'` and at most `Y`, so the vector vanishes
    have hv0 : v = 0 := by
      obtain ⟨w, hw⟩ : ∃ w : X, w = v := ⟨v, rfl⟩
      have h2 := hgap (fun _ => 1) continuous_const
      rw [fc_one hA] at h2
      obtain ⟨w, hw, hwn⟩ := exists_pow hA h1 hv 1
      have h3 : Real.exp (-Y) * ‖v‖ ≤ ‖A v‖ := by
        have hc : Continuous fun x : ℝ => max (x - Real.exp (-Y)) (0 : ℝ) := by fun_prop
        have e1 : Mot.fc (fun x => max x (Real.exp (-Y))) A v = A v := by
          have h4 : Mot.fc (fun x => max x (Real.exp (-Y)) - x) A v = 0 := by
            refine hv _ (by fun_prop) fun E hE => ?_
            rw [max_eq_left (Real.exp_le_exp.2 (neg_le_neg hE)), sub_self]
          rw [fc_sub (by fun_prop) continuous_id', fc_id hA, sub_eq_zero] at h4
          exact h4
        have hp : ∀ x : ℝ, 0 < max x (Real.exp (-Y)) := fun x => lt_max_of_lt_right (Real.exp_pos _)
        have hi : Continuous fun x : ℝ => (max x (Real.exp (-Y)))⁻¹ := Continuous.inv₀ (by fun_prop) fun x => (hp x).ne'
        have e2 : Mot.fc (fun x => (max x (Real.exp (-Y)))⁻¹) A (A v) = v := by
          rw [← e1, fc_mul hi (by fun_prop)]
          have : (fun x : ℝ => (max x (Real.exp (-Y)))⁻¹ * max x (Real.exp (-Y))) = fun _ => 1 := funext fun x => inv_mul_cancel₀ (hp x).ne'
          rw [this, fc_one hA]
        have e3 := norm_fc_le hA h1 (g := fun x => (max x (Real.exp (-Y)))⁻¹) (C := Real.exp Y) (Real.exp_pos _).le (fun x _ => by
          rw [abs_of_pos (inv_pos.2 (hp x)), show Real.exp Y = (Real.exp (-Y))⁻¹ by rw [Real.exp_neg, inv_inv]]
          exact inv_anti₀ (Real.exp_pos _) (le_max_right _ _)) (A v)
        rw [e2] at e3
        calc Real.exp (-Y) * ‖v‖ ≤ Real.exp (-Y) * (Real.exp Y * ‖A v‖) := by gcongr
          _ = ‖A v‖ := by rw [← mul_assoc, ← Real.exp_add]; simp
      have h5 : Real.exp (-γ) < Real.exp (-Y) := Real.exp_lt_exp.2 (by linarith)
      have h6 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.1 h6
    intro g hg _
    rw [hv0, map_zero]
  push Not at hY
  intro g hg hz
  -- the parts of `g` below and above
  let x₀ := Real.exp (-γ')
  let g₂ : ℝ → ℝ := fun x => g (max x x₀)
  have hg₂ : Continuous g₂ := hg.comp (continuous_id.max continuous_const)
  have hx₀ : g x₀ = 0 := hz γ' ⟨le_rfl, hY⟩
  have e1 : Mot.fc (fun x => g x - g₂ x) A v = 0 := by
    refine hv _ (hg.sub hg₂) fun E hE => ?_
    simp only [g₂]
    by_cases hE' : γ' ≤ E
    · rw [max_eq_right (Real.exp_le_exp.2 (neg_le_neg hE')), hx₀, hz E ⟨hE', hE⟩, sub_self]
    · rw [max_eq_left (Real.exp_le_exp.2 (neg_le_neg (not_le.1 hE').le)), sub_self]
  rw [fc_sub hg hg₂, sub_eq_zero] at e1
  change Mot.fc g A v = 0
  rw [e1]
  set u := Mot.fc g₂ A v with hu
  have h2 := hgap g₂ hg₂
  rw [← hu] at h2
  have h3 : x₀ ^ 2 * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 := by
    let q : ℝ → ℝ := fun x => Real.sqrt (max (x ^ 2 - x₀ ^ 2) 0)
    have hq : Continuous q := by fun_prop
    have h4 : ‖Mot.fc q A u‖ ^ 2 = ‖A u‖ ^ 2 - x₀ ^ 2 * ‖u‖ ^ 2 := by
      have n1 : ∀ (f : ℝ → ℝ), Continuous f → ((‖Mot.fc f A u‖ ^ 2 : ℝ) : ℂ) = ⟪v, Mot.fc (fun x => f x ^ 2 * g₂ x ^ 2) A v⟫_ℂ := fun f hf => by
        have hfg : Continuous fun x => f x * g₂ x := hf.mul hg₂
        have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Mot.fc f A u)
        rw [hu, fc_mul hf hg₂, fc_symm, fc_mul hfg hfg] at this
        rw [hu, fc_mul hf hg₂]
        push_cast
        refine this.symm.trans ?_
        congr 3
        funext x
        ring
      have n2 := n1 q hq
      have n3 := n1 (fun x => x) continuous_id'
      have n4 := n1 (fun _ => 1) continuous_const
      rw [fc_id hA] at n3
      rw [fc_one hA] at n4
      have e5 : Mot.fc (fun x => q x ^ 2 * g₂ x ^ 2) A v = Mot.fc (fun x => x ^ 2 * g₂ x ^ 2) A v - (x₀ ^ 2) • Mot.fc (fun x => (1 : ℝ) ^ 2 * g₂ x ^ 2) A v := by
        have e6 : (x₀ ^ 2) • Mot.fc (fun x => (1 : ℝ) ^ 2 * g₂ x ^ 2) A v = Mot.fc (fun x => x₀ ^ 2 * ((1 : ℝ) ^ 2 * g₂ x ^ 2)) A v := by
          have := cfc_const_mul (R := ℝ) (x₀ ^ 2) (fun x => (1 : ℝ) ^ 2 * g₂ x ^ 2) A (by fun_prop)
          exact (congrArg (fun L => L v) this).symm
        rw [e6, ← fc_sub (by fun_prop) (by fun_prop)]
        refine congrArg (fun L => L v) (fc_congr hA h1 fun x hx => ?_)
        simp only [q]
        rw [Real.sq_sqrt (le_max_right _ _)]
        by_cases hx' : x₀ ≤ x
        · rw [max_eq_left (by nlinarith [Real.exp_pos (-γ')])]; ring
        · have : g₂ x = 0 := by simp only [g₂]; rw [max_eq_right (not_le.1 hx').le, hx₀]
          rw [this]; ring
      rw [e5, inner_sub_right] at n2
      have e7 : ⟪v, (x₀ ^ 2) • Mot.fc (fun x => (1 : ℝ) ^ 2 * g₂ x ^ 2) A v⟫_ℂ = ((x₀ ^ 2 : ℝ) : ℂ) * ⟪v, Mot.fc (fun x => (1 : ℝ) ^ 2 * g₂ x ^ 2) A v⟫_ℂ := by
        rw [← Complex.coe_smul, inner_smul_right]
      rw [e7, ← n3, ← n4] at n2
      exact_mod_cast n2
    nlinarith [sq_nonneg ‖Mot.fc q A u‖]
  have h7 : x₀ * ‖u‖ ≤ ‖A u‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]; exact h3
  have h8 : Real.exp (-γ) < x₀ := Real.exp_lt_exp.2 (by linarith)
  have h9 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.1 h9

end

end IsingCompleteness.Mot
