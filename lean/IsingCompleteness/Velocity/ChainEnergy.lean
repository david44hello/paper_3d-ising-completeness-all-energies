-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainDefs
public import IsingCompleteness.Slow.FibersSpec

/-!
# Energies of product vectors and of the factors of a vector

1. Vectors with energies at most `y` form a closed subspace, and `y` may be replaced by all `y' > y`.
2. A product vector has at most the sum of the energies of its factors.
3. If a vector is orthogonal to the vacuum in each of its `k` factors and has a total energy of at most `y`, every factor has an energy of at most `y - (k - 1) m`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Self-adjoint operators -/

section gen
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X}

lemma energies_mono {s s' : Set ℝ} {v : X} (h : EnergiesIn A s v) (hs : s ⊆ s') : EnergiesIn A s' v := fun g hg h0 => h g hg fun E hE => h0 E (hs hE)

lemma energies_zero (A : X →L[ℂ] X) (s : Set ℝ) : EnergiesIn A s (0 : X) := fun _ _ _ => map_zero _

lemma energies_isClosed (A : X →L[ℂ] X) (s : Set ℝ) : IsClosed {v : X | EnergiesIn A s v} := by
  simp only [EnergiesIn, Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (cfc g A).continuous continuous_const

lemma energies_commute {B : X →L[ℂ] X} (h : Commute A B) {s : Set ℝ} {v : X} (hv : EnergiesIn A s v) : EnergiesIn A s (B v) := fun g hg h0 => by
  have h1 : cfc g A * B = B * cfc g A := h.cfc_real g
  have h2 := congrArg (fun L : X →L[ℂ] X => L v) h1
  change cfc g A (B v) = B (cfc g A v) at h2
  rw [h2, hv g hg h0, map_zero]

/-- The inverse of `e^{-H}`, cut off above the energy `y`. -/
noncomputable def rinv (y x : ℝ) : ℝ := (max x (Real.exp (-y)))⁻¹

lemma continuous_rinv (y : ℝ) : Continuous (rinv y) := (continuous_id.max continuous_const).inv₀ fun _ => (lt_max_of_lt_right (Real.exp_pos _)).ne'

lemma norm_rinv_le (y : ℝ) : ‖cfc (rinv y) A‖ ≤ Real.exp y := by
  refine norm_cfc_le (Real.exp_pos _).le fun x _ => ?_
  have h1 : 0 < max x (Real.exp (-y)) := lt_max_of_lt_right (Real.exp_pos _)
  rw [rinv, Real.norm_of_nonneg (inv_pos.2 h1).le, inv_le_comm₀ h1 (Real.exp_pos _), ← Real.exp_neg]
  exact le_max_right _ _

/-- On vectors with energies at most `y` the operator `e^{-H}` has an inverse of norm at most `e^y`. -/
lemma rinv_apply (hA : IsSelfAdjoint A) {y : ℝ} {v : X} (hv : EnergiesIn A (Set.Iic y) v) : cfc (rinv y) A (A v) = v := by
  have h1 : cfc (fun x => rinv y x * x - 1) A = cfc (rinv y) A * A - 1 := by
    rw [cfc_sub (fun x => rinv y x * x) (fun _ => 1) A ((continuous_rinv y).mul continuous_id).continuousOn continuous_const.continuousOn, cfc_mul (rinv y) (fun x => x) A (continuous_rinv y).continuousOn continuous_id.continuousOn,
      cfc_id' ℝ A, cfc_const_one ℝ A]
  have h2 := hv (fun x => rinv y x * x - 1) (((continuous_rinv y).mul continuous_id).sub continuous_const) fun E hE => by
    have h3 : Real.exp (-y) ≤ Real.exp (-E) := Real.exp_le_exp.2 (neg_le_neg hE)
    rw [rinv, max_eq_left h3, inv_mul_cancel₀ (Real.exp_pos _).ne', sub_self]
  rw [h1] at h2
  exact sub_eq_zero.1 h2

/-- `‖e^{-H} v‖ ≥ e^{-y} ‖v‖` for energies at most `y`. -/
lemma energies_lower (hA : IsSelfAdjoint A) {y : ℝ} {v : X} (hv : EnergiesIn A (Set.Iic y) v) : Real.exp (-y) * ‖v‖ ≤ ‖A v‖ := by
  have h1 := (cfc (rinv y) A).le_opNorm (A v)
  rw [rinv_apply hA hv] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (norm_rinv_le y) (norm_nonneg _))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h2

/-- A bound for all energies `y' > y` is a bound for the energy `y`. -/
lemma energies_of_gt (hA : IsSelfAdjoint A) {y : ℝ} {v : X} (h : ∀ y' > y, EnergiesIn A (Set.Iic y') v) : EnergiesIn A (Set.Iic y) v := by
  intro g hg h0
  set R : ℝ := ‖A‖ * ‖(1 : X →L[ℂ] X)‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have huc := (isCompact_Icc (a := -R) (b := R + 1)).uniformContinuousOn_of_continuous hg.continuousOn
  have key : ∀ e : ℝ, 0 < e → ‖cfc g A v‖ ≤ e * ‖v‖ := by
    intro e he
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 huc e he
    -- a small shift
    have hcont : Tendsto (fun y' : ℝ => Real.exp (-y) - Real.exp (-y')) (nhdsWithin y (Set.Ioi y)) (nhds (Real.exp (-y) - Real.exp (-y))) :=
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).tendsto y).mono_left nhdsWithin_le_nhds
    rw [sub_self] at hcont
    obtain ⟨y', hy1, hy2⟩ := ((hcont.eventually (gt_mem_nhds (lt_min hd one_pos))).and self_mem_nhdsWithin).exists
    have hy3 : y < y' := hy2
    set s : ℝ := Real.exp (-y) - Real.exp (-y') with hs
    have hs0 : 0 < s := sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg hy3))
    have h1 : cfc (fun x => g (x + s)) A v = 0 := by
      refine h y' hy3 _ (hg.comp (continuous_id.add continuous_const)) fun E hE => ?_
      have hE' : E ≤ y' := hE
      have e1 : Real.exp (-y) ≤ Real.exp (-E) + s := by
        have := Real.exp_le_exp.2 (neg_le_neg hE')
        rw [hs]; linarith
      have e2 : 0 < Real.exp (-E) + s := (Real.exp_pos _).trans_le e1
      have e3 := h0 (-Real.log (Real.exp (-E) + s)) (by
        have := (Real.le_log_iff_exp_le e2).2 e1
        exact neg_le.1 this)
      rwa [neg_neg, Real.exp_log e2] at e3
    have h2 : cfc g A v = (cfc (fun x => g x - g (x + s)) A) v := by
      rw [cfc_sub g (fun x => g (x + s)) A hg.continuousOn (hg.comp (continuous_id.add continuous_const)).continuousOn, _root_.sub_apply, h1, sub_zero]
    rw [h2]
    refine ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le he.le fun x hx => ?_) v
    have h3 : ‖x‖ ≤ R := spectrum.norm_le_norm_mul_of_mem hx
    rw [Real.norm_eq_abs, abs_le] at h3
    have h4 := hd' x ⟨h3.1, by linarith [h3.2]⟩ (x + s) ⟨by linarith [h3.1], by linarith [h3.2, min_le_right d 1]⟩ (by
      rw [Real.dist_eq, show x - (x + s) = -s by ring, abs_neg, abs_of_pos hs0]
      exact hy1.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact h4.le
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun e he => ?_
  have h1 := key (e / (‖v‖ + 1)) (by positivity)
  rw [zero_add]
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

/-- **A criterion for the energies**: if `v = e^{-nH} v_n` with `‖v_n‖ ≤ C e^{n y}` for all `n`, the energies of `v` are at most `y`. -/
lemma energies_of_roots (hA : IsSelfAdjoint A) (hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x) {y C : ℝ} {v : X} (h : ∀ n : ℕ, ∃ w : X, (A ^ n) w = v ∧ ‖w‖ ≤ C * Real.exp (n * y)) : EnergiesIn A (Set.Iic y) v := by
  refine energies_of_gt hA fun y' hy' g hg h0 => ?_
  set R : ℝ := ‖A‖ * ‖(1 : X →L[ℂ] X)‖ with hR
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨by rw [hR]; simp only [Left.neg_nonpos_iff]; positivity, by rw [hR]; positivity⟩)
  have key : ∀ n : ℕ, ‖cfc g A v‖ ≤ G * C * Real.exp (-(n * (y' - y))) := by
    intro n
    obtain ⟨w, hw, hwn⟩ := h n
    have h1 : cfc g A v = cfc (fun x => g x * x ^ n) A w := by
      rw [cfc_mul g (fun x => x ^ n) A hg.continuousOn (continuous_pow n).continuousOn, cfc_pow_id (R := ℝ) A n, ← hw]
      rfl
    have h2 : ‖cfc (fun x => g x * x ^ n) A‖ ≤ G * Real.exp (-(n * y')) := by
      refine norm_cfc_le (by positivity) fun x hx => ?_
      have hx0 := hspec x hx
      by_cases hxy : x < Real.exp (-y')
      · have h3 : ‖x‖ ≤ R := spectrum.norm_le_norm_mul_of_mem hx
        rw [Real.norm_eq_abs, abs_le] at h3
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hx0]
        have h4 : Real.exp (-(n * y')) = Real.exp (-y') ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h4]
        exact mul_le_mul (hG x h3) (pow_le_pow_left₀ hx0 hxy.le n) (by positivity) hG0
      · have hx1 : 0 < x := (Real.exp_pos _).trans_le (not_lt.1 hxy)
        have h3 := h0 (-Real.log x) (by
          have := (Real.le_log_iff_exp_le hx1).2 (not_lt.1 hxy)
          exact neg_le.1 this)
        rw [neg_neg, Real.exp_log hx1] at h3
        rw [h3, zero_mul, norm_zero]
        positivity
    rw [h1]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h2 w).trans ((mul_le_mul_of_nonneg_left hwn (by positivity)).trans (le_of_eq ?_))
    have h5 : Real.exp (-(n * (y' - y))) = Real.exp (-(n * y')) * Real.exp (n * y) := by rw [← Real.exp_add]; congr 1; ring
    rw [h5]; ring
  have hlim : Tendsto (fun n : ℕ => G * C * Real.exp (-(n * (y' - y)))) atTop (nhds (G * C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hy')
  rw [mul_zero] at hlim
  exact norm_eq_zero.1 (le_antisymm (ge_of_tendsto' hlim key) (norm_nonneg _))

end gen

/-! ### The tensor product -/

section tensor
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]

lemma stepH_positive : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => Emb.heat_positive T 1 zero_le_one

lemma stepH_selfAdjoint : IsSelfAdjoint (T.stepH ι) := stepH_positive.isSelfAdjoint

lemma stepH_spec (x : ℝ) (hx : x ∈ spectrum ℝ (T.stepH ι)) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 stepH_positive) hx

lemma heat_energies {y : ℝ} {x : T.H} (h : T.spec x {k | y < k.2.2} = 0) : EnergiesIn (T.heat 1) (Set.Iic y) x := fun _ hg h0 => cfc_heat_eq_zero h hg h0

lemma map_pow (A : ι → T.H →L[ℂ] T.H) (n : ℕ) : (HT.map A : T.HH ι →L[ℂ] T.HH ι) ^ n = HT.map fun i => A i ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact HT.map_id.symm
  | succ n ih =>
    simp only [pow_succ]
    rw [ih]
    exact HT.map_comp _ _

lemma norm_pow_apply_le (B : T.H →L[ℂ] T.H) {b : ℝ} (hb : ‖B‖ ≤ b) (n : ℕ) (x : T.H) : ‖(B ^ n) x‖ ≤ b ^ n * ‖x‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ‖B ((B ^ n) x)‖ ≤ _
    refine (B.le_opNorm _).trans ((mul_le_mul hb ih (norm_nonneg _) hb0).trans (le_of_eq ?_))
    rw [pow_succ]; ring

/-- **The energies of a product vector** are at most the sum of the energies of the factors. -/
lemma energies_tp {y : ι → ℝ} {x : ι → T.H} (h : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) : EnergiesIn (T.stepH ι) (Set.Iic (∑ i, y i)) (HT.tp x) := by
  have hs := Fib.heat_selfAdjoint T
  refine energies_of_roots stepH_selfAdjoint stepH_spec (C := ∏ i, ‖x i‖) fun n => ⟨HT.tp fun i => (cfc (rinv (y i)) (T.heat 1) ^ n) (x i), ?_, ?_⟩
  · rw [ScalingLimit.stepH, map_pow, HT.map_tp]
    congr 1
    funext i
    have h1 : Commute (T.heat 1) (cfc (rinv (y i)) (T.heat 1)) := ((Commute.refl (T.heat 1)).cfc_real _).symm
    have h2 : (T.heat 1 ^ n) ((cfc (rinv (y i)) (T.heat 1) ^ n) (x i)) = ((cfc (rinv (y i)) (T.heat 1) * T.heat 1) ^ n) (x i) := by
      rw [← h1.eq, h1.mul_pow]; rfl
    rw [h2]
    have h3 : (cfc (rinv (y i)) (T.heat 1) * T.heat 1) (x i) = x i := rinv_apply hs (heat_energies (h i))
    clear h2
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      change ((cfc (rinv (y i)) (T.heat 1) * T.heat 1) ^ n) ((cfc (rinv (y i)) (T.heat 1) * T.heat 1) (x i)) = x i
      rw [h3, ih]
  · rw [HT.norm_tp, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    refine (norm_pow_apply_le _ (norm_rinv_le (y i)) n (x i)).trans (le_of_eq ?_)
    rw [mul_comm, Real.exp_nat_mul]

/-- The projection to the complement of the vacuum. -/
noncomputable def Qv (T : ScalingLimit S) : T.H →L[ℂ] T.H := ContinuousLinearMap.id ℂ T.H - (innerSL ℂ T.vac).smulRight T.vac

lemma Qv_apply (x : T.H) : Qv T x = x - ⟪T.vac, x⟫_ℂ • T.vac := rfl

lemma vac_Qv (x : T.H) : ⟪T.vac, Qv T x⟫_ℂ = 0 := by
  rw [Qv_apply, inner_sub_right, inner_smul_right, HR.vac_inner, mul_one, sub_self]

lemma occ_eq : T.occ (ι := ι) = HT.map fun _ => Qv T := rfl

/-- The energies above `y` are cut to `y`. -/
noncomputable def low (y x : ℝ) : ℝ := min x (Real.exp (-y))

lemma continuous_low (y : ℝ) : Continuous (low y) := continuous_id.min continuous_const

lemma norm_low_le (y : ℝ) : ‖cfc (low y) (T.heat 1)‖ ≤ Real.exp (-y) := by
  refine norm_cfc_le (Real.exp_pos _).le fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 (Emb.heat_positive T 1 zero_le_one)) hx
  rw [low, Real.norm_of_nonneg (le_min hx0 (Real.exp_pos _).le)]
  exact min_le_right _ _

/-- On the complement of the vacuum the energies are at least `m`. -/
lemma low_Qv : (cfc (low T.m) (T.heat 1)).comp (Qv T) = (T.heat 1).comp (Qv T) := by
  have hs := Fib.heat_selfAdjoint T
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : cfc (fun x => low T.m x - x) (T.heat 1) (Qv T x) = 0 := by
    refine cfc_heat_ae ((continuous_low _).sub continuous_id) ?_
    filter_upwards [ae_gap (vac_Qv x)] with k hk
    rw [low, min_eq_left (Real.exp_le_exp.2 (neg_le_neg hk)), sub_self]
  rw [cfc_sub (low T.m) (fun x => x) (T.heat 1) (continuous_low _).continuousOn continuous_id.continuousOn, cfc_id' ℝ (T.heat 1), _root_.sub_apply] at h1
  exact sub_eq_zero.1 h1

/-- With `k` factors that are orthogonal to the vacuum there is no energy below `k m`. -/
lemma occupied_eq_zero {v : T.HH ι} (hv : T.Occupied v) {y : ℝ} (hE : EnergiesIn (T.stepH ι) (Set.Iic y) v) (hy : y < Fintype.card ι * T.m) : v = 0 := by
  have h1 : T.stepH ι v = HT.map (fun _ => cfc (low T.m) (T.heat 1)) v := by
    have h2 : (T.stepH ι).comp (T.occ (ι := ι)) = (HT.map fun _ : ι => cfc (low T.m) (T.heat 1)).comp (T.occ (ι := ι)) := by
      rw [occ_eq, ScalingLimit.stepH, HT.map_comp, HT.map_comp, low_Qv]
    have h3 := congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2
    change T.stepH ι (T.occ v) = HT.map _ (T.occ v) at h3
    rwa [show T.occ v = v from hv] at h3
  have h4 : ‖T.stepH ι v‖ ≤ Real.exp (-(Fintype.card ι * T.m)) * ‖v‖ := by
    rw [h1]
    refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) v
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_low_le T.m).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring
  have h5 := energies_lower stepH_selfAdjoint hE
  have h6 : Real.exp (-(Fintype.card ι * T.m)) < Real.exp (-y) := Real.exp_lt_exp.2 (neg_lt_neg hy)
  by_contra hne
  have h7 : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith

/-- A continuous cutoff in the variable `e^{-E}`: one for `E ≥ y₂` and zero for `E ≤ y₁`. -/
lemma exists_step {y₁ y₂ : ℝ} (h : y₁ < y₂) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ≤ Real.exp (-y₂), g x = 1) ∧ ∀ x, Real.exp (-y₁) ≤ x → g x = 0 := by
  have h1 : 0 < Real.exp (-y₁) - Real.exp (-y₂) := sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg h))
  refine ⟨fun x => max 0 (min 1 ((Real.exp (-y₁) - x) / (Real.exp (-y₁) - Real.exp (-y₂)))), by fun_prop, fun x hx => ?_, fun x hx => ?_⟩
  · have h2 : 1 ≤ (Real.exp (-y₁) - x) / (Real.exp (-y₁) - Real.exp (-y₂)) := by rw [le_div_iff₀ h1]; linarith
    simp only
    rw [min_eq_left h2, max_eq_right zero_le_one]
  · have h2 : (Real.exp (-y₁) - x) / (Real.exp (-y₁) - Real.exp (-y₂)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    exact max_eq_left ((min_le_right _ _).trans h2)

variable [DecidableEq ι]

/-- **The energies of the factors.** If `v` is orthogonal to the vacuum in each of its factors and the total energy is at most `y < y₂ + (k - 1) m`, then `v` is fixed by the product of an operator `B` whose values have energies at most `y₂` and are orthogonal to the vacuum. -/
theorem energies_factor {v : T.HH ι} (hv : T.Occupied v) {y y₂ : ℝ} (hE : EnergiesIn (T.stepH ι) (Set.Iic y) v) (hy : y < y₂ + (Fintype.card ι - 1) * T.m) :
    ∃ B : T.H →L[ℂ] T.H, (∀ x, T.spec (B x) {k | y₂ < k.2.2} = 0) ∧ (∀ x, ⟪T.vac, B x⟫_ℂ = 0) ∧ HT.map (fun _ : ι => B) v = v := by
  have hs := Fib.heat_selfAdjoint T
  obtain ⟨y₁, hy1, hy2⟩ : ∃ y₁, y < y₁ + (Fintype.card ι - 1) * T.m ∧ y₁ < y₂ :=
    ⟨(y - (Fintype.card ι - 1) * T.m + y₂) / 2, by linarith, by linarith⟩
  obtain ⟨g, hg, hg1, hg0⟩ := exists_step hy2
  set G : T.H →L[ℂ] T.H := cfc g (T.heat 1) with hG
  have hcomm : Commute (T.heat 1) G := ((Commute.refl (T.heat 1)).cfc_real g).symm
  -- one factor
  have hone : ∀ i, HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G) v = 0 := by
    intro i
    set w := HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G) v with hw
    have hwE : EnergiesIn (T.stepH ι) (Set.Iic y) w := by
      refine energies_commute (B := HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G)) ?_ hE
      change (T.stepH ι).comp (HT.map _) = (HT.map _).comp (T.stepH ι)
      rw [ScalingLimit.stepH, HT.map_comp, HT.map_comp]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact hcomm.eq
      · simp only [Function.update_of_ne hj]; rfl
    -- the operators that replace `e^{-H}` in the factors
    let r : ι → T.H →L[ℂ] T.H := Function.update (fun _ : ι => cfc (low T.m) (T.heat 1)) i (cfc (low y₁) (T.heat 1))
    have h1 : T.stepH ι w = HT.map r w := by
      have h2 : ∀ j, (T.heat 1).comp ((Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G j).comp (Qv T)) = (r j).comp ((Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G j).comp (Qv T)) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [r, Function.update_self]
          have h3 : T.heat 1 * G = cfc (low y₁) (T.heat 1) * G := by
            rw [hG, ← cfc_mul (low y₁) g (T.heat 1) (continuous_low _).continuousOn hg.continuousOn]
            nth_rewrite 1 [← cfc_id' ℝ (T.heat 1)]
            rw [← cfc_mul (fun x => x) g (T.heat 1) continuous_id.continuousOn hg.continuousOn]
            congr 1
            funext x
            by_cases hx : Real.exp (-y₁) ≤ x
            · rw [hg0 x hx, mul_zero, mul_zero]
            · rw [low, min_eq_left (not_le.1 hx).le]
          rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
          exact congrArg (fun L : T.H →L[ℂ] T.H => L.comp (Qv T)) h3
        · simp only [r, Function.update_of_ne hj]
          rw [ContinuousLinearMap.id_comp]
          exact low_Qv.symm
      have h4 : w = HT.map (fun j => (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G j).comp (Qv T)) v := by
        rw [← HT.map_comp]
        change w = HT.map _ (T.occ v)
        rw [show T.occ v = v from hv]
      rw [h4]
      change ((T.stepH ι).comp (HT.map _)) v = ((HT.map r).comp (HT.map _)) v
      rw [ScalingLimit.stepH, HT.map_comp, HT.map_comp]
      simp only [h2]
    have h5 : ‖T.stepH ι w‖ ≤ Real.exp (-(y₁ + (Fintype.card ι - 1) * T.m)) * ‖w‖ := by
      rw [h1]
      refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) w
      have h6 : ∀ j, ‖r j‖ ≤ Function.update (fun _ : ι => Real.exp (-T.m)) i (Real.exp (-y₁)) j := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [r, Function.update_self]; exact norm_low_le _
        · simp only [r, Function.update_of_ne hj]; exact norm_low_le _
      refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h6 j).trans (le_of_eq ?_)
      rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have h7 : ((Finset.univ \ {i} : Finset ι).card : ℝ) = Fintype.card ι - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_singleton, Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]
      rw [h7]; ring
    have h8 := energies_lower stepH_selfAdjoint hwE
    have h9 : Real.exp (-(y₁ + (Fintype.card ι - 1) * T.m)) < Real.exp (-y) := Real.exp_lt_exp.2 (neg_lt_neg hy1)
    by_contra hne
    have h10 : 0 < ‖w‖ := norm_pos_iff.2 hne
    nlinarith
  -- all factors
  have hall : ∀ s : Finset ι, HT.map (fun j => if j ∈ s then ContinuousLinearMap.id ℂ T.H - G else ContinuousLinearMap.id ℂ T.H) v = v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false, HT.map_id, ContinuousLinearMap.id_apply]
    | insert i s hi ih =>
      have h1 : HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - G)) v = v := by
        have h2 := HT.map_update_add (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - G) G
        rw [sub_add_cancel, show Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H) = fun _ => ContinuousLinearMap.id ℂ T.H from Function.update_eq_self i _, HT.map_id] at h2
        have h3 : v = HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - G)) v + HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i G) v :=
          congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h2
        rw [hone i, add_zero] at h3
        exact h3.symm
      have h4 : (HT.map (fun j => if j ∈ insert i s then ContinuousLinearMap.id ℂ T.H - G else ContinuousLinearMap.id ℂ T.H) : T.HH ι →L[ℂ] T.HH ι) =
          (HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i (ContinuousLinearMap.id ℂ T.H - G))).comp (HT.map fun j => if j ∈ s then ContinuousLinearMap.id ℂ T.H - G else ContinuousLinearMap.id ℂ T.H) := by
        rw [HT.map_comp]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [Function.update_of_ne hj, Finset.mem_insert, hj]
      rw [h4, ContinuousLinearMap.comp_apply, ih, h1]
  refine ⟨(ContinuousLinearMap.id ℂ T.H - G).comp (Qv T), fun x => ?_, fun x => ?_, ?_⟩
  · refine spec_of_cfc fun g' hg' h0 => ?_
    have h1 : cfc g' (T.heat 1) * (1 - G) = 0 := by
      have h2 : (1 : T.H →L[ℂ] T.H) - G = cfc (fun x => 1 - g x) (T.heat 1) := by
        rw [cfc_sub (fun _ => 1) g (T.heat 1) continuous_const.continuousOn hg.continuousOn, cfc_const_one ℝ (T.heat 1)]
      rw [h2, ← cfc_mul g' (fun x => 1 - g x) (T.heat 1) hg'.continuousOn (continuous_const.sub hg).continuousOn, ← cfc_const_zero ℝ (T.heat 1)]
      congr 1
      funext x
      by_cases hx : x ≤ Real.exp (-y₂)
      · rw [hg1 x hx, sub_self, mul_zero]
      · have hx1 : 0 < x := (Real.exp_pos _).trans (not_le.1 hx)
        have h3 := h0 (-Real.log x) (by
          have := (Real.le_log_iff_exp_le hx1).2 (not_le.1 hx).le
          exact neg_le.1 this)
        rw [neg_neg, Real.exp_log hx1] at h3
        rw [h3, zero_mul]
    exact congrArg (fun L : T.H →L[ℂ] T.H => L (Qv T x)) h1
  · have h1 : IsSelfAdjoint G := cfc_predicate _ _
    have h2 : G T.vac = 0 ∨ ∃ a : ℝ, G T.vac = (a : ℂ) • T.vac := by
      right
      refine ⟨g 1, ?_⟩
      have h3 : cfc (fun x => g x - g 1) (T.heat 1) T.vac = 0 := by
        refine cfc_heat_ae (hg.sub continuous_const) ?_
        rw [spec_vac]
        refine (ae_dirac_iff ?_).2 (by simp)
        exact measurableSet_eq_fun ((hg.measurable.comp (by fun_prop)).sub measurable_const) measurable_const
      rw [cfc_sub g (fun _ => g 1) (T.heat 1) hg.continuousOn continuous_const.continuousOn, cfc_const (R := ℝ) (g 1) (T.heat 1), _root_.sub_apply] at h3
      rw [hG, sub_eq_zero.1 h3, Algebra.algebraMap_eq_smul_one]
      change (g 1) • T.vac = _
      rw [Complex.coe_smul]
    have h4 : ⟪T.vac, G (Qv T x)⟫_ℂ = 0 := by
      have h5 := h1.isSymmetric T.vac (Qv T x)
      change ⟪G T.vac, Qv T x⟫_ℂ = ⟪T.vac, G (Qv T x)⟫_ℂ at h5
      rw [← h5]
      rcases h2 with h2 | ⟨a, h2⟩
      · rw [h2, inner_zero_left]
      · rw [h2, inner_smul_left, vac_Qv, mul_zero]
    change ⟪T.vac, Qv T x - G (Qv T x)⟫_ℂ = 0
    rw [inner_sub_right, vac_Qv, h4, sub_zero]
  · have h1 := hall Finset.univ
    simp only [Finset.mem_univ, if_true] at h1
    have h2 : HT.map (fun _ : ι => (ContinuousLinearMap.id ℂ T.H - G).comp (Qv T)) v = HT.map (fun _ : ι => ContinuousLinearMap.id ℂ T.H - G) (T.occ v) := by
      rw [← HT.map_comp]; rfl
    rw [h2, show T.occ v = v from hv, h1]

end tensor

end IsingCompleteness.VelMain
