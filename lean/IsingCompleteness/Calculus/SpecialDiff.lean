-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialRead
public import IsingCompleteness.Slow.FibersBoost

/-!
# First differences of translations and boosts

A vector `e^{-H} g` changes by at most a constant times `|t| ‖g‖` under a translation by `t` of one factor, and by at most a constant times `r |η| ‖g‖` under a boost of one factor with the rapidity `η` about a point `z`, if `g` lives in the ball of radius `r` about `z`.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-! ### Operators in one factor -/

open Classical in
/-- The operator `X` in the factor `i`. -/
noncomputable def atf (T : ScalingLimit S) (i : ι) (X : T.H →L[ℂ] T.H) : T.HH ι →L[ℂ] T.HH ι := HT.map (Function.update (fun _ : ι => ContinuousLinearMap.id ℂ T.H) i X)

lemma atf_comp (i : ι) (X Y : T.H →L[ℂ] T.H) : (atf T i X).comp (atf T i Y) = atf T i (X.comp Y) := by
  classical
  unfold atf
  rw [HT.map_comp]
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]; rfl

lemma atf_comp_apply (i : ι) (X Y : T.H →L[ℂ] T.H) (y : T.HH ι) : atf T i X (atf T i Y y) = atf T i (X.comp Y) y := congrArg (fun A => A y) (atf_comp i X Y)

lemma atf_id (i : ι) : atf T i (ContinuousLinearMap.id ℂ T.H) = ContinuousLinearMap.id ℂ (T.HH ι) := by
  classical
  unfold atf
  rw [Function.update_eq_self_iff.2 rfl]
  exact HT.map_id

lemma atf_norm (i : ι) {X : T.H →L[ℂ] T.H} (hX : ∀ v, ‖X v‖ = ‖v‖) (y : T.HH ι) : ‖atf T i X y‖ = ‖y‖ := by
  classical
  refine HT.norm_map_of_isometry _ (fun j v => ?_) y
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact hX v
  · rw [Function.update_of_ne h]; rfl

/-- **Telescoping**: contractions that act in every factor are compared factor by factor. -/
lemma tele {A B : ι → T.H →L[ℂ] T.H} (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) (y : T.HH ι) : ‖HT.map A y - HT.map B y‖ ≤ ∑ i, ‖atf T i (A i) y - atf T i (B i) y‖ := by
  classical
  let M : Finset ι → T.HH ι →L[ℂ] T.HH ι := fun s => HT.map fun i => if i ∈ s then A i else B i
  have h0 : ∀ s : Finset ι, ‖M s y - M ∅ y‖ ≤ ∑ i ∈ s, ‖atf T i (A i) y - atf T i (B i) y‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      let C : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => if i = a then ContinuousLinearMap.id ℂ T.H else if i ∈ s then A i else B i
      have hC : ‖C‖ ≤ 1 := by
        refine (HT.norm_map_le _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
        split_ifs
        · exact ContinuousLinearMap.norm_id_le
        · exact hA i
        · exact hB i
      have e1 : M (insert a s) = C.comp (atf T a (A a)) := by
        change HT.map _ = (HT.map _).comp (HT.map _)
        rw [HT.map_comp]
        congr 1; funext i
        by_cases h : i = a
        · subst h; rw [if_pos (Finset.mem_insert_self _ _), if_pos rfl, Function.update_self]; rfl
        · rw [Function.update_of_ne h, if_neg h]; simp only [Finset.mem_insert, h, false_or]; rfl
      have e2 : M s = C.comp (atf T a (B a)) := by
        change HT.map _ = (HT.map _).comp (HT.map _)
        rw [HT.map_comp]
        congr 1; funext i
        by_cases h : i = a
        · subst h; rw [if_neg ha, if_pos rfl, Function.update_self]; rfl
        · rw [Function.update_of_ne h, if_neg h]; rfl
      rw [Finset.sum_insert ha]
      calc ‖M (insert a s) y - M ∅ y‖ = ‖C (atf T a (A a) y - atf T a (B a) y) + (M s y - M ∅ y)‖ := by rw [map_sub, e1, e2]; congr 1; simp only [ContinuousLinearMap.comp_apply]; abel
        _ ≤ ‖C (atf T a (A a) y - atf T a (B a) y)‖ + ‖M s y - M ∅ y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (by simpa using C.le_of_opNorm_le hC (atf T a (A a) y - atf T a (B a) y)) ih
  have h1 := h0 Finset.univ
  have e1 : M Finset.univ = HT.map A := by change HT.map _ = _; congr 1; funext i; rw [if_pos (Finset.mem_univ i)]
  have e2 : M ∅ = HT.map B := congrArg HT.map (funext fun i => if_neg (Finset.notMem_empty i))
  rwa [e1, e2] at h1

/-! ### Translations -/

/-- Translations change `e^{-H}` by at most a constant times their size. -/
lemma heat_diff (t : Vec3) : ‖(T.U t).comp (T.heat 1) - T.heat 1‖ ≤ 12 * ‖t‖ := by
  have h1 := (LimB.rep_U T t).comp (LimB.rep_heat T zero_le_one) (by unfold mink; fun_prop) (LimB.measurable_eE _) 1 (fun k _ => by
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le) (fun k hk => LimB.norm_eE_le (by simp) k hk)
  have h2 := h1.sub (LimB.rep_heat T zero_le_one) (LimB.integrable_bdd (T := T) ((by unfold mink; fun_prop : Measurable fun k : Vec3 => Complex.exp (Complex.I * (mink k t : ℝ))).mul (LimB.measurable_eE _)) 1 fun k hk => by
      rw [norm_mul]
      exact mul_le_one₀ (by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le) (norm_nonneg _) (LimB.norm_eE_le (by simp) k hk))
    (LimB.integrable_bdd (T := T) (LimB.measurable_eE _) 1 fun k hk => LimB.norm_eE_le (by simp) k hk)
  have h3 : ‖(T.U t).comp (T.heat 1) - T.heat 1‖ ≤ 4 * (3 * ‖t‖) := by
    refine LimB.opNorm_le_of_quad _ _ (by positivity) fun ψ => ?_
    rw [h2 ψ, ← LimB.spec_univ T ψ]
    refine norm_integral_le_of_norm_le_const ?_
    have hc : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := by rw [ae_iff]; exact T.spec_cone ψ
    filter_upwards [hc] with k hk
    obtain ⟨hE, hp⟩ := hk
    have e1 : Complex.exp (Complex.I * (mink k t : ℝ)) * LimB.eE ((1 : ℝ) : ℂ) k - LimB.eE ((1 : ℝ) : ℂ) k = (Complex.exp (Complex.I * (mink k t : ℝ)) - 1) * LimB.eE ((1 : ℝ) : ℂ) k := by ring
    have e2 : ‖Complex.exp (Complex.I * (mink k t : ℝ)) - 1‖ ≤ 3 * k.2.2 * ‖t‖ := by
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      have a1 : |k.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.2.1]) hE
      have a2 : |k.2.1| ≤ k.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k.1]) hE
      have b1 : |t.1| ≤ ‖t‖ := norm_fst_le t
      have b2 : |t.2.1| ≤ ‖t‖ := (norm_fst_le t.2).trans (norm_snd_le t)
      have b3 : |t.2.2| ≤ ‖t‖ := (norm_snd_le t.2).trans (norm_snd_le t)
      have ht := norm_nonneg t
      have c1 : |k.1 * t.1| ≤ k.2.2 * ‖t‖ := by rw [abs_mul]; gcongr
      have c2 : |k.2.1 * t.2.1| ≤ k.2.2 * ‖t‖ := by rw [abs_mul]; gcongr
      have c3 : |k.2.2 * t.2.2| ≤ k.2.2 * ‖t‖ := by rw [abs_mul, abs_of_nonneg hE]; gcongr
      rw [Real.norm_eq_abs]
      unfold mink
      rw [abs_le] at c1 c2 c3 ⊢
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
    have e3 : ‖LimB.eE ((1 : ℝ) : ℂ) k‖ = Real.exp (-k.2.2) := by rw [LimB.norm_eE]; simp
    have e4 : k.2.2 * Real.exp (-k.2.2) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp k.2.2]
    calc _ = ‖(Complex.exp (Complex.I * (mink k t : ℝ)) - 1) * LimB.eE ((1 : ℝ) : ℂ) k‖ := congrArg _ e1
      _ ≤ 3 * k.2.2 * ‖t‖ * Real.exp (-k.2.2) := by rw [norm_mul, e3]; gcongr
      _ = 3 * ‖t‖ * (k.2.2 * Real.exp (-k.2.2)) := by ring
      _ ≤ 3 * ‖t‖ * 1 := by gcongr
      _ = _ := mul_one _
  linarith

/-- **Translations of one factor.** -/
lemma atf_U_diff (i : ι) (t : Vec3) (g : T.HH ι) : ‖atf T i (T.U t) (T.stepH ι g) - T.stepH ι g‖ ≤ 12 * ‖t‖ * ‖g‖ := by
  classical
  have hheat : ‖T.heat 1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact LimB.norm_heat_le T zero_le_one ψ
  set X := (T.U t).comp (T.heat 1) - T.heat 1 with hX
  have e1 : (atf T i (T.U t)).comp (T.stepH ι) - T.stepH ι = HT.map (Function.update (fun _ : ι => T.heat 1) i X) := by
    have a1 : (atf T i (T.U t)).comp (T.stepH ι) = HT.map (Function.update (fun _ : ι => T.heat 1) i (X + T.heat 1)) := by
      unfold atf ScalingLimit.stepH
      rw [HT.map_comp]
      congr 1; funext j
      by_cases h : j = i
      · subst h; rw [Function.update_self, Function.update_self, hX, sub_add_cancel]
      · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl
    have a2 : T.stepH ι = HT.map (Function.update (fun _ : ι => T.heat 1) i (T.heat 1)) := by
      unfold ScalingLimit.stepH; rw [Function.update_eq_self_iff.2 rfl]
    rw [a1, HT.map_update_add, ← a2, add_sub_cancel_right]
  have e2 : ‖HT.map (Function.update (fun _ : ι => T.heat 1) i X)‖ ≤ 12 * ‖t‖ := by
    refine (HT.norm_map_le _).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => ?_)).trans (heat_diff t)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hheat
  have := (HT.map (Function.update (fun _ : ι => T.heat 1) i X)).le_of_opNorm_le e2 g
  rwa [← e1] at this

lemma atf_U_diff' (i : ι) (t t' : Vec3) (g : T.HH ι) : ‖atf T i (T.U t) (T.stepH ι g) - atf T i (T.U t') (T.stepH ι g)‖ ≤ 12 * ‖t - t'‖ * ‖g‖ := by
  have e1 : T.U t = (T.U t').comp (T.U (t - t')) := by
    ext v; rw [ContinuousLinearMap.comp_apply, ← T.U_add, add_sub_cancel]
  rw [e1, ← atf_comp_apply, ← map_sub, atf_norm i (T.U_norm t')]
  exact atf_U_diff i _ g

/-! ### Boosts -/

/-- The boost in the direction `j` with the rapidity `η` about the point `z`. -/
noncomputable def cbst (T : ScalingLimit S) (j : Fin 2) (z : Plane) (η : ℝ) : T.H →L[ℂ] T.H := (T.U (z.1, z.2, 0)).comp ((T.boost j η).comp (T.U (-z.1, -z.2, 0)))

lemma cbst_norm (j : Fin 2) (z : Plane) (η : ℝ) (v : T.H) : ‖cbst T j z η v‖ = ‖v‖ := by
  unfold cbst; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.U_norm, T.boost_norm, T.U_norm]

lemma cbst_zero (j : Fin 2) (z : Plane) : cbst T j z 0 = ContinuousLinearMap.id ℂ T.H := by
  ext v
  unfold cbst
  rw [T.boost_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply, ← T.U_add]
  have : ((z.1, z.2, 0) : Vec3) + (-z.1, -z.2, 0) = 0 := by ext <;> simp
  rw [this, T.U_zero]

open Classical in
lemma boostH_single (j : Fin 2) (z : ι → Plane) (i : ι) (η : ℝ) : T.boostH j z (fun k => if k = i then η else 0) = atf T i (cbst T j (z i) η) := by
  change HT.map (fun k => cbst T j (z k) (if k = i then η else 0)) = HT.map _
  congr 1; funext k
  by_cases h : k = i
  · subst h; rw [if_pos rfl, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h, cbst_zero]

variable (Em : T.Embedding ω)

/-- **Boosts of one factor** about the centre of the region. -/
theorem boost_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r : ℝ) (j : Fin 2) (i : ι) (η : ℝ) (g : S.KK ω ι) (u : T.HH ι),
    1 ≤ r → S.KE ω (balls z fun _ => r) g = g → Em.emb ι u = KS S ω ι g → ‖atf T i (cbst T j (z i) η) u - u‖ ≤ C * r * |η| * ‖g‖ := by
  classical
  have hm := T.m_pos
  obtain ⟨c₀, C₀, hc₀, -, hcen⟩ := lim_centre Em hIn hω (T.m / 2) (by linarith) (by linarith)
  refine ⟨2 / c₀, by positivity, fun ι _ z r j i η g u hr hg hu => ?_⟩
  have hr0 : 0 < r := by linarith
  set a := c₀ / r with ha
  have ha0 : 0 < a := by positivity
  choose V hV using fun x : ℝ => exists_boostGroup (T := T) (ι := ι) j z fun k => if k = i then x * a else 0
  set W := V 1 with hW
  have hWop : ∀ τ, W.op τ = atf T i (cbst T j (z i) (τ * a)) := fun τ => by
    rw [hW, hV 1 τ, ← boostH_single]; congr 1; funext k; split_ifs <;> simp
  have hVW : ∀ x τ, (V x).op τ = W.op (τ * x) := fun x τ => by
    rw [hV x τ, hWop, ← boostH_single]; congr 1; funext k; split_ifs
    · ring
    · simp
  have hexp : ∀ x : ℝ, x = 1 ∨ x = -1 → ∃ v, W.ExpAt x u v ∧ ‖v‖ ≤ ‖g‖ := by
    intro x hx
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> norm_num
    have hx1 : |x| ≤ 1 := by rcases hx with rfl | rfl <;> simp
    obtain ⟨v, h1, h2, -⟩ := hcen ι z (fun _ => r) (fun k => if k = i then x * a else 0) 1 j (V x) g u one_pos
      (fun k => ⟨hr, hr, by
        split_ifs
        · rw [abs_mul, abs_of_pos ha0, mul_one]; exact mul_le_of_le_one_left ha0.le hx1
        · rw [abs_zero]; positivity⟩) (hV x) (by
        change _ = S.Kheat ω (fun _ => 1) (S.KE ω (balls z fun _ => r) g)
        rw [hg]; exact hu)
    exact ⟨v, Fib.expAt_rescale hx0 (hVW x) h1, h2⟩
  obtain ⟨v₁, e1, b1⟩ := hexp 1 (Or.inl rfl)
  obtain ⟨v₂, e2, b2⟩ := hexp (-1) (Or.inr rfl)
  have hun : ‖u‖ ≤ ‖g‖ := by rw [← (Em.emb ι).norm_map u, hu]; exact LimB.norm_Kheat_apply_le S _ _
  obtain ⟨F, hFc, hFd, hFb, hFt, -, -, -⟩ := W.expAt_strip 1 ‖g‖ one_pos u v₁ v₂ e1 e2 b1 b2 hun
  have hopen : IsOpen {z : ℂ | |z.re| < 1} := isOpen_lt (by fun_prop) continuous_const
  -- the derivative in the inner strip
  set s : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} with hs
  have hconv : Convex ℝ s := (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).linear_preimage Complex.reLm
  have hsub : ∀ w ∈ s, ∀ z ∈ Metric.ball w (1 / 2), |z.re| < 1 := fun w hw z hz => by
    rw [mem_ball_iff_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - w)).trans_lt hz
    rw [Complex.sub_re, abs_lt] at h1
    rw [abs_lt]
    exact ⟨by linarith [hw.1, h1.1], by linarith [hw.2, h1.2]⟩
  have hsub' : ∀ w ∈ s, ∀ z ∈ Metric.ball w (1 / 4), |z.re| < 1 := fun w hw z hz => hsub w hw z (Metric.ball_subset_ball (by norm_num) hz)
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ F w := fun w hw => (hFd w (hsub w hw w (Metric.mem_ball_self (by norm_num)))).differentiableAt (hopen.mem_nhds (hsub w hw w (Metric.mem_ball_self (by norm_num))))
  have hder : ∀ w ∈ s, ‖deriv F w‖ ≤ ‖g‖ / (1 / 2) := fun w hw => by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ⟨hFd.mono (hsub w hw), ?_⟩ fun z hz => ?_
    · rw [closure_ball _ (by norm_num)]
      refine hFc.mono fun z hz => ?_
      rw [mem_closedBall_iff_norm] at hz
      have h1 := (Complex.abs_re_le_norm (z - w)).trans hz
      rw [Complex.sub_re, abs_le] at h1
      change |z.re| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [hw.1, h1.1], by linarith [hw.2, h1.2]⟩
    · rw [mem_sphere_iff_norm] at hz
      have h1 := (Complex.abs_re_le_norm (z - w)).trans hz.le
      rw [Complex.sub_re, abs_le] at h1
      refine hFb z ?_
      rw [abs_le]
      exact ⟨by linarith [hw.1, h1.1], by linarith [hw.2, h1.2]⟩
  have hmem : ∀ t : ℝ, (t : ℂ) * Complex.I ∈ s := fun t => by simp [hs]
  have h3 := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hder (hmem 0) (hmem (η / a))
  rw [hFt, hFt, hWop, hWop, div_mul_cancel₀ _ ha0.ne', zero_mul, cbst_zero, atf_id] at h3
  refine h3.trans (le_of_eq ?_)
  rw [Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ha0, ha]
  field_simp

end

end IsingCompleteness.Spc
