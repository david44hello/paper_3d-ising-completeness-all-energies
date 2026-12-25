-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalCurve
public import IsingCompleteness.Slow.Split

/-!
# What is needed from the towers, and how it gives Theorem 6.15 and Corollary 6.16

There is ONE base `L` of the scales for all thresholds. `towerK k t` is the part of the tower for the time `t` with the scales above the threshold `2^k L`. So the towers for different `k` are the beginnings of one list, and two of them are never compared by a change of the list:
Lemma 6.11 of the paper is not needed. The last step `S_L` of the paper is left out, the vectors are `w = V u` with the tower `V` above the threshold.

The four steps are the statements `StepCurve` (norms, states, evolution), `StepTotal` (functions of the total energy and momentum), `StepKin` (the virial estimate and slowness) and `StepTight` (the number of the factors, and clusters of a fixed size; Lemmas 6.12 and 6.14 (iv) of the paper).
`towerOutput_of_steps` proves `TowerOutput` from them.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-! ### Slow vectors -/

/-- `u` is slow with the bound `y` of the energies: `IsSlow` with a given `y`. -/
def SlowAt (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (c₀ y : ℝ) (u : T.H) : Prop :=
  ⟪T.vac, u⟫_ℂ = 0 ∧ T.spec u {k | y < k.2.2} = 0 ∧ ∀ ε > 0, ∀ (Z : Cut) (P : CalcParam) (h : P.m = T.m) (c C : ℝ), CutFits Z P c C → 8 * y ≤ P.Y → P.ε₂ ≤ c₀ * c * ε →
    Tendsto (fun t : ℝ => ‖(𝒦 P h).op t (ballReg (4 * t ^ (1 + P.δ))) (Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ)) (T.toFam (T.U (0, 0, -t) u))‖) atTop (nhds 0)

theorem slowAt_of_isSlow {𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P} {c₀ : ℝ} {u : T.H} (h : IsSlow 𝒦 c₀ u) (y₁ : ℝ) : ∃ y ≥ y₁, SlowAt 𝒦 c₀ y u := by
  obtain ⟨h1, y, h2, h3⟩ := h
  refine ⟨max y y₁, le_max_right _ _, h1, measure_mono_null (fun k (hk : max y y₁ < k.2.2) => show y < k.2.2 from (le_max_left _ _).trans_lt hk) h2, fun ε hε Z P hP c C hf hY hε₂ => h3 ε hε Z P hP c C hf ?_ hε₂⟩
  linarith [le_max_left y y₁]

theorem SlowAt.mono {𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P} {c₀ y y' : ℝ} {u : T.H} (h : SlowAt 𝒦 c₀ y u) (hy : y ≤ y') : SlowAt 𝒦 c₀ y' u :=
  ⟨h.1, measure_mono_null (fun _ (hk : y' < _) => lt_of_le_of_lt hy hk) h.2.1, fun ε hε Z P hP c C hf hY hε₂ => h.2.2 ε hε Z P hP c C hf (by linarith) hε₂⟩

theorem SlowAt.smul {𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P} {c₀ y : ℝ} {u : T.H} (h : SlowAt 𝒦 c₀ y u) (a : ℂ) : SlowAt 𝒦 c₀ y (a • u) := by
  refine ⟨by rw [inner_smul_right, h.1, mul_zero], ?_, fun ε hε Z P hP c C hf hY hε₂ => ?_⟩
  · have hm : MeasurableSet {k : Vec3 | y < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
    refine HR.spec_eq_zero T hm ?_
    rw [map_smul, HR.E_eq_zero T hm h.2.1, smul_zero]
  · have h1 := (h.2.2 ε hε Z P hP c C hf hY hε₂).const_mul ‖a‖
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [map_smul, map_smul, map_smul, norm_smul]

/-! ### The towers above a threshold -/

open Classical in
/-- The scales of the tower for the time `t` with the base `L` that lie above the threshold `2^k L`. -/
noncomputable def upper (P : CalcParam) (C₃ L : ℝ) (k : ℕ) (t : ℝ) : List ℝ := (scalesAt P C₃ L t).takeWhile fun ρ => decide ((2 ^ k * L) ^ 3 < ρ)

/-- The tower for the time `t` above the threshold `2^k L`. -/
noncomputable def towerK (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (k : ℕ) (t : ℝ) : Tower T Idx.one := 𝒞.tower Z C₃ (upper P C₃ L k t) Idx.one (ballReg (4 * t ^ (1 + P.δ)))

/-- The curve `s ↦ V e^{-isH} u`. -/
noncomputable def curveK (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (k : ℕ) (t : ℝ) (u : T.Fam Idx.one) (s : ℝ) : T.Fam (towerK 𝒞 Z C₃ L k t).J := (towerK 𝒞 Z C₃ L k t).map (T.evolF Idx.one s u)

/-- The vectors whose evolution consists of localized states at all late times. -/
def Late (Em : T.Embedding ω) (P : CalcParam) (u : T.Fam Idx.one) : Prop :=
  ‖u‖ ≤ 1 ∧ ∃ c' > 0, ∃ t₁ : ℝ, ∀ t ≥ t₁, ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∃ u'' : T.Fam Idx.one, IsState Em c' t (P.Y / 4) 2 (ballReg (2 * t ^ (1 + P.δ))) u'' ∧ ‖T.evolF Idx.one s u - u''‖ ≤ Real.exp (-(t ^ (P.δ / 5)))

/-- The vector of a family with one component and one factor. -/
noncomputable def vec (u : T.Fam Idx.one) : T.H := HT.unique (ι := Unit) (E := fun _ => T.H) (u ())

/-- The bound for the number of the factors. -/
noncomputable def maxF (P : CalcParam) : ℕ := ⌈P.Y / P.m⌉₊

/-! ### The four steps -/

/-- **Step 1: norms, states and the evolution in time.** -/
def StepCurve (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) : Prop :=
  ∃ D a : ℝ, 0 ≤ D ∧ 0 < a ∧ ∀ (k : ℕ) (u : T.Fam Idx.one), Late Em P u → ∀ᶠ t in atTop, ‖(towerK 𝒞 Z C₃ L k t).map‖ ≤ 2 ∧ ∀ s ∈ Set.Icc 0 t,
    (∃ w', ‖curveK 𝒞 Z C₃ L k t u s - w'‖ ≤ D * (2 ^ k * L) ^ (-a) ∧ RegFam P.Y (maxF P) w') ∧ ‖T.evolF _ 1 (curveK 𝒞 Z C₃ L k t u s) - curveK 𝒞 Z C₃ L k t u (s + 1)‖ ≤ D * (2 ^ k * L) ^ (-a)

/-- **Step 2: functions of the total mass** do not change. -/
def StepTotal (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) : Prop :=
  ∀ (g : ℝ → ℝ) (hG : ∀ k, 𝓢(Fin k → Vec3, ℂ)), ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ k, ∀ κ ∈ goods k T.m P.Y, hat (hG k) κ = (g (mass (∑ j, κ j)) : ℂ)) →
    ∃ D a : ℝ, 0 ≤ D ∧ 0 < a ∧ ∀ (k : ℕ) (u : T.Fam Idx.one), Late Em P u → ∀ᶠ t in atTop, ∀ s ∈ Set.Icc 0 t,
      |qf (famOp T _ (maxF P) hG) (curveK 𝒞 Z C₃ L k t u s) - ∫ κ, g (mass κ) ∂(T.spec (vec u))| ≤ D * (2 ^ k * L) ^ (-a)

/-- **Step 3: the kinetic energy of the factors relative to each other is small** in the mean, for slow vectors. -/
def StepKin (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (c₀ y : ℝ) (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) : Prop :=
  ∀ (hK : ∀ k, 𝓢(Fin k → Vec3, ℂ)), (∀ k, ∀ κ ∈ goods k T.m P.Y, hat (hK k) κ = (kinF κ : ℂ)) → ∀ ε > 0, ∃ k₂ : ℕ, ∀ k ≥ k₂, ∃ η > 0, ∀ u : T.H, SlowAt 𝒦 c₀ y u → ‖u‖ ≤ 1 → ∀ u' : T.Fam Idx.one, Late Em P u' →
    ‖T.toFam u - u'‖ ≤ η → ∀ᶠ t in atTop, (mean t fun s => qf (famOp T _ (maxF P) hK) (curveK 𝒞 Z C₃ L k t u' s)) ≤ ε

/-- **Step 4: the number of the factors, and clusters of a fixed size.** `k'` is a threshold from which on the number of the factors changes little. There is one operator with compact fibers for all larger thresholds `k`. -/
def StepTight (X : Wigner T) (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε > 0, ∃ k₃ : ℕ, ∀ k' ≥ k₃, ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
    ∀ k ≥ k', ∀ u : T.Fam Idx.one, Late Em P u → ∀ᶠ τ in atTop, ∀ s ∈ Set.Icc 0 τ,
      numF (maxF P) (curveK 𝒞 Z C₃ L k τ u s) ≤ numF (maxF P) (curveK 𝒞 Z C₃ L k' τ u s) + ε ∧
      (∀ D : Finset ℝ, qf ((factorRep T _ (maxF P)).Φ (offMass T D)) (curveK 𝒞 Z C₃ L k τ u s) ≤
        C₁ * Real.sqrt (qf ((factorRep T _ (maxF P)).Φ (cutOp X ht hb D)) (curveK 𝒞 Z C₃ L k τ u s)) +
          C₁ * Real.sqrt (numF (maxF P) (curveK 𝒞 Z C₃ L k' τ u s) - numF (maxF P) (curveK 𝒞 Z C₃ L k τ u s) + ε) + ε) ∧
      qf (cardProj T _ 1) (curveK 𝒞 Z C₃ L k τ u s) ≤ C₁ * Real.sqrt ‖⟪ev T s (vec u), fibOp X ht hb (ev T s (vec u))⟫_ℂ‖ +
        C₁ * Real.sqrt (numF (maxF P) (curveK 𝒞 Z C₃ L k' τ u s) - numF (maxF P) (curveK 𝒞 Z C₃ L k τ u s) + ε) + ε

/-- Late vectors are dense among the vectors with bounded energies. -/
def StepLate (Em : T.Embedding ω) (P : CalcParam) (y : ℝ) : Prop := ∀ u : T.H, ⟪T.vac, u⟫_ℂ = 0 → T.spec u {k | y < k.2.2} = 0 → ‖u‖ ≤ 1 → ∀ ε > 0, ∃ u' : T.Fam Idx.one, Late Em P u' ∧ ‖T.toFam u - u'‖ ≤ ε

/-! ### Families with one component and one factor -/

theorem one_eq_single (u : T.Fam Idx.one) : u = T.famSingle Idx.one () (u ()) := by
  classical
  refine lp.ext (funext fun w => ?_)
  have hw : w = () := Subsingleton.elim (α := Unit) w ()
  subst hw
  exact (lp.single_apply_self (E := fun w : Idx.one.W => T.HH (Idx.one.ι w)) 2 () (u ())).symm

theorem toFam_vec (u : T.Fam Idx.one) : T.toFam (vec u) = u := by
  conv_rhs => rw [one_eq_single u]
  exact congrArg (T.famSingle Idx.one ()) (LinearIsometryEquiv.symm_apply_apply (HT.unique (ι := Unit) (E := fun _ => T.H)) (u ()))

theorem norm_vec (u : T.Fam Idx.one) : ‖vec u‖ = ‖u‖ := by rw [← T.toFam.norm_map (vec u), toFam_vec]

theorem unique_map (B : T.H →L[ℂ] T.H) (v : T.HH Unit) : HT.unique (ι := Unit) (E := fun _ => T.H) (HT.map (fun _ : Unit => B) v) = B (HT.unique (ι := Unit) (E := fun _ => T.H) v) := by
  let U := (HT.unique (ι := Unit) (E := fun _ => T.H)).toContinuousLinearEquiv.toContinuousLinearMap
  have h : U.comp (HT.map fun _ : Unit => B) = B.comp U := HT.ext_clm fun x => by
    change HT.unique (ι := Unit) (E := fun _ => T.H) (HT.map (fun _ : Unit => B) (HT.tp x)) = B (HT.unique (ι := Unit) (E := fun _ => T.H) (HT.tp x))
    rw [HT.map_tp, HT.unique_tp, HT.unique_tp]
  exact congrArg (fun L : T.HH Unit →L[ℂ] T.H => L v) h

theorem vec_evolF (s : ℝ) (u : T.Fam Idx.one) : vec (T.evolF Idx.one s u) = ev T s (vec u) :=
  (congrArg (HT.unique (ι := Unit) (E := fun _ => T.H)) ((evolF_apply Idx.one s u ()).trans (congrArg (fun A : T.HH Unit →L[ℂ] T.HH Unit => A (u ())) (evol_eq (ι := Unit) s)))).trans (unique_map (ev T s) (u ()))

theorem evolF_toFam (s : ℝ) (u : T.H) : T.evolF Idx.one s (T.toFam u) = T.toFam (ev T s u) := by
  have h : vec (T.toFam u) = u := T.toFam.injective (toFam_vec _)
  rw [← toFam_vec (T.evolF Idx.one s (T.toFam u)), vec_evolF, h]

theorem ev_continuous (x : T.H) : Continuous fun s => ev T s x := by
  refine (T.U_cont x).comp ?_
  unfold tm; fun_prop

theorem curveK_continuous (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (k : ℕ) (t : ℝ) (u : T.Fam Idx.one) : Continuous (curveK 𝒞 Z C₃ L k t u) := by
  have h : ∀ s, T.evolF Idx.one s u = T.toFam (ev T s (vec u)) := fun s => by rw [← evolF_toFam, toFam_vec]
  unfold curveK
  simp only [h]
  exact (ContinuousLinearMap.continuous _).comp (T.toFam.continuous.comp (ev_continuous _))

/-- The mean of a function of the mass changes little if the vector changes little. -/
theorem spec_mean_diff {g : ℝ → ℝ} (hg : Continuous g) (h01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (u v : T.H) : |∫ κ, g (mass κ) ∂(T.spec u) - ∫ κ, g (mass κ) ∂(T.spec v)| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hc : Continuous fun κ => g (mass κ) := hg.comp HR.continuous_mass
  have hi : ∀ u : T.H, Integrable (fun κ => g (mass κ)) (T.spec u) := fun u => by
    haveI := T.spec_finite u
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun κ => by rw [Real.norm_of_nonneg (h01 _).1]; exact (h01 _).2)
  -- the integral over the levels
  have h1 : ∀ u : T.H, ∫ κ, g (mass κ) ∂(T.spec u) = ∫ s in (0 : ℝ)..1, (T.spec u).real {κ | s < g (mass κ)} := fun u => by
    rw [(hi u).integral_eq_integral_meas_lt (Eventually.of_forall fun κ => (h01 _).1), intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.mem_Ioi.2 hs.1)]
    · rw [Set.indicator_of_notMem hs]
      by_cases hs' : s ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs']
        have : {κ | s < g (mass κ)} = ∅ := Set.eq_empty_of_forall_notMem fun κ hκ => hs ⟨hs', (le_of_lt hκ).trans (h01 _).2⟩
        rw [this, measureReal_empty]
      · rw [Set.indicator_of_notMem hs']
  have hmeas : ∀ s, MeasurableSet {κ | s < g (mass κ)} := fun s => measurableSet_lt measurable_const hc.measurable
  have hint : ∀ u : T.H, IntervalIntegrable (fun s => (T.spec u).real {κ | s < g (mass κ)}) volume 0 1 := fun u => by
    haveI := T.spec_finite u
    have hanti : Antitone fun s => (T.spec u).real {κ | s < g (mass κ)} := fun s s' hs => measureReal_mono fun κ (hκ : s' < _) => lt_of_le_of_lt hs hκ
    exact hanti.intervalIntegrable
  rw [h1, h1, ← intervalIntegral.integral_sub (hint u) (hint v)]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := (‖u‖ + ‖v‖) * ‖u - v‖) (f := fun s => (T.spec u).real {κ | s < g (mass κ)} - (T.spec v).real {κ | s < g (mass κ)}) fun s _ => by
    rw [← HR.norm_E_sq T (hmeas s), ← HR.norm_E_sq T (hmeas s), Real.norm_eq_abs, sq_sub_sq, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [abs_of_nonneg (by positivity)]; exact add_le_add (HR.norm_E_le T (hmeas s) u) (HR.norm_E_le T (hmeas s) v)
    · refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]; exact HR.norm_E_le T (hmeas s) _
  simpa using h2

/-! ### The tower output from the four steps -/

/-- `D (2^k L)^{-a}` is small for large `k`. -/
theorem small_threshold {L : ℝ} (hL : 1 ≤ L) (D : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ᶠ k : ℕ in atTop, D * (2 ^ k * L) ^ (-a) ≤ b := by
  have h6 : Tendsto (fun k : ℕ => D * ((2 : ℝ) ^ k * L) ^ (-a)) atTop (nhds (D * 0)) :=
    ((tendsto_rpow_neg_atTop ha).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith))).const_mul D
  rw [mul_zero] at h6
  exact h6.eventually (ge_mem_nhds hb)

/-- **The assembly.** The limits are taken along ultrafilters: first the time, then the vectors `u n`. -/
theorem towerOutput_of_steps (X : Wigner T) (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (c₀ y : ℝ) (𝒞 : Calculus Em P) (Z : Cut) (C₃ L : ℝ) (hL : 1 ≤ L) (h1 : StepCurve 𝒞 Z C₃ L) (h2 : StepTotal 𝒞 Z C₃ L) (h3 : StepKin 𝒦 c₀ y 𝒞 Z C₃ L)
    (h4 : StepTight X 𝒞 Z C₃ L) (h5 : StepLate Em P y) (u : ℕ → T.H) (hu : ∀ n, ‖u n‖ ≤ 1) (hslow : ∀ n, SlowAt 𝒦 c₀ y (u n)) :
    ∃ (𝒰 : Ultrafilter ℕ) (C₁ : ℝ), (𝒰 : Filter ℕ) ≤ atTop ∧ 0 ≤ C₁ ∧ TowerOutput X 𝒰 u P.Y (maxF P) C₁ (Fading X u) := by
  classical
  obtain ⟨C₁, hC₁, h4⟩ := h4
  obtain ⟨D₁, a₁, hD₁, ha₁, h1⟩ := h1
  choose u' hu' huu' using fun n => h5 (u n) (hslow n).1 (hslow n).2.1 (hu n) (1 / ((n : ℝ) + 1)) (by positivity)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  let 𝒱 : Ultrafilter ℝ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h𝒱 : (𝒱 : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = maxF P := ⟨_, rfl⟩
  rw [← hk₀]
  simp only [← hk₀] at h1 h4
  -- the curves and the numbers of the factors
  have hnorm : ∀ k n, ∀ᶠ t in atTop, ∀ s, ‖curveK 𝒞 Z C₃ L k t (u' n) s‖ ≤ 2 := fun k n => by
    filter_upwards [h1 k (u' n) (hu' n)] with t ht s
    calc _ ≤ ‖(towerK 𝒞 Z C₃ L k t).map‖ * ‖T.evolF Idx.one s (u' n)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * 1 := by gcongr; exacts [ht.1, by rw [evolF_norm]; exact (hu' n).1]
      _ = 2 := mul_one _
  have hcn : ∀ k t n, Continuous fun s => numF k₀ (curveK 𝒞 Z C₃ L k t (u' n) s) := fun k t n => numF_continuous k₀ (curveK_continuous 𝒞 Z C₃ L k t (u' n))
  have hlim1 : ∀ k n, ∃ x ∈ Set.Icc (0 : ℝ) (4 * k₀), Tendsto (fun t => mean t fun s => numF k₀ (curveK 𝒞 Z C₃ L k t (u' n) s)) 𝒱 (nhds x) := fun k n => by
    refine exists_ultra_lim 𝒱 (h𝒱 ?_)
    filter_upwards [hnorm k n, eventually_gt_atTop 0] with t ht ht0
    refine ⟨mean_nonneg ht0 (hcn k t n) fun s _ => (numF_mem k₀ (ht s)).1, ?_⟩
    rw [← mean_const ht0 (4 * (k₀ : ℝ))]
    exact mean_mono ht0 (hcn k t n) continuous_const fun s _ => (numF_mem k₀ (ht s)).2
  choose ν hν hνlim using hlim1
  have hlim2 : ∀ k, ∃ x ∈ Set.Icc (0 : ℝ) (4 * k₀), Tendsto (fun n => ν k n) 𝒰 (nhds x) := fun k => exists_ultra_lim 𝒰 (Eventually.of_forall fun n => hν k n)
  choose ν' hν' hν'lim using hlim2
  refine ⟨𝒰, 3 * (C₁ + 1), h𝒰, by positivity, fun ε hε => ?_⟩
  -- the threshold from which on the number of the factors is nearly constant
  obtain ⟨e, he, he1, he2⟩ : ∃ e > 0, e ≤ ε / 16 ∧ 8 * e ≤ (ε / (16 * (C₁ + 1))) ^ 2 := by
    refine ⟨min (ε / 16) ((ε / (16 * (C₁ + 1))) ^ 2 / 8), by positivity, min_le_left _ _, ?_⟩
    linarith [min_le_right (ε / 16) ((ε / (16 * (C₁ + 1))) ^ 2 / 8)]
  obtain ⟨k₃, h4⟩ := h4 e he
  obtain ⟨k', hk', hmin⟩ : ∃ k' ≥ k₃, ∀ k ≥ k', ν' k' - ν' k ≤ e := by
    let Q : Set ℝ := ν' '' Set.Ici k₃
    have hQ : BddBelow Q := ⟨0, by rintro _ ⟨k, -, rfl⟩; exact (hν' k).1⟩
    obtain ⟨_, ⟨k', hk', rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := Q) ⟨_, k₃, Set.mem_Ici.2 le_rfl, rfl⟩ (lt_add_of_pos_right (sInf Q) he)
    refine ⟨k', hk', fun k hk => ?_⟩
    have := csInf_le hQ ⟨k, Set.mem_Ici.2 (le_trans hk' hk), rfl⟩
    linarith
  obtain ⟨t, ht, hb, hcp, h4⟩ := h4 k' hk'
  refine ⟨t, ht, hb, hcp, ?_⟩
  intro N₁ η g hG hK hη hg hg01 hhG hhK
  obtain ⟨D₂, a₂, hD₂, ha₂, h2⟩ := h2 g hG hg hg01 hhG
  obtain ⟨k₂, h3⟩ := h3 hK hhK (η / 2) (half_pos hη)
  simp only [← hk₀] at h2 h3
  -- the threshold of the curves
  obtain ⟨k, hkA, hkB, hk2, hkk'⟩ := ((small_threshold hL D₁ ha₁ (show 0 < η / (N₁ + 1) by positivity)).and ((small_threshold hL D₂ ha₂ (show 0 < η / 4 by positivity)).and ((eventually_ge_atTop k₂).and (eventually_ge_atTop k')))).exists
  obtain ⟨η', hη', h3⟩ := h3 k hk2
  -- the vectors
  have hfade' : ∀ᶠ n in atTop, Fading X u → ∀ τ : ℝ, ‖⟪ev T τ (u n), fibOp X ht hb (ev T τ (u n))⟫_ℂ‖ ≤ e := by
    by_cases h : Fading X u
    · exact (h t ht hb (fun p => (hcp p).1) e he).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h' => absurd h' h
  have hdist : ∀ b > 0, ∀ᶠ n : ℕ in atTop, ‖T.toFam (u n) - u' n‖ ≤ b := fun b hb => by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hb)] with n hn
    exact (huu' n).trans hn
  obtain ⟨M, hM⟩ : ∃ M, M = ‖fibOp X ht hb‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hnu : ∀ᶠ n in (𝒰 : Filter ℕ), ν k' n - ν k n ≤ 2 * e := by
    have h6 := (hν'lim k').sub (hν'lim k)
    have h7 : ν' k' - ν' k < 2 * e := by linarith [hmin k hkk']
    exact (h6.eventually (gt_mem_nhds h7)).mono fun n hn => le_of_lt hn
  filter_upwards [h𝒰 hfade', h𝒰 (hdist η' hη'), h𝒰 (hdist (η / 8) (by positivity)), h𝒰 (hdist (e / (2 * M + 1)) (by positivity)), hnu] with n n1 n2 n3 n4 n5
  -- the time
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : ℝ, 0 < B ∧ 4 * (k₀ : ℝ) ≤ B ∧ hBound k₀ hK * 4 ≤ B := by
    refine ⟨4 * k₀ + hBound k₀ hK * 4 + 1, ?_, ?_, ?_⟩ <;> nlinarith [hBound_nonneg k₀ hK, (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]
  have htime : ∀ᶠ τ : ℝ in atTop, N₁ < τ ∧ 2 * N₁ / τ ≤ η ∧ 2 * B * N₁ / τ ≤ min (η / 4) e ∧ 2 * (N₁ : ℝ) ≤ τ := by
    have h6 : ∀ c b : ℝ, 0 < b → ∀ᶠ τ : ℝ in atTop, c / τ ≤ b := fun c b hb => (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds hb)
    filter_upwards [eventually_gt_atTop (N₁ : ℝ), h6 (2 * N₁) η hη, h6 (2 * B * N₁) (min (η / 4) e) (by positivity), eventually_ge_atTop (2 * (N₁ : ℝ))] with τ a b c d using ⟨a, b, c, d⟩
  have hν1 : ∀ k'', ∀ᶠ τ in (𝒱 : Filter ℝ), |(mean τ fun s => numF k₀ (curveK 𝒞 Z C₃ L k'' τ (u' n) s)) - ν k'' n| ≤ e := fun k'' =>
    ((hνlim k'' n).eventually (Metric.closedBall_mem_nhds _ he)).mono fun τ h => (Real.dist_eq _ _).symm.trans_le h
  have hall := h𝒱 ((h1 k (u' n) (hu' n)).and ((h2 k (u' n) (hu' n)).and ((h3 (u n) (hslow n) (hu n) (u' n) (hu' n) n2).and ((h4 k hkk' (u' n) (hu' n)).and ((hnorm k n).and ((hnorm k' n).and htime))))))
  obtain ⟨τ, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := ((hν1 k).and ((hν1 k').and hall)).exists
  -- the vector `u n` in place of `u' n`
  have b3 : ‖vec (u' n) - u n‖ ≤ η / 8 := by rw [← T.toFam.norm_map, map_sub, toFam_vec, norm_sub_rev]; exact n3
  have b4 : |∫ κ, g (mass κ) ∂(T.spec (vec (u' n))) - ∫ κ, g (mass κ) ∂(T.spec (u n))| ≤ η / 4 := by
    refine (spec_mean_diff hg.continuous hg01 (vec (u' n)) (u n)).trans ?_
    calc _ ≤ (1 + 1) * (η / 8) := by gcongr; exacts [(norm_vec _).trans_le (hu' n).1, hu n]
      _ = _ := by ring
  have b0 : Fading X u → ∀ s, ‖⟪ev T s (vec (u' n)), fibOp X ht hb (ev T s (vec (u' n)))⟫_ℂ‖ ≤ 2 * e := fun hF s => by
    have c1 : ‖ev T s (vec (u' n)) - ev T s (u n)‖ ≤ e / (2 * M + 1) * 1 := by
      rw [← map_sub, ev_norm, ← T.toFam.norm_map, map_sub, toFam_vec, norm_sub_rev, mul_one]; exact n4
    have c2 := form_change (fibOp X ht hb) (fibOp X ht hb) (ev T s (vec (u' n))) (ev T s (u n)) 1 _ (by rw [ev_norm, norm_vec]; exact (hu' n).1) (by rw [ev_norm]; exact hu n) c1
    rw [sub_self, norm_zero, ← hM] at c2
    have c5 : 2 * M * (e / (2 * M + 1)) ≤ e := by
      have : 2 * M * (e / (2 * M + 1)) = e * (2 * M / (2 * M + 1)) := by ring
      rw [this]
      exact mul_le_of_le_one_right he.le ((div_le_one (by positivity)).2 (by linarith))
    have := n1 hF s
    linarith
  obtain ⟨w, t₀, r1, r2, r3, r4, r5⟩ := output_at X (Y := P.Y) (P₁ := Fading X u) (I := ∫ κ, g (mass κ) ∂(T.spec (u n))) (I' := ∫ κ, g (mass κ) ∂(T.spec (vec (u' n)))) (curveK_continuous 𝒞 Z C₃ L k τ (u' n)) (curveK_continuous 𝒞 Z C₃ L k' τ (u' n)) t7 t8 ht hb (fun p => (hcp p).2)
    hη he hε hC₁ he1 he2 hB1 hB2 t9 t10 t11 t12 (fun s hs => ⟨by obtain ⟨⟨w', a1, a2⟩, -⟩ := t3.2 s hs; exact ⟨w', a1.trans hkA, a2⟩, (t3.2 s hs).2.trans hkA⟩) (fun s hs => (t4 s hs).trans hkB) b4 t5 t6 b0
    (by have d1 := (abs_le.1 t1).1; have d2 := (abs_le.1 t2).2; linarith)
  exact ⟨_, w, t₀, r1, r2, r3, r4, r5⟩

end

end IsingCompleteness.Fin6
