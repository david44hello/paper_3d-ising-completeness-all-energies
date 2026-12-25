-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialPoint

/-!
# Sums of states, and states moved by the boosts

The part of a family outside of the regions is a bounded linear function of the family. So sums of states are states, a state of small norm is a state of small size, and the motions `T.boostStep` map states to states.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Operators between square summable families -/

/-- A bounded family of operators, for two families of spaces. -/
lemma lpMap_exists {W : Type} {E F : W → Type} [∀ w, NormedAddCommGroup (E w)] [∀ w, InnerProductSpace ℂ (E w)] [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] (A : ∀ w, E w →L[ℂ] F w) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w, ‖A w‖ ≤ M) : ∃ B : lp E 2 →L[ℂ] lp F 2, (∀ v w, B v w = A w (v w)) ∧ ‖B‖ ≤ M := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hb : ∀ (v : lp E 2) w, ‖A w (v w)‖ ^ (2 : ENNReal).toReal ≤ M ^ (2 : ENNReal).toReal * ‖v w‖ ^ (2 : ENNReal).toReal := fun v w => by
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((A w).le_of_opNorm_le (h w) _) hp.le
  have hs : ∀ v : lp E 2, Summable fun w => ‖v w‖ ^ (2 : ENNReal).toReal := fun v => (memℓp_gen_iff hp).1 (lp.memℓp v)
  have hm : ∀ v : lp E 2, Memℓp (fun w => A w (v w)) 2 := fun v =>
    memℓp_gen (((hs v).mul_left _).of_nonneg_of_le (fun w => Real.rpow_nonneg (norm_nonneg _) _) (hb v))
  let B₀ : lp E 2 →ₗ[ℂ] lp F 2 :=
    { toFun := fun v => ⟨fun w => A w (v w), hm v⟩
      map_add' := fun u v => by
        ext w : 2
        change A w ((u + v) w) = A w (u w) + A w (v w)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        ext w : 2
        change A w ((c • v) w) = c • A w (v w)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
  have hn : ∀ v, ‖B₀ v‖ ≤ M * ‖v‖ := fun v => by
    refine lp.norm_le_of_tsum_le hp (by positivity) ?_
    refine ((((hs v).mul_left _).of_nonneg_of_le (fun w => Real.rpow_nonneg (norm_nonneg _) _) (hb v)).tsum_le_tsum (hb v) ((hs v).mul_left _)).trans ?_
    rw [tsum_mul_left, ← lp.norm_rpow_eq_tsum hp, Real.mul_rpow hM (norm_nonneg _)]
  exact ⟨B₀.mkContinuous M hn, fun v w => rfl, LinearMap.mkContinuous_norm_le _ hM hn⟩

lemma lp_norm_sq {W : Type} {E : W → Type} [∀ w, NormedAddCommGroup (E w)] (v : lp E 2) : (Summable fun w => ‖v w‖ ^ 2) ∧ ∑' w, ‖v w‖ ^ 2 = ‖v‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp v
  have h2 := (memℓp_gen_iff hp).1 (lp.memℓp v)
  have e : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [e, Real.rpow_two] at h1 h2
  exact ⟨h2, h1.symm⟩

/-- Comparison of norms of families. -/
lemma lp_norm_le {W : Type} {E F : W → Type} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedAddCommGroup (F w)] (u : lp E 2) (v : lp F 2) (h : ∀ w, ‖u w‖ ≤ ‖v w‖) : ‖u‖ ≤ ‖v‖ := by
  obtain ⟨h1, h2⟩ := lp_norm_sq u
  obtain ⟨h3, h4⟩ := lp_norm_sq v
  have h5 : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← h2, ← h4]; exact h1.tsum_le_tsum (fun w => pow_le_pow_left₀ (norm_nonneg _) (h w) 2) h3
  exact le_of_sq_le_sq h5 (norm_nonneg _)

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### The loss -/

/-- One component of the part outside of the region. -/
noncomputable def loss1 {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ _ - S.KE ω B).comp (Em.emb ι).toContinuousLinearMap

lemma loss1_apply {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (x : T.HH ι) : loss1 Em B x = Em.emb ι x - S.KE ω B (Em.emb ι x) := rfl

lemma loss1_norm {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : ‖loss1 Em B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
  rw [loss1_apply, one_mul, ← (Em.emb ι).norm_map x]; exact LimB.norm_sub_KE_le S _ _

lemma loss_exists {I : Idx} (B : Reg I) : ∃ Λ : T.Fam I →L[ℂ] lp (fun w => S.KK ω (I.ι w)) 2, (∀ v w, Λ v w = loss1 Em (B w) (v w)) ∧ ‖Λ‖ ≤ 1 :=
  lpMap_exists (E := fun w => T.HH (I.ι w)) (F := fun w => S.KK ω (I.ι w)) (fun w => loss1 Em (B w)) zero_le_one fun w => loss1_norm Em (B w)

/-- The part of a family outside of the regions. -/
noncomputable def loss {I : Idx} (B : Reg I) : T.Fam I →L[ℂ] lp (fun w => S.KK ω (I.ι w)) 2 := (loss_exists Em B).choose

lemma loss_apply {I : Idx} (B : Reg I) (v : T.Fam I) (w : I.W) : loss Em B v w = Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w)) := (loss_exists Em B).choose_spec.1 v w

lemma loss_norm {I : Idx} (B : Reg I) (v : T.Fam I) : ‖loss Em B v‖ ≤ ‖v‖ := by simpa using (loss Em B).le_of_opNorm_le (loss_exists Em B).choose_spec.2 v

lemma tail_iff {I : Idx} (B : Reg I) (v : T.Fam I) {t : ℝ} (ht : 0 ≤ t) : ((Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2) ∧ tailSq Em B v ≤ t ^ 2) ↔ ‖loss Em B v‖ ≤ t := by
  obtain ⟨h1, h2⟩ := lp_norm_sq (loss Em B v)
  have e : (fun w => ‖loss Em B v w‖ ^ 2) = fun w => ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := funext fun w => by rw [loss_apply]
  rw [e] at h1 h2
  have h3 : tailSq Em B v = ‖loss Em B v‖ ^ 2 := h2
  rw [h3]
  exact ⟨fun h => le_of_sq_le_sq h.2 ht, fun h => ⟨h1, pow_le_pow_left₀ (norm_nonneg _) h 2⟩⟩

/-- The definition of states in terms of the loss. -/
lemma state_iff {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (hq : 0 ≤ q) : IsState Em c L Y q B v ↔ (∀ w, T.Occupied (v w)) ∧
    (∃ u : T.Fam I, (∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y) (u w)) ∧ ‖v - u‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ∧ ‖v‖ ≤ q ∧ ‖loss Em B v‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  have ht : 0 ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by positivity
  constructor
  · exact fun h => ⟨h.occupied, h.energy, h.norm, (tail_iff Em B v ht).1 ⟨h.summable, h.tail⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := (tail_iff Em B v ht).2 h4
    exact ⟨h1, h2, h3, h5, h6⟩

/-- **A state of small norm is a state of small size**, with a worse rate. -/
lemma state_shrink {I : Idx} {c L Y q q' : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hv : ‖v‖ ≤ q') (hq' : q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ≤ q') : IsState Em (c / 2) L Y q' B v := by
  have hq : 0 ≤ q := (norm_nonneg _).trans h.norm
  have hq'0 : 0 ≤ q' := (norm_nonneg _).trans hv
  obtain ⟨a1, ⟨u, a2, a3⟩, a4, a5⟩ := (state_iff Em hq).1 h
  have key : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
    have e : Real.exp (-(c * L ^ (1 / 20 : ℝ))) = Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le
  exact (state_iff Em hq'0).2 ⟨a1, ⟨u, a2, a3.trans key⟩, hv, a5.trans key⟩

/-! ### The boosts -/

/-- The parameters of the boosts in every factor. -/
noncomputable def bpar (j : Fin 2) (τ : ℝ) : Mv := if j = 0 then ((τ, 0, 0), (τ, 0)) else ((0, τ, 0), (0, τ))

lemma bpar_norm (j : Fin 2) {τ : ℝ} (h : |τ| ≤ 1) : ‖bpar j τ‖ ≤ 1 := by
  unfold bpar
  split_ifs <;> simp [Prod.norm_def, h]

/-- The boost in every factor is an exponential about the origin. -/
lemma boost_factor (j : Fin 2) {L : ℝ} (hL : 0 < L) (τ : ℝ) : (T.U (0, 0, -L)).comp ((T.boost j (τ / L)).comp (T.U (0, 0, L))) = T.expo 0 L (bpar j τ) := by
  have h1 := T.expo_time 0 L (-L) (0, if j = 0 then (τ, 0) else (0, τ))
  have h2 := T.expo_boost 0 L j τ
  have e0 : T.U (atZero 0) = ContinuousLinearMap.id ℂ T.H := by rw [show atZero 0 = 0 from rfl, T.U_zero]
  have e1 : T.U (-atZero 0) = ContinuousLinearMap.id ℂ T.H := by rw [show atZero 0 = 0 from rfl, neg_zero, T.U_zero]
  rw [e0, e1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h2
  rw [h2, neg_neg] at h1
  rw [h1]
  congr 1
  unfold bpar
  have hne := hL.ne'
  split_ifs <;> ext <;> simp <;> field_simp

/-- The motion `T.boostStep` in the components. -/
lemma boostStep_apply (I : Idx) (j : Fin 2) {L : ℝ} (hL : 0 < L) (τ : ℝ) (v : T.Fam I) (w : I.W) : T.boostStep I j L τ v w = HT.map (fun _ : I.ι w => T.expo 0 L (bpar j τ)) (v w) := by
  have hiso : ∀ {ι : Type} [Fintype ι] (X : T.H →L[ℂ] T.H), (∀ x, ‖X x‖ = ‖x‖) → ‖(HT.map fun _ : ι => X : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 := fun X hX =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul, HT.norm_map_of_isometry _ (fun _ => hX) x]
  have h1 : ∀ (t : ℝ) (x : T.Fam I) w, T.evolF I t x w = T.evol t (x w) := fun t => (famMap_spec (T := T) (fun w => T.evol (ι := I.ι w) t) zero_le_one fun w => hiso _ (T.U_norm _)).1
  have h2 := (famMap_spec (T := T) (fun w => HT.map fun _ : I.ι w => T.boost j (τ / L)) zero_le_one fun w => hiso _ (T.boost_norm j _)).1
  unfold ScalingLimit.boostStep
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h1]
  have h3 : (T.evol (ι := I.ι w) L).comp ((HT.map fun _ : I.ι w => T.boost j (τ / L)).comp (T.evol (-L))) = HT.map fun _ : I.ι w => T.expo 0 L (bpar j τ) := by
    unfold ScalingLimit.evol
    rw [HT.map_comp, HT.map_comp]
    congr 1; funext i
    rw [neg_neg]; exact boost_factor j hL τ
  exact congrArg (fun A => A (v w)) h3

lemma boostStep_norm (I : Idx) (j : Fin 2) {L : ℝ} (hL : 0 < L) (τ : ℝ) (v : T.Fam I) : ‖T.boostStep I j L τ v‖ = ‖v‖ := by
  have h : ∀ w, ‖T.boostStep I j L τ v w‖ = ‖v w‖ := fun w => by
    rw [boostStep_apply I j hL]; exact HT.norm_map_of_isometry _ (fun _ => T.expo_norm _ _ _) _
  exact le_antisymm (lp_norm_le _ _ fun w => (h w).le) (lp_norm_le _ _ fun w => (h w).ge)

/-- The components with too many factors are exponentially small. -/
lemma big_small (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ 201 / 200 * P.Y → IsState Em c L Y' q B v →
    ∃ v₀ : T.Fam I, ‖v - v₀‖ ≤ q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧ ∀ w, (Fintype.card (I.ι w) ≤ P.n₀ → v₀ w = v w) ∧ (P.n₀ < Fintype.card (I.ι w) → v₀ w = 0) := by
  classical
  intro c hc
  obtain ⟨c', hc', L₀, h⟩ := first_state_room Em 𝒟 hIn hω hm c hc
  obtain ⟨M, hM, hf⟩ := first_norm Em 𝒟
  refine ⟨c', hc', max 0 L₀, fun L hL I B v Y' q hB hY' hv => ?_⟩
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have h1 := h L ((le_max_right _ _).trans hL) I B v q hB (isState_mono Em hv le_rfl hL0 hY' le_rfl fun _ => subset_rfl)
  let A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w) := fun w => if Fintype.card (I.ι w) ≤ P.n₀ then ContinuousLinearMap.id ℂ _ else 0
  have hA : ∀ w, ‖A w‖ ≤ 1 := fun w => by
    change ‖if Fintype.card (I.ι w) ≤ P.n₀ then ContinuousLinearMap.id ℂ _ else 0‖ ≤ 1
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · rw [norm_zero]; exact zero_le_one
  have h2 := (famMap_spec (T := T) A zero_le_one hA).1
  have h3 := (famMap_spec (T := T) (fun w => 𝒟.first Em (B w)) (by linarith : 0 ≤ M) fun w => hf _ (B w)).1
  refine ⟨famMap T A v, ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · refine le_trans (lp_norm_le _ _ fun w => ?_) h1
    rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, h2, h3]
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · have : A w = ContinuousLinearMap.id ℂ _ := if_pos hw
      rw [this, ContinuousLinearMap.id_apply, sub_self, norm_zero]; exact norm_nonneg _
    · have : A w = 0 := if_neg hw
      rw [this, (ends_eq_zero Em 𝒟 hm (I.ι w) (not_le.1 hw)).2 (B w), ContinuousLinearMap.zero_apply, zero_sub, sub_zero, norm_neg]
  · rw [h2]; have : A w = ContinuousLinearMap.id ℂ _ := if_pos hw
    rw [this]; rfl
  · rw [h2]; have : A w = 0 := if_neg (not_le.2 hw)
    rw [this]; rfl

lemma arith_one {q E M : ℝ} (hq : 0 ≤ q) (hE : 0 ≤ E) (h : E ≤ M) : 2 * (q * E) ≤ q * (12 * M) := by
  have h1 := mul_le_mul_of_nonneg_left h hq
  have h2 := mul_nonneg hq hE
  linarith

lemma arith_two {q E R M : ℝ} (hq : 0 ≤ q) (hE : 0 ≤ E) (hM : M = R * E) (h : E ≤ M) : (R * (3 * (q * E)) + E * (3 * q)) + 2 * (q * E) ≤ q * (12 * M) := by
  have h1 := mul_le_mul_of_nonneg_left h hq
  have h2 := mul_nonneg hq hE
  have h3 : R * (3 * (q * E)) = 3 * (q * M) := by rw [hM]; ring
  rw [h3]; linarith

set_option maxHeartbeats 1600000 in
/-- **Boosted states are states** on the neighborhood of radius `L^{1/4}`, for regions in the ball of radius `L^{1 + 2 δ}` about the origin. -/
theorem boost_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) : ∀ c > 0, ∃ c' > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ) (j : Fin 2),
    (∀ w, B w ⊆ {x | dist x.2 0 ≤ L ^ (1 + 2 * P.δ)}) → Y' ≤ 201 / 200 * P.Y → |τ| ≤ 1 → IsState Em c L Y' q B v → IsState Em c' L ((1 + L ^ (-(1 / 2) : ℝ)) * Y') q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (T.boostStep I j L τ v) := by
  classical
  intro c hc
  have hδ1 : P.δ ≤ 1 / 1000 := by
    have h1 := P.δ_small
    have h2 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have h3 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [P.δ_pos]
  obtain ⟨c₁, L₁, hc₁, h1⟩ := expo_state Em hIn hω (201 / 200 * P.Y) P.n₀ P.δ P.δ_pos hδ1
  obtain ⟨c₂, hc₂, L₂, h2⟩ := big_small Em hIn hω hm 𝒟 c hc
  set c₃ := min c (min c₁ c₂) with hc₃
  have hc₃0 : 0 < c₃ := lt_min hc (lt_min hc₁ hc₂)
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 + 2 * P.δ) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) ∧ 1 * L ^ (1 / 25 : ℝ) ≤ c₃ / 4 * L ^ (1 / 20 : ℝ) ∧ Real.log 12 ≤ c₃ / 4 * L ^ (1 / 20 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, log_small (1 + 2 * P.δ) two_pos (by norm_num : (0 : ℝ) < 1 / 100), rpow_small 1 (by positivity : 0 < c₃ / 4) (by norm_num : (1 / 25 : ℝ) < 1 / 20),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul_atTop (by positivity : 0 < c₃ / 4)).eventually_ge_atTop (Real.log 12)] with L a1 a2 a3 a4
    refine ⟨a1, ?_, a3, a4⟩
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨L₃, h3⟩ := eventually_atTop.1 ev
  refine ⟨c₃ / 2, by positivity, max L₁ (max L₂ L₃), fun L hL I B v Y' q τ j hB hY' hτ hv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  obtain ⟨a1, a2, a3, a4⟩ := h3 L hL3
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have hx0 : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0.le _
  set E := Real.exp (-(c₃ * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have k0 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ E := by rw [hE]; gcongr; exact min_le_left _ _
  have k1 : Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ E := by rw [hE]; gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have k2 : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ E := by rw [hE]; gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcell : IsCell L B := fun w => ⟨fun _ => 0, fun x hx => (hB w hx).trans a2⟩
  obtain ⟨v₀, hv₀, hv₀w⟩ := h2 L hL2 I B v Y' q hcell hY' hv
  obtain ⟨b1, ⟨e, b2, b3⟩, b4, b5⟩ := (state_iff Em hq).1 hv
  -- the occupied approximation with few factors
  let A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w) := fun w => if Fintype.card (I.ι w) ≤ P.n₀ then T.occ else 0
  have hA : ∀ w, ‖A w‖ ≤ 1 := fun w => by
    change ‖if Fintype.card (I.ι w) ≤ P.n₀ then T.occ else 0‖ ≤ 1
    split_ifs
    · exact norm_occL_le _
    · rw [norm_zero]; exact zero_le_one
  obtain ⟨hA1, hA2⟩ := famMap_spec (T := T) A zero_le_one hA
  set x := famMap T A e with hx
  have hAv : famMap T A v = v₀ := by
    ext w : 2
    rw [hA1]
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · have : A w = T.occ := if_pos hw
      rw [this, (hv₀w w).1 hw]; exact b1 w
    · have : A w = 0 := if_neg hw
      rw [this, (hv₀w w).2 (not_le.1 hw)]; rfl
  have d1 : ‖v - x‖ ≤ 2 * (q * E) := by
    have : v - x = (v - v₀) + famMap T A (v - e) := by rw [map_sub, hAv]; abel
    rw [this]
    calc _ ≤ q * E + q * E := (norm_add_le _ _).trans (add_le_add (hv₀.trans (mul_le_mul_of_nonneg_left k2 hq)) (((famMap T A).le_of_opNorm_le hA2 _).trans (by rw [one_mul]; exact b3.trans (mul_le_mul_of_nonneg_left k0 hq))))
      _ = _ := by ring
  have hxn : ‖x‖ ≤ q + 2 * (q * E) := by
    calc ‖x‖ = ‖v - (v - x)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add b4 d1)
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hc₃0.le hx0; linarith)
  have hxn' : ‖x‖ ≤ 3 * q := hxn.trans (by nlinarith)
  have hxl : ‖loss Em B x‖ ≤ 3 * (q * E) := by
    have : x = v - (v - x) := by abel
    rw [this, map_sub]
    calc _ ≤ q * E + 2 * (q * E) := (norm_sub_le _ _).trans (add_le_add (b5.trans (mul_le_mul_of_nonneg_left k0 hq)) ((loss_norm Em B _).trans d1))
      _ = _ := by ring
  set V := T.boostStep I j L τ with hV
  -- one component
  have hcomp : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic ((1 + L ^ (-(1 / 2) : ℝ)) * Y')) (V x w) ∧ ‖loss Em (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (V x) w‖ ≤ Real.exp (L ^ (1 / 25 : ℝ)) * ‖loss Em B x w‖ + E * ‖x w‖ := by
    intro w
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · have hxw : x w = T.occ (e w) := by rw [hx, hA1]; have : A w = T.occ := if_pos hw
                                         rw [this]
      have hocc : T.Occupied (x w) := by rw [hxw]; exact occupied_occ _
      have hen : EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') (x w) := by
        rw [hxw]
        intro g hg h0
        have hcom : Commute (T.stepH (I.ι w)) (T.occ (ι := I.ι w)) := by
          change (T.stepH (I.ι w)).comp T.occ = T.occ.comp (T.stepH (I.ι w))
          unfold ScalingLimit.stepH ScalingLimit.occ
          rw [HT.map_comp, HT.map_comp]
          congr 1; funext i; ext u
          change T.heat 1 (u - pvac T u) = T.heat 1 u - pvac T (T.heat 1 u)
          rw [map_sub, heat_pvac]
        have h4 : cfc g (T.stepH (I.ι w)) (T.occ (e w)) = T.occ (cfc g (T.stepH (I.ι w)) (e w)) := congrArg (fun X => X (e w)) (hcom.cfc_real g)
        rw [h4, b2 w g hg h0, map_zero]
      have hpar : ∀ _i : I.ι w, ‖bpar j τ‖ ≤ L ^ (2 * P.δ) := fun _ => (bpar_norm j hτ).trans (Real.one_le_rpow a1 (by linarith [P.δ_pos]))
      obtain ⟨-, r2, r3⟩ := h1 L hL1 (I.ι w) (B w) (fun _ => 0) (fun _ => bpar j τ) (x w) ‖loss Em B x w‖ Y' hw hpar (fun y hy => hB w hy) hocc hY' hen (by rw [loss_apply]; exact le_rfl)
      rw [hV, boostStep_apply I j hL0]
      refine ⟨r2, ?_⟩
      rw [loss_apply, boostStep_apply I j hL0]
      exact r3.trans (add_le_add_right (mul_le_mul_of_nonneg_right k1 (norm_nonneg _)) _)
    · have hxw : x w = 0 := by rw [hx, hA1]; have : A w = 0 := if_neg hw
                               rw [this]; rfl
      have hVw : V x w = 0 := by rw [hV, boostStep_apply I j hL0, hxw, map_zero]
      refine ⟨by rw [hVw]; intro g _ _; exact map_zero _, ?_⟩
      rw [loss_apply, hVw, map_zero, map_zero, sub_zero, norm_zero]; positivity
  have hVl : ‖loss Em (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (V x)‖ ≤ Real.exp (L ^ (1 / 25 : ℝ)) * ‖loss Em B x‖ + E * ‖x‖ := by
    -- compare with the sum of the families of the norms
    let n₁ : lp (fun _ : I.W => ℝ) 2 := ⟨fun w => ‖loss Em B x w‖, (memℓp_norm_iff).2 (lp.memℓp _)⟩
    let n₂ : lp (fun _ : I.W => ℝ) 2 := ⟨fun w => ‖x w‖, (memℓp_norm_iff).2 (lp.memℓp _)⟩
    have m1 : ‖n₁‖ ≤ ‖loss Em B x‖ := lp_norm_le _ _ fun w => (norm_norm _).le
    have m2 : ‖n₂‖ ≤ ‖x‖ := lp_norm_le _ _ fun w => (norm_norm _).le
    have m3 : ‖loss Em (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (V x)‖ ≤ ‖Real.exp (L ^ (1 / 25 : ℝ)) • n₁ + E • n₂‖ := lp_norm_le _ _ fun w => by
      have : (Real.exp (L ^ (1 / 25 : ℝ)) • n₁ + E • n₂) w = Real.exp (L ^ (1 / 25 : ℝ)) * ‖loss Em B x w‖ + E * ‖x w‖ := rfl
      rw [this, Real.norm_of_nonneg (by positivity)]
      exact (hcomp w).2
    refine m3.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
    · rw [norm_smul, Real.norm_of_nonneg hE0.le]; gcongr
  -- together
  have hbound : 12 * (Real.exp (L ^ (1 / 25 : ℝ)) * E) ≤ Real.exp (-(c₃ / 2 * L ^ (1 / 20 : ℝ))) := by
    have h12 : (12 : ℝ) = Real.exp (Real.log 12) := (Real.exp_log (by norm_num)).symm
    rw [h12, hE, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hone : 1 ≤ Real.exp (L ^ (1 / 25 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hEE : E ≤ Real.exp (L ^ (1 / 25 : ℝ)) * E := le_mul_of_one_le_left hE0.le hone
  have hd : ‖V v - V x‖ ≤ 2 * (q * E) := by rw [← map_sub, hV, boostStep_norm I j hL0]; exact d1
  refine (state_iff Em hq).2 ⟨fun w => ?_, ⟨V x, fun w => (hcomp w).1, ?_⟩, ?_, ?_⟩
  · rw [boostStep_apply I j hL0]
    have h4 : T.occ (T.expoN (fun _ : I.ι w => (0 : Plane)) L (fun _ => bpar j τ) (v w)) = T.expoN (fun _ => 0) L (fun _ => bpar j τ) (T.occ (v w)) := occ_expoN _ _ _ _
    rw [b1 w] at h4; exact h4
  · refine hd.trans ?_
    calc 2 * (q * E) ≤ q * (12 * (Real.exp (L ^ (1 / 25 : ℝ)) * E)) := arith_one hq hE0.le hEE
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hq
  · rw [boostStep_norm I j hL0]; exact b4
  · have e1 : V v = V x + (V v - V x) := by abel
    change ‖loss Em (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (V v)‖ ≤ _
    rw [e1, map_add]
    calc _ ≤ (Real.exp (L ^ (1 / 25 : ℝ)) * (3 * (q * E)) + E * (3 * q)) + 2 * (q * E) :=
          (norm_add_le _ _).trans (add_le_add (hVl.trans (by gcongr)) ((loss_norm Em _ _).trans hd))
      _ ≤ q * (12 * (Real.exp (L ^ (1 / 25 : ℝ)) * E)) := arith_two hq hE0.le rfl hEE
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hq

end

end IsingCompleteness.Spc
