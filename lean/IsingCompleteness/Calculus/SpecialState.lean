-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialSmooth
public import IsingCompleteness.Calculus.SpecialPerm
public import IsingCompleteness.Calculus.SpecialFam

/-!
# The state after the cutoff of the energy

The cutoff of the energy maps a vector in small balls to a smooth vector in slightly larger balls. A renaming of the factors does not change its properties.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### Elementary facts -/

lemma KE_univ_emb {ι : Type} [Fintype ι] (v : T.HH ι) : S.KE ω Set.univ (Em.emb ι v) = Em.emb ι v := by
  have key : (S.KE ω Set.univ).comp (Em.emb ι).toContinuousLinearMap = (Em.emb ι).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (Emb.tp_total T ι)) ?_
    rintro _ ⟨B, rfl⟩
    change S.KE ω Set.univ (Em.emb ι (HT.tp fun j => T.vecOf (B j))) = Em.emb ι (HT.tp fun j => T.vecOf (B j))
    rw [emb_rows, ScalingSequence.KE, Ultra.map_mk _ (LimB.opBdd_EB S _) _ (Emb.rows_bdd B)]
    congr 1; funext k
    rw [Emb.rows, Emb.cop_rowVec]
    exact Clus.EB_idem S k Set.univ _
  exact congrArg (fun A => A v) key

lemma state_loc' {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (w : I.W) :
    ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
  have hq : 0 ≤ q := (norm_nonneg _).trans h.norm
  exact le_of_sq_le_sq ((h.summable.le_tsum w fun _ _ => sq_nonneg _).trans h.tail) (by positivity)

lemma state_loc {ι : Type} [Fintype ι] [DecidableEq ι] {c L Y q : ℝ} {B : Set (ι × Plane)} {v : T.Fam (Idx.single ι)} (h : IsState Em c L Y q (I := Idx.single ι) (fun _ => B) v) :
    ‖Em.emb ι (v ()) - S.KE ω B (Em.emb ι (v ()))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := state_loc' Em h ()

lemma stepH_selfAdjoint (ι : Type) [Fintype ι] : IsSelfAdjoint (T.stepH ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold ScalingLimit.stepH
  rw [HT.adjoint_map]
  congr 1; funext i; exact LimB.heat_adjoint T zero_le_one

lemma stepH_empty (ι : Type) [Fintype ι] [IsEmpty ι] : T.stepH ι = ContinuousLinearMap.id ℂ (T.HH ι) := by
  unfold ScalingLimit.stepH
  rw [← HT.map_id]
  congr 1; funext i; exact isEmptyElim i

lemma emb_stepH {ι : Type} [Fintype ι] (v : T.HH ι) : Em.emb ι (T.stepH ι v) = KS S ω ι (Em.emb ι v) := Em.emb_heat ι (fun _ => 1) v fun _ => zero_le_one

/-- The energies after a cutoff. -/
lemma energiesIn_funOf {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) {Λ a b : ℝ} {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) (v : X) :
    EnergiesIn A (Set.Iic b) (funOf F A v) := by
  intro g hg h0
  have h1 : cfc (fun x => g x * ofEnergy F x) A = cfc g A * cfc (ofEnergy F) A := cfc_mul g (ofEnergy F) A hg.continuousOn (Fib.gevrey_ofEnergy hF).continuousOn
  have h2 : (fun x => g x * ofEnergy F x) = fun _ => (0 : ℝ) := by
    funext x
    unfold ofEnergy
    split_ifs with hx
    · rw [mul_zero]
    · by_cases hb : -Real.log x ≤ b
      · have := h0 (-Real.log x) hb
        rw [neg_neg, Real.exp_log (not_le.1 hx)] at this
        rw [this, zero_mul]
      · rw [Fib.gevrey_zero hF fun h => hb h.2, mul_zero]
  have h3 : cfc (fun _ : ℝ => (0 : ℝ)) A = 0 := cfc_const_zero ℝ A
  rw [h2, h3] at h1
  change (cfc g A * cfc (ofEnergy F) A) v = 0
  rw [← h1]; rfl

/-! ### Smooth states -/

/-- Functions of the energy keep vectors in small balls localized. -/
lemma loc_fun (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {Λ a b : ℝ} (ha : 0 < a) (hab : a < b) {F : ℝ → ℝ} (hF : F ∈ Gevrey Λ a b) (n₀ : ℕ) : ∀ c > 0, ∃ C c' L₀ : ℝ, 0 < C ∧ 0 < c' ∧ ∀ L ≥ L₀,
    ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (q : ℝ) (f : S.KK ω ι), Fintype.card ι ≤ n₀ → 0 ≤ q → ‖f‖ ≤ q → ‖f - S.KE ω (balls z fun _ => 2 * L ^ (1 / 2 : ℝ)) f‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) →
      ‖funOf F (KS S ω ι) f - S.KE ω (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) (funOf F (KS S ω ι) f)‖ ≤ C * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
  intro c hc
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, h1⟩ := K_fun_local (ω := ω) hIn.lattice hω ha hab (le_max_left 1 |Λ|) (gevrey_one_le hF)
  obtain ⟨D, hD, h2⟩ := funOf_KS (ω := ω) hIn.lattice hω (Fib.gevrey_ofEnergy hF)
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ d₁ ≤ L ^ (1 / 3 : ℝ) ∧ L ^ (1 / 3 : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ c * L ^ (1 / 20 : ℝ) ≤ c₁ / 2 * L ^ (1 / 6 : ℝ) ∧ L ^ (1 : ℝ) * Real.exp (-(c₁ / 2 * L ^ (1 / 6 : ℝ))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop d₁, rpow_small c (half_pos hc₁) (by norm_num : (1 / 20 : ℝ) < 1 / 6),
      asy' 1 (half_pos hc₁) (by norm_num : (0 : ℝ) < 1 / 6)] with L a1 a2 a3 a4
    exact ⟨a1, a2, Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), a3, a4⟩
  obtain ⟨L₀, h3⟩ := eventually_atTop.1 ev
  refine ⟨C₁ * (225 * n₀) + D + 1, c, L₀, by positivity, hc, fun L hL ι _ z q f hι hq hf hloc => ?_⟩
  obtain ⟨hL0, b1, b2, b3, b4⟩ := h3 L hL
  have hL00 : 0 < L := by linarith
  have hs1 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL0 (by norm_num)
  set A := balls z fun _ => 2 * L ^ (1 / 2 : ℝ) with hA
  obtain ⟨p, hp1, hp2⟩ := LimB.covered_balls z (2 * L ^ (1 / 2 : ℝ)) (by linarith)
  have hpn : (p : ℝ) ≤ 225 * n₀ * L := by
    have hc1 : (Fintype.card ι : ℝ) ≤ n₀ := by exact_mod_cast hι
    have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL00]; norm_num
    calc (p : ℝ) ≤ 25 * (1 + 2 * L ^ (1 / 2 : ℝ)) ^ 2 * Fintype.card ι := hp2
      _ ≤ 25 * (3 * L ^ (1 / 2 : ℝ)) ^ 2 * n₀ := by gcongr; linarith
      _ = 225 * n₀ * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hsq]
  have hsub : nbhd (L ^ (1 / 3 : ℝ)) A ⊆ balls z fun _ => 3 * L ^ (1 / 2 : ℝ) := fun x hx =>
    le_trans (show dist x.2 (z x.1) ≤ 2 * L ^ (1 / 2 : ℝ) + L ^ (1 / 3 : ℝ) from LimB.nbhd_balls z _ _ hx) (show 2 * L ^ (1 / 2 : ℝ) + L ^ (1 / 3 : ℝ) ≤ 3 * L ^ (1 / 2 : ℝ) by linarith)
  set X := funOf F (KS S ω ι) with hX
  set B' := balls z fun _ => 3 * L ^ (1 / 2 : ℝ) with hB'
  have hsq6 : Real.sqrt (L ^ (1 / 3 : ℝ)) = L ^ (1 / 6 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL00.le]; norm_num
  have e1 := h1 ι p (L ^ (1 / 3 : ℝ)) A b1 hp1 f
  rw [hsq6] at e1
  have e2 : ‖X (f - S.KE ω A f)‖ ≤ D * (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := (X.le_of_opNorm_le (h2 ι).2.2.2 _).trans (mul_le_mul_of_nonneg_left hloc hD)
  set E := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e3 : L * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) ≤ E := by
    rw [Real.rpow_one] at b4
    have a1 : Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) = Real.exp (-(c₁ / 2 * L ^ (1 / 6 : ℝ))) * Real.exp (-(c₁ / 2 * L ^ (1 / 6 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [a1, ← mul_assoc]
    calc _ ≤ 1 * Real.exp (-(c₁ / 2 * L ^ (1 / 6 : ℝ))) := mul_le_mul_of_nonneg_right b4 (Real.exp_pos _).le
      _ ≤ E := by rw [one_mul, hE]; exact Real.exp_le_exp.2 (by linarith)
  have e4 : X f - S.KE ω B' (X f) = (X (S.KE ω A f) - S.KE ω B' (X (S.KE ω A f))) + (X (f - S.KE ω A f) - S.KE ω B' (X (f - S.KE ω A f))) := by
    have : X f = X (S.KE ω A f) + X (f - S.KE ω A f) := by rw [← map_add]; congr 1; abel
    rw [this, map_add]; abel
  rw [e4]
  calc _ ≤ ‖X (S.KE ω A f) - S.KE ω B' (X (S.KE ω A f))‖ + ‖X (f - S.KE ω A f) - S.KE ω B' (X (f - S.KE ω A f))‖ := norm_add_le _ _
    _ ≤ C₁ * p * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) * ‖f‖ + D * (q * E) := add_le_add ((LimB.norm_sub_KE_mono S hsub _).trans e1) ((LimB.norm_sub_KE_le S _ _).trans e2)
    _ ≤ C₁ * (225 * n₀ * L) * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ))) * q + D * (q * E) := by gcongr
    _ = C₁ * (225 * n₀) * q * (L * Real.exp (-(c₁ * L ^ (1 / 6 : ℝ)))) + D * (q * E) := by ring
    _ ≤ C₁ * (225 * n₀) * q * E + D * (q * E) := by gcongr
    _ ≤ (C₁ * (225 * n₀) + D + 1) * q * E := by nlinarith [mul_nonneg hq hE0.le]

/-- **The state after the cutoff** is smooth and localized, with bounded energies. -/
theorem smooth_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (𝒟 : OpData P) : ∀ c > 0, ∃ C c' L₀ : ℝ, 0 < C ∧ 0 < c' ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] (z z' : ι → Plane) (R q : ℝ) (v : T.HH ι),
    Fintype.card ι ≤ P.n₀ → 0 ≤ q → ‖v‖ ≤ q → ‖Em.emb ι v - S.KE ω (balls z fun _ => 2 * L ^ (1 / 2 : ℝ)) (Em.emb ι v)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) → (∀ i, 3 * L ^ (1 / 2 : ℝ) + dist (z i) (z' i) ≤ R) →
      Smooth Em z' R (C * q) (C * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ)))) (T.ecut 𝒟.φ ι v) ∧
        ‖Em.emb ι (T.ecut 𝒟.φ ι v) - S.KE ω (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) (Em.emb ι (T.ecut 𝒟.φ ι v))‖ ≤ C * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) ∧
          EnergiesIn (T.stepH ι) (Set.Iic (21 / 20 * P.Y)) (T.ecut 𝒟.φ ι v) := by
  intro c hc
  obtain ⟨Λ, hφ⟩ := 𝒟.φ_gevrey
  have hm := P.m_pos
  have hY := P.Y_large
  have ha : 0 < P.m / 4 := by positivity
  have hab : P.m / 4 < 21 / 20 * P.Y := by linarith
  obtain ⟨Λ₁, hΛ₁, hG⟩ := gevrey_exp (le_max_left _ _) (ha.le.trans hab.le) (gevrey_one_le hφ)
  set G := fun x => 𝒟.φ x * Real.exp x with hGd
  obtain ⟨C₁, c₁, L₁, hC₁, hc₁, h1⟩ := loc_fun (ω := ω) hIn hω ha hab hG P.n₀ c hc
  obtain ⟨C₂, c₂, L₂, hC₂, hc₂, h2⟩ := loc_fun (ω := ω) hIn hω ha hab hφ P.n₀ c hc
  obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le (ofEnergy G) (Fib.gevrey_ofEnergy hG) 1
  obtain ⟨D', hD'0, hD'⟩ := funOf_KS (ω := ω) hIn.lattice hω (Fib.gevrey_ofEnergy hG)
  set C := 1 + |D| + D' + C₁ + C₂ with hC
  have hC1 : 1 ≤ C := by rw [hC]; have := abs_nonneg D; linarith
  refine ⟨C, min c₁ c₂, max 0 (max L₁ L₂), by linarith, lt_min hc₁ hc₂, fun L hL ι _ z z' R q v hι hq hv hloc hR => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL0, hL1, hL2⟩ := hL
  have hr : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0 _
  have k1 : Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(min c₁ c₂ * L ^ (1 / 20 : ℝ))) := by gcongr; exact min_le_left _ _
  have k2 : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(min c₁ c₂ * L ^ (1 / 20 : ℝ))) := by gcongr; exact min_le_right _ _
  have hsub : (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) ⊆ balls z' fun _ => R := fun x hx => (dist_triangle x.2 (z x.1) (z' x.1)).trans ((add_le_add_left hx _).trans (hR x.1))
  have c1 : C₁ ≤ C := by rw [hC]; have := abs_nonneg D; linarith
  have c2 : C₂ ≤ C := by rw [hC]; have := abs_nonneg D; linarith
  by_cases hemp : IsEmpty ι
  · -- no factors
    have e1 : T.ecut 𝒟.φ ι = ContinuousLinearMap.id ℂ _ := by unfold ScalingLimit.ecut; rw [if_pos hemp]
    rw [e1, ContinuousLinearMap.id_apply]
    have hall : ∀ B : Set (ι × Plane), S.KE ω B (Em.emb ι v) = Em.emb ι v := fun B => by
      have : B = Set.univ := by ext x; exact hemp.elim x.1
      rw [this, KE_univ_emb]
    have hE0 := Real.exp_pos (-(min c₁ c₂ * L ^ (1 / 20 : ℝ)))
    have hCq : q ≤ C * q := le_mul_of_one_le_left hq hC1
    refine ⟨⟨⟨v, by rw [stepH_empty]; rfl, hv.trans hCq⟩, ⟨Em.emb ι v, v, hall _, by rw [LinearIsometry.norm_map]; exact hv.trans hCq, by rw [← emb_stepH, stepH_empty]; rfl, by rw [sub_self, norm_zero]; positivity⟩⟩, ?_, ?_⟩
    · rw [hall, sub_self, norm_zero]; positivity
    · intro g hg h0
      rw [stepH_empty]
      have h3 : cfc g (ContinuousLinearMap.id ℂ (T.HH ι)) = algebraMap ℝ (T.HH ι →L[ℂ] T.HH ι) (g 1) := by
        have := cfc_algebraMap (A := T.HH ι →L[ℂ] T.HH ι) (p := IsSelfAdjoint) (1 : ℝ) g
        rwa [map_one] at this
      have h4 : g 1 = 0 := by have := h0 0 (Set.mem_Iic.2 (by linarith : (0 : ℝ) ≤ 21 / 20 * P.Y)); rwa [neg_zero, Real.exp_zero] at this
      rw [h3, h4, map_zero]; rfl
  · have e1 : T.ecut 𝒟.φ ι = funOf 𝒟.φ (T.stepH ι) := by unfold ScalingLimit.ecut; rw [if_neg hemp]
    rw [e1]
    have hemb : Em.emb ι (funOf 𝒟.φ (T.stepH ι) v) = funOf 𝒟.φ (KS S ω ι) (Em.emb ι v) := Em.emb_fun ι 𝒟.φ v hφ.1.continuous (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hφ.2.1))
      (hφ.2.1.trans fun x hx => lt_of_lt_of_le ha hx.1)
    have hvn : ‖Em.emb ι v‖ ≤ q := by rw [LinearIsometry.norm_map]; exact hv
    set g₁ := funOf G (KS S ω ι) (Em.emb ι v) with hg₁
    have a1 := h1 L hL1 ι z q (Em.emb ι v) hι hq hvn hloc
    have a2 := h2 L hL2 ι z q (Em.emb ι v) hι hq hvn hloc
    have hCq : ∀ {C' : ℝ}, C' ≤ C → C' * q ≤ C * q := fun h => mul_le_mul_of_nonneg_right h hq
    set g₀ := S.KE ω (balls z' fun _ => R) g₁ with hg₀
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := ι) 1 one_pos (balls z' fun _ => R) (LimB.bounded_balls z' fun _ => R)
    refine ⟨⟨⟨funOf G (T.stepH ι) v, ?_, ?_⟩, ⟨g₀, Q g₁, LimB.KE_apply S subset_rfl g₁, ?_, hQ g₁, ?_⟩⟩, ?_, energiesIn_funOf _ hφ v⟩
    · exact (congrArg (fun A => A v) (Fib.funOf_exp (stepH_selfAdjoint ι) (Fib.gevrey_ofEnergy hG) (F := 𝒟.φ) fun x => mul_comm _ _).1).symm
    · refine ((funOf G (T.stepH ι)).le_of_opNorm_le (hD _ _ (norm_stepH_le ι)) v).trans ?_
      calc D * ‖v‖ ≤ |D| * q := mul_le_mul (le_abs_self D) hv (norm_nonneg _) (abs_nonneg _)
        _ ≤ C * q := hCq (by rw [hC]; linarith)
    · refine (LimB.norm_KE_apply_le S _ _).trans (((funOf G (KS S ω ι)).le_of_opNorm_le (hD' ι).2.2.2 _).trans ?_)
      calc D' * ‖Em.emb ι v‖ ≤ D' * q := mul_le_mul_of_nonneg_left hvn hD'0
        _ ≤ C * q := hCq (by rw [hC]; have := abs_nonneg D; linarith)
    · have e2 : KS S ω ι g₁ = Em.emb ι (funOf 𝒟.φ (T.stepH ι) v) := by
        rw [hemb]; exact congrArg (fun A => A (Em.emb ι v)) (Fib.funOf_exp (hD' ι).1 (Fib.gevrey_ofEnergy hG) (F := 𝒟.φ) fun x => mul_comm _ _).1
      rw [← (Em.emb ι).norm_map, map_sub, ← e2, hQ g₁]
      change ‖KS S ω ι g₁ - KS S ω ι g₀‖ ≤ _
      rw [← map_sub]
      refine (LimB.norm_Kheat_apply_le S _ _).trans (((LimB.norm_sub_KE_mono S hsub g₁).trans a1).trans ?_)
      exact mul_le_mul (hCq c1) k1 (Real.exp_pos _).le (by positivity)
    · rw [hemb]
      exact a2.trans (mul_le_mul (hCq c2) k2 (Real.exp_pos _).le (by positivity))

/-! ### Renaming the factors -/

/-- The functional calculus and unitary maps. -/
lemma cfc_unitary {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (U : X ≃ₗᵢ[ℂ] Y) {A : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (hA : IsSelfAdjoint A) (h : ∀ x, U (A x) = B (U x)) {f : ℝ → ℝ} (hf : Continuous f) (x : X) : U (cfc f A x) = cfc f B (U x) := by
  let φ := U.conjStarAlgEquiv
  have hφ : ∀ C, φ C = ((U : X →L[ℂ] Y).comp C).comp (U.symm : Y →L[ℂ] X) := fun C => rfl
  have h1 : φ A = B := by
    ext y
    change U (A (U.symm y)) = B y
    rw [h, LinearIsometryEquiv.apply_symm_apply]
  have h2 : φ (cfc f A) = cfc f B := by
    rw [← h1]
    have hc : Continuous φ := by
      have h3 : (φ : (X →L[ℂ] X) → (Y →L[ℂ] Y)) = fun C => ((U : X →L[ℂ] Y).comp C).comp (U.symm : Y →L[ℂ] X) := funext hφ
      rw [h3]
      exact (continuous_const.clm_comp continuous_id).clm_comp continuous_const
    exact StarAlgHomClass.map_cfc (S := ℂ) φ f A hf.continuousOn hc hA (hA.map φ)
  rw [← h2]
  change _ = U (cfc f A (U.symm (U x)))
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma rix_energies {ν ι : Type} [Fintype ν] [Fintype ι] (e : ν ≃ ι) {s : Set ℝ} {y : T.HH ι} (h : EnergiesIn (T.stepH ι) s y) : EnergiesIn (T.stepH ν) s (rix T e y) := by
  intro g hg h0
  rw [← cfc_unitary (B := T.stepH ν) (rix T e) (stepH_selfAdjoint ι) (fun x => rix_map e _ x) hg, h g hg h0, map_zero]

/-- The reading of a bijection keeps the norm. -/
lemma Kread_equiv_norm {ν ι : Type} [Fintype ν] [Fintype ι] (hω : (ω : Filter ℕ) ≤ atTop) (e : ν ≃ ι) (A : Set (ν × Plane)) (f : S.KK ω ν) : ‖S.Kread ω e A f‖ = ‖S.KE ω A f‖ := by
  choose J hJ using fun k => exists_ren S k e
  have hJn : ∀ k (f : S.L2 ν k), ‖J k f‖ = ‖f‖ := fun k f => by
    have h1 := (hJ k).inner f f
    rw [Real.exp_zero, sub_self, mul_zero, zero_mul] at h1
    have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    have h3 : Clus.SE S k Set.univ f = f := by rw [Clus.SE_eq_self_iff, copyAlg_univ]; exact Lp.aestronglyMeasurable f
    rw [h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    have h4 : ‖J k f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
  have hb : Ultra.OpBdd fun k => S.readN k e A := ⟨1, fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    change ‖S.readN k e A f‖ ≤ 1 * ‖f‖
    rw [(readN_equiv (hJ k) A).2, ContinuousLinearMap.comp_apply, hJn, one_mul]; exact Clus.EB_apply_norm_le S k A f⟩
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  rw [ScalingSequence.Kread, ScalingSequence.KE, Ultra.map_mk _ hb _ hx, Ultra.map_mk _ (LimB.opBdd_EB S _) _ hx]
  refine tendsto_nhds_unique (Ultra.norm_mk _ (hb.apply hx)) ((Ultra.norm_mk _ ((LimB.opBdd_EB S A).apply hx)).congr fun k => ?_)
  rw [(readN_equiv (hJ k) A).2, ContinuousLinearMap.comp_apply, hJn]

lemma pythagoras {ι : Type} [Fintype ι] (B : Set (ι × Plane)) (f : S.KK ω ι) : ‖f - S.KE ω B f‖ ^ 2 = ‖f‖ ^ 2 - ‖S.KE ω B f‖ ^ 2 := by
  have h1 : ⟪S.KE ω B f, f - S.KE ω B f⟫_ℂ = 0 := by
    rw [KE_inner, map_sub, LimB.KE_apply S subset_rfl, sub_self, inner_zero_right]
  have h2 := norm_add_sq (𝕜 := ℂ) (S.KE ω B f) (f - S.KE ω B f)
  rw [h1, add_sub_cancel] at h2
  simp only [map_zero, mul_zero, add_zero] at h2
  linarith

/-- The localization after a renaming. -/
lemma rix_loc {ν ι : Type} [Fintype ν] [Fintype ι] (hω : (ω : Filter ℕ) ≤ atTop) (e : ν ≃ ι) (A : Set (ν × Plane)) (y : T.HH ι) :
    ‖Em.emb ν (rix T e y) - S.KE ω A (Em.emb ν (rix T e y))‖ = ‖Em.emb ι y - S.KE ω (Clus.imgReg e A) (Em.emb ι y)‖ := by
  have h1 := Kread_equiv Em hω e A (rix T e y)
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  have h2 := Kread_equiv_norm hω e A (Em.emb ν (rix T e y))
  rw [h1] at h2
  have h3 : ‖Em.emb ν (rix T e y) - S.KE ω A (Em.emb ν (rix T e y))‖ ^ 2 = ‖Em.emb ι y - S.KE ω (Clus.imgReg e A) (Em.emb ι y)‖ ^ 2 := by
    rw [pythagoras, pythagoras, h2, LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-! ### Two cutoffs -/

/-- If two cutoffs change a vector a little, one of them does too. -/
lemma cut_twice {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {A : X →L[ℂ] X} (hA : ∀ w, 0 ≤ (⟪w, A w⟫_ℂ).re) (v : X) : ‖v - A v‖ ≤ ‖v - A (A v)‖ := by
  set w := v - A v with hw
  have h1 : v - A (A v) = w + A w := by rw [hw, map_sub]; abel
  rw [h1]
  have h2 : ‖w‖ ^ 2 ≤ (⟪w, w + A w⟫_ℂ).re := by
    rw [inner_add_right, Complex.add_re]
    have h3 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    linarith [hA w]
  have h4 : (⟪w, w + A w⟫_ℂ).re ≤ ‖w‖ * ‖w + A w‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

lemma ecut_pos (𝒟 : OpData P) {ι : Type} [Fintype ι] (w : T.HH ι) : 0 ≤ (⟪w, T.ecut 𝒟.φ ι w⟫_ℂ).re := by
  unfold ScalingLimit.ecut
  split_ifs
  · have : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    change 0 ≤ (⟪w, w⟫_ℂ).re
    rw [this]; positivity
  · have h1 : 0 ≤ cfc (ofEnergy 𝒟.φ) (T.stepH ι) := cfc_nonneg fun x _ => by
      unfold ofEnergy; split_ifs
      · exact le_rfl
      · exact (𝒟.φ_range _).1
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.1 h1).re_inner_nonneg_right w
    exact h2

end

end IsingCompleteness.Spc
