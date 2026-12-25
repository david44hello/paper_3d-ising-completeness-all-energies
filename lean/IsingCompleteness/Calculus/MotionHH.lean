-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionFc
public import IsingCompleteness.Calculus.MotionMul
public import IsingCompleteness.Calculus.MotionGevrey
public import IsingCompleteness.Proofs.Basics

/-!
# Energies in the product of several copies of the limit theory
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-! ### One factor -/

theorem norm_heat_le (t : ℝ) (ht : 0 ≤ t) : ‖T.heat t‖ ≤ 1 := by
  rw [← heatC_real t ht]
  exact norm_heatC_le (by simpa using ht)

theorem heat_isPositive (t : ℝ) (ht : 0 ≤ t) : (T.heat t).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have h : ⟪T.heat t ψ, ψ⟫_ℂ = ((∫ k, Real.exp (-(t * k.2.2)) ∂(T.spec ψ) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, T.spec_heat ψ t ht, Complex.conj_ofReal]
  rw [h]
  exact ⟨by simp, by simpa using integral_nonneg fun k => (Real.exp_pos _).le⟩

theorem heat_U (t : ℝ) (ht : 0 ≤ t) (a : Vec3) : (T.heat t).comp (T.U a) = (T.U a).comp (T.heat t) := by
  have h1 : Bd fun k : Vec3 => Complex.exp (-(((t : ℝ) : ℂ) * (max k.2.2 0 : ℝ))) := bd_heatC (by simpa using ht)
  have h2 : Bd fun k : Vec3 => Complex.exp (Complex.I * (mink k a : ℝ)) := bd_exp ((Complex.measurable_ofReal.comp (measurable_mink a)).const_mul _) fun k => by simp
  rw [← heatC_real t ht, U_eq_mulOp]
  unfold heatC
  rw [mulOp_mul h1 h2, mulOp_mul h2 h1]
  congr 1
  funext k
  exact mul_comm _ _

/-! ### Several factors -/

theorem prod_le_one' {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i, f i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i

theorem norm_map_le_one {A : ι → T.H →L[ℂ] T.H} (h : ∀ i, ‖A i‖ ≤ 1) : ‖(HT.map A : T.HH ι →L[ℂ] T.HH ι)‖ ≤ 1 :=
  (HT.norm_map_le A).trans (prod_le_one' (fun _ => norm_nonneg _) h)

theorem stepH_pos : (T.stepH ι).IsPositive := HT.map_nonneg _ fun _ => heat_isPositive 1 zero_le_one

theorem norm_stepH_le : ‖T.stepH ι‖ ≤ 1 := norm_map_le_one fun _ => norm_heat_le 1 zero_le_one

/-- `e^{-ζ H}` for the total energy. -/
noncomputable def heatCH (T : ScalingLimit S) (ι : Type) [Fintype ι] (ζ : ℂ) : T.HH ι →L[ℂ] T.HH ι := HT.map fun _ => heatC T ζ

theorem heatCH_real (t : ℝ) (ht : 0 ≤ t) : heatCH T ι t = T.heatH fun _ => t := congrArg HT.map (funext fun _ => heatC_real t ht)

theorem heatCH_one : heatCH T ι 1 = T.stepH ι := by
  have := heatCH_real (T := T) (ι := ι) 1 zero_le_one
  rw [Complex.ofReal_one] at this
  exact this

theorem heatCH_add {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) (v : T.HH ι) : heatCH T ι ζ (heatCH T ι ζ' v) = heatCH T ι (ζ + ζ') v := by
  have h : (heatCH T ι ζ).comp (heatCH T ι ζ') = heatCH T ι (ζ + ζ') := (HT.map_comp _ _).trans (congrArg HT.map (funext fun _ => heatC_add hζ hζ'))
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) h

theorem stepH_pow (n : ℕ) (v : T.HH ι) : (T.stepH ι ^ n) v = T.heatH (fun _ => (n : ℝ)) v := by
  rw [← heatCH_real _ (Nat.cast_nonneg n)]
  induction n with
  | zero =>
    have h : heatCH T ι ((0 : ℕ) : ℝ) = ContinuousLinearMap.id ℂ _ := by
      have h0 : heatC T ((0 : ℕ) : ℝ) = ContinuousLinearMap.id ℂ T.H := by
        have h1 := heatC_im (T := T) 0
        rw [Complex.ofReal_zero, zero_mul, neg_zero] at h1
        rw [Nat.cast_zero, Complex.ofReal_zero, h1]
        exact T.U_zero
      exact (congrArg HT.map (funext fun _ => h0)).trans HT.map_id
    rw [h, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ']
    change T.stepH ι ((T.stepH ι ^ n) v) = _
    rw [ih, ← heatCH_one, heatCH_add (by simp) (by simp)]
    congr 2
    push_cast
    ring

theorem stepH_vacN : T.stepH ι (T.vacN ι) = T.vacN ι := by
  unfold ScalingLimit.stepH ScalingLimit.vacN
  rw [HT.map_tp]
  exact congrArg HT.tp (funext fun _ => Basics.heat_vac 1 zero_le_one)

theorem fc_vacN {g : ℝ → ℝ} (hg : Continuous g) (v : T.HH ι) (hv : ⟪T.vacN ι, v⟫_ℂ = 0) : ⟪T.vacN ι, fc g (T.stepH ι) v⟫_ℂ = 0 := by
  rw [← fc_symm, fc_eigen stepH_pos norm_stepH_le hg stepH_vacN, inner_smul_left, hv, mul_zero]

/-- An operator `B = ⊗ B_i` that commutes with the energy in every factor. -/
theorem stepH_comm {B : ι → T.H →L[ℂ] T.H} (h : ∀ i, (T.heat 1).comp (B i) = (B i).comp (T.heat 1)) (v : T.HH ι) :
    T.stepH ι (HT.map B v) = HT.map B (T.stepH ι v) := by
  have e : (T.stepH ι).comp (HT.map B) = (HT.map B).comp (T.stepH ι) :=
    (HT.map_comp _ _).trans ((congrArg HT.map (funext h)).trans (HT.map_comp _ _).symm)
  exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L v) e

theorem moveH_comm (b : ι → Plane) (v : T.HH ι) : T.stepH ι (T.moveH b v) = T.moveH b (T.stepH ι v) := stepH_comm (fun _ => heat_U 1 zero_le_one _) v

theorem norm_moveH (b : ι → Plane) (v : T.HH ι) : ‖T.moveH b v‖ = ‖v‖ := HT.norm_map_of_isometry _ (fun _ => T.U_norm _) v

theorem norm_boostH (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (v : T.HH ι) : ‖T.boostH j z η v‖ = ‖v‖ :=
  HT.norm_map_of_isometry _ (fun i x => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.U_norm, T.boost_norm, T.U_norm]) v

/-! ### The vacuum -/

/-- An operator `⊗ B_i` with `B_i Ω = Ω` and isometric `B_i` keeps vectors orthogonal to the vacuum. -/
theorem vac_perp {B : ι → T.H →L[ℂ] T.H} (h : ∀ i, B i T.vac = T.vac) (hu : ∀ i x, ‖B i x‖ = ‖x‖) (v : T.HH ι) : ⟪T.vacN ι, HT.map B v⟫_ℂ = ⟪T.vacN ι, v⟫_ℂ := by
  have h1 : HT.map B (T.vacN ι) = T.vacN ι := by
    unfold ScalingLimit.vacN
    rw [HT.map_tp]
    exact congrArg HT.tp (funext h)
  have h2 := (⟨(HT.map B : T.HH ι →L[ℂ] T.HH ι).toLinearMap, HT.norm_map_of_isometry B hu⟩ : T.HH ι →ₗᵢ[ℂ] T.HH ι).inner_map_map (T.vacN ι) v
  change ⟪HT.map B (T.vacN ι), HT.map B v⟫_ℂ = _ at h2
  rwa [h1] at h2

theorem boost_vac (j : Fin 2) (η : ℝ) : T.boost j η T.vac = T.vac := by
  rw [← HR.vecL_nil, HR.vecL_bo]
  rfl

theorem moveH_vac (b : ι → Plane) (v : T.HH ι) : ⟪T.vacN ι, T.moveH b v⟫_ℂ = ⟪T.vacN ι, v⟫_ℂ := vac_perp (fun _ => HR.U_vac T _) (fun _ => T.U_norm _) v

theorem boostH_vac (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (v : T.HH ι) : ⟪T.vacN ι, T.boostH j z η v⟫_ℂ = ⟪T.vacN ι, v⟫_ℂ :=
  vac_perp (fun i => by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, HR.U_vac, boost_vac, HR.U_vac])
    (fun i x => by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.U_norm, T.boost_norm, T.U_norm]) v

/-! ### Boosts and energies -/

theorem boostH_energy (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (l : ℝ) (hη : ∀ i, |η i| ≤ l) {Y : ℝ} (hY : 0 ≤ Y) {v : T.HH ι} (hv : EnergiesIn (T.stepH ι) (Set.Iic Y) v) :
    EnergiesIn (T.stepH ι) (Set.Iic (Real.exp l * Y)) (T.boostH j z η v) := by
  have key : ∀ p q : ℕ, 0 < q → Real.exp l ≤ p / q → EnergiesIn (T.stepH ι) (Set.Iic (p * Y / q)) (T.boostH j z η v) := by
    intro p q hq hpq
    have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    refine energiesIn_of_growth stepH_pos norm_stepH_le (C := ‖v‖) hq fun n => ?_
    obtain ⟨w, hw, hwn⟩ := exists_pow stepH_pos norm_stepH_le hv (n * p)
    have hC : ∀ i, ∃ C : T.H →L[ℂ] T.H, ‖C‖ ≤ 1 ∧ (T.boost j (η i)).comp (T.heat ((n * p : ℕ) : ℝ)) = (T.heat ((n * q : ℕ) : ℝ)).comp (C.comp (T.boost j (η i))) := fun i => by
      refine boost_heat j (η i) _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
      have h1 : Real.exp |η i| * q ≤ p := by
        calc Real.exp |η i| * q ≤ Real.exp l * q := by gcongr; exact hη i
          _ ≤ p / q * q := by gcongr
          _ = p := div_mul_cancel₀ _ hq'.ne'
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      push_cast
      calc (n : ℝ) * q * Real.exp |η i| = n * (Real.exp |η i| * q) := by ring
        _ ≤ n * p := by gcongr
    choose C hC1 hC2 using hC
    refine ⟨HT.map (fun i => (T.U ((z i).1, (z i).2, 0)).comp ((C i).comp ((T.boost j (η i)).comp (T.U (-(z i).1, -(z i).2, 0))))) w, ?_, ?_⟩
    · rw [← hw, stepH_pow, stepH_pow]
      have e : (T.heatH fun _ : ι => ((n * q : ℕ) : ℝ)).comp (HT.map (fun i => (T.U ((z i).1, (z i).2, 0)).comp ((C i).comp ((T.boost j (η i)).comp (T.U (-(z i).1, -(z i).2, 0)))))) =
          (T.boostH j z η).comp (T.heatH fun _ : ι => ((n * p : ℕ) : ℝ)) := by
        refine (HT.map_comp _ _).trans (Eq.trans ?_ (HT.map_comp _ _).symm)
        refine congrArg HT.map (funext fun i => ?_)
        ext x
        have e1 := fun a (y : T.H) => congrArg (fun L : T.H →L[ℂ] T.H => L y) (heat_U (T := T) ((n * q : ℕ) : ℝ) (Nat.cast_nonneg _) a)
        have e2 := fun a (y : T.H) => congrArg (fun L : T.H →L[ℂ] T.H => L y) (heat_U (T := T) ((n * p : ℕ) : ℝ) (Nat.cast_nonneg _) a)
        have e3 := fun (y : T.H) => congrArg (fun L : T.H →L[ℂ] T.H => L y) (hC2 i)
        simp only [ContinuousLinearMap.comp_apply] at e1 e2 e3 ⊢
        rw [e1, ← e3, e2]
      exact congrArg (fun L : T.HH ι →L[ℂ] T.HH ι => L w) e
    · refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_map_le_one fun i => ?_) w).trans ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        simp only [ContinuousLinearMap.comp_apply]
        rw [T.U_norm]
        refine (ContinuousLinearMap.le_of_opNorm_le _ (hC1 i) _).trans ?_
        rw [T.boost_norm, T.U_norm]
      · rw [one_mul, mul_comm ‖v‖]
        exact_mod_cast hwn
  refine energiesIn_of_forall_gt stepH_pos norm_stepH_le fun Y' hY' => ?_
  rcases hY.eq_or_lt with h0 | h0
  · subst h0
    obtain ⟨p, hp⟩ := exists_nat_ge (Real.exp l)
    have := key p 1 one_pos (by simpa using hp)
    refine EnergiesIn.mono this (Set.Iic_subset_Iic.2 ?_)
    rw [mul_zero, zero_div]
    rw [mul_zero] at hY'
    exact le_of_lt hY'
  · have h1 : Real.exp l < Y' / Y := (lt_div_iff₀ h0).2 hY'
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
    have hr0 : (0 : ℝ) < r := (Real.exp_pos l).trans hr1
    have hr0' : 0 < r := by exact_mod_cast hr0
    have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.2 hr0').le
      exact_mod_cast this
    have hr3 : (r : ℝ) = (r.num.toNat : ℕ) / (r.den : ℕ) := by rw [hnum]; exact Rat.cast_def r
    refine EnergiesIn.mono (key r.num.toNat r.den r.den_pos (by rw [← hr3]; exact hr1.le)) (Set.Iic_subset_Iic.2 ?_)
    rw [mul_div_right_comm, ← hr3]
    exact ((lt_div_iff₀ h0).1 hr2).le

/-! ### The embedding -/

/-- An isometry that intertwines two positive contractions intertwines their functions. -/
theorem intertwine {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {A : X →L[ℂ] X} {B : Z →L[ℂ] Z} (hA : A.IsPositive) (hA1 : ‖A‖ ≤ 1) (hB : B.IsPositive) (hB1 : ‖B‖ ≤ 1) (J : X →L[ℂ] Z) (h : ∀ v, J (A v) = B (J v))
    {g : ℝ → ℝ} (hg : Continuous g) (v : X) : J (fc g A v) = fc g B (J v) := by
  have hp : ∀ p : Polynomial ℝ, J (fc (fun x => p.eval x) A v) = fc (fun x => p.eval x) B (J v) := by
    intro p
    have e1 : fc (fun x => p.eval x) A = Polynomial.aeval A p := cfc_polynomial p A hA.isSelfAdjoint
    have e2 : fc (fun x => p.eval x) B = Polynomial.aeval B p := cfc_polynomial p B hB.isSelfAdjoint
    rw [e1, e2]
    clear e1 e2
    have hn : ∀ (n : ℕ), J ((A ^ n) v) = (B ^ n) (J v) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ']; change J (A ((A ^ n) v)) = B ((B ^ n) (J v)); rw [h, ih]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, _root_.add_apply, _root_.add_apply, map_add, hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
      change J (c • (A ^ n) v) = c • (B ^ n) (J v)
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, hn]
  refine eq_of_forall_dist_le fun ε hε => ?_
  set D := ‖J‖ * ‖v‖ + ‖J v‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  have hδ : 0 < ε / D := by positivity
  obtain ⟨p, hpg⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn _ hδ
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x - p.eval x| ≤ ε / D := fun x hx => by rw [abs_sub_comm]; exact (hpg x hx).le
  have h1 : ‖J (fc g A v) - J (fc (fun x => p.eval x) A v)‖ ≤ ‖J‖ * (ε / D * ‖v‖) := by
    rw [← map_sub, ← fc_sub hg p.continuous]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fc_le hA hA1 hδ.le hb v) (norm_nonneg _))
  have h2 : ‖fc g B (J v) - fc (fun x => p.eval x) B (J v)‖ ≤ ε / D * ‖J v‖ := by
    rw [← fc_sub hg p.continuous]
    exact norm_fc_le hB hB1 hδ.le hb _
  rw [dist_eq_norm]
  calc ‖J (fc g A v) - fc g B (J v)‖ = ‖(J (fc g A v) - J (fc (fun x => p.eval x) A v)) - (fc g B (J v) - fc (fun x => p.eval x) B (J v))‖ := by rw [hp]; congr 1; abel
    _ ≤ ‖J‖ * (ε / D * ‖v‖) + ε / D * ‖J v‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = ε / D * (‖J‖ * ‖v‖ + ‖J v‖) := by ring
    _ ≤ ε / D * D := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ hD0.ne'

variable (Em : T.Embedding ω)

theorem Kheat_one_pos (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : (S.Kheat ω fun _ : ι => 1).IsPositive := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  rw [Kheat_one]
  refine Ultra.map_nonneg _ (opBdd_step1 ι) ?_
  filter_upwards [ev_ge hω k₀] with k hk using (hk₀ k hk ι).heat_pos _

theorem Kheat_one_norm : ‖S.Kheat ω fun _ : ι => 1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => (norm_Kheat_le _ f).trans_eq (one_mul _).symm

theorem emb_step (v : T.HH ι) : Em.emb ι (T.stepH ι v) = S.Kheat ω (fun _ => 1) (Em.emb ι v) := Em.emb_heat ι (fun _ => 1) v fun _ => zero_le_one

theorem emb_fc (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {g : ℝ → ℝ} (hg : Continuous g) (v : T.HH ι) :
    Em.emb ι (fc g (T.stepH ι) v) = fc g (S.Kheat ω fun _ => 1) (Em.emb ι v) :=
  intertwine stepH_pos norm_stepH_le (Kheat_one_pos hIn hω) Kheat_one_norm (Em.emb ι).toContinuousLinearMap (emb_step Em) hg v

theorem emb_vacN : Em.emb ι (T.vacN ι) = Kone ω S ι := Em.emb_vac ι

include Em in
/-- The gap in the product of the copies. -/
theorem gap_HH (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {γ : ℝ} (hγ : 0 < γ) (hγm : γ < T.m) (v : T.HH ι) (hv : ⟪T.vacN ι, v⟫_ℂ = 0) :
    ‖T.stepH ι v‖ ≤ Real.exp (-γ) * ‖v‖ := by
  rw [← (Em.emb ι).norm_map, ← (Em.emb ι).norm_map v, emb_step]
  refine Kgap hIn hω hγ hγm _ ?_
  rw [← emb_vacN Em, LinearIsometry.inner_map_map, hv]

include Em in
theorem energies_gap (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {γ Y : ℝ} (hγ : 0 < γ) (hγm : γ < T.m) {v : T.HH ι} (h0 : ⟪T.vacN ι, v⟫_ℂ = 0)
    (hv : EnergiesIn (T.stepH ι) (Set.Iic Y) v) : EnergiesIn (T.stepH ι) (Set.Icc γ Y) v := by
  have h1 : γ < (γ + T.m) / 2 := by linarith
  refine energiesIn_Icc stepH_pos norm_stepH_le h1 hv fun g hg => ?_
  exact gap_HH Em hIn hω (by linarith) (by linarith) _ (fc_vacN hg v h0)

end

end IsingCompleteness.Mot
