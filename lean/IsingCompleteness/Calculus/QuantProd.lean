-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantOp
public import IsingCompleteness.Calculus.QuantLocal

/-!
# Products of symbols, and the operators

`Dat.op σ Γ = ∫ f(p) G(j p) dμ(p)` for a representation `Γ`. The product of the operators of `n` symbols is the integral of `G(a₁) ⋯ G(a_n)` against the product data. The symbol of the product data vanishes near a point if
one of the symbols does.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {X T : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [TopologicalSpace T]

/-- Isometries that depend strongly continuously on a parameter, applied to a continuous function. -/
theorem continuous_apply₂ {A : T → Bd X} (hn : ∀ t x, ‖A t x‖ = ‖x‖) (hA : ∀ x, Continuous fun t => A t x) {y : T → X} (hy : Continuous y) :
    Continuous fun t => A t (y t) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 : Tendsto (fun t => A t (y t - y t₀)) (𝓝 t₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hn]
    have := (hy.tendsto t₀).sub_const (y t₀)
    rw [sub_self] at this
    simpa using this.norm
  have h2 := h1.add ((hA (y t₀)).tendsto t₀)
  rw [zero_add] at h2
  refine h2.congr fun t => ?_
  rw [map_sub, sub_add_cancel]

end

namespace Dat

section
variable {B₁ B₂ X : Type} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [MeasurableSpace B₁] [BorelSpace B₁] [SecondCountableTopology B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [MeasurableSpace B₂] [BorelSpace B₂] [SecondCountableTopology B₂] [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem weight_le (a : B₁) (b : B₂) (n : ℕ) : (1 + ‖(a, b)‖) ^ n ≤ (1 + ‖a‖) ^ n * (1 + ‖b‖) ^ n := by
  rw [← mul_pow]
  gcongr
  rw [Prod.norm_def]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h]; nlinarith [norm_nonneg a, norm_nonneg b]
  · rw [max_eq_left h]; nlinarith [norm_nonneg a, norm_nonneg b]

/-- The product of the data: the product of the densities as operators, and the pair of the frequencies. -/
noncomputable def prod (σ : Dat B₁ (Bd X)) (τ : Dat B₂ (Bd X)) : Dat (B₁ × B₂) (Bd X) where
  P := σ.P × τ.P
  μ := σ.μ.prod τ.μ
  f q := σ.f q.1 * τ.f q.2
  j q := (σ.j q.1, τ.j q.2)
  j_meas := (σ.j_meas.comp measurable_fst).prodMk (τ.j_meas.comp measurable_snd)
  mom n := by
    have hj : Measurable fun q : σ.P × τ.P => (σ.j q.1, τ.j q.2) := (σ.j_meas.comp measurable_fst).prodMk (τ.j_meas.comp measurable_snd)
    have hm : AEStronglyMeasurable (fun q : σ.P × τ.P => (((1 + ‖(σ.j q.1, τ.j q.2)‖) ^ n : ℝ) : ℂ) • (σ.f q.1 * τ.f q.2)) (σ.μ.prod τ.μ) :=
      (Complex.measurable_ofReal.comp (((hj.norm).const_add 1).pow_const n)).aestronglyMeasurable.smul
        ((σ.int_f.aestronglyMeasurable.comp_fst).mul (τ.int_f.aestronglyMeasurable.comp_snd))
    refine ((σ.int_norm n).mul_prod (τ.int_norm n)).mono' hm (Eventually.of_forall fun q => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖(σ.j q.1, τ.j q.2)‖) ^ n * ‖σ.f q.1 * τ.f q.2‖ ≤ ((1 + ‖σ.j q.1‖) ^ n * (1 + ‖τ.j q.2‖) ^ n) * (‖σ.f q.1‖ * ‖τ.f q.2‖) := by
          gcongr
          · exact weight_le _ _ n
          · exact norm_mul_le _ _
      _ = _ := by ring

theorem momN_prod_le (σ : Dat B₁ (Bd X)) (τ : Dat B₂ (Bd X)) (n : ℕ) : (σ.prod τ).momN n ≤ σ.momN n * τ.momN n := by
  rw [momN, momN, momN, ← integral_prod_mul]
  refine integral_mono ((σ.prod τ).int_norm n) ((σ.int_norm n).mul_prod (τ.int_norm n)) fun q => ?_
  change (1 + ‖(σ.j q.1, τ.j q.2)‖) ^ n * ‖σ.f q.1 * τ.f q.2‖ ≤ ((1 + ‖σ.j q.1‖) ^ n * ‖σ.f q.1‖) * ((1 + ‖τ.j q.2‖) ^ n * ‖τ.f q.2‖)
  calc (1 + ‖(σ.j q.1, τ.j q.2)‖) ^ n * ‖σ.f q.1 * τ.f q.2‖ ≤ ((1 + ‖σ.j q.1‖) ^ n * (1 + ‖τ.j q.2‖) ^ n) * (‖σ.f q.1‖ * ‖τ.f q.2‖) := by
        gcongr
        · exact weight_le _ _ n
        · exact norm_mul_le _ _
    _ = _ := by ring

theorem symL_prod [CompleteSpace X] (σ : Dat B₁ (Bd X)) (τ : Dat B₂ (Bd X)) (l : B₁ × B₂ →L[ℝ] ℝ) :
    (σ.prod τ).symL l = σ.symL (l.comp (ContinuousLinearMap.inl ℝ B₁ B₂)) * τ.symL (l.comp (ContinuousLinearMap.inr ℝ B₁ B₂)) := by
  have h := integral_prod_bilin (ContinuousLinearMap.mul ℂ (Bd X)) (σ.int_exp (l.comp (ContinuousLinearMap.inl ℝ B₁ B₂))) (τ.int_exp (l.comp (ContinuousLinearMap.inr ℝ B₁ B₂)))
  rw [ContinuousLinearMap.mul_apply'] at h
  rw [symL, symL, symL, ← h]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change Complex.exp (Complex.I * ((l (σ.j q.1, τ.j q.2) : ℝ) : ℂ)) • (σ.f q.1 * τ.f q.2) =
    (Complex.exp (Complex.I * ((l (σ.j q.1, 0) : ℝ) : ℂ)) • σ.f q.1) * (Complex.exp (Complex.I * ((l (0, τ.j q.2) : ℝ) : ℂ)) • τ.f q.2)
  have e : l (σ.j q.1, τ.j q.2) = l (σ.j q.1, 0) + l (0, τ.j q.2) := by rw [← map_add]; simp
  rw [smul_mul_smul_comm, ← Complex.exp_add, e]
  congr 2
  push_cast
  ring

theorem app_prod [CompleteSpace X] (σ : Dat B₁ (Bd X)) (τ : Dat B₂ (Bd X)) {ψ : B₁ × B₂ → X} (hψ : Continuous ψ) {C : ℝ} {n : ℕ} (h : ∀ a, ‖ψ a‖ ≤ C * (1 + ‖a‖) ^ n) :
    (σ.prod τ).app ψ = σ.app fun a => τ.app fun b => ψ (a, b) := by
  have h1 := integral_prod _ ((σ.prod τ).int_app hψ h)
  rw [app]
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  have hint : Integrable (fun p' => τ.f p' (ψ (σ.j p, τ.j p'))) τ.μ := by
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (h 0)
      simpa using this
    refine τ.int_app (ψ := fun b => ψ (σ.j p, b)) (by fun_prop) (C := C * (1 + ‖σ.j p‖) ^ n) (n := n) fun b => (h _).trans ?_
    rw [mul_assoc]
    gcongr
    exact weight_le _ _ n
  change ∫ p', σ.f p (τ.f p' (ψ (σ.j p, τ.j p'))) ∂τ.μ = σ.f p (∫ p', τ.f p' (ψ (σ.j p, τ.j p')) ∂τ.μ)
  exact ContinuousLinearMap.integral_comp_comm _ hint

end

section
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The first entry and the others. -/
noncomputable def consL (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) : V × (Fin n → V) →L[ℝ] (Fin (n + 1) → V) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ V (Fin n → V)) fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ V (Fin n → V)))

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem consL_zero (n : ℕ) (q : V × (Fin n → V)) : consL V n q 0 = q.1 := rfl

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem consL_succ (n : ℕ) (q : V × (Fin n → V)) (i : Fin n) : consL V n q i.succ = q.2 i := rfl

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem norm_consL (n : ℕ) (q : V × (Fin n → V)) : ‖consL V n q‖ ≤ ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact norm_fst_le q
  · exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)

/-- The product data of `n` symbols. -/
noncomputable def tup : ∀ {n : ℕ}, (Fin n → Dat V (Bd X)) → Dat (Fin n → V) (Bd X)
  | 0, _ =>
    { P := Unit
      μ := Measure.dirac ()
      f := fun _ => 1
      j := fun _ => 0
      j_meas := measurable_const
      mom := fun _ => integrable_const _ }
  | _ + 1, σ => ((σ 0).prod (tup fun i => σ i.succ)).push (consL V _)

theorem momN_push_le {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup B'] [NormedSpace ℝ B'] [MeasurableSpace B'] [BorelSpace B']
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] (σ : Dat B M) (S : B →L[ℝ] B') (hS : ∀ b, ‖S b‖ ≤ ‖b‖) (n : ℕ) : (σ.push S).momN n ≤ σ.momN n :=
  integral_mono ((σ.push S).int_norm n) (σ.int_norm n) fun p => by
    change (1 + ‖S (σ.j p)‖) ^ n * ‖σ.f p‖ ≤ (1 + ‖σ.j p‖) ^ n * ‖σ.f p‖
    gcongr
    exact hS _

theorem momN_tup_le {n : ℕ} (σ : Fin n → Dat V (Bd X)) (m : ℕ) : (tup σ).momN m ≤ max 1 ‖(1 : Bd X)‖ * ∏ i, (σ i).momN m := by
  induction n with
  | zero =>
    have : (tup σ).momN m = ‖(1 : Bd X)‖ := by
      change ∫ _p : Unit, (1 + ‖(0 : Fin 0 → V)‖) ^ m * ‖(1 : Bd X)‖ ∂(Measure.dirac ()) = _
      simp [-Matrix.zero_empty]
    rw [this]; simp
  | succ n ih =>
    refine (momN_push_le _ _ (norm_consL n) m).trans ((momN_prod_le _ _ m).trans ?_)
    rw [Fin.prod_univ_succ]
    calc (σ 0).momN m * (tup fun i => σ i.succ).momN m ≤ (σ 0).momN m * (max 1 ‖(1 : Bd X)‖ * ∏ i : Fin n, (σ i.succ).momN m) :=
          mul_le_mul_of_nonneg_left (ih _) (momN_nonneg _ _)
      _ = _ := by ring

/-- If one of the symbols vanishes near its variable, so does the symbol of the product data. -/
theorem symL_tup [CompleteSpace X] {n : ℕ} (σ : Fin n → Dat V (Bd X)) (l₀ : (Fin n → V) →L[ℝ] ℝ) (i : Fin n)
    (h : ∀ᶠ l in 𝓝 (l₀.comp (ContinuousLinearMap.single ℝ (fun _ => V) i)), (σ i).symL l = 0) : ∀ᶠ l in 𝓝 l₀, (tup σ).symL l = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hs : ∀ l : (Fin (n + 1) → V) →L[ℝ] ℝ, (tup σ).symL l = (σ 0).symL ((l.comp (consL V n)).comp (ContinuousLinearMap.inl ℝ V (Fin n → V))) *
        (tup fun i => σ i.succ).symL ((l.comp (consL V n)).comp (ContinuousLinearMap.inr ℝ V (Fin n → V))) := fun l =>
      symL_prod (σ 0) (tup fun i => σ i.succ) (l.comp (consL V n))
    have hc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] (Fin (n + 1) → V)), Tendsto (fun l : (Fin (n + 1) → V) →L[ℝ] ℝ => l.comp A) (𝓝 l₀) (𝓝 (l₀.comp A)) :=
      fun A => (by fun_prop : Continuous fun l : (Fin (n + 1) → V) →L[ℝ] ℝ => l.comp A).tendsto l₀
    revert h
    refine Fin.cases (fun h => ?_) (fun i h => ?_) i
    · have e : (consL V n).comp (ContinuousLinearMap.inl ℝ V (Fin n → V)) = ContinuousLinearMap.single ℝ (fun _ => V) 0 := by
        ext x k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp [consL_zero]
        · simp [consL_succ]
      filter_upwards [(hc (ContinuousLinearMap.single ℝ (fun _ => V) 0)).eventually h] with l hl
      rw [hs, ContinuousLinearMap.comp_assoc, e, hl, zero_mul]
    · have e : (consL V n).comp (ContinuousLinearMap.inr ℝ V (Fin n → V)) ∘SL ContinuousLinearMap.single ℝ (fun _ => V) i = ContinuousLinearMap.single ℝ (fun _ => V) i.succ := by
        ext x k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp [consL_zero]
        · by_cases hk : k = i
          · subst hk; simp [consL_succ]
          · simp [consL_succ, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h => hk (Fin.succ_injective _ h))]
      have h' := ih (fun i => σ i.succ) (l₀.comp ((consL V n).comp (ContinuousLinearMap.inr ℝ V (Fin n → V)))) i (by
        rw [ContinuousLinearMap.comp_assoc, e]; exact h)
      filter_upwards [(hc _).eventually h'] with l hl
      rw [hs, ContinuousLinearMap.comp_assoc _ _ (ContinuousLinearMap.inr ℝ V (Fin n → V)), hl, mul_zero]

end

section
variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔾 : LocGroup E V} {h : ℝ}

/-- **The operator of a symbol.** -/
noncomputable def op (σ : Dat V (Bd X)) (Γ : LocRep 𝔾 h X) : Bd X :=
  LinearMap.mkContinuous
    { toFun := fun x => σ.app fun a => Γ.G a x
      map_add' := fun x y => by
        have hb : ∀ x a, ‖Γ.G a x‖ ≤ ‖x‖ * (1 + ‖a‖) ^ 0 := fun x a => by simp [Γ.norm_G]
        rw [app, app, app, ← integral_add (σ.int_app (Γ.cont_G x) (hb x)) (σ.int_app (Γ.cont_G y) (hb y))]
        simp only [map_add]
      map_smul' := fun c x => by
        rw [app, app, RingHom.id_apply, ← integral_smul]
        simp only [map_smul] } (σ.momN 0) fun x => by
    have hb : ∀ a, ‖Γ.G a x‖ ≤ ‖x‖ * (1 + ‖a‖) ^ 0 := fun a => by simp [Γ.norm_G]
    rw [mul_comm]
    exact σ.norm_app_le hb

theorem op_apply (σ : Dat V (Bd X)) (Γ : LocRep 𝔾 h X) (x : X) : σ.op Γ x = σ.app fun a => Γ.G a x := rfl

theorem norm_op_le (σ : Dat V (Bd X)) (Γ : LocRep 𝔾 h X) : ‖σ.op Γ‖ ≤ σ.momN 0 := LinearMap.mkContinuous_norm_le _ (σ.momN_nonneg 0) _

/-- The values of the density commute with the motions. -/
def Comm (σ : Dat V (Bd X)) (Γ : LocRep 𝔾 h X) : Prop := ∀ p a x, σ.f p (Γ.G a x) = Γ.G a (σ.f p x)

/-- The product of the operators of `n` symbols, applied to a vector. -/
noncomputable def opn (Γ : LocRep 𝔾 h X) : ∀ {n : ℕ}, (Fin n → Dat V (Bd X)) → X → X
  | 0, _, x => x
  | _ + 1, σ, x => (σ 0).op Γ (opn Γ (fun i => σ i.succ) x)

end

end Dat

section
variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔾 : LocGroup E V} {h : ℝ}

/-- `G(a₁) ⋯ G(a_n)`. -/
noncomputable def LocRep.Gpr (Γ : LocRep 𝔾 h X) : ∀ {n : ℕ}, (Fin n → V) → Bd X
  | 0, _ => 1
  | _ + 1, a => Γ.G (a 0) * Γ.Gpr fun i => a i.succ

theorem LocRep.norm_Gpr (Γ : LocRep 𝔾 h X) {n : ℕ} (a : Fin n → V) (x : X) : ‖Γ.Gpr a x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Γ.norm_G _ _).trans (ih _)

theorem LocRep.cont_Gpr (Γ : LocRep 𝔾 h X) {n : ℕ} (x : X) : Continuous fun a : Fin n → V => Γ.Gpr a x := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_apply₂ (A := fun a : Fin (n + 1) → V => Γ.G (a 0)) (fun a => Γ.norm_G _) (fun x => (Γ.cont_G x).comp (continuous_apply 0))
      (ih.comp (continuous_pi fun i => continuous_apply i.succ))

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- The product of operators as one integral. -/
theorem Dat.opn_eq [CompleteSpace X] (Γ : LocRep 𝔾 h X) {n : ℕ} (σ : Fin n → Dat V (Bd X)) (hσ : ∀ i, (σ i).Comm Γ) (x : X) :
    Dat.opn Γ σ x = (Dat.tup σ).app fun a => Γ.Gpr a x := by
  induction n with
  | zero =>
    change x = ∫ _p : Unit, (1 : Bd X) ((1 : Bd X) x) ∂(Measure.dirac ())
    simp
  | succ n ih =>
    have hc : Continuous fun q : V × (Fin n → V) => Γ.Gpr (Dat.consL V n q) x := (Γ.cont_Gpr x).comp (Dat.consL V n).continuous
    have hb : ∀ q : V × (Fin n → V), ‖Γ.Gpr (Dat.consL V n q) x‖ ≤ ‖x‖ * (1 + ‖q‖) ^ 0 := fun q => by simp [Γ.norm_Gpr]
    have h1 : (Dat.tup σ).app (fun a => Γ.Gpr a x) = ((σ 0).prod (Dat.tup fun i => σ i.succ)).app fun q => Γ.Gpr (Dat.consL V n q) x := rfl
    rw [h1, Dat.app_prod _ _ hc hb]
    change (σ 0).op Γ (Dat.opn Γ (fun i => σ i.succ) x) = _
    rw [ih (fun i => σ i.succ) fun i => hσ i.succ, Dat.op_apply]
    congr 1
    funext a
    have hint : Integrable (fun p => (Dat.tup fun i => σ i.succ).f p (Γ.Gpr ((Dat.tup fun i => σ i.succ).j p) x)) (Dat.tup fun i => σ i.succ).μ :=
      (Dat.tup fun i => σ i.succ).int_app (ψ := fun b => Γ.Gpr b x) (Γ.cont_Gpr x) (C := ‖x‖) (n := 0) fun b => by simp [Γ.norm_Gpr]
    rw [Dat.app, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hcomm : ∀ {m : ℕ} (τ : Fin m → Dat V (Bd X)), (∀ i, (τ i).Comm Γ) → ∀ p a x, (Dat.tup τ).f p (Γ.G a x) = Γ.G a ((Dat.tup τ).f p x) := by
      intro m
      induction m with
      | zero => intro τ _ p a x; rfl
      | succ m ihm =>
        intro τ hτ p a x
        change (τ 0).f p.1 ((Dat.tup fun i => τ i.succ).f p.2 (Γ.G a x)) = Γ.G a ((τ 0).f p.1 ((Dat.tup fun i => τ i.succ).f p.2 x))
        rw [ihm (fun i => τ i.succ) (fun i => hτ i.succ), hτ 0]
    exact (hcomm (fun i => σ i.succ) (fun i => hσ i.succ) p a _).symm

end

end IsingCompleteness.Quant
