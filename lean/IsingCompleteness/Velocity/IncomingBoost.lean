-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.IncomingTheta
public import IsingCompleteness.Limit.BoostsShift

/-!
# The time reflection and the boosts

`Θ U(Λ_η) = U(Λ_{-η}) Θ`. Both sides, as groups in `η`, have the same derivative at `η = 0` on the products of fields at ordered Euclidean times, because the infinitesimal rotation maps real
tests to real tests. So both agree with the group of the rotations from the theorem of Klein and Landau (`LimB.exists_KL`), by the argument of `LimB.op_eq_on_products`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.Incoming
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span IsingCompleteness.LimB

variable {S : ScalingSequence} {T : ScalingLimit S} {i : Fin 2} {κ : ℝ}

/-- A group with the derivative of the rotations on ordered products agrees with the group of the rotations there. -/
lemma op_eq_of_deriv {V V' : UGroup T.H}
    (hV : ∀ (n : ℕ) (f : Fin n → Vec3 → ℝ), Ord f → HasDerivAt (fun t => V.op t (vec T n f)) (Complex.I • (κ : ℂ) • ∑ l, vec T n (Function.update f l (rotationGen i (f l)))) 0)
    (hV' : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ψ φ : T.H, (ψ, φ) ∈ G T i κ a → V'.ExpAt a ψ φ) {n : ℕ} {f : Fin n → Vec3 → ℝ} (hf : Ord f) (t : ℝ) :
    V.op t (vec T n f) = V'.op t (vec T n f) := by
  obtain ⟨δ, K, hδ, hδ1, hK, hKp, hs⟩ := exists_small hf i κ
  let ψ : ℝ → T.H := fun b => vec T n fun l => rt i (κ * b) (f l)
  let Ξ : ℝ → T.H := fun b => ∑ l, vec T n (Function.update (fun l => rt i (κ * b) (f l)) l (rotationGen i (rt i (κ * b) (f l))))
  have hsm : ∀ l, ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × Vec3 => (fun b => rt i (κ * b) (f l)) q.1 q.2 := fun l =>
    (hf.pos l).1.1.comp ((contDiff_Rt i).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  have hd : ∀ b, |b| < δ → HasDerivAt ψ ((κ : ℂ) • Ξ b) b := fun b hb => by
    have ho : IsOpen {a : ℝ | |a| < δ} := isOpen_lt continuous_abs continuous_const
    have h1 := hasDerivAt_vec T K hK hKp (fun l b => rt i (κ * b) (f l)) hsm b fun l => by
      filter_upwards [ho.mem_nhds hb] with a ha using (hs a ha).1 l
    refine h1.congr_deriv ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hOrd := (hs b hb).2
    have h2 : (fun x => deriv (fun a => rt i (κ * a) (f l) x) b) = fun x => κ * rotationGen i (rt i (κ * b) (f l)) x + 0 * rotationGen i (rt i (κ * b) (f l)) x := by
      funext x
      have h3 := HasDerivAt.scomp b (Rt_hasDerivAt (hf.pos l).1.1 i (κ * b) x) ((hasDerivAt_id b).const_mul κ)
      have h4 : HasDerivAt (fun a => rt i (κ * a) (f l) x) ((κ * 1) • rotationGen i (rt i (κ * b) (f l)) x) b := h3
      rw [h4.deriv, mul_one, smul_eq_mul]; ring
    have h3 : IsPosTest (rotationGen i (rt i (κ * b) (f l))) := (rotOp i).pos (hOrd.pos l)
    have h4 := vec_linear T n (fun l => rt i (κ * b) (f l)) hOrd.pos l h3 h3 κ 0
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h4
    rw [h2, h4]
  have habs : ∀ x ∈ Set.Icc (0 : ℝ) (δ / 2), |x| < δ := fun x hx => by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have h0 : ψ 0 = vec T n f := by simp only [ψ, mul_zero, rt_zero]
  rw [← h0]
  refine op_eq_of_curve (V := V) (V' := V') (ψ := ψ) (ψ' := fun b => (κ : ℂ) • Ξ b) (half_pos hδ) (fun x hx => hd x (habs x hx)) (fun x hx => hV n _ (hs x (habs x hx)).2) (fun x hx => ?_) t
  have hT : ∀ l, f l ∈ Tst i κ x := fun l => ⟨(hf.pos l).1, fun b hb => (hs b (habs b ⟨hb.1, hb.2.trans hx.2⟩)).2.pos l⟩
  refine expAt_closed_strong V' x (fun m : ℕ => T.locVec n f (quoP n (1 / ((m : ℝ) + 1)))) (fun m : ℕ => T.locVec n (fun l => rt i (κ * x) (f l)) (quoP n (1 / ((m : ℝ) + 1))))
    _ _ (fun m => hV' x ⟨hx.1, by linarith [hx.2]⟩ _ _ (trig_mem_G hx.1 hT (quoP_mem n _))) ?_ (tendsto_quoP T (hs x (habs x hx)).2.pos)
  rw [h0]
  exact tendsto_quoP T hf.pos

variable (T) in
/-- `Θ` as a real linear map. -/
noncomputable def ThetaR : T.H →L[ℝ] T.H where
  toFun x := Theta T x
  map_add' x y := map_add (Theta T) x y
  map_smul' c x := by
    change Theta T (c • x) = c • Theta T x
    rw [← Complex.coe_smul, LinearIsometry.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  cont := (Theta T).continuous

variable (T) in
/-- The conjugate `Θ A Θ` of a linear operator. -/
noncomputable def conjOp (A : T.H →L[ℂ] T.H) : T.H →L[ℂ] T.H where
  toFun x := Theta T (A (Theta T x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by rw [LinearIsometry.map_smulₛₗ, map_smul, LinearIsometry.map_smulₛₗ, Complex.conj_conj]; rfl
  cont := (Theta T).continuous.comp (A.continuous.comp (Theta T).continuous)

lemma conjOp_apply (A : T.H →L[ℂ] T.H) (x : T.H) : conjOp T A x = Theta T (A (Theta T x)) := rfl

variable (T) in
/-- The group `Θ U(Λ_{-κ t}) Θ`. -/
noncomputable def conjG (i : Fin 2) (κ : ℝ) : UGroup T.H where
  op t := conjOp T (T.boost i (-(κ * t)))
  zero := by
    ext x
    rw [conjOp_apply, mul_zero, neg_zero, T.boost_zero]
    exact Theta_Theta T x
  add s t := by
    ext x
    rw [ContinuousLinearMap.comp_apply, conjOp_apply, conjOp_apply, conjOp_apply, Theta_Theta, ← T.boost_add]
    congr 3
    ring
  norm t x := by rw [conjOp_apply, LinearIsometry.norm_map, T.boost_norm, LinearIsometry.norm_map]
  cont x := (Theta T).continuous.comp ((T.boost_cont i (Theta T x)).comp (continuous_const.mul continuous_id).neg)

/-- Products of fields are real. -/
lemma Theta_prod {n : ℕ} {f : Fin n → Vec3 → ℝ} (hf : ∀ l, IsPosTest (f l)) : Theta T (vec T n f) = vec T n f := by
  rw [vec, Theta_locVec T hf (prodF_poly n)]
  congr 1
  funext x
  exact Complex.conj_ofReal _

lemma boostG_deriv (hB : EuclideanBoosts T) (n : ℕ) (f : Fin n → Vec3 → ℝ) (hf : Ord f) :
    HasDerivAt (fun t => (boostG T i κ).op t (vec T n f)) (Complex.I • (κ : ℂ) • ∑ l, vec T n (Function.update f l (rotationGen i (f l)))) 0 := by
  have h1 := hB i n _ hf.pos hf.ord
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h1 ((hasDerivAt_id (0 : ℝ)).const_mul κ) (by simp)
  have h3 : HasDerivAt (fun t : ℝ => (boostG T i κ).op t (vec T n f)) ((κ * 1) • Complex.I • ∑ l, vec T n (Function.update f l (rotationGen i (f l)))) 0 := h2
  refine h3.congr_deriv ?_
  rw [mul_one, ← Complex.coe_smul, smul_comm]

lemma conjG_deriv (hB : EuclideanBoosts T) (n : ℕ) (f : Fin n → Vec3 → ℝ) (hf : Ord f) :
    HasDerivAt (fun t => (conjG T i κ).op t (vec T n f)) (Complex.I • (κ : ℂ) • ∑ l, vec T n (Function.update f l (rotationGen i (f l)))) 0 := by
  have h1 := boostG_deriv (i := i) (κ := -κ) hB n f hf
  have h2 := (ThetaR T).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (ThetaR T) (Complex.I • ((-κ : ℝ) : ℂ) • ∑ l, vec T n (Function.update f l (rotationGen i (f l)))) =
      Complex.I • (κ : ℂ) • ∑ l, vec T n (Function.update f l (rotationGen i (f l))) := by
    change Theta T _ = _
    rw [LinearIsometry.map_smulₛₗ, LinearIsometry.map_smulₛₗ, map_sum, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_smul, neg_smul, smul_neg, neg_neg]
    congr 2
    exact Finset.sum_congr rfl fun l _ => Theta_prod (isPosTest_update hf.pos l ((rotOp i).pos (hf.pos l)))
  rw [h3] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change Theta T (T.boost i (-(κ * t)) (Theta T (vec T n f))) = Theta T (T.boost i (-κ * t) (vec T n f))
  rw [Theta_prod hf.pos, neg_mul]

/-- **The time reflection and the boosts.** -/
theorem Theta_boost (hIn : LimitInputs T) (i : Fin 2) (η : ℝ) (x : T.H) : Theta T (T.boost i η x) = T.boost i (-η) (Theta T x) := by
  have hκ : |(1 / 2 : ℝ)| ≤ Real.pi / 4 := by
    rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]
  obtain ⟨V', hV'⟩ := exists_KL (T := T) (i := i) hIn.local_semigroup hIn.euclidean hκ
  have h1 : ∀ t, (conjG T i (1 / 2)).op t = (boostG T i (1 / 2)).op t := fun t => by
    set A := (conjG T i (1 / 2)).op t
    set B := (boostG T i (1 / 2)).op t
    have h2 : ∀ χ : T.H, ContinuousLinearMap.adjoint (A - B) χ = 0 := fun χ => dense_all T fun n f hf => by
      rw [ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, op_eq_of_deriv (conjG_deriv T.euclideanBoosts) hV' hf t, op_eq_of_deriv (boostG_deriv T.euclideanBoosts) hV' hf t,
        sub_self, inner_zero_right]
    have h3 : ContinuousLinearMap.adjoint (A - B) = 0 := ContinuousLinearMap.ext h2
    have h4 : A - B = 0 := by
      have := congrArg ContinuousLinearMap.adjoint h3
      rwa [ContinuousLinearMap.adjoint_adjoint, map_zero] at this
    exact sub_eq_zero.1 h4
  have h2 : Theta T (T.boost i (-(1 / 2 * (-2 * η))) (Theta T (Theta T x))) = T.boost i (1 / 2 * (-2 * η)) (Theta T x) :=
    congrArg (fun L : T.H →L[ℂ] T.H => L (Theta T x)) (h1 (-2 * η))
  have e1 : -(1 / 2 * (-2 * η)) = η := by ring
  have e2 : 1 / 2 * (-2 * η) = -η := by ring
  rwa [e1, e2, Theta_Theta] at h2

end IsingCompleteness.VelMain.Incoming
