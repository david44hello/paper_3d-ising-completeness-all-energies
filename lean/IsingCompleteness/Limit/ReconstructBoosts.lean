-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Reconstruct
public import IsingCompleteness.Limit.ReconstructCurve

/-!
# Boosts of the vectors of the Euclidean field

At ordered Euclidean times the boosts can be differentiated, and the derivative is `i` times the sum over the fields of the vectors in
which one test is replaced by its rotation in the plane of the time and the direction of the boost. The transform of a boosted test is the
transform at the boosted momenta, where the energies stay above `-3/4`; an integration by parts turns its derivative into rotations.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators SchwartzMap ContDiff
open MeasureTheory Filter Topology IsingCompleteness.Span

namespace Rec
variable {n : ℕ}

/-! ### The transform of one test at boosted momenta -/

/-- Integration by parts in any direction. -/
lemma Lf_fderiv {f : Vec3 → ℝ} (hf : IsTest f) (v k : Vec3) : Lf (fun x => fderiv ℝ f x v) k = -(LkL k v) * Lf f k := by
  have hFs : ContDiff ℝ (⊤ : ℕ∞) fun x => (f x : ℂ) := contDiff_ofReal.comp hf.1
  have hfd : ∀ x, fderiv ℝ (fun x => (f x : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
    intro x
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hf.1.differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun x => (f x : ℂ)) x = _ := h.fderiv
    rw [h2]
    rfl
  have hL : ∀ x, fderiv ℝ (Lk k) x v = LkL k v * Lk k x := by
    intro x
    have h : HasFDerivAt (Lk k) (Complex.exp (LkL k x) • LkL k) x := by
      rw [show Lk k = fun x => Complex.exp (LkL k x) from funext (Lk_eq k)]
      exact (LkL k).hasFDerivAt.cexp
    rw [h.fderiv, Lk_eq, mul_comm]
    rfl
  have hD : IsTest fun x => fderiv ℝ f x v :=
    ⟨(hf.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
      IsCompact.of_isClosed_subset hf.2 (isClosed_tsupport _) (tsupport_of_fderiv fun x hx => by simp [hx])⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Vec3)) (f := fun x => (f x : ℂ)) (g := Lk k)
    (v := v) (by simp only [hfd]; exact integrable_test_Lk hD k)
    (by
      simp only [hL]
      exact ((integrable_test_Lk hf k).const_mul (LkL k v)).congr (Eventually.of_forall fun x => by ring))
    (integrable_test_Lk hf k) (fun x _ => hFs.differentiable (by simp) x) (fun x _ => (contDiff_Lk k).differentiable (by simp) x)
  simp only [hfd, hL] at h
  have h2 : ∫ x, (f x : ℂ) * (LkL k v * Lk k x) = LkL k v * Lf f k := by
    rw [Lf, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [h2] at h
  change ∫ x, ((fderiv ℝ f x v : ℝ) : ℂ) * Lk k x = _
  linear_combination h

lemma fderiv_mulL (c : Vec3 →L[ℝ] ℝ) {f : Vec3 → ℝ} (hf : IsTest f) (x v : Vec3) :
    fderiv ℝ (mulL c f) x v = c x * fderiv ℝ f x v + c v * f x := by
  have h := c.hasFDerivAt.mul (hf.1.differentiable (by simp) x).hasFDerivAt (x := x)
  have h2 : fderiv ℝ (mulL c f) x = _ := h.fderiv
  rw [h2]
  simp [mul_comm]

/-- The rotation in terms of derivatives of products. -/
lemma rotationGen_eq (i : Fin 2) {f : Vec3 → ℝ} (hf : IsTest f) (x : Vec3) :
    rotationGen i f x = fderiv ℝ (mulL (xc i.castSucc) f) x (0, 0, 1) - fderiv ℝ (mulL (xc 2) f) x (e3 i) := by
  rw [fderiv_mulL _ hf, fderiv_mulL _ hf, rotationGen, xc_two, xc_two]
  fin_cases i
  · change _ = x.1 * fderiv ℝ f x (0, 0, 1) + 0 * f x - (x.2.2 * fderiv ℝ f x (1, 0, 0) + 0 * f x)
    simp
  · change _ = x.2.1 * fderiv ℝ f x (0, 0, 1) + 0 * f x - (x.2.2 * fderiv ℝ f x (0, 1, 0) + 0 * f x)
    simp

lemma Lf_rotationGen (i : Fin 2) {f : Vec3 → ℝ} (hf : IsTest f) (k : Vec3) :
    Lf (rotationGen i f) k = -(LkL k (0, 0, 1)) * Lf (mulL (xc i.castSucc) f) k + LkL k (e3 i) * Lf (mulL (xc 2) f) k := by
  have h1 := mulL_test (xc i.castSucc) hf
  have h2 := mulL_test (xc 2) hf
  have ht : ∀ {g : Vec3 → ℝ} (_ : IsTest g) (v : Vec3), IsTest fun x => fderiv ℝ g x v := fun {g} hg v =>
    ⟨(hg.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
      IsCompact.of_isClosed_subset hg.2 (isClosed_tsupport _) (tsupport_of_fderiv fun x hx => by simp [hx])⟩
  have h3 : Lf (rotationGen i f) k = Lf (fun x => fderiv ℝ (mulL (xc i.castSucc) f) x (0, 0, 1)) k -
      Lf (fun x => fderiv ℝ (mulL (xc 2) f) x (e3 i)) k := by
    unfold Lf
    rw [← integral_sub (integrable_test_Lk (ht h1 _) k) (integrable_test_Lk (ht h2 _) k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rotationGen_eq i hf]
    push_cast
    ring
  rw [h3, Lf_fderiv h1, Lf_fderiv h2]
  ring

lemma hasDerivAt_boostMap (i : Fin 2) (k : Vec3) : HasDerivAt (fun η : ℝ => boostMap i (-η) k) (pB i k) 0 := by
  have hc : HasDerivAt (fun η : ℝ => Real.cosh (-η)) 0 0 := by
    exact ((Real.hasDerivAt_cosh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
  have hs : HasDerivAt (fun η : ℝ => Real.sinh (-η)) (-1) 0 := by
    exact ((Real.hasDerivAt_sinh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
  have h1 : ∀ a b : ℝ, HasDerivAt (fun η : ℝ => Real.cosh (-η) * a + Real.sinh (-η) * b) (-b) 0 := fun a b => by
    exact ((hc.mul_const a).add (hs.mul_const b)).congr_deriv (by simp)
  have h2 : ∀ a b : ℝ, HasDerivAt (fun η : ℝ => Real.sinh (-η) * a + Real.cosh (-η) * b) (-a) 0 := fun a b => by
    exact ((hs.mul_const a).add (hc.mul_const b)).congr_deriv (by simp)
  rw [pB_apply]
  unfold boostMap
  split_ifs
  · exact (h1 _ _).prodMk ((hasDerivAt_const _ _).prodMk (h2 _ _))
  · exact (hasDerivAt_const _ _).prodMk ((h1 _ _).prodMk (h2 _ _))

/-- **The transform at boosted momenta.** -/
lemma hasDerivAt_Lf_boost (i : Fin 2) {f : Vec3 → ℝ} (hf : IsTest f) (k : Vec3) :
    HasDerivAt (fun η : ℝ => Lf f (boostMap i (-η) k)) (Complex.I * Lf (rotationGen i f) k) 0 := by
  have h0 : boostMap i (-0) k = k := by rw [neg_zero, HR.boostMap_zero]
  have h1 : HasFDerivAt (Lf f) (fderiv ℝ (Lf f) k) (boostMap i (-0) k) := by
    rw [h0]
    exact (hasFDerivAt_Lf hf k).differentiableAt.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_boostMap i k)
  refine h2.congr_deriv ?_
  rw [fderiv_Lf hf, Lf_rotationGen i hf, LkL_eq, LkL_eq, pB_apply]
  simp only [Fin.sum_univ_three, xc_zero, xc_one, xc_two, fac, e3]
  fin_cases i
  · change -Complex.I * ((-k.2.2 : ℝ) : ℂ) * Lf (mulL (xc 0) f) k + -Complex.I * ((0 : ℝ) : ℂ) * Lf (mulL (xc 1) f) k +
        -1 * ((-k.1 : ℝ) : ℂ) * Lf (mulL (xc 2) f) k =
      Complex.I * (-(-Complex.I * ((0 : ℝ) : ℂ) * (k.1 : ℂ) + -Complex.I * ((0 : ℝ) : ℂ) * (k.2.1 : ℂ) + -1 * ((1 : ℝ) : ℂ) * (k.2.2 : ℂ)) *
        Lf (mulL (xc 0) f) k + (-Complex.I * ((1 : ℝ) : ℂ) * (k.1 : ℂ) + -Complex.I * ((0 : ℝ) : ℂ) * (k.2.1 : ℂ) +
          -1 * ((0 : ℝ) : ℂ) * (k.2.2 : ℂ)) * Lf (mulL (xc 2) f) k)
    push_cast
    linear_combination ((k.1 : ℂ) * Lf (mulL (xc 2) f) k) * Complex.I_mul_I
  · change -Complex.I * ((0 : ℝ) : ℂ) * Lf (mulL (xc 0) f) k + -Complex.I * ((-k.2.2 : ℝ) : ℂ) * Lf (mulL (xc 1) f) k +
        -1 * ((-k.2.1 : ℝ) : ℂ) * Lf (mulL (xc 2) f) k =
      Complex.I * (-(-Complex.I * ((0 : ℝ) : ℂ) * (k.1 : ℂ) + -Complex.I * ((0 : ℝ) : ℂ) * (k.2.1 : ℂ) + -1 * ((1 : ℝ) : ℂ) * (k.2.2 : ℂ)) *
        Lf (mulL (xc 1) f) k + (-Complex.I * ((0 : ℝ) : ℂ) * (k.1 : ℂ) + -Complex.I * ((1 : ℝ) : ℂ) * (k.2.1 : ℂ) +
          -1 * ((0 : ℝ) : ℂ) * (k.2.2 : ℂ)) * Lf (mulL (xc 2) f) k)
    push_cast
    linear_combination ((k.2.1 : ℂ) * Lf (mulL (xc 2) f) k) * Complex.I_mul_I

/-- The derivative of the product of the transforms. -/
lemma hasDerivAt_prod_boost (i : Fin 2) {f : Fin n → Vec3 → ℝ} (hf : Ord f) (k : EE n) :
    HasDerivAt (fun η : ℝ => ∏ l, Lf (f l) (boE i (-η) k l))
      (Complex.I * ∑ l, ∏ j, Lf (Function.update f l (rotationGen i (f l)) j) (k j)) 0 := by
  have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ)) fun l (_ : l ∈ Finset.univ) => hasDerivAt_Lf_boost i (hf.pos l).1 (k l)
  refine h1.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [prod_update (fun (g : Vec3 → ℝ) x => Lf g x) f l _ k, smul_eq_mul]
  simp only [neg_zero, HR.boostMap_zero]
  ring

/-! ### The vectors -/

/-- A cutoff that is one above `-3/4`. -/
noncomputable def th4 (s : ℝ) : ℝ := Real.smoothTransition (4 * (s + 1))

lemma th4_one (s : ℝ) (hs : -(3 / 4) ≤ s) : th4 s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma adm_th4 : Adm th4 :=
  adm_of (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))) th4_one
    fun _ hs => Real.smoothTransition.zero_of_nonpos (by linarith)

lemma prod_th4 {k : EE n} (hk : ∀ l, -(3 / 4) ≤ sm l k) : ∏ l, (th4 (sm l k) : ℂ) = 1 :=
  Finset.prod_eq_one fun l _ => by rw [th4_one _ (hk l), Complex.ofReal_one]

end Rec

open Rec in
/-- **Boosts of the vectors at ordered Euclidean times.** -/
theorem ScalingLimit.euclideanBoosts {S : ScalingSequence} (T : ScalingLimit S) : EuclideanBoosts T := by
  intro i n f hpos hord
  have hf : Ord f := ⟨hpos, hord⟩
  have hfl : ∀ l, Ord (Function.update f l (rotationGen i (f l))) := fun l =>
    Ord.update hf l ((rotOp i).isTest (hf.pos l).1) ((rotOp i).supp (f l))
  obtain ⟨g, -, hg⟩ := exists_test adm_th4 hf
  choose gl hgl0 hgl using fun l => exists_test adm_th4 (hfl l)
  obtain ⟨Dg, hDg⟩ := exists_derivative i g
  have hhalf : ∀ {k : EE n}, (∀ l, -(1 / 2) ≤ sm l k) → ∀ l, -(3 / 4) ≤ sm l k := fun hk l => by linarith [hk l]
  have hv : T.locVec n f (fun x => ((∏ l, x l : ℝ) : ℂ)) = T.field n g :=
    laplace T hf g fun k hk => by rw [hg, prod_th4 (hhalf hk), one_mul]
  have hvl : ∀ l, T.locVec n (Function.update f l (rotationGen i (f l))) (fun x => ((∏ l, x l : ℝ) : ℂ)) = T.field n (gl l) := fun l =>
    laplace T (hfl l) (gl l) fun k hk => by rw [hgl, prod_th4 (hhalf hk), one_mul]
  -- the transform of the derivative
  have hTr : ∀ k : EE n, (∀ l, -(1 / 2) ≤ sm l k) → Tr Dg k = Tr (Complex.I • ∑ l, gl l : 𝓢(EE n, ℂ)) k := by
    intro k hk
    obtain ⟨L, hL⟩ := exists_TrL k
    have h1 := hDg ℂ L
    have h2 : (fun η : ℝ => L (bS i η g)) =ᶠ[𝓝 0] fun η => ∏ l, Lf (f l) (boE i (-η) k l) := by
      have h3 : ∀ l, ∀ᶠ η in 𝓝 (0 : ℝ), -(3 / 4) < sm l (boE i (-η) k) := by
        intro l
        have h4 : Continuous fun η : ℝ => sm l (boE i (-η) k) := by
          unfold sm
          refine continuous_finsetSum _ fun j _ => ?_
          have h5 : Continuous fun η : ℝ => boostMap i (-η) (k j) := by
            unfold boostMap
            split_ifs <;> fun_prop
          exact (continuous_snd.comp continuous_snd).comp h5
        have h6 : -(3 / 4) < sm l (boE i (-0) k) := by
          have h7 : boE i (-0) k = k := funext fun j => by rw [boE_apply, neg_zero, HR.boostMap_zero]
          rw [h7]
          linarith [hk l]
        exact h4.continuousAt.eventually (lt_mem_nhds h6)
      filter_upwards [eventually_all.mpr h3] with η hη
      rw [hL, Tr_boost, hg, prod_th4 fun l => (hη l).le, one_mul]
    have h3 := (hasDerivAt_prod_boost i hf k).congr_of_eventuallyEq h2
    rw [← hL, ← hL, h1.unique h3, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hL, hgl, prod_th4 (hhalf hk), one_mul]
  -- the transform decides
  have hD : T.field n Dg = Complex.I • ∑ l, T.field n (gl l) := by
    have h1 : T.locVec n f (fun x => ((∏ l, x l : ℝ) : ℂ)) = T.field n (g + (Dg - Complex.I • ∑ l, gl l)) := by
      refine laplace T hf _ fun k hk => ?_
      obtain ⟨L, hL⟩ := exists_TrL k
      rw [← hL, map_add, map_sub, hL, hL, hL, hTr k hk, sub_self, add_zero, hg, prod_th4 (hhalf hk), one_mul]
    rw [hv, map_add, map_sub, map_smul, map_sum] at h1
    exact sub_eq_zero.mp (left_eq_add.mp h1)
  have h1 := hDg T.H (T.field n)
  rw [hD] at h1
  simp only [hvl]
  rw [hv]
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_)
  exact T.field_boost i η n g (bS i η g) fun x => rfl

end IsingCompleteness
