-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockGeo
public import IsingCompleteness.Calculus.BlockWord
public import IsingCompleteness.Calculus.BlockApply

/-!
# The elementary motions of the clusters

For a base point there are six one-parameter groups: three translations, two boosts and the rotation about the point. The product of two motions is the motion of the sum, times elementary motions of every cluster.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Blk

section one
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- The unitary group of a one-parameter group of motions. -/
noncomputable def motG (ψ : ℝ → Vec3 → Vec3) (hP : ∀ t, Poin (ψ t)) (h0 : ∀ x, ψ 0 x = x) (hadd : ∀ s t x, ψ (s + t) x = ψ s (ψ t x)) (hc : ∀ x, Continuous fun t => ψ t x) : UGroup T.H where
  op t := T.mot (ψ t)
  zero := by rw [show ψ 0 = fun x => x from funext h0, grp_mot_id]
  add s t := by rw [← T.mot_comp (hP s) (hP t)]; exact congrArg T.mot (funext (hadd s t))
  norm t x := (T.acts_mot (hP t)).norm x
  cont x := T.mot_continuous ψ hP hc x

/-- The elementary maps about the origin. -/
noncomputable def elm (κ : Fin 6) (t : ℝ) (x : Vec3) : Vec3 :=
  match κ with
  | 0 => x + (t, 0, 0)
  | 1 => x + (0, t, 0)
  | 2 => x + (0, 0, t)
  | 3 => boostMap 0 t x
  | 4 => boostMap 1 t x
  | 5 => rotMap t x

theorem elm_poin (κ : Fin 6) (t : ℝ) : Poin (elm κ t) := by
  fin_cases κ
  · exact Poin.trans _
  · exact Poin.trans _
  · exact Poin.trans _
  · exact Poin.boost _ _
  · exact Poin.boost _ _
  · exact poin_rot t

theorem elm_zero (κ : Fin 6) (x : Vec3) : elm κ 0 x = x := by
  fin_cases κ
  · simp [elm]
  · simp [elm]
  · simp [elm]
  · exact grp_boost_zero _ _
  · exact grp_boost_zero _ _
  · exact rotMap_zero x

theorem elm_add (κ : Fin 6) (s t : ℝ) (x : Vec3) : elm κ (s + t) x = elm κ s (elm κ t x) := by
  fin_cases κ
  · simp only [elm]; ext <;> simp; ring
  · simp only [elm]; ext <;> simp; ring
  · simp only [elm]; ext <;> simp; ring
  · exact grp_boost_add _ _ _ _
  · exact grp_boost_add _ _ _ _
  · exact rotMap_add _ _ _

theorem elm_continuous (κ : Fin 6) (x : Vec3) : Continuous fun t => elm κ t x := by
  fin_cases κ
  · simp only [elm]; fun_prop
  · simp only [elm]; fun_prop
  · simp only [elm]; fun_prop
  · simp only [elm, boostMap, ite_true]
    have := Real.continuous_cosh; have := Real.continuous_sinh; fun_prop
  · simp only [elm, boostMap, one_ne_zero, ite_false]
    have := Real.continuous_cosh; have := Real.continuous_sinh; fun_prop
  · simp only [elm, rotMap]; fun_prop

/-- The elementary maps about the point `z`. -/
noncomputable def elz (z : Plane) (κ : Fin 6) (t : ℝ) (x : Vec3) : Vec3 := elm κ t (x + -atZero z) + atZero z

theorem elz_poin (z : Plane) (κ : Fin 6) (t : ℝ) : Poin (elz z κ t) := (Poin.trans (atZero z)).comp ((elm_poin κ t).comp (Poin.trans (-atZero z)))

/-- The elementary groups of one cluster. -/
noncomputable def elG (z : Plane) (κ : Fin 6) : UGroup T.H :=
  motG T (elz z κ) (elz_poin z κ) (fun x => by simp [elz, elm_zero]) (fun s t x => by simp [elz, elm_add]) fun x => (elm_continuous κ _).add continuous_const

theorem elG_op (z : Plane) (κ : Fin 6) (t : ℝ) : (elG T z κ).op t = T.mot (elz z κ t) := rfl

/-- The affine map of a motion about its base point, at the height `L`. -/
theorem expoMap_aff (z : Plane) {L : ℝ} (hL : 0 < L) (a : Par) (x : Vec3) : ((expoMap z L a x - atZero z, L) : Aff) = affE (L⁻¹ • a) (x - atZero z, L) := by
  rw [affE_apply]
  refine Prod.ext ?_ rfl
  simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, expoMap]
  abel

theorem brt_smul (u v θ c : ℝ) (y : Vec3) : boostMap 0 u (boostMap 1 v (rotMap θ (c • y))) = c • boostMap 0 u (boostMap 1 v (rotMap θ y)) := by
  simp only [boostMap, rotMap, ite_true, one_ne_zero, ite_false]
  ext <;> simp <;> ring

/-- **The product of two motions of one cluster.** -/
theorem expo_factor₂ : ∃ ρ > 0, ∀ (S : ScalingSequence) (T : ScalingLimit S) (z : Plane) (L : ℝ) (a b : Par), 0 < L → ‖L⁻¹ • a‖ ≤ ρ → ‖L⁻¹ • b‖ ≤ ρ →
    let r := rr (L⁻¹ • a, L⁻¹ • b)
    (T.expo z L a).comp (T.expo z L b) = (T.expo z L (a + b)).comp (((elG T z 0).op (L * r 0)).comp (((elG T z 1).op (L * r 1)).comp (((elG T z 2).op (L * r 2)).comp
      (((elG T z 3).op (r 3)).comp (((elG T z 4).op (r 4)).comp ((elG T z 5).op (r 5))))))) := by
  obtain ⟨ρ, hρ, h⟩ := comb_factor
  refine ⟨ρ, hρ, fun S T z L a b hL ha hb => ?_⟩
  intro r
  simp only [elG_op]
  unfold ScalingLimit.expo
  rw [← T.mot_comp (elz_poin _ _ _) (elz_poin _ _ _), ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp (elz_poin _ _ _)),
    ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp (elz_poin _ _ _))),
    ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp (elz_poin _ _ _)))),
    ← T.mot_comp (elz_poin _ _ _) ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp (elz_poin _ _ _))))),
    ← T.mot_comp (poin_expo _ _ _) (poin_expo _ _ _),
    ← T.mot_comp (poin_expo _ _ _) ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp ((elz_poin _ _ _).comp (elz_poin _ _ _))))))]
  refine congrArg T.mot (funext fun x => ?_)
  set y := x - atZero z with hy
  -- both sides at the height `L`
  have e1 : ((expoMap z L a (expoMap z L b x) - atZero z, L) : Aff) = affE (L⁻¹ • a) (affE (L⁻¹ • b) (y, L)) := by
    rw [expoMap_aff z hL, expoMap_aff z hL]
  have e2 : affE (L⁻¹ • a) (affE (L⁻¹ • b) (y, L)) = affE (L⁻¹ • (a + b)) (comb (L⁻¹ • a, L⁻¹ • b) (y, L)) := by
    have h2 : affE (L⁻¹ • (a + b)) * affE (-(L⁻¹ • a + L⁻¹ • b)) = 1 := by
      have h3 := affE_neg (-(L⁻¹ • a + L⁻¹ • b))
      rw [neg_neg] at h3
      rw [smul_add]; exact h3
    have h4 := congrArg (fun A => A (affE (L⁻¹ • a) (affE (L⁻¹ • b) (y, L)))) h2
    exact h4.symm
  have e3 : comb (L⁻¹ • a, L⁻¹ • b) (y, L) = (boostMap 0 (r 3) (boostMap 1 (r 4) (rotMap (r 5) y)) + (L * r 0, L * r 1, L * r 2), L) := by
    have h5 : ((y, L) : Aff) = L • (L⁻¹ • y, 1) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      · simp
    have h6 : comb (L⁻¹ • a, L⁻¹ • b) (L⁻¹ • y, 1) = (boostMap 0 (r 3) (boostMap 1 (r 4) (rotMap (r 5) (L⁻¹ • y))) + (r 0, r 1, r 2), 1) :=
      h (L⁻¹ • a, L⁻¹ • b) (by rw [Prod.norm_def]; exact max_le ha hb) (L⁻¹ • y)
    rw [h5, map_smul, h6]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_add]
      rw [← brt_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      congr 1
    · simp
  have e4 : expoMap z L (a + b) (atZero z + (boostMap 0 (r 3) (boostMap 1 (r 4) (rotMap (r 5) y)) + (L * r 0, L * r 1, L * r 2))) = expoMap z L a (expoMap z L b x) := by
    have h7 := expoMap_aff z hL (a + b) (atZero z + (boostMap 0 (r 3) (boostMap 1 (r 4) (rotMap (r 5) y)) + (L * r 0, L * r 1, L * r 2)))
    rw [add_sub_cancel_left, ← e3, ← e2, ← e1] at h7
    exact sub_left_injective (congrArg Prod.fst h7)
  simp only [Function.comp_apply]
  rw [← e4]
  congr 1
  simp only [elz, elm, add_neg_cancel_right, ← sub_eq_add_neg, ← hy]
  ext <;> simp <;> ring

end one

section fac
variable {S : ScalingSequence} (T : ScalingLimit S) {ν : Type} [Fintype ν] [DecidableEq ν]

/-- An operator in one factor. -/
noncomputable def atF (i : ν) (A : T.H →L[ℂ] T.H) : T.HH ν →L[ℂ] T.HH ν := HT.map (Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i A)

theorem atF_comp (i : ν) (A B : T.H →L[ℂ] T.H) : (atF T i A).comp (atF T i B) = atF T i (A.comp B) := by
  unfold atF
  rw [HT.map_comp]
  refine congrArg HT.map (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

theorem atF_id (i : ν) : atF T i (ContinuousLinearMap.id ℂ T.H) = ContinuousLinearMap.id ℂ (T.HH ν) := by
  unfold atF
  rw [Function.update_eq_self_iff.2 rfl, HT.map_id]

/-- A group in one factor. -/
noncomputable def facG (i : ν) (V : UGroup T.H) : UGroup (T.HH ν) where
  op t := atF T i (V.op t)
  zero := by rw [V.zero, atF_id]
  add s t := by rw [V.add, atF_comp]
  norm t x := HT.norm_map_of_isometry _ (fun j y => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, V.norm]
    · rw [Function.update_of_ne hj]; rfl) x
  cont x := HT.continuous_map_apply (fun j t => Function.update (fun _ => ContinuousLinearMap.id ℂ T.H) i (V.op t) j) 1 (fun j t => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, V.norm, one_mul]
      · rw [Function.update_of_ne hj, one_mul]; rfl) (fun j y => by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact V.cont y
      · simp only [Function.update_of_ne hj]; exact continuous_const) x

theorem facG_op (i : ν) (V : UGroup T.H) (t : ℝ) : (facG T i V).op t = atF T i (V.op t) := rfl

/-- The elementary motions of all clusters. -/
noncomputable def elF (z : ν → Plane) (j : ν × Fin 6) : UGroup (T.HH ν) := facG T j.1 (elG T (z j.1) j.2)

/-- The list of the elementary motions of the cluster `i`. -/
def six (i : ν) : List (ν × Fin 6) := [(i, 0), (i, 1), (i, 2), (i, 3), (i, 4), (i, 5)]

theorem prodV_append {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (V : J → UGroup X) (r : J → ℝ) (l l' : List J) : prodV V r (l ++ l') = (prodV V r l).comp (prodV V r l') := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.cons_append, prodV, prodV, ih, ContinuousLinearMap.comp_assoc]

/-- The product of operators in different factors. -/
theorem prod_factors (z : ν → Plane) (r : ν × Fin 6 → ℝ) (l : List ν) (hl : l.Nodup) :
    prodV (elF T z) r (l.flatMap six) = HT.map fun i => if i ∈ l then ((elG T (z i) 0).op (r (i, 0))).comp (((elG T (z i) 1).op (r (i, 1))).comp (((elG T (z i) 2).op (r (i, 2))).comp
      (((elG T (z i) 3).op (r (i, 3))).comp (((elG T (z i) 4).op (r (i, 4))).comp ((elG T (z i) 5).op (r (i, 5))))))) else ContinuousLinearMap.id ℂ T.H := by
  induction l with
  | nil => simp [prodV, HT.map_id]
  | cons i l ih =>
    have hi := (List.nodup_cons.1 hl).1
    rw [List.flatMap_cons, prodV_append, ih (List.nodup_cons.1 hl).2]
    have h1 : prodV (elF T z) r (six i) = atF T i (((elG T (z i) 0).op (r (i, 0))).comp (((elG T (z i) 1).op (r (i, 1))).comp (((elG T (z i) 2).op (r (i, 2))).comp
        (((elG T (z i) 3).op (r (i, 3))).comp (((elG T (z i) 4).op (r (i, 4))).comp ((elG T (z i) 5).op (r (i, 5)))))))) := by
      simp only [six, prodV, elF, facG_op, ContinuousLinearMap.comp_id, atF_comp]
    rw [h1, atF, HT.map_comp]
    refine congrArg HT.map (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp [Function.update_of_ne hj, hj]

/-- **The product of two motions of all clusters.** -/
theorem expoN_factor : ∃ ρ > 0, ∀ (S : ScalingSequence) (T : ScalingLimit S) (n : ℕ) (z : Fin n → Plane) (L : ℝ) (a b : Fin n → Par), 0 < L → ‖L⁻¹ • a‖ ≤ ρ → ‖L⁻¹ • b‖ ≤ ρ → ∀ x,
    T.expoN z L a (T.expoN z L b x) = T.expoN z L (a + b) (prodV (elF T z) (fun j => if j.2.1 < 3 then L * rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2 else rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2) ((List.finRange n).flatMap six) x) := by
  obtain ⟨ρ, hρ, h⟩ := expo_factor₂
  refine ⟨ρ, hρ, fun S T n z L a b hL ha hb x => ?_⟩
  rw [prod_factors T z _ _ (List.nodup_finRange n)]
  have ha' : ∀ i, ‖L⁻¹ • a i‖ ≤ ρ := fun i => (norm_le_pi_norm (L⁻¹ • a) i).trans ha
  have hb' : ∀ i, ‖L⁻¹ • b i‖ ≤ ρ := fun i => (norm_le_pi_norm (L⁻¹ • b) i).trans hb
  unfold ScalingLimit.expoN
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, HT.map_comp, HT.map_comp]
  congr 1
  refine congrArg HT.map (funext fun i => ?_)
  rw [ite_eq_left (List.mem_finRange i)]
  exact h S T (z i) L (a i) (b i) hL (ha' i) (hb' i)

end fac

end Blk

end IsingCompleteness
