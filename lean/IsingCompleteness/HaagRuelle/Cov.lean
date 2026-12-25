-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.HaagRuelle.Blocks

/-!
# Translations, boosts and spin flip of products of fields; growth
-/

@[expose] public section

namespace IsingCompleteness.HR
open scoped BigOperators InnerProductSpace SchwartzMap
open Filter Topology

/-! ### Boosts of points -/

lemma boostMap_zero (i : Fin 2) (k : Vec3) : boostMap i 0 k = k := by
  unfold boostMap; split_ifs <;> simp

lemma boostMap_add (i : Fin 2) (η η' : ℝ) (k : Vec3) :
    boostMap i (η + η') k = boostMap i η (boostMap i η' k) := by
  unfold boostMap
  split_ifs <;> simp only [Real.cosh_add, Real.sinh_add] <;> ext <;> dsimp only <;> ring

lemma boostMap_neg_cancel (i : Fin 2) (η : ℝ) (k : Vec3) : boostMap i η (boostMap i (-η) k) = k := by
  rw [← boostMap_add, add_neg_cancel, boostMap_zero]

lemma boostMap_cancel_neg (i : Fin 2) (η : ℝ) (k : Vec3) : boostMap i (-η) (boostMap i η k) = k := by
  rw [← boostMap_add, neg_add_cancel, boostMap_zero]

/-- The boost as a linear equivalence. -/
noncomputable def boostLE (i : Fin 2) (η : ℝ) : Vec3 ≃ₗ[ℝ] Vec3 where
  toFun := boostMap i η
  invFun := boostMap i (-η)
  map_add' x y := by
    unfold boostMap; split_ifs <;> ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r x := by
    unfold boostMap
    split_ifs <;> ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      ring
  left_inv := boostMap_cancel_neg i η
  right_inv := boostMap_neg_cancel i η

/-- The boost as a continuous linear equivalence. -/
noncomputable def boostCLE (i : Fin 2) (η : ℝ) : Vec3 ≃L[ℝ] Vec3 := (boostLE i η).toContinuousLinearEquiv

/-! ### Blocks under translations and boosts -/

/-- The block translated by `a`. -/
noncomputable def tr (a : Vec3) (b : Blk) : Blk := ⟨b.n, b.g.compSubConstCLM ℂ fun _ => a⟩

lemma tr_n (a : Vec3) (b : Blk) : (tr a b).n = b.n := rfl

lemma tr_ini (a : Vec3) (b : Blk) (x : Sq) : (tr a b).g (ini b.n x) = b.g (ini b.n fun i => x i - a) := rfl

/-- The boosted block. -/
noncomputable def bo (i : Fin 2) (η : ℝ) (b : Blk) : Blk :=
  ⟨b.n, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin b.n => boostCLE i (-η)) b.g⟩

lemma bo_n (i : Fin 2) (η : ℝ) (b : Blk) : (bo i η b).n = b.n := rfl

lemma bo_ini (i : Fin 2) (η : ℝ) (b : Blk) (x : Sq) :
    (bo i η b).g (ini b.n x) = b.g (ini b.n fun l => boostMap i (-η) (x l)) := rfl

lemma tot_map {f : Blk → Blk} (hf : ∀ b, (f b).n = b.n) : ∀ L : List Blk, tot (L.map f) = tot L
  | [] => rfl
  | b :: L => by simp only [List.map_cons, tot, hf, tot_map hf L]

lemma evalL_tr_cons (a : Vec3) (b : Blk) (L : List Blk) (x : Sq) : evalL (tr a b :: L) x =
    b.g (ini b.n fun i => x i - a) * evalL L fun i => x (b.n + i) :=
  congrArg₂ (· * ·) (tr_ini a b x) rfl

lemma evalL_bo_cons (i : Fin 2) (η : ℝ) (b : Blk) (L : List Blk) (x : Sq) : evalL (bo i η b :: L) x =
    b.g (ini b.n fun l => boostMap i (-η) (x l)) * evalL L fun l => x (b.n + l) :=
  congrArg₂ (· * ·) (bo_ini i η b x) rfl

lemma evalL_tr (a : Vec3) : ∀ (L : List Blk) (x : Sq),
    evalL (L.map (tr a)) x = evalL L fun i => x i - a
  | [], _ => rfl
  | b :: L, x => by
    rw [List.map_cons, evalL_tr_cons, evalL_tr a L]
    rfl

lemma evalL_bo (i : Fin 2) (η : ℝ) : ∀ (L : List Blk) (x : Sq),
    evalL (L.map (bo i η)) x = evalL L fun l => boostMap i (-η) (x l)
  | [], _ => rfl
  | b :: L, x => by
    rw [List.map_cons, evalL_bo_cons, evalL_bo i η L]
    rfl

section Vectors

variable {S : ScalingSequence} (T : ScalingLimit S)

lemma vecL_tr (a : Vec3) (L : List Blk) : T.U a (vecL T L) = vecL T (L.map (tr a)) := by
  rw [vecL, T.field_U a (tot L) (tens L) ((tens L).compSubConstCLM ℂ fun _ => a) fun x => rfl]
  refine (vecL_eq T _ (L.map (tr a)) (tot_map (tr_n a) L) fun x => ?_).symm
  rw [evalL_tr, ← tens_ini]
  rfl

lemma vecL_bo (i : Fin 2) (η : ℝ) (L : List Blk) :
    T.boost i η (vecL T L) = vecL T (L.map (bo i η)) := by
  rw [vecL, T.field_boost i η (tot L) (tens L) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin (tot L) => boostCLE i (-η)) (tens L)) fun x => rfl]
  refine (vecL_eq T _ (L.map (bo i η)) (tot_map (bo_n i η) L) fun x => ?_).symm
  rw [evalL_bo, ← tens_ini]
  rfl

end Vectors

end IsingCompleteness.HR
