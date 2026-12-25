-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutEnergy

/-!
# Tensor products of strongly localized vectors are states on products of small balls
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The value of a family in one component, as an operator. -/
noncomputable def evF {I : Idx} (w : I.W) : T.Fam I →L[ℂ] T.HH (I.ι w) :=
  LinearMap.mkContinuous { toFun := fun v => v w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun v => by
    rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) v w

lemma norm_apply_le {I : Idx} (w : I.W) (v : T.Fam I) : ‖v w‖ ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num) v w

/-- The value of a family with one component and one factor. -/
noncomputable def valOne : T.Fam Idx.one →L[ℂ] T.HH Unit := evF (I := Idx.one) ()

lemma norm_valOne_le (f : T.Fam Idx.one) : ‖valOne f‖ ≤ ‖f‖ := norm_apply_le (I := Idx.one) () f

lemma valOne_toFam (x : T.H) : valOne (T.toFam x) = up T x := toFam_apply x

lemma toFam_of_valOne (f : T.Fam Idx.one) : T.toFam ((up T).symm (valOne f)) = f := by
  refine lp.ext (funext fun w => ?_)
  obtain rfl : w = () := rfl
  have h1 : valOne (T.toFam ((up T).symm (valOne f))) = valOne f := by rw [valOne_toFam, LinearIsometryEquiv.apply_symm_apply]
  exact h1

section single
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The family with the single vector `v`. -/
noncomputable def oneFam (v : T.HH ι) : T.Fam (Idx.single ι) := T.famSingle (Idx.single ι) () v

/-- The same as an operator. -/
noncomputable def oneFamL : T.HH ι →L[ℂ] T.Fam (Idx.single ι) := (T.famSingle (Idx.single ι) ()).toContinuousLinearMap

lemma single_apply (v : T.HH ι) : T.comp1 (oneFam v) = v := famSingle_self (I := Idx.single ι) () v

lemma norm_oneFam (v : T.HH ι) : ‖oneFam v‖ = ‖v‖ := LinearIsometry.norm_map (T.famSingle (Idx.single ι) ()) v

lemma out_fam_ext {u v : T.Fam (Idx.single ι)} (h : T.comp1 u = T.comp1 v) : u = v := by
  refine lp.ext (funext fun w => ?_)
  obtain rfl : w = () := rfl
  exact h

lemma evolF_single (t : ℝ) (v : T.HH ι) : T.evolF (Idx.single ι) t (oneFam v) = oneFam (T.evol t v) := by
  refine out_fam_ext ?_
  have h1 : T.comp1 (T.evolF (Idx.single ι) t (oneFam v)) = T.evol t (T.comp1 (oneFam v)) := evolF_apply (I := Idx.single ι) t (oneFam v) ()
  rw [h1, single_apply, single_apply]

lemma out_tailSq_single (B : Set (ι × Plane)) (v : T.HH ι) :
    tailSq Em (I := Idx.single ι) (fun _ => B) (oneFam v) = ‖Em.emb ι v - S.KE ω B (Em.emb ι v)‖ ^ 2 := by
  have h1 : tailSq Em (I := Idx.single ι) (fun _ => B) (oneFam v) = ∑' _w : Unit, ‖Em.emb ι (T.comp1 (oneFam v)) - S.KE ω B (Em.emb ι (T.comp1 (oneFam v)))‖ ^ 2 := rfl
  rw [h1, tsum_fintype, Fintype.sum_unique, single_apply]

/-- What makes a vector a state with the factors `ι`. -/
lemma isState_single {c L Y' q : ℝ} {B : Set (ι × Plane)} {v : T.HH ι} (h0 : T.Occupied v) (hE : EnergiesIn (T.stepH ι) (Set.Iic Y') v) (hq : ‖v‖ ≤ q)
    (ht : ‖Em.emb ι v - S.KE ω B (Em.emb ι v)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) : IsState Em c L Y' q (I := Idx.single ι) (fun _ => B) (oneFam v) where
  occupied w := by
    have h1 : T.Occupied (T.comp1 (oneFam v)) := by rw [single_apply]; exact h0
    exact h1
  energy := ⟨oneFam v, fun w => by
    have h1 : EnergiesIn (T.stepH ι) (Set.Iic Y') (T.comp1 (oneFam v)) := by rw [single_apply]; exact hE
    exact h1, by rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hq) (Real.exp_pos _).le⟩
  norm := (norm_oneFam v).le.trans hq
  summable := by
    have : Finite (Idx.single ι).W := inferInstanceAs (Finite Unit)
    exact Summable.of_finite
  tail := (out_tailSq_single Em B v).le.trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)

/-- **Translates of tensor products of strongly localized vectors** are states on products of balls of radius `t^{1/2}` at all late times, uniformly in the translations. -/
theorem strong_states_tp (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {y : ι → ℝ} {x : ι → T.H} (hx : ∀ i, Strong Em (y i) (x i)) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ t : ℝ in atTop, ∀ b : ι → Graf.V2, T.Occupied (HT.tp fun i => T.U (sp (b i)) (x i)) ∧ EnergiesIn (T.stepH ι) (Set.Iic (∑ i, y i)) (HT.tp fun i => T.U (sp (b i)) (x i)) ∧
      ‖(HT.tp fun i => T.U (sp (b i)) (x i) : T.HH ι)‖ ≤ q ∧
        ‖Em.emb ι (HT.tp fun i => T.U (sp (b i)) (x i)) - S.KE ω (balls (fun i => (b i 0, b i 1)) fun _ => t ^ (1 / 2 : ℝ)) (Em.emb ι (HT.tp fun i => T.U (sp (b i)) (x i)))‖ ≤ q * Real.exp (-(1 * t ^ (1 / 20 : ℝ))) := by
  choose q hq0 hq using fun i => strong_states Em hIn hω (hx i)
  set Q := ∑ i, q i with hQ
  set M := 1 + ∑ i, ‖x i‖ with hM
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => hq0 i
  have hM1 : 1 ≤ M := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (x i); linarith
  have hxM : ∀ i, ‖x i‖ ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i); linarith
  have hqQ : ∀ i, q i ≤ Q := fun i => Finset.single_le_sum (f := q) (fun i _ => hq0 i) (Finset.mem_univ i)
  refine ⟨M ^ Fintype.card ι * (Fintype.card ι + 1) * (Q + 1), by positivity, ?_⟩
  filter_upwards [eventually_all.2 hq] with t ht b
  refine ⟨occupied_tp fun i => vac_translate (hx i).vac _, energiesIn_tp fun i => by rw [HR.spec_U_eq]; exact (hx i).energy, ?_, ?_⟩
  · rw [HT.norm_tp]
    simp only [T.U_norm]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hxM i).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
    have h1 : 0 ≤ M ^ Fintype.card ι := by positivity
    have h2 : (1 : ℝ) ≤ Fintype.card ι + 1 := by linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
    calc M ^ Fintype.card ι ≤ M ^ Fintype.card ι * (Fintype.card ι + 1) := le_mul_of_one_le_right h1 h2
      _ ≤ M ^ Fintype.card ι * (Fintype.card ι + 1) * (Q + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  · set e := Real.exp (-(1 * t ^ (1 / 20 : ℝ))) with he
    have he0 : 0 < e := Real.exp_pos _
    have h1 : ∀ i, ‖Em.emb Unit (up T (T.U (sp (b i)) (x i))) - S.KE ω (prodReg fun _ : Unit => {z : Plane | dist z (b i 0, b i 1) ≤ t ^ (1 / 2 : ℝ)}) (Em.emb Unit (up T (T.U (sp (b i)) (x i))))‖ ≤ Q * e := fun i => by
      have h2 := (tailSq_toFam Em (fun _ => discAt (b i 0, b i 1) (t ^ (1 / 2 : ℝ))) (T.U (sp (b i)) (x i))).ge.trans (ht i (b i)).tail
      have h3 := abs_le_of_sq_le_sq h2 (mul_nonneg (hq0 i) he0.le)
      rw [abs_of_nonneg (norm_nonneg _)] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (hqQ i) he0.le)
    have h2 := tail_tp Em hω (fun i => {z : Plane | dist z (b i 0, b i 1) ≤ t ^ (1 / 2 : ℝ)}) (fun i => T.U (sp (b i)) (x i)) hM1 (fun i => by rw [T.U_norm]; exact hxM i) (mul_nonneg hQ0 he0.le) h1
    refine h2.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) he0.le

end single

end IsingCompleteness.VelMain
