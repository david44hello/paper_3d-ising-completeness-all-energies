-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsOne

/-!
# Boosts about a point of the plane, and the characteristic functional
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

/-- The test rotated about the point `z` at time zero. -/
noncomputable def rz (i : Fin 2) (z : Plane) (a : ℝ) (f : Vec3 → ℝ) : Vec3 → ℝ := fun x => f (rotE i a (x - (z.1, z.2, 0)) + (z.1, z.2, 0))

/-- The test in coordinates about `z`. -/
def ce (z : Plane) (f : Vec3 → ℝ) : Vec3 → ℝ := translate (-z.1, -z.2, 0) f

lemma ce_apply (z : Plane) (f : Vec3 → ℝ) (x : Vec3) : ce z f x = f (x + (z.1, z.2, 0)) := by
  rw [ce, translate]; congr 1; ext <;> simp

lemma rz_eq (i : Fin 2) (z : Plane) (a : ℝ) (f : Vec3 → ℝ) : rz i z a f = translate (z.1, z.2, 0) (rt i a (ce z f)) := by
  funext x
  rw [translate, rt, ce_apply, rz]

lemma ce_back (z : Plane) (f : Vec3 → ℝ) : translate (z.1, z.2, 0) (ce z f) = f := by
  funext x; rw [translate, ce_apply, sub_add_cancel]

lemma isTest_translate {f : Vec3 → ℝ} (hf : IsTest f) (a : Vec3) : IsTest (translate a f) :=
  ⟨hf.1.comp (contDiff_id.sub contDiff_const), hf.2.comp_homeomorph (Homeomorph.subRight a)⟩

lemma tsupport_translate' (a : Vec3) (f : Vec3 → ℝ) : tsupport (translate a f) = (fun x => x - a) ⁻¹' tsupport f := tsupport_comp_eq_preimage f (Homeomorph.subRight a)

lemma isPosTest_translate {f : Vec3 → ℝ} (hf : IsPosTest f) (z : Plane) : IsPosTest (translate (z.1, z.2, 0) f) := by
  refine ⟨isTest_translate hf.1 _, fun x hx => ?_⟩
  rw [tsupport_translate'] at hx
  have h1 : 0 < (x - (z.1, z.2, 0)).2.2 := hf.2 hx
  simpa using h1

lemma isPosTest_ce {f : Vec3 → ℝ} (hf : IsPosTest f) (z : Plane) : IsPosTest (ce z f) := isPosTest_translate hf (-z.1, -z.2)

/-- The tests that stay at positive times under the rotations about `z`. -/
def Good (i : Fin 2) (z : Plane) (κ : ℝ) (f : Vec3 → ℝ) : Prop := ce z f ∈ Tst i κ 1

lemma Good.pos {i : Fin 2} {z : Plane} {κ : ℝ} {f : Vec3 → ℝ} (h : Good i z κ f) : IsPosTest f := by
  have h1 := isPosTest_translate (tst_pos0 h zero_le_one) z
  rwa [ce_back] at h1

lemma Good.pos_rz {i : Fin 2} {z : Plane} {κ : ℝ} {f : Vec3 → ℝ} (h : Good i z κ f) : IsPosTest (rz i z κ f) := by
  have h1 := tst_pos h (b := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at h1
  rw [rz_eq]
  exact isPosTest_translate h1 z

lemma Good.sum {i : Fin 2} {z : Plane} {κ : ℝ} {d : ℕ} {f : Fin d → Vec3 → ℝ} {t : Fin d → ℝ} (h : ∀ l, t l ≠ 0 → Good i z κ (f l)) : Good i z κ fun x => ∑ l, t l * f l x := by
  classical
  have h0 : (0 : Vec3 → ℝ) ∈ Tst i κ 1 := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun b _ => by
    have : rt i (κ * b) (0 : Vec3 → ℝ) = 0 := rfl
    rw [this]; exact ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩⟩
  have h1 := tst_sum (i := i) (κ := κ) (a := 1) (f := fun l => if t l = 0 then 0 else ce z (f l)) (fun l => by
    by_cases hl : t l = 0
    · simp only [hl, ite_true]; exact h0
    · simp only [hl, ite_false]; exact h l hl) t
  have h2 : ce z (fun x => ∑ l, t l * f l x) = fun x => ∑ l, t l * (if t l = 0 then 0 else ce z (f l)) x := by
    funext x
    rw [ce_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : t l = 0
    · simp [hl]
    · simp only [hl, ite_false]; rw [ce_apply]
  rw [Good, h2]; exact h1

section
variable {S : ScalingSequence} (T : ScalingLimit S)

lemma ex_translate {f : Vec3 → ℝ} (hf : IsPosTest f) (z : Plane) : ex T (translate (z.1, z.2, 0) f) = T.U (z.1, z.2, 0) (ex T f) :=
  (T.U_locVec z 1 _ _ (fun _ => hf) (polyGrowth_chr _)).symm

/-- The boosts as a group. -/
noncomputable def boostG (i : Fin 2) (κ : ℝ) : UGroup T.H where
  op t := T.boost i (κ * t)
  zero := by rw [mul_zero]; exact T.boost_zero i
  add s t := by ext v; rw [mul_add]; exact T.boost_add i _ _ v
  norm t x := T.boost_norm i _ x
  cont x := (T.boost_cont i x).comp (continuous_const.mul continuous_id)

/-- **Imaginary boosts about the point `z`.** The function on the strip. -/
theorem one_copy_z (hIn : LimitInputs T) {i : Fin 2} {κ : ℝ} (hκ : |κ| ≤ Real.pi / 4) (z : Plane) {f : Vec3 → ℝ} (hf : Good i z κ f) :
    ∃ F : ℂ → T.H, ContinuousOn F {w | w.re ∈ Set.uIcc 0 1} ∧ DifferentiableOn ℂ F {w | w.re ∈ Set.Ioo (min 0 1) (max 0 1)} ∧
      (∃ C, ∀ w, w.re ∈ Set.uIcc 0 1 → ‖F w‖ ≤ C) ∧
      (∀ t : ℝ, F (t * Complex.I) = ((T.U (z.1, z.2, 0)).comp ((T.boost i (t * κ)).comp (T.U (-z.1, -z.2, 0)))) (ex T f)) ∧ F 1 = ex T (rz i z κ f) := by
  obtain ⟨F, h1, h2, ⟨C, h3⟩, h4, h5⟩ := one_copy (T := T) (i := i) hIn hκ (boostG T i κ) (fun _ => rfl) hf
  refine ⟨fun w => T.U (z.1, z.2, 0) (F w), (T.U (z.1, z.2, 0)).continuous.comp_continuousOn h1, (T.U (z.1, z.2, 0)).differentiable.comp_differentiableOn h2,
    ⟨C, fun w hw => by rw [T.U_norm]; exact h3 w hw⟩, fun t => ?_, ?_⟩
  · have e1 : ex T (ce z f) = T.U (-z.1, -z.2, 0) (ex T f) := ex_translate T hf.pos (-z.1, -z.2)
    change T.U _ (F _) = _
    rw [h4 t, e1, mul_comm t κ]; rfl
  · rw [Complex.ofReal_one] at h5
    have h6 := tst_pos hf (b := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at h6
    change T.U _ (F 1) = _
    rw [h5, rz_eq, ex_translate T h6]

lemma U_vac (a : ℝ × ℝ) : T.U (a.1, a.2, 0) T.vac = T.vac := by
  have h0 := T.locVec_one (fun i : Fin 0 => i.elim0)
  have h1 := T.U_locVec a 0 (fun i : Fin 0 => i.elim0) (fun _ => 1) (fun i => i.elim0) (polyGrowth_bdd continuous_const 1 fun _ => by simp)
  rw [h0, T.locVec_one] at h1
  exact h1

lemma ex_zero : ex T 0 = T.vac := by
  have hp : IsPosTest (0 : Vec3 → ℝ) := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩
  rw [← T.locVec_one (fun i : Fin 0 => i.elim0)]
  have hz : ∀ k σ, S.field k (0 : Vec3 → ℝ) σ = 0 := fun k σ => by simp [ScalingSequence.field]
  refine locVec_congr T (fun _ => hp) (fun i => i.elim0) (polyGrowth_chr _) (polyGrowth_bdd continuous_const 1 fun _ => by simp) ?_ ?_
  · refine Eventually.of_forall fun k σ => ?_
    have : refl (0 : Vec3 → ℝ) = 0 := rfl
    rw [this, hz, chr_one_apply]; simp
  · refine Eventually.of_forall fun k σ => ?_
    rw [hz, chr_one_apply]; simp

/-- The limit of the characteristic function of one field. -/
lemma tendsto_char {f : Vec3 → ℝ} (hf : IsPosTest f) : Tendsto (fun k => ∫ σ, Complex.exp (Complex.I * (S.field k f σ : ℂ)) ∂(S.μ k)) atTop (𝓝 ⟪T.vac, ex T f⟫_ℂ) := by
  rw [← T.locVec_one (fun i : Fin 0 => i.elim0)]
  refine (T.locVec_inner 0 1 _ (fun _ => f) _ _ (fun i => i.elim0) (fun _ => hf) (polyGrowth_bdd continuous_const 1 fun _ => by simp) (polyGrowth_chr _)).congr fun k => ?_
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [star_one, one_mul]
  rw [chr_one_apply]

/-- The limit does not change under rotations about `z`. -/
lemma char_rz (hIn : LimitInputs T) {i : Fin 2} {κ : ℝ} (z : Plane) {f : Vec3 → ℝ} (hf : Good i z κ f) : ⟪T.vac, ex T (rz i z κ f)⟫_ℂ = ⟪T.vac, ex T f⟫_ℂ := by
  have h6 := tst_pos hf (b := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at h6
  have h7 := tst_pos0 hf zero_le_one
  have hU : ∀ v, ⟪T.vac, T.U (z.1, z.2, 0) v⟫_ℂ = ⟪T.vac, v⟫_ℂ := fun v => by
    conv_lhs => rw [← U_vac T z]
    exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.U (z.1, z.2, 0))).1 (T.U_norm _) _ _
  have hp : IsPosTest (0 : Vec3 → ℝ) := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩
  have h8 := ex_symm T hIn.euclidean i κ hp h7 (by exact hp) h6
  have h9 : rt i κ (0 : Vec3 → ℝ) = 0 := rfl
  rw [h9, ex_zero] at h8
  rw [rz_eq, ex_translate T h6, hU, ← h8, ← hU, ← ex_translate T h7, ce_back]

end

end IsingCompleteness.LimB
