-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.MainDense
public import IsingCompleteness.Velocity.MainWave

/-!
# The translates of a strongly localized vector are states on small balls
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The ball of radius `r` about `z`, for one copy. -/
def discAt (z : Plane) (r : ℝ) : Set (Unit × Plane) := {x | dist x.2 z ≤ r}

/-! ### Translations on the ultraproduct -/

lemma norm_moveN_le {ι : Type} [Fintype ι] (k : ℕ) (b : ι → ℤ × ℤ) : ‖S.moveN k b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  unfold ScalingSequence.moveN ScalingSequence.compL2
  split_ifs with h
  · exact (LinearIsometry.norm_map _ _).le
  · simp

lemma opBdd_move (b : Unit → Plane) : Ultra.OpBdd fun k => S.moveN k fun i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋) := ⟨1, fun k => norm_moveN_le k _⟩

/-- A translation moves the regions; one unit of room takes care of the lattice. -/
lemma move_tail (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (z : Plane) (ρ : ℝ) (u : S.KK ω Unit) :
    ‖S.Kmove ω (fun _ => z) u - S.KE ω (discAt z (ρ + 1)) (S.Kmove ω (fun _ => z) u)‖ ≤ ‖u - S.KE ω (disc ρ) u‖ := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  have hoB := Ultra.opBdd_id.sub (opBdd_EB (S := S) (discAt z (ρ + 1)))
  have h0 : (ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (discAt z (ρ + 1))).comp ((S.Kmove ω fun _ => z).comp (S.KE ω (disc ρ))) = 0 := by
    have h1 : (ContinuousLinearMap.id ℂ (S.KK ω Unit) - S.KE ω (discAt z (ρ + 1))).comp ((S.Kmove ω fun _ => z).comp (S.KE ω (disc ρ))) =
        Ultra.map ω fun k => (ContinuousLinearMap.id ℂ (S.L2 Unit k) - S.EB k (discAt z (ρ + 1))).comp ((S.moveN k fun _ => (⌊z.1 * S.R k⌋, ⌊z.2 * S.R k⌋)).comp (S.EB k (disc ρ))) := by
      unfold ScalingSequence.KE ScalingSequence.Kmove
      rw [Ultra.map_comp _ _ (opBdd_move fun _ => z) (opBdd_EB _), ← Ultra.map_id (E := fun k => S.L2 Unit k), ← Ultra.map_sub _ _ Ultra.opBdd_id (opBdd_EB _), Ultra.map_comp _ _ hoB ((opBdd_move fun _ => z).comp (opBdd_EB _))]
    rw [h1]
    refine norm_le_zero_iff.1 (Ultra.norm_map_le _ (hoB.comp ((opBdd_move fun _ => z).comp (opBdd_EB _))) 0 (hω ?_))
    filter_upwards [eventually_ge_atTop k₀, TraceclassAux.eventually_R T] with k hk hR
    have hf := hk₀ k hk Unit
    have hR' : (1 : ℝ) ≤ S.R k := by exact_mod_cast hR
    have hR0 : (0 : ℝ) < S.R k := one_pos.trans_le hR'
    rw [hf.move_EB]
    have hsub : {x : Unit × Plane | (x.1, x.2 - ((((⌊z.1 * S.R k⌋ : ℤ), (⌊z.2 * S.R k⌋ : ℤ)).1 : ℝ) / S.R k, (((⌊z.1 * S.R k⌋ : ℤ), (⌊z.2 * S.R k⌋ : ℤ)).2 : ℝ) / S.R k)) ∈ disc ρ} ⊆ discAt z (ρ + 1) := by
      intro x hx
      have h2 : dist (x.2 - ((⌊z.1 * S.R k⌋ : ℝ) / S.R k, (⌊z.2 * S.R k⌋ : ℝ) / S.R k)) (0 : Plane) ≤ ρ := hx
      have h3 : ∀ s : ℝ, |(⌊s * S.R k⌋ : ℝ) / S.R k - s| ≤ 1 := fun s => by
        have e : (⌊s * S.R k⌋ : ℝ) / S.R k - s = -((s * S.R k - ⌊s * S.R k⌋) / S.R k) := by field_simp; ring
        have a1 := Int.floor_le (s * S.R k)
        have a2 := Int.lt_floor_add_one (s * S.R k)
        rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hR0.le), div_le_one hR0]
        linarith
      have h4 : dist ((⌊z.1 * S.R k⌋ : ℝ) / S.R k, (⌊z.2 * S.R k⌋ : ℝ) / S.R k) z ≤ 1 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (h3 _) (h3 _)
      have h5 : dist x.2 ((⌊z.1 * S.R k⌋ : ℝ) / S.R k, (⌊z.2 * S.R k⌋ : ℝ) / S.R k) ≤ ρ := by
        rwa [dist_zero_right, ← dist_eq_norm] at h2
      exact (dist_triangle _ _ _).trans (add_le_add h5 h4)
    have h6 := (EB_comp_of_subset S k _ _ hsub).2
    have h7 : (ContinuousLinearMap.id ℂ (S.L2 Unit k) - S.EB k (discAt z (ρ + 1))).comp (S.EB k {x : Unit × Plane | (x.1, x.2 - ((((⌊z.1 * S.R k⌋ : ℤ), (⌊z.2 * S.R k⌋ : ℤ)).1 : ℝ) / S.R k, (((⌊z.1 * S.R k⌋ : ℤ), (⌊z.2 * S.R k⌋ : ℤ)).2 : ℝ) / S.R k)) ∈ disc ρ}) = 0 := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, h6, sub_self]
    rw [← ContinuousLinearMap.comp_assoc, h7, ContinuousLinearMap.zero_comp, norm_zero]
  have h1 := congrArg (fun L : S.KK ω Unit →L[ℂ] S.KK ω Unit => L u) h0
  have h2 : S.Kmove ω (fun _ => z) (S.KE ω (disc ρ) u) - S.KE ω (discAt z (ρ + 1)) (S.Kmove ω (fun _ => z) (S.KE ω (disc ρ) u)) = 0 := h1
  have h3 : S.Kmove ω (fun _ => z) u - S.KE ω (discAt z (ρ + 1)) (S.Kmove ω (fun _ => z) u) =
      S.Kmove ω (fun _ => z) (u - S.KE ω (disc ρ) u) - S.KE ω (discAt z (ρ + 1)) (S.Kmove ω (fun _ => z) (u - S.KE ω (disc ρ) u)) := by
    rw [map_sub (S.Kmove ω fun _ => z), map_sub (S.KE ω (discAt z (ρ + 1))), sub_sub_sub_comm, h2, sub_zero]
  rw [h3]
  refine (norm_sub_KE_le _ _).trans ?_
  have h4 : ‖S.Kmove ω fun _ : Unit => z‖ ≤ 1 := Ultra.norm_map_le _ (opBdd_move fun _ => z) 1 (Eventually.of_forall fun k => norm_moveN_le k _)
  have h5 := ContinuousLinearMap.le_of_opNorm_le _ h4 (u - S.KE ω (disc ρ) u)
  rwa [one_mul] at h5

/-! ### States with one factor -/

lemma tailSq_toFam (B : Reg Idx.one) (x : T.H) : tailSq Em B (T.toFam x) = ‖Em.emb Unit (up T x) - S.KE ω (ι := Unit) (B ()) (Em.emb Unit (up T x))‖ ^ 2 := by
  change ∑' w : Unit, ‖Em.emb Unit ((T.toFam x : T.Fam Idx.one) w) - S.KE ω (ι := Unit) (B w) (Em.emb Unit ((T.toFam x : T.Fam Idx.one) w))‖ ^ 2 = _
  rw [tsum_fintype, Fintype.sum_unique]
  change ‖Em.emb Unit ((T.toFam x : T.Fam Idx.one) ()) - S.KE ω (ι := Unit) (B ()) (Em.emb Unit ((T.toFam x : T.Fam Idx.one) ()))‖ ^ 2 = _
  rw [toFam_apply]

/-- What makes a vector a state with one factor. -/
lemma isState_toFam {c L Y' q : ℝ} {B : Reg Idx.one} {x : T.H} (h0 : ⟪T.vac, x⟫_ℂ = 0) (hE : T.spec x {k | Y' < k.2.2} = 0) (hq : ‖x‖ ≤ q)
    (ht : ‖Em.emb Unit (up T x) - S.KE ω (ι := Unit) (B ()) (Em.emb Unit (up T x))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) : IsState Em c L Y' q B (T.toFam x) where
  occupied w := by
    have h1 := occupied_up h0
    rw [← toFam_apply] at h1
    exact h1
  energy := ⟨T.toFam x, fun w => by
    have h1 := energiesIn_up hE
    rw [← toFam_apply] at h1
    exact h1, by rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hq) (Real.exp_pos _).le⟩
  norm := by rw [norm_toFam]; exact hq
  summable := by
    have : Finite Idx.one.W := inferInstanceAs (Finite Unit)
    exact Summable.of_finite
  tail := by
    rw [tailSq_toFam]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2

lemma vac_translate {x : T.H} (h0 : ⟪T.vac, x⟫_ℂ = 0) (a : Vec3) : ⟪T.vac, T.U a x⟫_ℂ = 0 := by
  rw [← HR.U_vac T a, HR.U_inner, h0]

lemma growth_aux {c : ℝ} (hc : 0 < c) (r d₀ : ℝ) : ∀ᶠ t : ℝ in atTop, d₀ ≤ t ^ (1 / 2 : ℝ) - r - 1 ∧ 1 * t ^ (1 / 20 : ℝ) ≤ c * Real.sqrt (t ^ (1 / 2 : ℝ) - r - 1) := by
  have h1 := (tendsto_rpow_atTop (y := (1 / 2 : ℝ)) (by norm_num)).eventually_ge_atTop (|r| + |d₀| + 1 + 2 * (|r| + 1))
  have h2 := (tendsto_rpow_atTop (y := (1 / 5 : ℝ)) (by norm_num)).eventually_ge_atTop (2 / c)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with t a1 a2 a3
  have b1 := le_abs_self r
  have b2 := le_abs_self d₀
  have b3 := abs_nonneg r
  have b4 := abs_nonneg d₀
  refine ⟨by linarith, ?_⟩
  have h3 : (t ^ (1 / 4 : ℝ) / 2) ^ 2 ≤ t ^ (1 / 2 : ℝ) - r - 1 := by
    have h4 : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul a3.le]; norm_num
    rw [div_pow, h4]
    linarith
  have h5 : t ^ (1 / 4 : ℝ) / 2 ≤ Real.sqrt (t ^ (1 / 2 : ℝ) - r - 1) := Real.le_sqrt_of_sq_le h3
  have h6 : t ^ (1 / 4 : ℝ) = t ^ (1 / 20 : ℝ) * t ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add a3]; norm_num
  have h7 : 0 ≤ t ^ (1 / 20 : ℝ) := by positivity
  rw [div_le_iff₀ hc] at a2
  calc 1 * t ^ (1 / 20 : ℝ) ≤ c * (t ^ (1 / 20 : ℝ) * t ^ (1 / 5 : ℝ) / 2) := by nlinarith
    _ ≤ _ := by rw [← h6]; exact mul_le_mul_of_nonneg_left h5 hc.le

/-- **The translates of a strongly localized vector** are states on balls of radius `t^{1/2}` at all late times, uniformly in the translation. -/
theorem strong_states (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {y : ℝ} {x : T.H} (hx : Strong Em y x) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ t : ℝ in atTop, ∀ b : Graf.V2, IsState Em 1 t y q (fun _ => discAt (b 0, b 1) (t ^ (1 / 2 : ℝ)) : Reg Idx.one) (T.toFam (T.U (sp b) x)) := by
  obtain ⟨r, C, c, d₀, hc, hC, htail⟩ := hx.tail
  refine ⟨‖x‖ + C, by positivity, ?_⟩
  filter_upwards [growth_aux hc r d₀] with t ht b
  refine isState_toFam Em (vac_translate hx.vac _) (by rw [HR.spec_U_eq]; exact hx.energy) (by rw [T.U_norm]; linarith) ?_
  have h1 : up T (T.U (sp b) x) = T.moveH (fun _ => (b 0, b 1)) (up T x) := (map_up _ _).symm
  rw [h1, Em.emb_move]
  have h2 := move_tail hIn hω (b 0, b 1) (r + (t ^ (1 / 2 : ℝ) - r - 1)) (Em.emb Unit (up T x))
  have h3 : r + (t ^ (1 / 2 : ℝ) - r - 1) + 1 = t ^ (1 / 2 : ℝ) := by ring
  rw [h3] at h2
  refine h2.trans ((htail _ ht.1).trans ?_)
  refine mul_le_mul (by linarith [norm_nonneg x]) (Real.exp_le_exp.2 (neg_le_neg ht.2)) (Real.exp_pos _).le (by positivity)

end IsingCompleteness.VelMain
