-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutBoostParticle

/-!
# Boosts in small steps

1. `orbit_states`: for several factors, one product vector whose whole orbit under the boosts consists of localized states at late times.
2. `one_step`: the operator of the symbol `F` commutes with a boost of rapidity `τ / t`, up to `C / t` times the norm of the operator of `ξ`.
3. `telescope`: the steps are added up.
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### General facts -/

/-- Bounded operators that tend to zero at every point of a curve tend to zero uniformly on compact parts of the curve. -/
lemma unif_small {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (A : ℝ → Y →L[ℂ] Z) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᶠ t : ℝ in atTop, ∀ v, ‖A t v‖ ≤ B * ‖v‖)
    {X : ℝ → Y} (hX : Continuous X) {s : Set ℝ} (hs : IsCompact s) (h : ∀ η ∈ s, Tendsto (fun t => ‖A t (X η)‖) atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ η ∈ s, ‖A t (X η)‖ ≤ ε := by
  have hr : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨c, hcs, hc⟩ := hs.elim_nhds_subcover (fun η => X ⁻¹' Metric.ball (X η) (ε / (2 * (B + 1)))) fun η _ => hX.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have h1 : ∀ᶠ t : ℝ in atTop, ∀ η ∈ c, ‖A t (X η)‖ < ε / 2 := (Filter.eventually_all_finset c).2 fun η hη => (h η (hcs η hη)).eventually_lt_const (half_pos hε)
  filter_upwards [hB, h1] with t a1 a2 η hη
  obtain ⟨ζ, hζ, hηζ⟩ := Set.mem_iUnion₂.1 (hc hη)
  have h2 : ‖X η - X ζ‖ < ε / (2 * (B + 1)) := by rw [← dist_eq_norm]; exact hηζ
  have h3 : A t (X η) = A t (X η - X ζ) + A t (X ζ) := by rw [← map_add, sub_add_cancel]
  have h4 : B * ‖X η - X ζ‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h2.le hB0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [h3]
  linarith [norm_add_le (A t (X η - X ζ)) (A t (X ζ)), a1 (X η - X ζ), a2 ζ hζ]

/-- Many small steps. -/
lemma telescope {Y : Type} [NormedAddCommGroup Y] (β : ℝ → Y → Y) (h0 : ∀ v, β 0 v = v) (hadd : ∀ a b v, β (a + b) v = β a (β b v)) (hiso : ∀ a v w, ‖β a v - β a w‖ = ‖v - w‖) (G : ℝ → Y) {h e : ℝ} {N : ℕ}
    (hstep : ∀ k < N, ‖G ((k : ℝ) * h + h) - β h (G ((k : ℝ) * h))‖ ≤ e) : ∀ k ≤ N, ‖G ((k : ℝ) * h) - β ((k : ℝ) * h) (G 0)‖ ≤ k * e := by
  intro k
  induction k with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hstep k (by omega)
    have h3 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    have h4 : β ((k : ℝ) * h + h) (G 0) = β h (β ((k : ℝ) * h) (G 0)) := by rw [add_comm, hadd]
    rw [h3, h4]
    calc ‖G ((k : ℝ) * h + h) - β h (β ((k : ℝ) * h) (G 0))‖ = ‖(G ((k : ℝ) * h + h) - β h (G ((k : ℝ) * h))) + (β h (G ((k : ℝ) * h)) - β h (β ((k : ℝ) * h) (G 0)))‖ := by rw [sub_add_sub_cancel]
      _ ≤ e + k * e := (norm_add_le _ _).trans (add_le_add h2 (by rw [hiso]; exact h1))
      _ = _ := by push_cast; ring

theorem Flat.mono {P : CalcParam} {K K' : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (hA : 0 ≤ A) (h : Flat P K L A Ψ) (hK : ∀ N, K N ≤ K' N) : Flat P K' L A Ψ :=
  ⟨fun N w n o l hl s => (h.1 N w n o l hl s).trans (mul_le_mul_of_nonneg_right (hK N) hA), fun N z n t l hl s => (h.2 N z n t l hl s).trans (mul_le_mul_of_nonneg_right (hK N) hA)⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {n : ℕ}

/-- Tensor products of vectors that are close to each other. -/
lemma tp_close {a b : Fin n → T.H} {M e : ℝ} (hM : 1 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) (hb : ∀ i, ‖b i‖ ≤ M) (he : 0 ≤ e) (h : ∀ i, ‖a i - b i‖ ≤ e) : ‖(HT.tp a - HT.tp b : T.HH (Fin n))‖ ≤ n * M ^ n * e := by
  have h1 := MultilinearMap.norm_image_sub_le_of_bound (HT.tpL fun _ : Fin n => T.H).toMultilinearMap zero_le_one (fun m => by
    rw [one_mul]; exact (HT.norm_tp m).le) a b
  rw [one_mul, Fintype.card_fin] at h1
  have hM0 : 0 ≤ M := by linarith
  have h2 : max ‖a‖ ‖b‖ ≤ M := max_le ((pi_norm_le_iff_of_nonneg hM0).2 ha) ((pi_norm_le_iff_of_nonneg hM0).2 hb)
  have h3 : ‖a - b‖ ≤ e := (pi_norm_le_iff_of_nonneg he).2 h
  refine LE.le.trans h1 ?_
  have h4 : max ‖a‖ ‖b‖ ^ (n - 1) ≤ M ^ n := (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) h2 _).trans (pow_le_pow_right₀ hM (Nat.sub_le n 1))
  gcongr

lemma norm_famSingle_sub (v w : T.HH (Fin n)) : ‖T.famSingle (Idx.single (Fin n)) () v - T.famSingle (Idx.single (Fin n)) () w‖ = ‖v - w‖ :=
  (congrArg norm ((T.famSingle (Idx.single (Fin n)) ()).map_sub v w)).symm.trans (LinearIsometry.norm_map (T.famSingle (Idx.single (Fin n)) ()) (v - w))

/-! ### The boosts of a family -/

/-- The boost with the rapidity `η` in every factor. -/
noncomputable def bF (T : ScalingLimit S) (I : Idx) (j : Fin 2) (η : ℝ) : T.Fam I →L[ℂ] T.Fam I := famMap T fun _ => HT.map fun _ => T.boost j η

lemma bF_apply (I : Idx) (j : Fin 2) (η : ℝ) (v : T.Fam I) (w : I.W) : (bF T I j η v) w = HT.map (fun _ => T.boost j η) (v w) :=
  famMap_apply _ 1 (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [HT.norm_map_of_isometry _ (fun _ y => T.boost_norm _ _ y), one_mul]) v w

lemma norm_bF (I : Idx) (j : Fin 2) (η : ℝ) (v : T.Fam I) : ‖bF T I j η v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fam, norm_sq_fam]
  exact tsum_congr fun w => by rw [bF_apply, HT.norm_map_of_isometry _ (fun _ y => T.boost_norm _ _ y)]

lemma bF_zero (I : Idx) (j : Fin 2) (v : T.Fam I) : bF T I j 0 v = v := by
  ext w
  rw [bF_apply]
  simp only [T.boost_zero, HT.map_id, ContinuousLinearMap.id_apply]

lemma bF_add (I : Idx) (j : Fin 2) (a b : ℝ) (v : T.Fam I) : bF T I j (a + b) v = bF T I j a (bF T I j b v) := by
  ext w
  rw [bF_apply, bF_apply, bF_apply]
  have h1 : (HT.map fun _ : I.ι w => T.boost j a).comp (HT.map fun _ => T.boost j b) = HT.map fun _ : I.ι w => T.boost j (a + b) := by
    rw [HT.map_comp]
    exact congrArg HT.map (funext fun _ => ContinuousLinearMap.ext fun x => (T.boost_add j a b x).symm)
  exact (congrArg (fun L : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w) => L (v w)) h1).symm

lemma bF_toFam (j : Fin 2) (η : ℝ) (x : T.H) : bF T Idx.one j η (T.toFam x) = T.toFam (T.boost j η x) := by
  ext w
  obtain rfl : w = () := rfl
  refine (bF_apply Idx.one j η (T.toFam x) ()).trans ?_
  rw [toFam_apply]
  exact (map_up _ x).trans (toFam_apply _).symm

lemma bF_tp (j : Fin 2) (η : ℝ) (x : Fin n → T.H) : bF T (Idx.single (Fin n)) j η (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n))) =
    T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.boost j η (x i)) : T.HH (Fin n)) := by
  refine out_fam_ext ?_
  have h1 : T.comp1 (bF T (Idx.single (Fin n)) j η (oneFam (HT.tp x : T.HH (Fin n)))) = HT.map (fun _ : Fin n => T.boost j η) (T.comp1 (oneFam (HT.tp x : T.HH (Fin n)))) :=
    bF_apply (Idx.single (Fin n)) j η (oneFam (HT.tp x : T.HH (Fin n))) ()
  rw [single_apply, HT.map_tp] at h1
  exact h1.trans (single_apply _).symm

lemma evolF_cancel (I : Idx) (t : ℝ) (v : T.Fam I) : T.evolF I (-t) (T.evolF I t v) = v ∧ T.evolF I t (T.evolF I (-t) v) = v := by
  have key : ∀ (s : ℝ) (v : T.Fam I), T.evolF I (-s) (T.evolF I s v) = v := fun s v => by
    ext w
    rw [evolF_apply, evolF_apply]
    have h1 : (T.evol (ι := I.ι w) (-s)).comp (T.evol s) = ContinuousLinearMap.id ℂ _ := by
      unfold ScalingLimit.evol
      rw [HT.map_comp, ← HT.map_id]
      refine congrArg HT.map (funext fun _ => ContinuousLinearMap.ext fun x => ?_)
      change T.U (0, 0, - -s) (T.U (0, 0, -s) x) = x
      rw [← T.U_add]
      have : ((0, 0, - -s) : Vec3) + (0, 0, -s) = 0 := by ext <;> simp
      rw [this, T.U_zero]; rfl
    exact congrArg (fun L : T.HH (I.ι w) →L[ℂ] T.HH (I.ι w) => L (v w)) h1
  refine ⟨key t v, ?_⟩
  have := key (-t) v
  rwa [neg_neg] at this

lemma boostStep_eq (I : Idx) (j : Fin 2) (t τ : ℝ) (v : T.Fam I) : T.boostStep I j t τ v = T.evolF I t (bF T I j (τ / t) (T.evolF I (-t) v)) := rfl

/-! ### States of several factors -/

/-- **One product vector whose whole orbit under the boosts is localized at late times.** -/
theorem orbit_states (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {y : ℝ} (hy : T.m ≤ y) : ∃ Y₀ : ℝ, ∀ (n : ℕ) (x : Fin n → T.H), (∀ i, Fib.Cut T y (x i)) → ∀ ε > 0, ∃ x' : Fin n → T.H,
    (∀ i, ‖x i - x' i‖ ≤ ε) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ t : ℝ in atTop, ∀ (j : Fin 2) (η : ℝ), |η| ≤ 1 → ∃ u : T.Fam (Idx.single (Fin n)),
      IsState Em 1 t (n * Y₀) q (ball0 (2 * t ^ (1 + δ)) _) u ∧
        ‖T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.boost j η (x' i)) : T.HH (Fin n))) - u‖ ≤ q * (t ^ 2)⁻¹ := by
  obtain ⟨Y₀, hY₀⟩ := orbit_one Em hIn hω hy
  refine ⟨Y₀, fun n x hx ε hε => ?_⟩
  choose x' hc' hxx' horb using fun i => hY₀ (x i) (hx i) ε hε
  refine ⟨x', hxx', fun δ hδ hδ1 => ?_⟩
  choose q hq0 hq using fun i => horb i δ hδ hδ1
  set M := 1 + ∑ i, (q i + ‖x' i‖) with hM
  have hsum : 0 ≤ ∑ i, (q i + ‖x' i‖) := Finset.sum_nonneg fun i _ => add_nonneg (hq0 i) (norm_nonneg _)
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hle : ∀ i, q i + ‖x' i‖ ≤ M := fun i => by
    have : q i + ‖x' i‖ ≤ ∑ i, (q i + ‖x' i‖) := Finset.single_le_sum (f := fun i => q i + ‖x' i‖) (fun i _ => add_nonneg (hq0 i) (norm_nonneg _)) (Finset.mem_univ i)
    linarith
  have hqM : ∀ i, q i ≤ M := fun i => (le_add_of_nonneg_right (norm_nonneg _)).trans (hle i)
  have hxM : ∀ i, ‖x' i‖ ≤ M := fun i => (le_add_of_nonneg_left (hq0 i)).trans (hle i)
  have hMn : 1 ≤ M ^ n := one_le_pow₀ hM1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨M ^ n * (n + 1) * M, by positivity, ?_⟩
  filter_upwards [eventually_all.2 hq, eventually_ge_atTop 1] with t ht ht1 j η hη
  choose z hz1 hz2 hz3 hz4 using fun i => ht i j η hη
  set X := Real.exp (-(1 * t ^ (1 / 20 : ℝ))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hzM : ∀ i, ‖z i‖ ≤ M := fun i => (hz2 i).trans (hqM i)
  have ht2 : 0 < (t ^ 2)⁻¹ := by positivity
  have hq1 : M ^ n ≤ M ^ n * (n + 1) * M := by
    have h1 : 1 ≤ ((n : ℝ) + 1) * M := by nlinarith
    calc M ^ n = M ^ n * 1 := (mul_one _).symm
      _ ≤ M ^ n * (((n : ℝ) + 1) * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  refine ⟨T.famSingle (Idx.single (Fin n)) () (HT.tp z : T.HH (Fin n)), ?_, ?_⟩
  · change IsState Em 1 t (n * Y₀) (M ^ n * (n + 1) * M) (I := Idx.single (Fin n)) (fun _ => {p : Fin n × Plane | dist p.2 0 ≤ 2 * t ^ (1 + δ)}) (oneFam (HT.tp z : T.HH (Fin n)))
    refine isState_single Em (v := (HT.tp z : T.HH (Fin n))) (occupied_tp fun i => (hz1 i).1) ?_ ?_ ?_
    · have h1 := energiesIn_tp (T := T) (y := fun _ : Fin n => Y₀) (x := z) fun i => (hz1 i).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    · rw [HT.norm_tp]
      refine le_trans ((Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hzM i).trans (le_of_eq ?_)) hq1
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have h1 := tail_tp Em hω (fun _ : Fin n => {p : Plane | dist p 0 ≤ 2 * t ^ (1 + δ)}) z hM1 hzM (δ := M * X) (by positivity) fun i =>
        LE.le.trans (hz4 i) (mul_le_mul_of_nonneg_right (hqM i) hX0.le)
      rw [Fintype.card_fin] at h1
      refine LE.le.trans h1 (le_of_eq ?_)
      ring
  · have h1 : T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.boost j η (x' i)) : T.HH (Fin n))) =
        T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.U (0, 0, -t) (T.boost j η (x' i))) : T.HH (Fin n)) := by
      refine (evolF_single t _).trans (congrArg _ ?_)
      exact HT.map_tp _ _
    rw [h1]
    refine (norm_famSingle_sub _ _).le.trans ?_
    refine (tp_close hM1 (fun i => by rw [T.U_norm, T.boost_norm]; exact hxM i) hzM ht2.le hz3).trans (mul_le_mul_of_nonneg_right ?_ ht2.le)
    calc (n : ℝ) * M ^ n = M ^ n * n * 1 := by ring
      _ ≤ M ^ n * (n + 1) * M := by gcongr; linarith

end

end IsingCompleteness.VelMain.OutBoost
