-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ApproxDefs
public import IsingCompleteness.Velocity.LocalizesTail

/-!
# Localized approximations of particle states exist

At the time `t` the vector `e^{-itH} x` is, up to a small error, a function `f` of the row over a neighborhood of `t K` (`tail_particle`). For small `s` the vector `e^{-sH} f` is close to it, and by
Lemma 4.1 (`lim_compact`) `e^{-sH} f` is a limit of vectors of local functionals over a slightly larger region, at times in `(s/2, 3s/2)`, with second moments at most `‖f‖² ≤ ‖x‖²`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Small Euclidean times -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- `e^{-sH}` is close to one on vectors of bounded energy. -/
lemma heat_near {y : ℝ} {v : T.H} (hE : T.spec v {k | y < k.2.2} = 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖T.heat s v - v‖ ^ 2 ≤ 2 * (1 - Real.exp (-(s * y))) * ‖v‖ ^ 2 := by
  have h1 := LimB.norm_heat_le T hs v
  have hint : Integrable (fun k : Vec3 => Real.exp (-(s * k.2.2))) (T.spec v) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [TraceclassAux.energy_nonneg T v] with k hk
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hk))
  have h2 : Real.exp (-(s * y)) * ‖v‖ ^ 2 ≤ ∫ k, Real.exp (-(s * k.2.2)) ∂(T.spec v) := by
    have h3 : ∫ _k, Real.exp (-(s * y)) ∂(T.spec v) = Real.exp (-(s * y)) * ‖v‖ ^ 2 := by
      rw [integral_const, HR.spec_univ, smul_eq_mul, mul_comm]
    rw [← h3]
    refine integral_mono_ae (integrable_const _) hint ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE] with k hk
    have := not_lt.1 hk
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this hs))
  have h4 : RCLike.re ⟪T.heat s v, v⟫_ℂ = ∫ k, Real.exp (-(s * k.2.2)) ∂(T.spec v) := by
    rw [← inner_conj_symm, T.spec_heat v s hs, Complex.conj_ofReal]
    exact Complex.ofReal_re _
  rw [@norm_sub_sq ℂ, h4]
  have h5 : ‖T.heat s v‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- One small time for all vectors with a common bound of the energies. -/
lemma exists_small_time (y N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ v : T.H, T.spec v {k | y < k.2.2} = 0 → ‖v‖ = N → ‖T.heat s v - v‖ ≤ ε := by
  have h1 : Tendsto (fun s : ℝ => 2 * (1 - Real.exp (-(s * y))) * N ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h2 : Continuous fun s : ℝ => 2 * (1 - Real.exp (-(s * y))) * N ^ 2 := by fun_prop
    have h3 := h2.tendsto 0
    simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨h2, h3⟩, h4⟩ := (((h1.eventually_le_const (by positivity : (0 : ℝ) < ε ^ 2)).and (Ioc_mem_nhdsGT one_pos)).and self_mem_nhdsWithin).exists
  refine ⟨s, h4, h3.2, fun v hv hN => ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) hε.le).1 ((heat_near hv (le_of_lt h4)).trans ?_)
  rw [hN]
  exact h2

/-! ### Functionals of one copy -/

/-- A functional of one copy as a local functional. -/
def oneLocal (A : CopyFunctional Unit) : LocalFunctional := ⟨A.d, A.f, A.F, A.test, A.continuous, A.bounded⟩

lemma emb_oneLocal {ω : Ultrafilter ℕ} (Em : T.Embedding ω) (A : CopyFunctional Unit) : Em.emb Unit (up T (T.vecOf (oneLocal A))) = Ultra.mk ω (A.rowVec S) :=
  emb_vecOf Em (oneLocal A)

lemma moment_oneLocal {A : CopyFunctional Unit} {C : ℝ} (h : A.MomentLE S C) : (oneLocal A).MomentLE S C := by
  refine h.mono fun k hk => ?_
  have h1 := (measurePreserving_funUnique (S.μ k) Unit).integral_comp' (fun σ : Spins => ‖A.F fun i => S.field k (A.f i) σ‖ ^ 2)
  refine (le_of_eq h1.symm).trans (le_trans (le_of_eq ?_) hk)
  rfl

end

/-! ### One particle -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- **A localized approximation with a small error** at all late times. -/
lemma exists_near (hIn : LimitInputs T) {D K : Set (ℝ × ℝ)} (hD : IsOpen D) (hKD : K ⊆ D) {x : T.H} (hx : x ∈ T.particles) (hv : T.VelocityIn x K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ A : LocalFunctional, ((A.Over (t • D) ∧ ∀ j, ∀ z ∈ tsupport (A.f j), z.2.2 ≤ 3 / 2) ∧ A.MomentLE S (‖x‖ ^ 2)) ∧ ‖T.vecOf A - T.U (0, 0, -t) x‖ ≤ ε := by
  have hω : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Em⟩ := exists_embedding T hIn hω
  obtain ⟨hK, hV, y, hy⟩ := id hv
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_cthickening_subset_open hD hKD
  have hδ : 0 < δ₀ / 4 := by positivity
  set δ := δ₀ / 4 with hδdef
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨s, hs0, hs1, hs⟩ := exists_small_time (T := T) y ‖x‖ hε4
  have htail := tail_particle Em hIn hω hδ hx hv
  filter_upwards [htail.eventually_le_const hε4, eventually_ge_atTop (1 / (4 * δ)), eventually_gt_atTop 0] with t a1 a2 a3
  have a4 : 1 / 4 ≤ δ * t := by
    rw [div_le_iff₀ (by positivity)] at a2
    linarith
  set v := T.U (0, 0, -t) x with hvdef
  have hvn : ‖v‖ = ‖x‖ := T.U_norm _ _
  have hvE : T.spec v {k | y < k.2.2} = 0 := by rw [hvdef, HR.spec_U_eq]; exact hy
  set f := Em.emb Unit (up T v) with hf
  have hfn : ‖f‖ = ‖x‖ := by rw [hf, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, hvn]
  set B := cone K (3 * δ) t with hB
  have hBb : Bornology.IsBounded (Prod.snd '' B) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 3 * δ * t + t * r)).subset ?_
    rintro _ ⟨z, ⟨k, hk, hz⟩, rfl⟩
    have b1 := mem_closedBall_zero_iff.1 (hr hk)
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ (t • k) _).trans (add_le_add hz ?_)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg a3.le]
    exact mul_le_mul_of_nonneg_left b1 a3.le
  obtain ⟨Q, -, hQ, hA⟩ := lim_compact Em hIn hω (ι := Unit) s hs0 B hBb
  obtain ⟨A, hA1, hA2⟩ := hA f
  obtain ⟨n, hn⟩ := (hA2.eventually_le_const hε4).exists
  obtain ⟨hover, hmom⟩ := hA1 n
  refine ⟨oneLocal (A n), ⟨⟨fun l z hz => ?_, fun l z hz => ?_⟩, ?_⟩, ?_⟩
  · -- the region
    obtain ⟨⟨p, ⟨k, hk, hpk⟩, hzp⟩, -⟩ := hover l z hz
    have b1 : dist ((z.1, z.2.1) : Plane) (t • k) ≤ δ₀ * t := by
      refine (dist_triangle _ p _).trans ((add_le_add hzp hpk).trans ?_)
      have b2 : min s 1 / 4 ≤ 1 / 4 := by linarith [min_le_right s 1]
      have b3 : δ₀ = 4 * δ := by rw [hδdef]; ring
      rw [b3]; linarith
    refine (Set.mem_smul_set_iff_inv_smul_mem₀ a3.ne' D _).2 (hsub (Metric.mem_cthickening_of_dist_le _ k _ _ hk ?_))
    have b4 : k = t⁻¹ • (t • k) := by rw [smul_smul, inv_mul_cancel₀ a3.ne', one_smul]
    rw [b4, dist_smul₀, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ a3]
    linarith
  · -- the times
    have b1 := (hover l z hz).2.2
    linarith
  · have h1 := moment_oneLocal hmom
    rwa [hfn] at h1
  · -- the vector
    have b1 : ‖T.vecOf (oneLocal (A n)) - v‖ = ‖Ultra.mk (hyperfilter ℕ) ((A n).rowVec S) - f‖ := by
      rw [← emb_oneLocal Em, hf, ← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
    have b2 : S.Kheat (hyperfilter ℕ) (fun _ => s) f = Em.emb Unit (up T (T.heat s v)) := by
      rw [hf, ← Em.emb_heat Unit (fun _ => s) (up T v) fun _ => hs0.le]
      exact congrArg _ (map_up (T.heat s) v)
    have b3 : ‖S.Kheat (hyperfilter ℕ) (fun _ => s) f - f‖ ≤ ε / 4 := by
      rw [b2, hf, ← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
      exact hs v hvE hvn
    have b4 : ‖S.Kheat (hyperfilter ℕ) (fun _ => s) (S.KE (hyperfilter ℕ) B f) - S.Kheat (hyperfilter ℕ) (fun _ => s) f‖ ≤ ε / 4 := by
      rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
      exact (norm_Kheat_le _ _).trans a1
    rw [hQ] at hn
    rw [b1]
    have b5 : Ultra.mk (hyperfilter ℕ) ((A n).rowVec S) - f = (Ultra.mk (hyperfilter ℕ) ((A n).rowVec S) - S.Kheat (hyperfilter ℕ) (fun _ => s) (S.KE (hyperfilter ℕ) B f)) +
        ((S.Kheat (hyperfilter ℕ) (fun _ => s) (S.KE (hyperfilter ℕ) B f) - S.Kheat (hyperfilter ℕ) (fun _ => s) f) + (S.Kheat (hyperfilter ℕ) (fun _ => s) f - f)) := by abel
    rw [b5]
    refine (norm_add_le _ _).trans ((add_le_add hn ((norm_add_le _ _).trans (add_le_add b4 b3))).trans ?_)
    linarith

/-- A choice with errors that tend to zero, from choices with small errors at late times. -/
lemma exists_diagonal {α : Type*} [Nonempty α] (P : ℝ → α → Prop) (e : ℝ → α → ℝ) (he : ∀ t a, 0 ≤ e t a) (h : ∀ ε > 0, ∀ᶠ t in atTop, ∃ a, P t a ∧ e t a ≤ ε) :
    ∃ a : ℝ → α, (∀ᶠ t in atTop, P t (a t)) ∧ Tendsto (fun t => e t (a t)) atTop (nhds 0) := by
  classical
  have h1 : ∀ t : ℝ, ∃ a : α, (∃ a', P t a') → P t a ∧ ∀ a', P t a' → e t a ≤ e t a' + Real.exp (-t) := fun t => by
    by_cases hP : ∃ a', P t a'
    · have hne : (e t '' {a | P t a}).Nonempty := Set.Nonempty.image _ hP
      have hbd : BddBelow (e t '' {a | P t a}) := ⟨0, by rintro _ ⟨a, -, rfl⟩; exact he t a⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (e t '' {a | P t a})) (Real.exp_pos (-t)))
      exact ⟨a, fun _ => ⟨ha, fun a' ha' => hlt.le.trans (add_le_add (csInf_le hbd ⟨a', ha', rfl⟩) le_rfl)⟩⟩
    · exact ⟨Classical.arbitrary α, fun h => absurd h hP⟩
  choose a ha using h1
  refine ⟨a, (h 1 one_pos).mono fun t ht => (ha t (ht.imp fun _ h => h.1)).1, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [h (ε / 2) (half_pos hε), Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos hε)] with t h2 h3
  obtain ⟨a', h4, h5⟩ := h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he t _)]
  linarith [(ha t ⟨a', h4⟩).2 a' h4]

end

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}
variable {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H}

/-- **Localized approximations exist.** -/
theorem exists_localizes (hIn : LimitInputs T) (h : Adapted T D K x) : ∃ A, T.Localizes atTop D x A := by
  have hne : Nonempty LocalFunctional := ⟨⟨0, Fin.elim0, fun _ => 0, fun i => i.elim0, continuous_const, 0, fun _ => by simp⟩⟩
  have h1 : ∀ i, ∃ A : ℝ → LocalFunctional, (∀ᶠ t in atTop, ((A t).Over (t • D i) ∧ ∀ j, ∀ z ∈ tsupport ((A t).f j), z.2.2 ≤ 3 / 2) ∧ (A t).MomentLE S (‖x i‖ ^ 2)) ∧
      Tendsto (fun t => ‖T.vecOf (A t) - T.U (0, 0, -t) (x i)‖) atTop (nhds 0) := fun i =>
    exists_diagonal (fun t (A : LocalFunctional) => (A.Over (t • D i) ∧ ∀ j, ∀ z ∈ tsupport (A.f j), z.2.2 ≤ 3 / 2) ∧ A.MomentLE S (‖x i‖ ^ 2)) (fun t A => ‖T.vecOf A - T.U (0, 0, -t) (x i)‖)
      (fun _ _ => norm_nonneg _) fun ε hε => exists_near hIn (h.region i).1 (h.region i).2.2 (h.particle i) (h.velocity i) hε
  choose A hA1 hA2 using h1
  refine ⟨fun t i => A i t, ⟨3 / 2, (eventually_all.2 hA1).mono fun t ht i => (ht i).1⟩, ⟨∑ i, ‖x i‖ ^ 2, (eventually_all.2 hA1).mono fun t ht i => ?_⟩, hA2⟩
  exact (ht i).2.mono fun k hk => hk.trans (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

end

end IsingCompleteness.VelMain
