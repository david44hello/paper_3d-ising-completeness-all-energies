-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionLoc

/-!
# Translations in space and one small boost
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-! ### Translations in space -/

theorem opBdd_moveN {ι : Type} [Fintype ι] (b : ℕ → ι → ℤ × ℤ) : Ultra.OpBdd fun k => S.moveN k (b k) := ⟨1, fun k => norm_compL2_le S k _⟩

theorem norm_Kmove_le {ι : Type} [Fintype ι] (b : ι → Plane) (f : S.KK ω ι) : ‖S.Kmove ω b f‖ ≤ ‖f‖ :=
  (norm_map_apply_le (opBdd_moveN fun k i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋)) 1 (Eventually.of_forall fun k => norm_compL2_le S k _) f).trans_eq (one_mul _)

theorem floor_near (x R : ℝ) (hR : 1 ≤ R) : |(⌊x * R⌋ : ℝ) / R| ≤ |x| + 1 := by
  have hR0 : 0 < R := by linarith
  have h1 := Int.floor_le (x * R)
  have h2 := Int.lt_floor_add_one (x * R)
  have h3 : (⌊x * R⌋ : ℝ) / R ≤ x := (div_le_iff₀ hR0).2 h1
  have h4 : x - 1 ≤ (⌊x * R⌋ : ℝ) / R := (le_div_iff₀ hR0).2 (by nlinarith)
  exact abs_le.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

theorem Kmove_KE (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (b : ι → Plane) (β : ℝ) (hb : ∀ i, ‖b i‖ + 1 ≤ β) (A : Set (ι × Plane)) (f : S.KK ω ι) :
    S.KE ω (nbhd β A) (S.Kmove ω b (S.KE ω A f)) = S.Kmove ω b (S.KE ω A f) := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  let bk : ℕ → ι → ℤ × ℤ := fun k i => (⌊(b i).1 * S.R k⌋, ⌊(b i).2 * S.R k⌋)
  have h1 : (S.KE ω (nbhd β A)).comp ((S.Kmove ω b).comp (S.KE ω A)) = (S.Kmove ω b).comp (S.KE ω A) := by
    have e1 : (S.Kmove ω b).comp (S.KE ω A) = Ultra.map ω fun k => (S.moveN k (bk k)).comp (S.EB k A) := Ultra.map_comp _ _ (opBdd_moveN bk) (opBdd_EB A)
    rw [e1]
    refine (Ultra.map_comp _ _ (opBdd_EB _) ((opBdd_moveN bk).comp (opBdd_EB A))).trans ?_
    refine map_congr_ev ((opBdd_EB _).comp ((opBdd_moveN bk).comp (opBdd_EB A))) ((opBdd_moveN bk).comp (opBdd_EB A)) ?_
    filter_upwards [ev_ge hω k₀] with k hk
    have hR : (1 : ℝ) ≤ S.R k := by exact_mod_cast (hk₀ k hk ι).R_pos
    rw [(hk₀ k hk ι).move_EB]
    have hsub : {x : ι × Plane | (x.1, x.2 - (((bk k x.1).1 : ℝ) / S.R k, ((bk k x.1).2 : ℝ) / S.R k)) ∈ A} ⊆ nbhd β A := by
      intro x hx
      refine ⟨_, hx, ?_⟩
      rw [dist_eq_norm, sub_sub_cancel, Prod.norm_def, max_le_iff]
      have h2 := hb x.1
      have h3 : |(b x.1).1| ≤ ‖b x.1‖ := norm_fst_le (b x.1)
      have h4 : |(b x.1).2| ≤ ‖b x.1‖ := norm_snd_le (b x.1)
      exact ⟨(floor_near _ _ hR).trans (by linarith), (floor_near _ _ hR).trans (by linarith)⟩
    rw [← ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k _ _ hsub).2]
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) h1

variable {Em}

theorem St.move (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] {ε Y q : ℝ} {A : Set (ι × Plane)} {v : T.HH ι} (h : St Em ε Y q A v)
    (b : ι → Plane) (β : ℝ) (hb : ∀ i, ‖b i‖ + 1 ≤ β) : St Em ε Y q (nbhd β A) (T.moveH b v) := by
  refine ⟨(moveH_vac b v).trans h.vac, EnergiesIn.map h.energy (moveH_comm b), (norm_moveH b v).trans_le h.norm, ?_⟩
  refine (KE_dist (Kmove_KE hIn hω b β hb A (Em.emb ι v))).trans (le_trans ?_ h.tail)
  rw [Em.emb_move, ← map_sub]
  exact norm_Kmove_le b _

/-! ### Boosts -/

theorem expAt_rescale {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {V V' : UGroup X} {x : ℝ} (hx : x ≠ 0) (h : ∀ τ, V'.op τ = V.op (τ * x)) {u v : X}
    (hv : V'.ExpAt 1 u v) : V.ExpAt x u v := by
  obtain ⟨F, hF1, hF2, ⟨C, hC⟩, hF3, hF4⟩ := hv
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have hre : ∀ z : ℂ, (z / x).re = z.re / x := fun z => Complex.div_ofReal_re z x
  have m1 : ∀ z : ℂ, z.re ∈ Set.uIcc 0 x → (z / x).re ∈ Set.uIcc 0 1 := fun z hz => by
    rw [hre, Set.uIcc_of_le zero_le_one]
    rcases lt_or_gt_of_ne hx with h0 | h0
    · rw [Set.uIcc_of_ge h0.le] at hz
      exact ⟨div_nonneg_of_nonpos hz.2 h0.le, (div_le_one_of_neg h0).2 hz.1⟩
    · rw [Set.uIcc_of_le h0.le] at hz
      exact ⟨div_nonneg hz.1 h0.le, (div_le_one h0).2 hz.2⟩
  have m2 : ∀ z : ℂ, z.re ∈ Set.Ioo (min 0 x) (max 0 x) → (z / x).re ∈ Set.Ioo (min 0 1 : ℝ) (max 0 1) := fun z hz => by
    rw [hre, min_eq_left zero_le_one, max_eq_right zero_le_one]
    rcases lt_or_gt_of_ne hx with h0 | h0
    · rw [min_eq_right h0.le, max_eq_left h0.le] at hz
      exact ⟨div_pos_of_neg_of_neg hz.2 h0, (div_lt_one_of_neg h0).2 hz.1⟩
    · rw [min_eq_left h0.le, max_eq_right h0.le] at hz
      exact ⟨div_pos hz.1 h0, (div_lt_one h0).2 hz.2⟩
  refine ⟨fun z => F (z / x), hF1.comp (by fun_prop) m1, hF2.comp (by fun_prop) m2, ⟨C, fun z hz => hC _ (m1 z hz)⟩, fun t => ?_, ?_⟩
  · have e : ((t : ℂ) * Complex.I / x) = ((t / x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only
    rw [e, hF3, h, div_mul_cancel₀ _ hx]
  · simp only
    rw [div_self hxC]
    simpa using hF4

/-- **One small boost** in every factor. -/
theorem boost_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) : ∃ C c d₀ c₁ : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ d₀ ∧ 0 < c₁ ∧
    ∀ (ι : Type) [Fintype ι] (P d ε q r : ℝ) (j : Fin 2) (z : ι → Plane) (η : ι → ℝ) (A : Set (ι × Plane)) (v : T.HH ι), d₀ ≤ d → Cov P A → 0 ≤ ε → 1 ≤ r → nbhd d A ⊆ balls z (fun _ => r) →
      (∀ i, |η i| ≤ c₁ / r) → St Em ε Y q A v →
        ‖Em.emb ι (T.boostH j z η v) - S.KE ω (nbhd (3 * d) A) (Em.emb ι (T.boostH j z η v))‖ ≤ C * (ε + P * Real.exp (-(c * Real.sqrt d))) * q := by
  have hm := T.m_pos
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hd₁, H1⟩ := smooth_back (Em := Em) hIn.lattice hω 1 Y
  obtain ⟨C₂, d₂, hC₂, hd₂, H2⟩ := Kql (S := S) (ω := ω) hIn.lattice hω
  obtain ⟨c₅, C₅, hc₅, hC₅, H5⟩ := lim_centre Em hIn hω (T.m / 2) (by positivity) (by linarith)
  obtain ⟨c₀, hc₀, H3⟩ := two_strip_scaled
  obtain ⟨C₃, c₃, hC₃, hc₃, H4⟩ := two_const_error (T.m / 2) c₀ (C₂ + C₅) (by positivity) hc₀ (by positivity)
  refine ⟨C₁ + C₁ * C₃, min c₁ c₃, max d₁ d₂, c₅, by nlinarith [mul_pos (show 0 < C₁ by linarith) hC₃], lt_min hc₁ hc₃, hd₁.trans (le_max_left _ _), hc₅,
    fun ι _ P d ε q r j z η A v hd hA hε hr hball hη hv => ?_⟩
  have hd1 : 1 ≤ d := hd₁.trans ((le_max_left _ _).trans hd)
  have hq := hv.q_nonneg
  have hP : 1 ≤ P := hA.1
  obtain ⟨w, f, hw, hf, hfn, hwf⟩ := H1 ι P d ε q A v ((le_max_left _ _).trans hd) hA hε hv
  rw [pow_one] at hw
  have hcovB := hA.nbhd d (by linarith)
  obtain ⟨_, p, hpP, hp⟩ := id hcovB
  obtain ⟨Q, _, hQ, _⟩ := lim_compact Em hIn hω 1 one_pos (nbhd d A) (Covered.bounded hp)
  have hu : Em.emb ι (Q f) = S.Kheat ω (fun _ => 1) f := by rw [hQ, hf]
  have hfb : S.KE ω (balls z fun _ => r) f = f := by
    have := (KE_KE_of_subset (S := S) (ω := ω) hball f).2
    rwa [hf] at this
  have hu' : Em.emb ι (Q f) = S.Kheat ω (fun _ => 1) (S.KE ω (balls z fun _ => r) f) := by rw [hfb, hu]
  have hun : ‖Q f‖ ≤ ‖f‖ := by
    rw [← (Em.emb ι).norm_map, hu]
    exact norm_Kheat_le _ _
  obtain ⟨V, hV⟩ := exists_boostGroup (T := T) j z η
  -- the values at real angles
  have hreal : ∀ x : ℝ, |x| ≤ 1 → x ≠ 0 → ∃ vx, V.ExpAt x (Q f) vx ∧ ‖vx‖ ≤ ‖f‖ ∧
      ‖Em.emb ι vx - S.KE ω (nbhd (2 * d) (nbhd d A)) (Em.emb ι vx)‖ ≤ C₅ * p * Real.exp (-(T.m / 2 * (2 * d) / 2)) * ‖f‖ := by
    intro x hx hx0
    obtain ⟨Vx, hVx⟩ := exists_boostGroup (T := T) j z fun i => x * η i
    have hα : ∀ i, 1 ≤ (fun _ : ι => r) i ∧ 1 ≤ (fun _ : ι => r) i ∧ |x * η i| ≤ c₅ * 1 / (fun _ : ι => r) i := fun i => by
      refine ⟨hr, hr, ?_⟩
      rw [abs_mul, mul_one]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (hη i)
    obtain ⟨vx, h1, h2, h3⟩ := H5 ι z (fun _ => r) (fun i => x * η i) 1 j Vx f (Q f) one_pos hα hVx hu'
    refine ⟨vx, expAt_rescale hx0 (fun τ => ?_) h1, h2, h3 p _ (2 * d) hp hball le_rfl (by linarith) hf⟩
    rw [hVx, hV]
    exact congrArg (T.boostH j z) (funext fun i => by ring)
  obtain ⟨v1, hv1, hv1n, _⟩ := hreal 1 (by simp) one_ne_zero
  obtain ⟨v2, hv2, hv2n, _⟩ := hreal (-1) (by simp) (by norm_num)
  obtain ⟨G, _, hG2, hG3, hG4, _, _, hG7⟩ := V.expAt_strip 1 ‖f‖ one_pos (Q f) v1 v2 hv1 hv2 hv1n hv2n hun
  set N := nbhd (3 * d) A with hN
  have hNsub : nbhd (2 * d) (nbhd d A) ⊆ N := (nbhd_nbhd _ _ A).trans (nbhd_mono (by linarith) subset_rfl)
  let L : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ _ - S.KE ω N).comp (Em.emb ι).toContinuousLinearMap
  have hL : ∀ x, L x = Em.emb ι x - S.KE ω N (Em.emb ι x) := fun x => rfl
  have hLn : ∀ x, ‖L x‖ ≤ ‖x‖ := fun x => by rw [hL]; exact (norm_sub_KE_le N _).trans_eq (LinearIsometry.norm_map _ _)
  have hpP' : (C₂ + C₅) * p * Real.exp (-(T.m / 2 * d)) ≤ (C₂ + C₅) * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * d)) := by gcongr
  have hmain := H3 (S.KK ω ι) (fun ζ => L (G ζ)) ‖f‖ ((C₂ + C₅) * (49 * (1 + d) ^ 2 * P) * Real.exp (-(T.m / 2 * d))) (norm_nonneg _) (by positivity)
    (L.differentiable.comp_differentiableOn hG2) (fun ζ hζ => (hLn _).trans (hG3 ζ hζ.le)) (fun x hx => ?_)
  · have h5 := H4 d P 0 hd1 hP (by rw [abs_zero]; exact Real.sqrt_nonneg _)
    rw [abs_zero, add_zero, div_one] at h5
    have hGI : G Complex.I = T.boostH j z η (Q f) := by
      have := hG4 1
      rw [Complex.ofReal_one, one_mul, hV] at this
      rw [this]
      exact congrArg (fun η' => T.boostH j z η' (Q f)) (funext fun i => one_mul _)
    have hmin1 : Real.exp (-(c₁ * Real.sqrt d)) ≤ Real.exp (-(min c₁ c₃ * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
    have hmin2 : Real.exp (-(c₃ * Real.sqrt d)) ≤ Real.exp (-(min c₁ c₃ * Real.sqrt d)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
    rw [hGI] at hmain
    calc _ ≤ ‖Em.emb ι (T.boostH j z η v) - Em.emb ι (T.boostH j z η (Q f))‖ + ‖L (T.boostH j z η (Q f))‖ := KE_tail_le N _ _
      _ ≤ C₁ * (ε + P * Real.exp (-(c₁ * Real.sqrt d))) * q + C₃ * P * Real.exp (-(c₃ * Real.sqrt d)) * (C₁ * q) := by
          refine add_le_add ?_ (hmain.trans (mul_le_mul h5 hfn (norm_nonneg _) (by positivity)))
          rw [← map_sub, LinearIsometry.norm_map, ← map_sub, norm_boostH, ← hw, ← (Em.emb ι).norm_map, map_sub, emb_step, hu, ← map_sub]
          exact (norm_Kheat_le _ _).trans hwf
      _ ≤ C₁ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * q + C₃ * P * Real.exp (-(min c₁ c₃ * Real.sqrt d)) * (C₁ * q) := by gcongr
      _ ≤ C₁ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * q + C₃ * (ε + P * Real.exp (-(min c₁ c₃ * Real.sqrt d))) * (C₁ * q) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hC₃.le
      _ = _ := by ring
  · -- real angles
    rw [hL]
    by_cases hx0 : x = 0
    · have h0 : G (x : ℂ) = Q f := by
        have := hG4 0
        rw [Complex.ofReal_zero, zero_mul, V.zero] at this
        rw [hx0, Complex.ofReal_zero, this]
        rfl
      have h10 := (H2 ι (49 * (1 + d) ^ 2 * P) d (nbhd d A) ((le_max_right _ _).trans hd) hcovB f).1 fun _ => 1
      rw [hf, ← hu, ← h0] at h10
      refine (KE_tail_mono ((nbhd_mono (by linarith) subset_rfl).trans hNsub) _).trans (h10.trans ?_)
      gcongr
      linarith
    · obtain ⟨vx, h1, _, h3⟩ := hreal x hx.le hx0
      have e : G (x : ℂ) = vx := V.expAt_unique x (Q f) _ _ (hG7 x hx.le) h1
      rw [e]
      refine (KE_tail_mono hNsub _).trans (h3.trans ?_)
      rw [show T.m / 2 * (2 * d) / 2 = T.m / 2 * d by ring]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hpP') (norm_nonneg _)
      gcongr
      linarith

end

end IsingCompleteness.Mot
