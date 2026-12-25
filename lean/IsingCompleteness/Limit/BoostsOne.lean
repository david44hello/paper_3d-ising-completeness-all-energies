-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsKL
public import IsingCompleteness.Limit.ReconstructBoosts
public import IsingCompleteness.Limit.BoostsStrip

/-!
# Boosts of imaginary rapidity rotate the exponentials of one field

[Klein, Landau 1981] gives a unitary group for the rotations. On products of fields at ordered times it agrees with the boosts, because there the infinitesimal rotation is the
derivative of the boosts. These products are total.
-/

@[expose] public section

namespace IsingCompleteness.LimB
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter IsingCompleteness.Span

section
variable {S : ScalingSequence} {T : ScalingLimit S} {i : Fin 2} {κ : ℝ}

/-- The rotated exponentials are continuous in the angle. -/
lemma continuousOn_ex_rt {a : ℝ} {f : Vec3 → ℝ} (hf : f ∈ Tst i κ a) : ContinuousOn (fun b => ex T (rt i (κ * b) f)) (Set.Icc 0 a) := by
  have hcR : Continuous fun q : ℝ × Vec3 => rotE i q.1 q.2 := (contDiff_Rt i).continuous
  let K : Set Vec3 := (fun q : ℝ × Vec3 => rotE i (-(κ * q.1)) q.2) '' (Set.Icc 0 a ×ˢ tsupport f)
  have hc1 : Continuous fun q : ℝ × Vec3 => rotE i (-(κ * q.1)) q.2 :=
    hcR.comp ((continuous_const.mul continuous_fst).neg.prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_Icc.prod hf.1.2.isCompact).image hc1
  have hsub : ∀ b ∈ Set.Icc 0 a, tsupport (rt i (κ * b) f) ⊆ K := fun b hb x hx => by
    rw [tsupport_rt] at hx
    exact ⟨(b, rotE i (κ * b) x), ⟨hb, hx⟩, by change rotE i (-(κ * b)) (rotE i (κ * b) x) = x; rw [rotE_add, neg_add_cancel, rotE_zero]⟩
  have hpos : K ⊆ {x | 0 < x.2.2} := by
    rintro _ ⟨⟨b, y⟩, ⟨hb, hy⟩, rfl⟩
    refine (tst_pos hf hb).2 ?_
    rw [tsupport_rt]
    change rotE i (κ * b) (rotE i (-(κ * b)) y) ∈ tsupport f
    rw [rotE_add, add_neg_cancel, rotE_zero]; exact hy
  obtain ⟨C, hC0, hC⟩ := ex_dist T hK hpos
  intro b₀ hb₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (C + 1) := by positivity
  have hunif : ∀ᶠ b in 𝓝 b₀, ∀ x ∈ K, |rt i (κ * b) f x - rt i (κ * b₀) f x| < ε / (C + 1) := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hcont : Continuous fun z : ℝ × Vec3 => |rt i (κ * z.1) f z.2 - rt i (κ * b₀) f z.2| := by
      have h1 : Continuous fun z : ℝ × Vec3 => f (rotE i (κ * z.1) z.2) := hf.1.1.continuous.comp (hcR.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      have h2 : Continuous fun z : ℝ × Vec3 => f (rotE i (κ * b₀) z.2) := hf.1.1.continuous.comp (hcR.comp (continuous_const.prodMk continuous_snd))
      exact (h1.sub h2).abs
    refine (hcont.tendsto (b₀, x)).eventually_lt_const ?_
    simpa using hη
  filter_upwards [mem_nhdsWithin_of_mem_nhds hunif, self_mem_nhdsWithin] with b hb hbI
  rw [Real.dist_0_eq_abs, abs_norm]
  have h1 := hC (rt i (κ * b) f) (rt i (κ * b₀) f) (isTest_rt hf.1 _ _) (isTest_rt hf.1 _ _) (hsub b hbI) (hsub b₀ hb₀) (ε / (C + 1)) hη.le fun x => by
    by_cases hx : x ∈ K
    · exact (hb x hx).le
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub b hbI h), image_eq_zero_of_notMem_tsupport fun h => hx (hsub b₀ hb₀ h), sub_zero, abs_zero]
      exact hη.le
  refine h1.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
  nlinarith

/-- The rotation by `κ a` as a function on the domain. -/
noncomputable def W (T : ScalingLimit S) (i : Fin 2) (κ a : ℝ) (ψ : T.H) : T.H := by
  classical exact if h : ∃ φ, (ψ, φ) ∈ G T i κ a then h.choose else 0

lemma W_eq (hE : EuclideanInvariance S) (hκ : |κ| ≤ Real.pi / 4) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {ψ φ : T.H} (h : (ψ, φ) ∈ G T i κ a) : W T i κ a ψ = φ := by
  have h1 : ∃ φ, (ψ, φ) ∈ G T i κ a := ⟨φ, h⟩
  rw [W, dite_eq_left h1]
  exact G_functional hE hκ ha.1 ha.2 h1.choose_spec h

lemma Dom_mono {a b : ℝ} (hab : a ≤ b) : Dom T i κ b ≤ Dom T i κ a := fun _ hψ => by
  obtain ⟨φ, h⟩ := mem_Dom.1 hψ
  exact G_induction (P := fun ψ _ => ψ ∈ Dom T i κ a) (fun f hf => ex_mem_Dom (tst_mono hab hf)) (zero_mem _) (fun _ _ _ _ e1 e2 => add_mem e1 e2)
    (fun c _ _ e1 => Submodule.smul_mem _ c e1) h

/-- **The unitary group of the rotations** from the theorem of Klein and Landau. -/
theorem exists_KL (hKL : KleinLandau) (hE : EuclideanInvariance S) (hκ : |κ| ≤ Real.pi / 4) :
    ∃ V : UGroup T.H, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ψ φ : T.H, (ψ, φ) ∈ G T i κ a → V.ExpAt a ψ φ := by
  have hW := fun {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {ψ φ : T.H} (h : (ψ, φ) ∈ G T i κ a) => W_eq (T := T) (i := i) hE hκ ha h
  suffices h0 : ∃ V : UGroup T.H, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ ψ ∈ Dom T i κ α, V.ExpAt α ψ (W T i κ α ψ) by
    obtain ⟨V, hV⟩ := h0
    refine ⟨V, fun a ha ψ φ h => ?_⟩
    have := hV a ha ψ (mem_Dom.2 ⟨φ, h⟩)
    rwa [hW ha h] at this
  refine hKL T.H 1 (Dom T i κ) (W T i κ) one_pos (fun α β _ h _ => Dom_mono h) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (dense_Dom (T := T) (i := i) hκ).mono (Set.subset_biUnion_of_mem (u := fun α => (Dom T i κ α : Set T.H)) (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩))
  · intro ψ hψ
    obtain ⟨φ, h⟩ := mem_Dom.1 hψ
    rw [hW ⟨le_rfl, zero_le_one⟩ h]
    exact G_induction (P := fun ψ φ => φ = ψ) (fun f _ => by rw [mul_zero, rt_zero]) rfl (fun _ _ _ _ e1 e2 => by rw [e1, e2]) (fun c _ _ e1 => by rw [e1]) h
  · intro α hα ψ hψ φ hφ c
    obtain ⟨ψ', h1⟩ := mem_Dom.1 hψ
    obtain ⟨φ', h2⟩ := mem_Dom.1 hφ
    have h3 : (ψ + c • φ, ψ' + c • φ') ∈ G T i κ α := add_mem h1 (Submodule.smul_mem _ c h2)
    rw [hW hα h1, hW hα h2, hW hα h3]
  · intro α hα ψ hψ φ hφ
    obtain ⟨ψ', h1⟩ := mem_Dom.1 hψ
    obtain ⟨φ', h2⟩ := mem_Dom.1 hφ
    rw [hW hα h1, hW hα h2]
    exact G_symm hE hα.1 h1 h2
  · intro α hα β hβ ψ hψ
    obtain ⟨φ, h⟩ := mem_Dom.1 hψ
    have h1 : ∃ χ, (ψ, χ) ∈ G T i κ β ∧ (χ, φ) ∈ G T i κ (α - β) := by
      refine G_induction (P := fun ψ φ => ∃ χ, (ψ, χ) ∈ G T i κ β ∧ (χ, φ) ∈ G T i κ (α - β)) (fun f hf => ?_) ⟨0, zero_mem _, zero_mem _⟩ ?_ ?_ h
      · refine ⟨_, mem_G (tst_mono hβ.2 hf), ?_⟩
        have h2 := mem_G (T := T) (tst_rot hf hβ.1)
        rwa [rt_rt, ← mul_add, add_sub_cancel] at h2
      · rintro _ _ _ _ ⟨χ, e1, e2⟩ ⟨χ', e3, e4⟩; exact ⟨χ + χ', add_mem e1 e3, add_mem e2 e4⟩
      · rintro c _ _ ⟨χ, e1, e2⟩; exact ⟨c • χ, Submodule.smul_mem _ c e1, Submodule.smul_mem _ c e2⟩
    obtain ⟨χ, h2, h3⟩ := h1
    rw [hW ⟨hβ.1, hβ.2.trans hα.2⟩ h2, hW ⟨sub_nonneg.2 hβ.2, by linarith [hα.2, hβ.1]⟩ h3, hW hα h]
    exact ⟨mem_Dom.2 ⟨φ, h3⟩, rfl⟩
  · intro α hα ψ hψ
    obtain ⟨φ, h⟩ := mem_Dom.1 hψ
    have h1 : ∃ g : ℝ → T.H, ContinuousOn g (Set.Icc 0 α) ∧ ∀ β ∈ Set.Icc 0 α, (ψ, g β) ∈ G T i κ β := by
      refine G_induction (P := fun ψ _ => ∃ g : ℝ → T.H, ContinuousOn g (Set.Icc 0 α) ∧ ∀ β ∈ Set.Icc 0 α, (ψ, g β) ∈ G T i κ β) (fun f hf => ?_)
        ⟨fun _ => 0, continuousOn_const, fun _ _ => zero_mem _⟩ ?_ ?_ h
      · exact ⟨_, continuousOn_ex_rt hf, fun β hβ => mem_G (tst_mono hβ.2 hf)⟩
      · rintro _ _ _ _ ⟨g, e1, e2⟩ ⟨g', e3, e4⟩; exact ⟨fun b => g b + g' b, e1.add e3, fun b hb => add_mem (e2 b hb) (e4 b hb)⟩
      · rintro c _ _ ⟨g, e1, e2⟩; exact ⟨fun b => c • g b, e1.const_smul c, fun b hb => Submodule.smul_mem _ c (e2 b hb)⟩
    obtain ⟨g, h2, h3⟩ := h1
    exact h2.congr fun β hβ => hW ⟨hβ.1, hβ.2.trans hα.2⟩ (h3 β hβ)

/-! ### Products at ordered times -/

/-- Ordered products stay ordered under small rotations. -/
lemma exists_small {n : ℕ} {f : Fin n → Vec3 → ℝ} (hf : Ord f) (i : Fin 2) (κ : ℝ) : ∃ (δ : ℝ) (K : Fin n → Set Vec3), 0 < δ ∧ δ ≤ 1 ∧ (∀ l, IsCompact (K l)) ∧
    (∀ l, K l ⊆ {x | 0 < x.2.2}) ∧ ∀ b, |b| < δ → (∀ l, tsupport (rt i (κ * b) (f l)) ⊆ K l) ∧ Ord fun l => rt i (κ * b) (f l) := by
  have hcR : Continuous fun q : ℝ × Vec3 => rotE i q.1 q.2 := (contDiff_Rt i).continuous
  have hcm : Continuous fun q : ℝ × Vec3 => rotE i (-(κ * q.1)) q.2 := hcR.comp ((continuous_const.mul continuous_fst).neg.prodMk continuous_snd)
  have htau : Continuous fun q : ℝ × Vec3 => (rotE i (-(κ * q.1)) q.2).2.2 := (continuous_snd.comp continuous_snd).comp hcm
  have hK : ∀ l, IsCompact (tsupport (f l)) := fun l => (hf.pos l).1.2.isCompact
  have ev1 : ∀ᶠ a : ℝ × ℝ in 𝓝 (0, 0), ∀ l, ∀ x ∈ tsupport (f l), 0 < (rotE i (-(κ * a.1)) x).2.2 := by
    refine eventually_all.mpr fun l => (hK l).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × Vec3 => (rotE i (-(κ * z.1.1)) z.2).2.2 := htau.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    refine hc.continuousAt.eventually_const_lt ?_
    simp only [mul_zero, neg_zero, rotE_zero]
    exact (hf.pos l).2 hx
  have ev2 : ∀ᶠ a : ℝ × ℝ in 𝓝 (0, 0), ∀ l l', l < l' → ∀ x ∈ tsupport (f l) ×ˢ tsupport (f l'), (rotE i (-(κ * a.1)) x.1).2.2 < (rotE i (-(κ * a.2)) x.2).2.2 := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun l' => ?_
    by_cases hl : l < l'
    · simp only [hl, true_imp_iff]
      refine ((hK l).prod (hK l')).eventually_forall_of_forall_eventually fun x hx => ?_
      have hc1 : Continuous fun z : (ℝ × ℝ) × Vec3 × Vec3 => (rotE i (-(κ * z.1.1)) z.2.1).2.2 :=
        htau.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      have hc2 : Continuous fun z : (ℝ × ℝ) × Vec3 × Vec3 => (rotE i (-(κ * z.1.2)) z.2.2).2.2 :=
        htau.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      refine hc1.continuousAt.eventually_lt hc2.continuousAt ?_
      simp only [mul_zero, neg_zero, rotE_zero]
      exact hf.ord l l' hl x.1 hx.1 x.2 hx.2
    · simp [hl]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ev1.and ev2)
  have hb : ∀ a b : ℝ, |a| ≤ ε / 2 → |b| ≤ ε / 2 → (a, b) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    intro a b ha hb
    rw [mem_ball_iff_norm, show (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 from rfl, sub_zero, Prod.norm_def]
    simp only [Real.norm_eq_abs, sup_lt_iff]
    constructor <;> linarith
  have hmem : ∀ a : ℝ, a ∈ Metric.closedBall (0 : ℝ) (ε / 2) ↔ |a| ≤ ε / 2 := by
    intro a; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hback : ∀ b x, rotE i (-(κ * b)) (rotE i (κ * b) x) = x := fun b x => by rw [rotE_add, neg_add_cancel, rotE_zero]
  refine ⟨min (ε / 2) 1, fun l => (fun q : ℝ × Vec3 => rotE i (-(κ * q.1)) q.2) '' (Metric.closedBall (0 : ℝ) (ε / 2) ×ˢ tsupport (f l)), by positivity, min_le_right _ _,
    fun l => ((isCompact_closedBall _ _).prod (hK l)).image hcm, ?_, fun b hb' => ?_⟩
  · rintro l _ ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩
    exact (hball _ (hb a a ((hmem a).mp ha) ((hmem a).mp ha))).1 l x hx
  · have hb2 : |b| ≤ ε / 2 := (hb'.trans_le (min_le_left _ _)).le
    refine ⟨fun l x hx => ?_, fun l => ⟨isTest_rt (hf.pos l).1 _ _, fun x hx => ?_⟩, fun l l' hl x hx y hy => ?_⟩
    · rw [tsupport_rt] at hx
      exact ⟨(b, rotE i (κ * b) x), ⟨(hmem b).2 hb2, hx⟩, hback b x⟩
    · rw [tsupport_rt] at hx
      have := (hball _ (hb b b hb2 hb2)).1 l _ hx
      simp only [hback] at this
      exact this
    · rw [tsupport_rt] at hx hy
      have := (hball _ (hb b b hb2 hb2)).2 l l' hl (rotE i (κ * b) x, rotE i (κ * b) y) ⟨hx, hy⟩
      simp only [hback] at this
      exact this

/-- **On ordered products the boosts and the rotations agree.** -/
lemma op_eq_on_products (hB : EuclideanBoosts T) {V V' : UGroup T.H} (hV : ∀ t, V.op t = T.boost i (κ * t))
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
  have hdV : ∀ b, |b| < δ → HasDerivAt (fun t => V.op t (ψ b)) (Complex.I • (κ : ℂ) • Ξ b) 0 := fun b hb => by
    have hOrd := (hs b hb).2
    have h1 := hB i n _ hOrd.pos hOrd.ord
    have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h1 ((hasDerivAt_id (0 : ℝ)).const_mul κ) (by simp)
    have h3 : HasDerivAt (fun t : ℝ => V.op t (ψ b)) ((κ * 1) • Complex.I • Ξ b) 0 := by
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      change V.op t _ = T.boost i (κ * t) _
      rw [hV]; rfl
    refine h3.congr_deriv ?_
    rw [mul_one, ← Complex.coe_smul, smul_comm]
  have habs : ∀ x ∈ Set.Icc (0 : ℝ) (δ / 2), |x| < δ := fun x hx => by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have h0 : ψ 0 = vec T n f := by simp only [ψ, mul_zero, rt_zero]
  rw [← h0]
  refine op_eq_of_curve (V := V) (V' := V') (ψ := ψ) (ψ' := fun b => (κ : ℂ) • Ξ b) (half_pos hδ) (fun x hx => hd x (habs x hx)) (fun x hx => hdV x (habs x hx)) (fun x hx => ?_) t
  have hT : ∀ l, f l ∈ Tst i κ x := fun l => ⟨(hf.pos l).1, fun b hb => (hs b (habs b ⟨hb.1, hb.2.trans hx.2⟩)).2.pos l⟩
  refine expAt_closed_strong V' x (fun m : ℕ => T.locVec n f (quoP n (1 / ((m : ℝ) + 1)))) (fun m : ℕ => T.locVec n (fun l => rt i (κ * x) (f l)) (quoP n (1 / ((m : ℝ) + 1))))
    _ _ (fun m => hV' x ⟨hx.1, by linarith [hx.2]⟩ _ _ (trig_mem_G hx.1 hT (quoP_mem n _))) ?_ (tendsto_quoP T (hs x (habs x hx)).2.pos)
  rw [h0]
  exact tendsto_quoP T hf.pos

/-- **Imaginary boosts of one field.** `e^{K}` maps `e^{iX(f)} Ω` to the exponential of the test rotated by the angle `κ`, if `V t = e^{itK}` is the boost with the rapidity `κ t`. -/
theorem one_copy (hIn : LimitInputs T) (hκ : |κ| ≤ Real.pi / 4) (V : UGroup T.H) (hV : ∀ t, V.op t = T.boost i (κ * t)) {f : Vec3 → ℝ} (hf : f ∈ Tst i κ 1) :
    V.ExpAt 1 (ex T f) (ex T (rt i κ f)) := by
  obtain ⟨V', hV'⟩ := exists_KL (T := T) (i := i) hIn.local_semigroup hIn.euclidean hκ
  have h1 := hV' 1 ⟨zero_le_one, le_rfl⟩ _ _ (mem_G hf)
  rw [mul_one] at h1
  refine expAt_congr (fun t => ?_) h1
  have h2 : ∀ χ : T.H, ContinuousLinearMap.adjoint (V'.op t - V.op t) χ = 0 := fun χ => dense_all T fun n f hf => by
    rw [ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, op_eq_on_products T.euclideanBoosts hV hV' hf t, sub_self, inner_zero_right]
  have h3 : ContinuousLinearMap.adjoint (V'.op t - V.op t) = 0 := ContinuousLinearMap.ext h2
  have h4 : V'.op t - V.op t = 0 := by
    have := congrArg ContinuousLinearMap.adjoint h3
    rwa [ContinuousLinearMap.adjoint_adjoint, map_zero] at this
  exact sub_eq_zero.1 h4

end

end IsingCompleteness.LimB
