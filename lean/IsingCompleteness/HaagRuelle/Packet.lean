-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import IsingCompleteness.HaagRuelle.Letters
public import IsingCompleteness.HaagRuelle.PacketDecay

/-!
# Wave packets with a general phase

`pkt h fh t x = ∫ fh(k) exp (i (t h(k) - k · x)) dk`. The phase `h` is any smooth function; its space-time velocity `vel h k` is the
Minkowski gradient. A packet with smooth `fh` of compact support is localized on `t K` with `K = vel h (supp fh)`.
-/

@[expose] public section

namespace IsingCompleteness.HR
open MeasureTheory Filter Topology
open scoped BigOperators Manifold ContDiff

/-- The packet with the phase `h`. -/
noncomputable def pkt (h : Vec3 → ℝ) (fh : Vec3 → ℂ) (t : ℝ) (x : Vec3) : ℂ :=
  ∫ k : Vec3, fh k * Complex.exp (Complex.I * ((t * h k - mink k x : ℝ) : ℂ))

/-- The space-time velocity of the phase `h` at `k`. -/
noncomputable def vel (h : Vec3 → ℝ) (k : Vec3) : Vec3 :=
  (-(fderiv ℝ h k (1, 0, 0)), -(fderiv ℝ h k (0, 1, 0)), fderiv ℝ h k (0, 0, 1))

lemma continuous_mink_left (x : Vec3) : Continuous fun k => mink k x := by unfold mink; fun_prop

lemma continuous_vel {h : Vec3 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) : Continuous (vel h) := by
  have h1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  unfold vel
  exact (h1.clm_apply continuous_const).neg.prodMk
    ((h1.clm_apply continuous_const).neg.prodMk (h1.clm_apply continuous_const))

lemma norm_expI (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y

lemma pkt_integrable {h : Vec3 → ℝ} (hh : Continuous h) {fh : Vec3 → ℂ} (hc : Continuous fh)
    (hs : HasCompactSupport fh) (t : ℝ) (x : Vec3) :
    Integrable fun k : Vec3 => fh k * Complex.exp (Complex.I * ((t * h k - mink k x : ℝ) : ℂ)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hs.mul_right
  have h2 := continuous_mink_left x
  fun_prop

lemma pkt_sum {h : Vec3 → ℝ} (hh : Continuous h) {ι : Type} [Fintype ι] {g : ι → Vec3 → ℂ}
    (hc : ∀ i, Continuous (g i)) (hs : ∀ i, HasCompactSupport (g i)) {fh : Vec3 → ℂ}
    (hsum : ∀ k, fh k = ∑ i, g i k) (t : ℝ) (x : Vec3) : pkt h fh t x = ∑ i, pkt h (g i) t x := by
  unfold pkt
  rw [← integral_finsetSum _ fun i _ => pkt_integrable hh (hc i) (hs i) t x]
  simp only [hsum, Finset.sum_mul]

/-! ### Cutting a packet into small pieces -/

/-- An open box. -/
def OBox (c d : Vec3) : Set Vec3 :=
  {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧ c.2.2 < k.2.2 ∧ k.2.2 < d.2.2}

lemma isOpen_obox (c d : Vec3) : IsOpen (OBox c d) := by
  unfold OBox
  simp only [Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))))
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The box of radius `ρ` about `p`. -/
def QBox (p : Vec3) (ρ : ℝ) : Set Vec3 := OBox (p - (ρ, ρ, ρ)) (p + (ρ, ρ, ρ))

lemma dist_le_of_mem_Icc {p k : Vec3} {ρ : ℝ} (hk : k ∈ Set.Icc (p - (ρ, ρ, ρ)) (p + (ρ, ρ, ρ))) :
    dist k p ≤ ρ := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hk
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at a1 a2 a3 b1 b2 b3
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_le, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Smooth decomposition into pieces with supports of radius `ρ` about points of the support. -/
lemma exists_cut {fh : Vec3 → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) fh) (hc : HasCompactSupport fh) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Vec3 → ℂ) (p : ι → Vec3),
      (∀ k, fh k = ∑ i, g i k) ∧ ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) ∧ tsupport (g i) ⊆ tsupport fh ∧
        tsupport (g i) ⊆ QBox (p i) ρ ∧ p i ∈ tsupport fh := by
  have hQ : ∀ x, QBox x ρ ∈ 𝓝 x := fun x => (isOpen_obox _ _).mem_nhds (by
    simp only [OBox, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
  obtain ⟨S, hSs, hS⟩ := hc.isCompact.elim_nhds_subcover (fun x => QBox x ρ) fun x _ => hQ x
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Vec3)) (M := Vec3)
    (isClosed_tsupport fh) (fun x : S => QBox x ρ) (fun x => isOpen_obox _ _) (by
      intro k hk
      obtain ⟨x, hx, hkx⟩ := Set.mem_iUnion₂.1 (hS hk)
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hkx⟩)
  refine ⟨S, inferInstance, fun x k => ((f x k : ℝ) : ℂ) * fh k, fun x => x, fun k => ?_,
    fun x => ⟨?_, tsupport_mul_subset_right, fun k hk => ?_, hSs x x.2⟩⟩
  · by_cases hk : k ∈ tsupport fh
    · have h1 := f.sum_eq_one hk
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hk]
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (f x) := (f x).contMDiff.contDiff
    exact (Complex.ofRealCLM.contDiff.comp h1).mul hs
  · refine hf x (closure_mono ?_ hk)
    intro k' hk'
    rw [Function.mem_support] at hk' ⊢
    intro h0
    apply hk'
    simp [h0]

/-- **Localization of a packet.** -/
lemma good_pkt {h : Vec3 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) {fh : Vec3 → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) fh) (hc : HasCompactSupport fh) :
    Good (pkt h fh) (vel h '' tsupport fh) := by
  have hbd : ∀ t x, ‖pkt h fh t x‖ ≤ ∫ k, ‖fh k‖ := fun t x => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_expI, mul_one]
  refine ⟨hc.isCompact.image (continuous_vel hh), fun t => ?_, ⟨∫ k, ‖fh k‖, 0, fun t x => by
    rw [pow_zero, mul_one]; exact hbd t x⟩, fun δ N hδ => ?_⟩
  · refine continuous_of_dominated (bound := fun k => ‖fh k‖) (fun x => ?_)
      (fun x => Filter.Eventually.of_forall fun k => ?_)
      (hs.continuous.integrable_of_hasCompactSupport hc).norm (Filter.Eventually.of_forall fun k => ?_)
    · exact (pkt_integrable hh.continuous hs.continuous hc t x).aestronglyMeasurable
    · rw [norm_mul, norm_expI, mul_one]
    · unfold mink; fun_prop
  · -- the resolution
    have hδ2 : 0 < δ / 2 := by positivity
    have hK : IsCompact (Metric.cthickening 1 (tsupport fh)) := hc.isCompact.cthickening
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (continuous_vel hh).continuousOn) (δ / 2) hδ2
    obtain ⟨ρ₁, h1, h2⟩ := exists_between (lt_min hρ one_pos)
    obtain ⟨ι, _, g, p, hsum, hg⟩ := exists_cut hs hc h1
    have hpiece : ∀ i, ∃ C : ℝ, ∀ t x, Far (vel h '' tsupport fh) δ t x →
        ‖pkt h (g i) t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N := fun i => by
      obtain ⟨g1, g2, g3, g4⟩ := hg i
      have hbox : ∀ k ∈ Set.Icc (p i - (ρ₁, ρ₁, ρ₁)) (p i + (ρ₁, ρ₁, ρ₁)), dist (vel h k) (vel h (p i)) < δ / 2 :=
        fun k hk => by
          have hk1 := dist_le_of_mem_Icc hk
          refine hρ' k ?_ (p i) (Metric.self_subset_cthickening _ g4)
            (hk1.trans_lt (h2.trans_le (min_le_left _ _)))
          exact Metric.mem_cthickening_of_dist_le _ _ _ _ g4 (hk1.trans (h2.le.trans (min_le_right _ _)))
      have hder : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ _ : Unit,
          ∀ k ∈ Set.Icc (p i - (ρ₁, ρ₁, ρ₁)) (p i + (ρ₁, ρ₁, ρ₁)), ‖iteratedFDeriv ℝ n h k‖ ≤ P := fun n _ => by
        obtain ⟨P, hP⟩ := (isCompact_Icc (a := p i - (ρ₁, ρ₁, ρ₁))
          (b := p i + (ρ₁, ρ₁, ρ₁))).exists_bound_of_continuousOn
          ((hh.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn)
        exact ⟨P, fun _ k hk => hP k hk⟩
      obtain ⟨C, hC⟩ := (packet_localized_on_box (S := Unit) (fun _ => h) (g i) (p i - (ρ₁, ρ₁, ρ₁))
        (p i + (ρ₁, ρ₁, ρ₁)) (vel h (p i) - (δ / 2, δ / 2, δ / 2)) (vel h (p i) + (δ / 2, δ / 2, δ / 2))
        g1 g3 (fun _ => hh) hder (fun _ k hk => by
          have h3 := (hbox k hk).le
          rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_le, abs_le, abs_le] at h3
          obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := h3
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
          · change (vel h (p i)).1 - δ / 2 ≤ (vel h k).1; linarith
          · change (vel h (p i)).2.1 - δ / 2 ≤ (vel h k).2.1; linarith
          · change (vel h (p i)).2.2 - δ / 2 ≤ (vel h k).2.2; linarith
          · change (vel h k).1 ≤ (vel h (p i)).1 + δ / 2; linarith
          · change (vel h k).2.1 ≤ (vel h (p i)).2.1 + δ / 2; linarith
          · change (vel h k).2.2 ≤ (vel h (p i)).2.2 + δ / 2; linarith)).2.2 (δ / 2) N hδ2
      refine ⟨C, fun t x hx => hC () t x fun hw => hx ?_⟩
      obtain ⟨w, ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩, rfl⟩ := hw
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at c1 c2 c3 d1 d2 d3
      refine ⟨w, Metric.mem_cthickening_of_dist_le _ (vel h (p i)) _ _ ⟨p i, g4, rfl⟩ ?_, rfl⟩
      rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_le, abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    choose C hC using hpiece
    refine ⟨∑ i, C i, fun t x hx => ?_⟩
    rw [pkt_sum hh.continuous (fun i => (hg i).1.continuous)
      (fun i => IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport _) (hg i).2.1) hsum,
      Finset.sum_div]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i t x hx)

/-! ### The relativistic phase -/

/-- The phase `k⁰ - ω_μ(𝐤)`. -/
noncomputable def hr (μ : ℝ) (k : Vec3) : ℝ := k.2.2 - omega μ (k.1, k.2.1)

lemma contDiff_hr {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ (⊤ : ℕ∞) (hr μ) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ × ℝ × ℝ => μ ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add ((contDiff_fst.comp contDiff_snd).pow 2)
  exact (contDiff_snd.comp contDiff_snd).sub (hg.sqrt fun k => by positivity)

lemma omega_pos {μ : ℝ} (hμ : 0 < μ) (p : ℝ × ℝ) : 0 < omega μ p := Real.sqrt_pos.mpr (by positivity)

lemma vel_hr {μ : ℝ} (hμ : 0 < μ) (k : Vec3) :
    vel (hr μ) k = ((velocity μ k).1, (velocity μ k).2, (1 : ℝ)) := by
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) p1 k := hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) p2 k := hasFDerivAt_fst.comp k hasFDerivAt_snd
  have hp3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) p3 k := hasFDerivAt_snd.comp k hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1 ^ 2) ((2 * k.1) • p1) k := by
    simpa [pow_one, mul_assoc] using hp1.pow 2
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2) ((2 * k.2.1) • p2) k := by
    simpa [pow_one, mul_assoc] using hp2.pow 2
  have hg : HasFDerivAt (fun p : ℝ × ℝ × ℝ => μ ^ 2 + p.1 ^ 2 + p.2.1 ^ 2)
      ((2 * k.1) • p1 + (2 * k.2.1) • p2) k := by
    have h1 := (hasFDerivAt_const (μ ^ 2) k).fun_add hsq1
    simpa using h1.fun_add hsq2
  have hgk_ne : μ ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 ≠ 0 := by positivity
  have hω_pos : 0 < Real.sqrt (μ ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : HasFDerivAt
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (μ ^ 2 + p.1 ^ 2 + p.2.1 ^ 2))
      ((1 / (2 * Real.sqrt (μ ^ 2 + k.1 ^ 2 + k.2.1 ^ 2))) •
        ((2 * k.1) • p1 + (2 * k.2.1) • p2)) k :=
    (Real.hasDerivAt_sqrt hgk_ne).comp_hasFDerivAt k hg
  have hh : HasFDerivAt (hr μ) _ k := hp3.fun_sub hsqrt
  rw [vel, hh.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    p1, p2, p3, ContinuousLinearMap.comp_apply, velocity, omega,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ext <;> dsimp only
  · field_simp [hω_pos.ne']; ring
  · field_simp [hω_pos.ne']; ring
  · ring

end IsingCompleteness.HR
