-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsCopies
public import IsingCompleteness.Limit.BoostsPins

/-!
# Proposition 4.2, boosts of localized vectors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter LimB

namespace LimB

/-- The time and the place of a rotated point. -/
lemma rotE_bounds (i : Fin 2) {b : ℝ} (hb : |b| ≤ 1 / 4) (y : Vec3) {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 < τ) (h1 : |y.1| ≤ r) (h2 : |y.2.1| ≤ r) (h3 : |y.2.2| ≤ τ) :
    y.2.2 / 2 - r * |b| ≤ (rotE i b y).2.2 ∨ y.2.2 < 0 := by
  by_cases hy : y.2.2 < 0
  · exact Or.inr hy
  push Not at hy
  left
  have hcos : 1 / 2 ≤ Real.cos b := by
    have := Real.one_sub_sq_div_two_le_cos (x := b)
    have hb2 : b ^ 2 ≤ (1 / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  have hsin : |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
  have key : ∀ w : ℝ, |w| ≤ r → y.2.2 / 2 - r * |b| ≤ w * Real.sin b + y.2.2 * Real.cos b := fun w hw => by
    have e1 : |w * Real.sin b| ≤ r * |b| := by rw [abs_mul]; exact mul_le_mul hw hsin (abs_nonneg _) hr
    have e2 := (abs_le.1 e1).1
    nlinarith
  unfold rotE
  split_ifs
  · exact key _ h1
  · exact key _ h2

/-- Rotations by small angles move points of a bounded region by little. -/
lemma rotE_move (i : Fin 2) {b : ℝ} (hb : |b| ≤ 1 / 4) (y : Vec3) {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (h1 : |y.1| ≤ r) (h2 : |y.2.1| ≤ r) (h3 : |y.2.2| ≤ τ) :
    dist (((rotE i b y).1, (rotE i b y).2.1) : Plane) (y.1, y.2.1) ≤ (r + τ) * |b| ∧ |(rotE i b y).2.2 - y.2.2| ≤ (r + τ) * |b| := by
  have hsin : |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
  have hcos : |Real.cos b - 1| ≤ |b| := by
    have e1 := Real.one_sub_sq_div_two_le_cos (x := b)
    have e2 := Real.cos_le_one b
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have e3 : b ^ 2 ≤ |b| := by rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    linarith [sq_nonneg b, abs_nonneg b]
  have hrt : 0 ≤ (r + τ) * |b| := by positivity
  have key : ∀ (w v : ℝ) (s : ℝ), |s| ≤ |b| → |w| ≤ r → |v| ≤ τ → |w * (Real.cos b - 1) + v * s| ≤ (r + τ) * |b| := fun w v s hs hw hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul hw hcos (abs_nonneg _) hr) (mul_le_mul hv hs (abs_nonneg _) hτ)
  have key' : ∀ (w v : ℝ) (s : ℝ), |s| ≤ |b| → |w| ≤ r → |v| ≤ τ → |w * s + v * (Real.cos b - 1)| ≤ (r + τ) * |b| := fun w v s hs hw hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul hw hs (abs_nonneg _) hr) (mul_le_mul hv hcos (abs_nonneg _) hτ)
  unfold rotE
  split_ifs
  · refine ⟨?_, ?_⟩
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ (by simpa using hrt)
      have := key y.1 y.2.2 (-Real.sin b) (by rwa [abs_neg]) h1 h3
      refine (le_of_eq ?_).trans this
      congr 1; ring
    · refine (le_of_eq ?_).trans (key' y.1 y.2.2 (Real.sin b) hsin h1 h3)
      congr 1; ring
  · refine ⟨?_, ?_⟩
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le (by simpa using hrt) ?_
      have := key y.2.1 y.2.2 (-Real.sin b) (by rwa [abs_neg]) h2 h3
      refine (le_of_eq ?_).trans this
      congr 1; ring
    · refine (le_of_eq ?_).trans (key' y.2.1 y.2.2 (Real.sin b) hsin h2 h3)
      congr 1; ring

lemma mem_tsupport_rz {i : Fin 2} {z : Plane} {a : ℝ} {f : Vec3 → ℝ} {x : Vec3} (hx : x ∈ tsupport (rz i z a f)) : rotE i a (x - (z.1, z.2, 0)) + (z.1, z.2, 0) ∈ tsupport f := by
  let e : Vec3 ≃ₜ Vec3 := ((Homeomorph.subRight ((z.1, z.2, 0) : Vec3)).trans (rotH i a)).trans (Homeomorph.addRight ((z.1, z.2, 0) : Vec3))
  have h2 : tsupport (rz i z a f) = e ⁻¹' tsupport f := tsupport_comp_eq_preimage f e
  rw [h2] at hx
  exact hx

/-- The tests of a localized functional may be rotated. `r` is the radius, `s` the time, and `|a| ≤ s / (32 r)`. -/
lemma good_of_over {i : Fin 2} {z : Plane} {r s a : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hsr : s ≤ r) (ha : |a| ≤ s / (32 * r)) {f : Vec3 → ℝ} (hf : IsPosTest f)
    (h : ∀ x ∈ tsupport f, dist ((x.1, x.2.1) : Plane) z ≤ r + 1 / 4 ∧ x.2.2 ∈ Set.Ioo (s / 2) (3 * s / 2)) : Good i z a f := by
  refine ⟨(isPosTest_ce hf z).1, fun b hb => ⟨isTest_rt (isPosTest_ce hf z).1 _ _, fun x hx => ?_⟩⟩
  rw [tsupport_rt, Set.mem_preimage, ce, tsupport_translate'] at hx
  set y := rotE i (a * b) x with hy
  have hx1 : y - (-z.1, -z.2, 0) ∈ tsupport f := hx
  have hxy : x = rotE i (-(a * b)) y := by rw [hy, rotE_add, neg_add_cancel, rotE_zero]
  obtain ⟨h1, h2, h3⟩ := h _ hx1
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h1
  simp only [Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, add_sub_cancel_right, sub_zero] at h1 h2 h3
  have hr0 : 0 < r := by linarith
  have hab : |-(a * b)| ≤ s / (32 * r) := by
    rw [abs_neg, abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb.2).trans ha
  have hsm : s / (32 * r) ≤ 1 / 32 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4 := rotE_bounds i (hab.trans (by linarith)) y (r := 2 * r) (τ := 2 * s) (by linarith) (by linarith) (h1.1.trans (by linarith)) (h1.2.trans (by linarith))
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  rcases h4 with h4 | h4
  · change 0 < x.2.2
    rw [hxy]
    have h5 : 2 * r * |-(a * b)| ≤ s / 16 := by
      calc 2 * r * |-(a * b)| ≤ 2 * r * (s / (32 * r)) := by gcongr
        _ = s / 16 := by field_simp; norm_num
    linarith
  · linarith

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **The basic step.** The vector `e^{-sH} E_A f` for a region in balls: the exponential exists, and it is a weak limit of the vectors of rotated functionals. -/
theorem centre_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (z : ι → Plane) (r α : ι → ℝ) (s : ℝ) (j : Fin 2) (V : UGroup (T.HH ι)) (f : S.KK ω ι)
    (u : T.HH ι) (hs : 0 < s) (hr : ∀ i, 1 ≤ r i ∧ s ≤ r i ∧ |α i| ≤ 1 / 32 * s / r i) (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i) (A : Set (ι × Plane)) (hA : A ⊆ balls z r)
    (hu : Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω A f)) :
    ∃ v, V.ExpAt 1 u v ∧ ‖v‖ ≤ ‖f‖ ∧ ∃ (G : ℕ → CopyFunctional ι) (w : ℕ → T.HH ι), (∀ n, Em.emb ι (w n) = Kv S ω (G n)) ∧
      (∀ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ⟪x, w (φ n)⟫_ℂ) atTop (𝓝 ⟪x, v⟫_ℂ)) ∧
      (∀ n, ∀ ε > 0, ∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖(G n).onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ ‖f‖ ^ 2 + ε) ∧ (s ≤ 1 → ∀ n, Near (G n) A) := by
  have hbd : Bornology.IsBounded (Prod.snd '' A) := (bounded_balls z r).subset (Set.image_mono hA)
  obtain ⟨Q, _, hQ, hQ2⟩ := lim_compact_proof Em hIn hω s hs A hbd
  obtain ⟨B, hB, hBl⟩ := hQ2 f
  have huQ : u = Q f := (Em.emb ι).injective (hu.trans (hQ f).symm)
  have hang : ∀ i, |α i| ≤ s / (32 * r i) := fun i => (hr i).2.2.trans (le_of_eq (by have := (hr i).1; field_simp))
  have hang' : ∀ i, |α i| ≤ 1 / 32 := fun i => (hang i).trans (by
    rw [div_le_div_iff₀ (by linarith [(hr i).1]) (by norm_num)]; linarith [(hr i).2.1])
  have hπ : ∀ i, |α i| ≤ Real.pi / 4 := fun i => (hang' i).trans (by linarith [Real.pi_gt_three])
  -- the tests stay in the balls
  have hball : ∀ n l, ∀ x ∈ tsupport ((B n).f l), (∃ y, ((B n).c l, y) ∈ A ∧ dist ((x.1, x.2.1) : Plane) y ≤ 1 / 4) ∧ dist ((x.1, x.2.1) : Plane) (z ((B n).c l)) ≤ r ((B n).c l) + 1 / 4 ∧
      x.2.2 ∈ Set.Ioo (s / 2) (3 * s / 2) := fun n l x hx => by
    obtain ⟨⟨y, hy, hxy⟩, h2⟩ := (hB n).1 l x hx
    have h3 : dist ((x.1, x.2.1) : Plane) y ≤ 1 / 4 := le_trans hxy (by have := min_le_right s 1; linarith)
    have h4 : dist y (z ((B n).c l)) ≤ r ((B n).c l) := hA hy
    exact ⟨⟨y, hy, h3⟩, by linarith [dist_triangle ((x.1, x.2.1) : Plane) y (z ((B n).c l))], h2⟩
  have hgood : ∀ n l, Good j (z ((B n).c l)) (α ((B n).c l)) ((B n).f l) := fun n l =>
    good_of_over (hr _).1 hs (hr _).2.1 (hang _) ((B n).test l) fun x hx => (hball n l x hx).2
  choose un vn hun hvn hE using fun n => rot_pair Em hIn hω hπ V hV (B n) (hgood n)
  have hnorm : ∀ n, ‖vn n‖ ≤ ‖f‖ := fun n => by
    refine le_of_sq_le_sq ?_ (norm_nonneg f)
    rw [← (Em.emb ι).norm_map, hvn n]
    exact norm_rot_le hIn hω (B n) (hgood n) (B n).continuous (B n).bounded _ (hB n).2
  have hlim : Tendsto un atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hBl.congr fun n => ?_
    have e1 : Ultra.mk ω ((B n).rowVec S) = Em.emb ι (un n) := (hun n).symm
    rw [e1, ← map_sub, (Em.emb ι).norm_map, huQ]
  obtain ⟨v, h1, h2, h3⟩ := V.expAt_closed 1 ‖f‖ un vn u hE hlim hnorm
  refine ⟨v, h1, h2, fun n => rotA (B n) j z α (hgood n), vn, hvn, h3, fun n ε hε => hω ?_, fun hs1 n l x hx => ?_⟩
  · have hG : Continuous fun x => ((‖(B n).F x‖ ^ 2 : ℝ) : ℂ) := by have := (B n).continuous; fun_prop
    have hGb : ∃ C : ℝ, ∀ x, ‖((‖(B n).F x‖ ^ 2 : ℝ) : ℂ)‖ ≤ C := by
      obtain ⟨C, hC⟩ := (B n).bounded
      exact ⟨C ^ 2, fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
    filter_upwards [(hB n).2, (Metric.tendsto_nhds.1 (law_rot (z := z) (α := α) hIn (B n) (hgood n) hG hGb)) ε hε] with k e1 e2
    rw [dist_zero_right, integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
    have e3 := (abs_lt.1 e2).2
    have e4 : ∫ σ, ‖(B n).F (CF S (B n) k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ ‖f‖ ^ 2 := e1
    change ∫ σ, ‖(B n).F (CF S (rotA (B n) j z α (hgood n)) k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ ‖f‖ ^ 2 + ε
    linarith
  · -- the rotated tests are near the region
    set i := (B n).c l with hi
    have hx1 := mem_tsupport_rz hx
    set y := rotE j (α i) (x - ((z i).1, (z i).2, 0)) with hy
    have hxy : x - ((z i).1, (z i).2, 0) = rotE j (-(α i)) y := by rw [hy, rotE_add, neg_add_cancel, rotE_zero]
    obtain ⟨⟨q, hq, hd⟩, h4, h5⟩ := hball n l _ hx1
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h4
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_zero] at h4 h5 hd
    have hri := (hr i).1
    have hm := rotE_move j (b := -(α i)) (by rw [abs_neg]; linarith [hang' i]) y (r := r i + 1 / 4) (τ := 3 / 2) (by linarith) (by norm_num) h4.1 h4.2 (by
      rw [abs_of_nonneg (by linarith [h5.1])]; linarith [h5.2])
    have hsmall : (r i + 1 / 4 + 3 / 2) * |-(α i)| ≤ 1 / 8 := by
      rw [abs_neg]
      calc (r i + 1 / 4 + 3 / 2) * |α i| ≤ (4 * r i) * (s / (32 * r i)) := mul_le_mul (by linarith) (hang i) (abs_nonneg _) (by linarith)
        _ = s / 8 := by field_simp; norm_num
        _ ≤ 1 / 8 := by linarith
    rw [← hxy] at hm
    refine ⟨⟨q, hq, ?_⟩, ?_⟩
    · have e1 : dist ((x.1, x.2.1) : Plane) (y.1 + (z i).1, y.2.1 + (z i).2) ≤ 1 / 8 := by
        have e2 : dist ((x.1, x.2.1) : Plane) (y.1 + (z i).1, y.2.1 + (z i).2) = dist (((x - ((z i).1, (z i).2, 0)).1, (x - ((z i).1, (z i).2, 0)).2.1) : Plane) (y.1, y.2.1) := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.fst_sub, Prod.snd_sub]
          congr 2 <;> ring
        rw [e2]; exact hm.1.trans hsmall
      linarith [dist_triangle ((x.1, x.2.1) : Plane) (y.1 + (z i).1, y.2.1 + (z i).2) q]
    · have e1 := (abs_le.1 (hm.2.trans hsmall)).2
      simp only [Prod.snd_sub, sub_zero] at e1
      linarith [h5.2]

/-- A bound for a sequence passes to the weak limit. -/
lemma norm_le_of_weak {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (L : X →L[ℂ] Y) {w : ℕ → X} {v : X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ⟪x, w (φ n)⟫_ℂ) atTop (𝓝 ⟪x, v⟫_ℂ))
    (hb : ∀ n, ‖L (w n)‖ ≤ C) : ‖L v‖ ≤ C := by
  obtain ⟨φ, _, h1⟩ := h (ContinuousLinearMap.adjoint L (L v))
  simp only [ContinuousLinearMap.adjoint_inner_left] at h1
  have h2 : ‖⟪L v, L v⟫_ℂ‖ ≤ ‖L v‖ * C := le_of_tendsto h1.norm (Eventually.of_forall fun n => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h2
  have h3 : ‖((‖L v‖ : ℝ) : ℂ)‖ = ‖L v‖ := by rw [Complex.norm_real, norm_norm]
  have h4 : ‖L v‖ ^ 2 ≤ ‖L v‖ * C := by rw [← h3]; simpa [h3] using h2
  by_cases h0 : ‖L v‖ = 0
  · rw [h0]; exact hC
  · have h5 : 0 < ‖L v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end LimB

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Proposition 4.2, boosts of localized vectors.** -/
theorem lim_centre_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r α : ι → ℝ) (s : ℝ) (j : Fin 2) (V : UGroup (T.HH ι)) (f : S.KK ω ι) (u : T.HH ι),
      0 < s → (∀ i, 1 ≤ r i ∧ s ≤ r i ∧ |α i| ≤ c * s / r i) → (∀ τ, V.op τ = T.boostH j z fun i => τ * α i) →
      Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω (balls z r) f) →
      ∃ v, V.ExpAt 1 u v ∧ ‖v‖ ≤ ‖f‖ ∧
        ∀ (p : ℕ) (A : Set (ι × Plane)) (ς : ℝ), Covered p A → A ⊆ balls z r → s ≤ 1 → 2 ≤ ς → S.KE ω A f = f →
          ‖Em.emb ι v - S.KE ω (nbhd ς A) (Em.emb ι v)‖ ≤ C * p * Real.exp (-(ν * ς / 2)) * ‖f‖ := by
  obtain ⟨C₀, d₀, hC₀, hd₀, hloc⟩ := Kv_local (T := T) hIn ν hν hνm
  refine ⟨1 / 32, C₀ + Real.exp (ν * d₀), by norm_num, by positivity, fun ι _ z r α s j V f u hs hr hV hu => ?_⟩
  obtain ⟨v, h1, h2, -⟩ := centre_step Em hIn hω z r α s j V f u hs hr hV (balls z r) subset_rfl hu
  refine ⟨v, h1, h2, fun p A ς hp hA hs1 hς hf => ?_⟩
  have hu' : Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω A f) := by
    rw [hu]
    conv_lhs => rw [← hf, KE_apply' S hA]
  obtain ⟨v', h1', h2', G, w, hw, hweak, hmom, hnear⟩ := centre_step Em hIn hω z r α s j V f u hs hr hV A hA hu'
  obtain rfl : v = v' := V.expAt_unique 1 u v v' h1 h1'
  let L : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd ς A)).comp (Em.emb ι).toContinuousLinearMap
  have hL : ∀ x, L x = Em.emb ι x - S.KE ω (nbhd ς A) (Em.emb ι x) := fun x => rfl
  -- the bound for a distance at least `d₀`
  have hfar : ∀ ς', d₀ ≤ ς' → ‖Em.emb ι v - S.KE ω (nbhd ς' A) (Em.emb ι v)‖ ≤ C₀ * p * Real.exp (-(ν * ς')) * ‖f‖ := fun ς' hς' => by
    let L' : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ (S.KK ω ι) - S.KE ω (nbhd ς' A)).comp (Em.emb ι).toContinuousLinearMap
    refine norm_le_of_weak L' (by positivity) hweak fun n => ?_
    change ‖Em.emb ι (w n) - S.KE ω (nbhd ς' A) (Em.emb ι (w n))‖ ≤ _
    rw [hw n]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- the second moment is almost at most `‖f‖²`
    set K := C₀ * p * Real.exp (-(ν * ς')) with hK
    have hK0 : 0 ≤ K := by positivity
    have hη : 0 < ε / (K + 1) := by positivity
    have h3 := hloc ω hω ι p ς' A (G n) (‖f‖ + ε / (K + 1)) hς' hp (hnear hs1 n) (by positivity) ((hmom n ((ε / (K + 1)) ^ 2) (by positivity)).mono fun k hk =>
      hk.trans (by nlinarith [mul_nonneg (norm_nonneg f) hη.le]))
    refine h3.trans ?_
    rw [mul_add]
    have h4 : K * (ε / (K + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp : 0 < Real.exp (-(ν * ς / 2)) := Real.exp_pos _
  by_cases hd : d₀ ≤ ς
  · refine (hfar ς hd).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    have e1 : Real.exp (-(ν * ς)) ≤ Real.exp (-(ν * ς / 2)) := Real.exp_le_exp.2 (by nlinarith)
    calc C₀ * p * Real.exp (-(ν * ς)) ≤ C₀ * p * Real.exp (-(ν * ς / 2)) := by gcongr
      _ ≤ (C₀ + Real.exp (ν * d₀)) * p * Real.exp (-(ν * ς / 2)) := by gcongr; linarith [Real.exp_pos (ν * d₀)]
  · push Not at hd
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · -- no tests at all
      subst hp0
      have hAe : A = ∅ := by
        obtain ⟨_, h3⟩ := hp
        exact Set.eq_empty_of_forall_notMem fun x hx => (h3 x hx).choose.elim0
      have h3 := hfar d₀ le_rfl
      have h4 : nbhd ς A = nbhd d₀ A := by subst hAe; ext x; simp [nbhd]
      rw [h4]
      simpa using h3
    · refine (norm_sub_KE_le S _ _).trans ?_
      rw [(Em.emb ι).norm_map]
      refine h2.trans ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
      have e1 : 1 ≤ Real.exp (ν * d₀) * Real.exp (-(ν * ς / 2)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have e2 : 1 ≤ (C₀ + Real.exp (ν * d₀)) * p * Real.exp (-(ν * ς / 2)) := by
        calc (1 : ℝ) ≤ Real.exp (ν * d₀) * Real.exp (-(ν * ς / 2)) := e1
          _ = Real.exp (ν * d₀) * 1 * Real.exp (-(ν * ς / 2)) := by ring
          _ ≤ (C₀ + Real.exp (ν * d₀)) * p * Real.exp (-(ν * ς / 2)) := by gcongr; linarith
      exact le_mul_of_one_le_left (norm_nonneg f) e2

end IsingCompleteness
