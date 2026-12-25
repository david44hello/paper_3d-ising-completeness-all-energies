-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.BoostsCentre
public import IsingCompleteness.Limit.BoostsDiag
public import IsingCompleteness.Limit.BoostsInterp

/-!
# Proposition 4.3, boosts act on clusters separately

For the angles `x α`, `|x| ≤ 1/2`, the two sides are compared through functionals. At the angle zero they are close by the products of rows, at the angles `± α` they are
bounded, and interpolation gives the bound between. The two constants theorem carries the bound from the real segment to the imaginary axis.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter LimB Clus

namespace LimB

/-- The two constants theorem for the strip, with one exponent for all Hilbert spaces: a functional reduces it to complex functions. -/
theorem strip_uniform (b : ℝ) (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (h : ℂ → X) (ε a : ℝ), 0 < ε → ε ≤ 1 → 0 < a →
    DifferentiableOn ℂ h {z | |z.re| < a} → (∀ z, |z.re| < a → ‖h z‖ ≤ 1) → (∀ x : ℝ, |x| < a → ‖h x‖ ≤ ε) →
    ∀ z : ℂ, |z.re| ≤ a / 2 → |z.im| ≤ b * a → ‖h z‖ ≤ ε ^ c := by
  obtain ⟨c, hc, hc1, h2⟩ := two_constants_strip (X := ℂ) b hb
  refine ⟨c, hc, hc1, fun X _ _ h ε a hε hε1 ha hd hb1 hr z hz hz' => ?_⟩
  by_cases h0 : h z = 0
  · rw [h0, norm_zero]; exact Real.rpow_nonneg hε.le _
  have hn : ‖h z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  let e : X := ((‖h z‖⁻¹ : ℝ) : ℂ) • h z
  have he : ‖e‖ = 1 := by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hle : ∀ v : X, ‖innerSL ℂ e v‖ ≤ ‖v‖ := fun v => by
    rw [innerSL_apply_apply]; exact (norm_inner_le_norm e v).trans_eq (by rw [he, one_mul])
  have h3 := h2 (fun w => innerSL ℂ e (h w)) ε a hε hε1 ha ((innerSL ℂ e).differentiable.comp_differentiableOn hd) (fun w hw => (hle _).trans (hb1 w hw))
    (fun x hx => (hle _).trans (hr x hx)) z hz hz'
  have h4 : ‖innerSL ℂ e (h z)‖ = ‖h z‖ := by
    rw [innerSL_apply_apply, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, norm_mul, norm_pow]
    have h5 : ‖((‖h z‖ : ℝ) : ℂ)‖ = ‖h z‖ := by rw [Complex.norm_real, norm_norm]
    have h6 : ‖((‖h z‖⁻¹ : ℝ) : ℂ)‖ = ‖h z‖⁻¹ := by rw [Complex.norm_real, norm_inv, norm_norm]
    calc _ = ‖h z‖⁻¹ * ‖h z‖ ^ 2 := by rw [h6]; congr 2
      _ = ‖h z‖ := by field_simp
  rwa [h4] at h3

section functionals
variable {S : ScalingSequence} {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- The tests of a localized functional may be rotated. -/
lemma over_good {A : CopyFunctional ι} {B : Set (ι × Plane)} {z : ι → Plane} {r s : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (hsr : s ≤ r) (hB : B ⊆ balls z fun _ => r)
    (hA : A.Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2))) (j : Fin 2) {α : ι → ℝ} (hα : ∀ i, |α i| ≤ s / (32 * r)) (l : Fin A.d) :
    Good j (z (A.c l)) (α (A.c l)) (A.f l) := by
  refine good_of_over hr hs hsr (hα _) (A.test l) fun x hx => ?_
  obtain ⟨⟨y, hy, hxy⟩, h2⟩ := hA l x hx
  have h3 : dist ((x.1, x.2.1) : Plane) y ≤ 1 / 4 := le_trans hxy (by have := min_le_right s 1; linarith)
  have h4 : dist y (z (A.c l)) ≤ r := hB hy
  exact ⟨by linarith [dist_triangle ((x.1, x.2.1) : Plane) y (z (A.c l))], h2⟩

omit [Fintype ι] in
lemma over_near {A : CopyFunctional ι} {B : Set (ι × Plane)} {s : ℝ} (hs1 : s ≤ 1) (hA : A.Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2))) : Near A B := fun l x hx => by
  obtain ⟨⟨y, hy, hxy⟩, h2⟩ := hA l x hx
  exact ⟨⟨y, hy, le_trans hxy (by have := min_le_right s 1; linarith)⟩, by linarith [h2.2]⟩

/-- The rotated tests stay near the region. -/
lemma over_near_rot {A : CopyFunctional ι} {B : Set (ι × Plane)} {z : ι → Plane} {r s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hr : 1 ≤ r) (hB : B ⊆ balls z fun _ => r)
    (hA : A.Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2))) (j : Fin 2) {α : ι → ℝ} (hα : ∀ i, |α i| ≤ s / (32 * r))
    (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) : Near (rotA A j z α h) B := fun l x hx => by
  set i := A.c l with hi
  have hx1 := mem_tsupport_rz hx
  set y := rotE j (α i) (x - ((z i).1, (z i).2, 0)) with hy
  have hxy : x - ((z i).1, (z i).2, 0) = rotE j (-(α i)) y := by rw [hy, rotE_add, neg_add_cancel, rotE_zero]
  obtain ⟨⟨q, hq, hd⟩, h5⟩ := hA l _ hx1
  have hd' : dist (((y + ((z i).1, (z i).2, 0)).1, (y + ((z i).1, (z i).2, 0)).2.1) : Plane) q ≤ 1 / 4 := le_trans hd (by have := min_le_right s 1; linarith)
  have hqz : dist q (z i) ≤ r := hB hq
  have h4 := dist_triangle (((y + ((z i).1, (z i).2, 0)).1, (y + ((z i).1, (z i).2, 0)).2.1) : Plane) q (z i)
  have h4' : dist (((y + ((z i).1, (z i).2, 0)).1, (y + ((z i).1, (z i).2, 0)).2.1) : Plane) (z i) ≤ r + 1 / 4 := by linarith
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h4'
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_zero] at h4' h5 hd'
  have hsm : s / (32 * r) ≤ 1 / 32 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm := rotE_move j (b := -(α i)) (by rw [abs_neg]; linarith [hα i]) y (r := r + 1 / 4) (τ := 3 / 2) (by linarith) (by norm_num) h4'.1 h4'.2 (by
    rw [abs_of_nonneg (by linarith [h5.1])]; linarith [h5.2])
  have hsmall : (r + 1 / 4 + 3 / 2) * |-(α i)| ≤ 1 / 8 := by
    rw [abs_neg]
    calc (r + 1 / 4 + 3 / 2) * |α i| ≤ (4 * r) * (s / (32 * r)) := mul_le_mul (by linarith) (hα i) (abs_nonneg _) (by linarith)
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

/-- The second moment after the rotation. -/
lemma rot_moment {T : ScalingLimit S} (hIn : LimitInputs T) (A : CopyFunctional ι) {j : Fin 2} {z : ι → Plane} {α : ι → ℝ} (h : ∀ l, Good j (z (A.c l)) (α (A.c l)) (A.f l)) {C : ℝ}
    (hC : A.MomentLE S C) {ε : ℝ} (hε : 0 < ε) : (rotA A j z α h).MomentLE S (C + ε) := by
  have hG : Continuous fun x => ((‖A.F x‖ ^ 2 : ℝ) : ℂ) := by have := A.continuous; fun_prop
  have hGb : ∃ C : ℝ, ∀ x, ‖((‖A.F x‖ ^ 2 : ℝ) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := A.bounded
    exact ⟨C ^ 2, fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  filter_upwards [hC, (Metric.tendsto_nhds.1 (law_rot (z := z) (α := α) hIn A h hG hGb)) ε hε] with k e1 e2
  rw [dist_zero_right, integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at e2
  have e3 := (abs_lt.1 e2).2
  have e4 : ∫ σ, ‖A.F (CF S A k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ C := e1
  change ∫ σ, ‖A.F (CF S (rotA A j z α h) k σ)‖ ^ 2 ∂(S.lawN ι k) ≤ C + ε
  linarith

end functionals

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The function on the strip `|Re w| ≤ 1` that belongs to a localized vector. -/
lemma strip_fun (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (z : ι → Plane) (r : ℝ) (α : ι → ℝ) (s : ℝ) (j : Fin 2) (V : UGroup (T.HH ι)) (f : S.KK ω ι)
    (u : T.HH ι) (hs : 0 < s) (hr : 1 ≤ r) (hsr : s ≤ r) (hα : ∀ i, |α i| ≤ s / (32 * r)) (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i) (A : Set (ι × Plane))
    (hA : A ⊆ balls z fun _ => r) (hu : Em.emb ι u = S.Kheat ω (fun _ => s) (S.KE ω A f)) :
    ∃ F : ℂ → T.HH ι, ContinuousOn F {w | |w.re| ≤ 1} ∧ DifferentiableOn ℂ F {w | |w.re| < 1} ∧ (∀ w, |w.re| ≤ 1 → ‖F w‖ ≤ ‖f‖) ∧ (∀ t : ℝ, F (t * Complex.I) = V.op t u) ∧
      ∀ x : ℝ, |x| ≤ 1 → V.ExpAt x u (F x) := by
  have hr0 : 0 < r := by linarith
  have h32 : s / (32 * r) = 1 / 32 * s / r := by field_simp
  obtain ⟨v, h1, h2, -⟩ := centre_step Em hIn hω z (fun _ => r) α s j V f u hs (fun i => ⟨hr, hsr, (hα i).trans_eq h32⟩) hV A hA hu
  obtain ⟨V', hV'⟩ := exists_boostGroup_proof (T := T) j z fun i => -α i
  obtain ⟨v', h1', h2', -⟩ := centre_step Em hIn hω z (fun _ => r) (fun i => -α i) s j V' f u hs (fun i => ⟨hr, hsr, by rw [abs_neg]; exact (hα i).trans_eq h32⟩) hV' A hA hu
  have h3 : V.ExpAt (-1) u v' := expAt_neg (fun τ => by rw [hV', hV]; congr 1; funext i; ring) h1'
  have h4 : ‖u‖ ≤ ‖f‖ := by
    rw [← (Em.emb ι).norm_map, hu]
    exact (norm_Kheat_apply_le S _ _).trans (norm_KE_apply_le S _ _)
  obtain ⟨F, f1, f2, f3, f4, _, _, f7⟩ := V.expAt_strip 1 ‖f‖ one_pos u v v' h1 h3 h2 h2' h4
  exact ⟨F, f1, f2, f3, f4, f7⟩

/-- Pairs of vectors for a functional and its rotation by the part `x` of the angles. -/
lemma rot_pair_scaled (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] {z : ι → Plane} {α : ι → ℝ} {j : Fin 2} {V : UGroup (T.HH ι)}
    (hV : ∀ τ, V.op τ = T.boostH j z fun i => τ * α i) {x : ℝ} (hx : x ≠ 0) (hα : ∀ i, |x * α i| ≤ Real.pi / 4) (A : CopyFunctional ι)
    (h : ∀ l, Good j (z (A.c l)) (x * α (A.c l)) (A.f l)) {u v : T.HH ι} (hu : Em.emb ι u = Kv S ω A) (hv : Em.emb ι v = Kv S ω (rotA A j z (fun i => x * α i) h)) :
    V.ExpAt x u v := by
  obtain ⟨V', hV'⟩ := exists_boostGroup_proof (T := T) j z fun i => x * α i
  obtain ⟨u', v', h1, h2, h3⟩ := rot_pair Em hIn hω hα V' hV' A h
  obtain rfl : u' = u := (Em.emb ι).injective (h1.trans hu.symm)
  obtain rfl : v' = v := (Em.emb ι).injective (h2.trans hv.symm)
  exact expAt_scale hx (fun τ => by rw [hV', hV]; congr 1; funext i; ring) h3

/-- **The bound on the real segment.** -/
lemma real_segment (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → κ} {z : κ → Plane} {α : κ → ℝ} {r s : ℝ} {j : Fin 2}
    {B B' : Set (ι × Plane)} {f : S.KK ω ι} {u : T.HH ι} {u' : T.HH κ} {Vι : UGroup (T.HH ι)} {Vκ : UGroup (T.HH κ)} {F : ℂ → T.HH ι} {F' : ℂ → T.HH κ} {ε₁ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hr : 1 ≤ r) (hα : ∀ i, |α i| ≤ s / (32 * r)) (hB : B ⊆ balls (fun i => z (β i)) fun _ => r)
    (hVι : ∀ τ, Vι.op τ = T.boostH j (fun i => z (β i)) fun i => τ * α (β i)) (hVκ : ∀ τ, Vκ.op τ = T.boostH j z fun i => τ * α i)
    (hf : S.KE ω B f = f) (hN : 0 < ‖f‖) (hu : Em.emb ι u = S.Kheat ω (fun _ => s) f)
    (hJ : ∀ g, ‖S.Kread ω β B' g‖ ≤ 2 * ‖g‖) (hε₁ : 0 ≤ ε₁)
    (hu' : ‖Em.emb κ u' - S.Kread ω β B' (Em.emb ι u)‖ ≤ ε₁ * ‖f‖)
    (hdiag : ∀ (A : CopyFunctional ι) (a : ℝ), Near A B → 0 ≤ a → (∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ a ^ 2) →
      ‖Kv S ω (relA β A) - S.Kread ω β B' (Kv S ω A)‖ ≤ ε₁ * a)
    (hF : ∀ x : ℝ, |x| ≤ 1 → Vι.ExpAt x u (F x)) (hF' : ∀ x : ℝ, |x| ≤ 1 → Vκ.ExpAt x u' (F' x)) (hFb' : ∀ x : ℝ, |x| ≤ 1 → ‖F' x‖ ≤ 2 * ‖f‖) (hu'n : ‖u'‖ ≤ 2 * ‖f‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεε : ε₁ ≤ ε) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖Em.emb κ (F' x) - S.Kread ω β B' (Em.emb ι (F x))‖ ≤ 7 * ‖f‖ * ε ^ (1 / 2 : ℝ) := by
  set N := ‖f‖ with hNdef
  have hsr : s ≤ r := hs1.trans hr
  have hsm : s / (32 * r) ≤ 1 / 32 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεs : ε ≤ ε ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  have hbd : Bornology.IsBounded (Prod.snd '' B) := (bounded_balls _ _).subset (Set.image_mono hB)
  obtain ⟨Q, _, hQ, hQ2⟩ := lim_compact_proof Em hIn hω s hs B hbd
  obtain ⟨A, hA, hAl⟩ := hQ2 f
  have huQ : u = Q f := (Em.emb ι).injective (by rw [hu, hQ, hf])
  -- angles
  have hang : ∀ (y : ℝ), |y| ≤ 1 → ∀ i : κ, |y * α i| ≤ s / (32 * r) := fun y hy i => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans (hα i)
  have hπ : ∀ (y : ℝ), |y| ≤ 1 → ∀ i : κ, |y * α i| ≤ Real.pi / 4 := fun y hy i => (hang y hy i).trans (by linarith [Real.pi_gt_three])
  have hg : ∀ n (y : ℝ), |y| ≤ 1 → ∀ l, Good j (z (β ((A n).c l))) (y * α (β ((A n).c l))) ((A n).f l) := fun n y hy l =>
    over_good (z := fun i => z (β i)) (α := fun i => y * α (β i)) hs hr hsr hB (hA n).1 j (fun i => hang y hy (β i)) l
  -- the vectors of the functionals
  choose un hun using fun n => Em.emb_functional ι (A n)
  choose un' hun' using fun n => Em.emb_functional κ (relA β (A n))
  have hmom : ∀ n, ∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖(A n).onLattice S k σ‖ ^ 2 ∂(S.lawN ι k) ≤ N ^ 2 := fun n => hω (hA n).2
  have hlim : Tendsto un atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hAl.congr fun n => ?_
    have e1 : Ultra.mk ω ((A n).rowVec S) = Em.emb ι (un n) := (hun n).symm
    rw [e1, ← map_sub, (Em.emb ι).norm_map, huQ]
  have hd0 : ∀ n, ‖Em.emb κ (un' n) - S.Kread ω β B' (Em.emb ι (un n))‖ ≤ ε₁ * N := fun n => by
    rw [hun n, hun' n]; exact hdiag (A n) N (over_near hs1 (hA n).1) hN.le (hmom n)
  have hunN : ∀ n, ‖un n‖ ≤ N := fun n => by
    refine le_of_sq_le_sq ?_ hN.le
    rw [← (Em.emb ι).norm_map, hun n]
    exact norm_Kv_sq_le _ _ (hmom n)
  -- the rotated vectors at the angle `y α`
  have hrot : ∀ n (y : ℝ), |y| ≤ 1 → y ≠ 0 → ∃ (v : T.HH ι) (v' : T.HH κ), Vι.ExpAt y (un n) v ∧ Vκ.ExpAt y (un' n) v' ∧ ‖v‖ ≤ N ∧
      ‖Em.emb κ v' - S.Kread ω β B' (Em.emb ι v)‖ ≤ 2 * ε₁ * N := by
    intro n y hy hy0
    let R := rotA (A n) j (fun i => z (β i)) (fun i => y * α (β i)) (hg n y hy)
    obtain ⟨v, hv⟩ := Em.emb_functional ι R
    obtain ⟨v', hv'⟩ := Em.emb_functional κ (relA β R)
    refine ⟨v, v', rot_pair_scaled Em hIn hω hVι hy0 (fun i => hπ y hy (β i)) (A n) (hg n y hy) (hun n) hv,
      rot_pair_scaled Em hIn hω hVκ hy0 (fun i => hπ y hy i) (relA β (A n)) (hg n y hy) (hun' n) hv', ?_, ?_⟩
    · refine le_of_sq_le_sq ?_ hN.le
      rw [← (Em.emb ι).norm_map, hv]
      exact norm_rot_le (z := fun i => z (β i)) (α := fun i => y * α (β i)) hIn hω (A n) (hg n y hy) (A n).continuous (A n).bounded _ (hA n).2
    · have hm2 := rot_moment (z := fun i => z (β i)) (α := fun i => y * α (β i)) hIn (A n) (hg n y hy) (hA n).2 (ε := N ^ 2) (by positivity)
      have hnr : Near R B := over_near_rot (z := fun i => z (β i)) hs hs1 hr hB (hA n).1 j (α := fun i => y * α (β i)) (fun i => hang y hy (β i)) (hg n y hy)
      have h5 := hdiag R (2 * N) hnr (by positivity) ((show ∀ᶠ k in (ω : Filter ℕ), _ from hω hm2).mono fun k hk => hk.trans (by rw [← hNdef]; nlinarith [sq_nonneg N]))
      rw [hv, hv']
      exact h5.trans_eq (by ring)
  -- the comparison at the angle zero
  have hzero : ∀ᶠ n in atTop, ‖un' n - u'‖ ≤ 3 * ε * N := by
    have h1 : ∀ᶠ n in atTop, ‖un n - u‖ < ε * N / 2 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_lt_const (by positivity)
    filter_upwards [h1] with n hn
    rw [← (Em.emb κ).norm_map, map_sub]
    have e1 : Em.emb κ (un' n) - Em.emb κ u' = (Em.emb κ (un' n) - S.Kread ω β B' (Em.emb ι (un n))) + S.Kread ω β B' (Em.emb ι (un n - u)) -
        (Em.emb κ u' - S.Kread ω β B' (Em.emb ι u)) := by rw [map_sub, map_sub]; abel
    rw [e1]
    have h2 := hJ (Em.emb ι (un n - u))
    rw [(Em.emb ι).norm_map] at h2
    have h3 : ε₁ * N ≤ ε * N := mul_le_mul_of_nonneg_right hεε hN.le
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith [hd0 n]
  have hε₁N : ε₁ * N ≤ N := by nlinarith
  have hbig : ∀ n (y : ℝ), |y| = 1 → ∃ w, Vκ.ExpAt y (un' n - u') w ∧ ‖w‖ ≤ 6 * N := fun n y hy => by
    have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; exact zero_ne_one hy
    obtain ⟨v, v', _, h2, h3, h4⟩ := hrot n y hy.le hy0
    refine ⟨v' + (-1 : ℂ) • F' y, ?_, ?_⟩
    · have := Vκ.expAt_add y _ _ _ _ h2 (Vκ.expAt_smul y (-1) _ _ (hF' y hy.le))
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    · have h5 : ‖v'‖ ≤ 4 * N := by
        rw [← (Em.emb κ).norm_map]
        have h6 := hJ (Em.emb ι v)
        rw [(Em.emb ι).norm_map] at h6
        have h7 := norm_le_norm_sub_add (Em.emb κ v') (S.Kread ω β B' (Em.emb ι v))
        linarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_neg, norm_one, one_mul]
      linarith [hFb' y hy.le]
  -- the difference of the rotated vectors
  have hclose : ∀ᶠ n in atTop, ∀ w, Vκ.ExpAt x (un' n - u') w → ‖w‖ ≤ 6 * N * (3 * ε * N / (6 * N)) ^ (1 / 2 : ℝ) := by
    filter_upwards [hzero] with n hn w hw
    obtain ⟨w₁, h1, h2⟩ := hbig n 1 abs_one
    obtain ⟨w₂, h3, h4⟩ := hbig n (-1) (by rw [abs_neg, abs_one])
    exact interp h1 h3 (by positivity) (by nlinarith) hn h2 h4 hx hw
  have hsq : 6 * N * (3 * ε * N / (6 * N)) ^ (1 / 2 : ℝ) ≤ 5 * N * ε ^ (1 / 2 : ℝ) := by
    have e1 : 3 * ε * N / (6 * N) = 1 / 2 * ε := by field_simp; norm_num
    rw [e1, Real.mul_rpow (by norm_num) hε.le]
    have e2 : ((1 : ℝ) / 2) ^ (1 / 2 : ℝ) ≤ 5 / 6 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have e3 : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε.le _
    calc 6 * N * (((1 : ℝ) / 2) ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) ≤ 6 * N * (5 / 6 * ε ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  by_cases hx0 : x = 0
  · -- the angle zero
    have e1 : F x = u := Vι.expAt_unique x u _ _ (hF x (by linarith)) (by rw [hx0]; exact expAt_zero u)
    have e2 : F' x = u' := Vκ.expAt_unique x u' _ _ (hF' x (by linarith)) (by rw [hx0]; exact expAt_zero u')
    rw [e1, e2]
    refine hu'.trans ?_
    have : ε₁ * N ≤ ε ^ (1 / 2 : ℝ) * N := mul_le_mul_of_nonneg_right (hεε.trans hεs) hN.le
    nlinarith [Real.rpow_nonneg hε.le (1 / 2 : ℝ), mul_nonneg hN.le (Real.rpow_nonneg hε.le (1 / 2 : ℝ))]
  · choose vn vn' h1 h2 h3 h4 using fun n => hrot n x (by linarith) hx0
    obtain ⟨v₀, g1, _, g3⟩ := Vι.expAt_closed x N un vn u h1 hlim h3
    have e1 : F x = v₀ := Vι.expAt_unique x u _ _ (hF x (by linarith)) g1
    rw [e1]
    let L : T.HH ι →L[ℂ] S.KK ω κ := (S.Kread ω β B').comp (Em.emb ι).toContinuousLinearMap
    refine dist_le_of_weak L (Em.emb κ (F' x)) (by have := Real.rpow_nonneg hε.le (1 / 2 : ℝ); positivity) g3 ?_
    filter_upwards [hclose] with n hn
    change ‖Em.emb κ (F' x) - S.Kread ω β B' (Em.emb ι (vn n))‖ ≤ _
    have h5 := hn (vn' n + (-1 : ℂ) • F' x) (by
      have := Vκ.expAt_add x _ _ _ _ (h2 n) (Vκ.expAt_smul x (-1) _ _ (hF' x (by linarith)))
      rwa [neg_one_smul, ← sub_eq_add_neg] at this)
    rw [neg_one_smul, ← sub_eq_add_neg, ← (Em.emb κ).norm_map, map_sub] at h5
    have h6 : Em.emb κ (F' x) - S.Kread ω β B' (Em.emb ι (vn n)) = (Em.emb κ (vn' n) - S.Kread ω β B' (Em.emb ι (vn n))) - (Em.emb κ (vn' n) - Em.emb κ (F' x)) := by abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    have h7 : 2 * ε₁ * N ≤ 2 * (N * ε ^ (1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (hεε.trans hεs) hN.le
      linarith
    linarith [h4 n, h5.trans hsq]

end

end LimB

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Proposition 4.3, boosts act on clusters separately**, with one rapidity for every copy. -/
theorem lim_additive_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ c c' C d₁ : ℝ, 0 < c ∧ 0 < c' ∧ 0 < C ∧
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (z : κ → Plane) (η : κ → ℝ) (r D s : ℝ) (p : ℕ) (j : Fin 2) (B : Set (ι × Plane)) (f : S.KK ω ι) (u : T.HH ι) (u' : T.HH κ),
      0 < s → s ≤ 1 → 1 ≤ r → d₁ ≤ D → (∀ i, |η i| ≤ c * s / r) → Covered p B → SeparatedBy β D B → B ⊆ liftReg β (balls z fun _ => r) → C * p * Real.exp (-(ν * D / 4)) ≤ 1 / 2 → S.KE ω B f = f →
      Em.emb ι u = S.Kheat ω (fun _ => s) f → Em.emb κ u' = S.Kheat ω (fun _ => s) (S.Kread ω β B f) →
        ‖Em.emb κ (T.boostH j z η u') - S.Kread ω β (nbhd (D / 3) B) (Em.emb ι (T.boostH j (fun i => z (β i)) (fun i => η (β i)) u))‖ ≤
          (C * p * Real.exp (-(ν * D / 4))) ^ c' * ‖f‖ := by
  obtain ⟨C₁, d₁, hC₁, hd₁, hread⟩ := K_read (T := T) hIn ν hν hνm
  obtain ⟨c₁, hc₁, hc₁1, htwo⟩ := strip_uniform 1 one_pos
  set c' := 1 / 2 * c₁ with hc'
  have hc'0 : 0 < c' := by positivity
  set K := (7 : ℝ) ^ (1 / c') with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  have hK7 : K ^ c' = 7 := by rw [hK, ← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc'0.ne', Real.rpow_one]
  refine ⟨1 / 64, c', K * C₁, d₁, by norm_num, hc'0, by positivity, ?_⟩
  intro ι κ _ _ β z η r D s p j B f u u' hs hs1 hr hD hη hB hsep hBr hsmall hf hu hu'
  set E₄ := Real.exp (-(ν * D / 4)) with hE₄
  set E₃ := Real.exp (-(ν * (D / 3))) with hE₃
  have hE₄0 : 0 < E₄ := Real.exp_pos _
  have hE₃0 : 0 < E₃ := Real.exp_pos _
  have hDpos : 0 < D := by linarith
  have hE34 : E₃ ≤ E₄ := Real.exp_le_exp.2 (by nlinarith [mul_pos hν hDpos])
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsm4 : C₁ * p * E₄ ≤ 1 / 2 := by
    have h1 : C₁ * p * E₄ ≤ K * C₁ * p * E₄ := by
      have : 0 ≤ C₁ * p * E₄ := by positivity
      nlinarith
    linarith
  have h34 : C₁ * p * E₃ ≤ C₁ * p * E₄ := by gcongr
  obtain ⟨r1, r2, r3, r4, r5⟩ := hread ω hω ι κ β p D B hD hB hsep (h34.trans hsm4)
  set B' := nbhd (D / 3) B with hB'
  have hRHS : 0 ≤ (K * C₁ * p * E₄) ^ c' * ‖f‖ := by positivity
  rcases (norm_nonneg f).eq_or_lt with hN | hN
  · -- the zero vector
    have hf0 : f = 0 := norm_eq_zero.1 hN.symm
    have hu0 : u = 0 := (Em.emb ι).injective (by rw [hu, hf0, map_zero, map_zero])
    have hu0' : u' = 0 := (Em.emb κ).injective (by rw [hu', hf0, map_zero, map_zero, map_zero])
    rw [hu0, hu0']
    simp only [map_zero, sub_zero, norm_zero]
    exact hRHS
  -- the groups with the speeds `2 η`
  have hr0 : 0 < r := by linarith
  have hα : ∀ i, |2 * η i| ≤ s / (32 * r) := fun i => by
    rw [abs_mul, abs_two]
    calc 2 * |η i| ≤ 2 * (1 / 64 * s / r) := by linarith [hη i]
      _ = _ := by field_simp; norm_num
  have hsr : s ≤ r := hs1.trans hr
  obtain ⟨Vι, hVι⟩ := exists_boostGroup_proof (T := T) j (fun i => z (β i)) fun i => 2 * η (β i)
  obtain ⟨Vκ, hVκ⟩ := exists_boostGroup_proof (T := T) j z fun i => 2 * η i
  have hBb : B ⊆ balls (fun i => z (β i)) fun _ => r := fun x hx => hBr hx
  have hBκ : imgReg β B ⊆ balls z fun _ => r := by
    rintro ⟨k, x⟩ ⟨i, hi, hx⟩
    have h1 : dist x (z (β i)) ≤ r := hBr hx
    have h2 : β i = k := hi
    rw [h2] at h1; exact h1
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := strip_fun Em hIn hω (fun i => z (β i)) r (fun i => 2 * η (β i)) s j Vι f u hs hr hsr (fun i => hα (β i)) hVι B hBb (by rw [hu, hf])
  obtain ⟨F', f1', f2', f3', f4', f5'⟩ := strip_fun Em hIn hω z r (fun i => 2 * η i) s j Vκ (S.Kread ω β B f) u' hs hr hsr hα hVκ (imgReg β B) hBκ (by rw [hu', r3])
  have hJf : ‖S.Kread ω β B f‖ ≤ 2 * ‖f‖ := r1 f
  have hu'n : ‖u'‖ ≤ 2 * ‖f‖ := by
    rw [← (Em.emb κ).norm_map, hu']
    exact (norm_Kheat_apply_le S _ _).trans hJf
  have h0 : ‖Em.emb κ u' - S.Kread ω β B' (Em.emb ι u)‖ ≤ C₁ * p * E₃ * ‖f‖ := by
    have := r4 s f
    rwa [hf, ← hu, ← hu'] at this
  -- the difference on the strip
  let A : T.HH ι →L[ℂ] S.KK ω κ := (S.Kread ω β B').comp (Em.emb ι).toContinuousLinearMap
  let H : ℂ → S.KK ω κ := fun w => (((7 * ‖f‖)⁻¹ : ℝ) : ℂ) • (Em.emb κ (F' w) - A (F w))
  have hHn : ∀ w, ‖H w‖ = (7 * ‖f‖)⁻¹ * ‖Em.emb κ (F' w) - A (F w)‖ := fun w => by
    change ‖(((7 * ‖f‖)⁻¹ : ℝ) : ℂ) • _‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h7 : 0 < 7 * ‖f‖ := by positivity
  have hsub : {w : ℂ | |w.re| < 1 / 2} ⊆ {w : ℂ | |w.re| < 1} := fun w hw => by
    have hw' : |w.re| < 1 / 2 := hw
    change |w.re| < 1
    linarith
  have hHd : DifferentiableOn ℂ H {w | |w.re| < 1 / 2} := by
    have e1 : DifferentiableOn ℂ (fun w => Em.emb κ (F' w)) {w | |w.re| < 1 / 2} := (Em.emb κ).toContinuousLinearMap.differentiable.comp_differentiableOn (f2'.mono hsub)
    have e2 : DifferentiableOn ℂ (fun w => A (F w)) {w | |w.re| < 1 / 2} := A.differentiable.comp_differentiableOn (f2.mono hsub)
    exact (e1.sub e2).const_smul (((7 * ‖f‖)⁻¹ : ℝ) : ℂ)
  have hHb : ∀ w : ℂ, |w.re| < 1 / 2 → ‖H w‖ ≤ 1 := fun w hw => by
    rw [hHn, inv_mul_le_iff₀ h7, mul_one]
    have hw1 : |w.re| ≤ 1 := by linarith
    refine (norm_sub_le _ _).trans ?_
    rw [(Em.emb κ).norm_map]
    have e1 : ‖A (F w)‖ ≤ 2 * ‖f‖ := by
      have e0 := r2 (Em.emb ι (F w))
      rw [(Em.emb ι).norm_map] at e0
      exact e0.trans (by linarith [f3 w hw1])
    linarith [f3' w hw1]
  -- the bound for every `ε` that is not smaller than the error
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C₁ * p * E₃ ≤ ε →
      ‖Em.emb κ (T.boostH j z η u') - S.Kread ω β B' (Em.emb ι (T.boostH j (fun i => z (β i)) (fun i => η (β i)) u))‖ ≤ 7 * ε ^ c' * ‖f‖ := by
    intro ε hε hε1 hεε
    have hreal : ∀ x : ℝ, |x| < 1 / 2 → ‖H x‖ ≤ ε ^ (1 / 2 : ℝ) := fun x hx => by
      rw [hHn, inv_mul_le_iff₀ h7]
      exact real_segment Em hIn hω (α := fun i => 2 * η i) hs hs1 hr hα hBb hVι hVκ hf hN hu r2 (by positivity) h0 r5 f5 f5'
        (fun x hx => (f3' _ (by rwa [Complex.ofReal_re])).trans hJf) hu'n hε hε1 hεε hx.le
    have h1 := htwo _ H (ε ^ (1 / 2 : ℝ)) (1 / 2) (Real.rpow_pos_of_pos hε _) (Real.rpow_le_one hε.le hε1 (by norm_num)) (by norm_num) hHd hHb hreal
      (((1 / 2 : ℝ) : ℂ) * Complex.I) (by
        have e1 : (((1 / 2 : ℝ) : ℂ) * Complex.I).re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
        rw [e1, abs_zero]; norm_num) (by
        have e1 : (((1 / 2 : ℝ) : ℂ) * Complex.I).im = 1 / 2 := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
        rw [e1, abs_of_pos (by norm_num)]; norm_num)
    rw [hHn, inv_mul_le_iff₀ h7, f4, f4', hVι, hVκ, ← Real.rpow_mul hε.le] at h1
    have e1 : (fun i => 1 / 2 * (2 * η i)) = η := by funext i; ring
    have e2 : (fun i => 1 / 2 * (2 * η (β i))) = fun i => η (β i) := by funext i; ring
    rw [e1, e2] at h1
    exact h1.trans_eq (by ring)
  rcases Nat.eq_zero_or_pos p with hp | hp
  · -- no pieces: the error is zero
    have h1 : Tendsto (fun n : ℕ => 7 * (1 / ((n : ℝ) + 1)) ^ c' * ‖f‖) atTop (𝓝 0) := by
      have e1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := c') (Or.inr hc'0.le)
      rw [Real.zero_rpow hc'0.ne'] at e1
      simpa using (e1.const_mul 7).mul_const ‖f‖
    refine le_trans (ge_of_tendsto h1 (Eventually.of_forall fun n => ?_)) hRHS
    refine key _ (by positivity) ?_ ?_
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [hp, Nat.cast_zero, mul_zero, zero_mul]; positivity
  · have hp1 : (0 : ℝ) < p := by exact_mod_cast hp
    refine (key (C₁ * p * E₄) (by positivity) (by linarith) h34).trans (le_of_eq ?_)
    have e1 : K * C₁ * p * E₄ = K * (C₁ * p * E₄) := by ring
    rw [e1, Real.mul_rpow (x := K) (y := C₁ * p * E₄) (by positivity) (by positivity), hK7]

end IsingCompleteness
