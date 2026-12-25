-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPairTensor

/-!
# Bessel's inequality over the lattice points

The conditional expectations on far balls are almost orthogonal on functions with mean zero. So the square sum over the balls about the points `σ z` is bounded: the points are divided into `N²` classes, in one class the balls are far from each other.
-/

@[expose] public section

namespace IsingCompleteness.FPair
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter VelMain Emb
open Fin6 hiding vec

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Almost orthogonal projections -/

theorem almost_bessel {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq Z] (P : Z → H →L[ℂ] H) (E : H →L[ℂ] H) (G : Finset Z) (f : H) (e : Z → Z → ℝ)
    (hs : ∀ z x y, ⟪P z x, y⟫_ℂ = ⟪x, P z y⟫_ℂ) (hi : ∀ z x, P z (P z x) = P z x) (hE : ∀ z, E (P z f) = 0) (he : ∀ z w, 0 ≤ e z w) (hsym : ∀ z w, e z w = e w z)
    (h : ∀ z ∈ G, ∀ w ∈ G, z ≠ w → ‖(P z).comp (P w) - E‖ ≤ e z w) (hrow : ∀ z ∈ G, ∑ w ∈ G, (if z = w then 0 else e z w) ≤ 1) :
    ∑ z ∈ G, ‖P z f‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
  set a : Z → ℝ := fun z => ‖P z f‖ ^ 2 with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => by positivity
  set c : Z → Z → ℝ := fun z w => if z = w then 0 else e z w with hc
  have hc0 : ∀ z w, 0 ≤ c z w := fun z w => by simp only [hc]; split_ifs; exacts [le_rfl, he z w]
  have hcs : ∀ z w, c z w = c w z := fun z w => by
    simp only [hc]
    by_cases hzw : z = w
    · rw [ite_eq_left hzw, ite_eq_left hzw.symm]
    · rw [ite_eq_right hzw, ite_eq_right (Ne.symm hzw), hsym]
  set A := ∑ z ∈ G, a z with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun z _ => ha0 z
  set u := ∑ z ∈ G, P z f with hu
  -- the sum of the squares is one matrix element
  have h1 : A ≤ ‖f‖ * ‖u‖ := by
    have e1 : ⟪f, u⟫_ℂ = (A : ℂ) := by
      rw [hu, inner_sum, hA, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hi z f, ← hs, inner_self_cast]
    have e2 := norm_inner_le_norm (𝕜 := ℂ) f u
    rwa [e1, Complex.norm_real, Real.norm_of_nonneg hA0] at e2
  -- the pairs
  have h2 : ∀ z ∈ G, ∀ w ∈ G, (⟪P z f, P w f⟫_ℂ).re ≤ (if z = w then a z else 0) + (c z w * a z / 2 + c z w * a w / 2) := by
    intro z hz w hw
    by_cases hzw : z = w
    · subst hzw
      rw [ite_eq_left rfl, inner_self_cast, Complex.ofReal_re]
      have := mul_nonneg (hc0 z z) (ha0 z)
      simp only [ha] at this ⊢; linarith
    · rw [ite_eq_right hzw, zero_add]
      have e1 : ⟪P z f, P w f⟫_ℂ = ⟪P z f, ((P z).comp (P w) - E) (P w f)⟫_ℂ := by
        rw [_root_.sub_apply, hE, sub_zero, ContinuousLinearMap.comp_apply, hi, ← hs z (P z f), hi]
      have e2 : ‖⟪P z f, P w f⟫_ℂ‖ ≤ ‖P z f‖ * (c z w * ‖P w f‖) := by
        rw [e1]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ ?_ _) (norm_nonneg _))
        simp only [hc]; rw [ite_eq_right hzw]; exact h z hz w hw hzw
      refine (Complex.re_le_norm _).trans (e2.trans ?_)
      simp only [ha]
      nlinarith [mul_nonneg (hc0 z w) (sq_nonneg (‖P z f‖ - ‖P w f‖))]
  have h3 : ‖u‖ ^ 2 ≤ 2 * A := by
    have e1 : ‖u‖ ^ 2 = ∑ z ∈ G, ∑ w ∈ G, (⟪P z f, P w f⟫_ℂ).re := by
      have : ((‖u‖ ^ 2 : ℝ) : ℂ) = ∑ z ∈ G, ∑ w ∈ G, ⟪P z f, P w f⟫_ℂ := by
        rw [← inner_self_cast, hu, sum_inner]
        exact Finset.sum_congr rfl fun z _ => inner_sum _ _ _
      have h5 := congrArg Complex.re this
      rw [Complex.ofReal_re, Complex.re_sum] at h5
      rw [h5]
      exact Finset.sum_congr rfl fun z _ => Complex.re_sum _ _
    have e3 : ∑ z ∈ G, ∑ w ∈ G, c z w * a z / 2 ≤ A / 2 := by
      rw [hA, Finset.sum_div]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have := mul_le_mul_of_nonneg_right (hrow z hz) (ha0 z)
      rw [one_mul] at this
      linarith
    have e4 : ∑ z ∈ G, ∑ w ∈ G, c z w * a w / 2 ≤ A / 2 := by
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) e3
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by rw [hcs]
    have e5 : ∑ z ∈ G, ∑ w ∈ G, (if z = w then a z else 0) = A := by
      rw [hA]
      exact Finset.sum_congr rfl fun z hz => by rw [Finset.sum_ite_eq, ite_eq_left hz]
    rw [e1]
    refine (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => h2 z hz w hw).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [e5]
    linarith
  -- both together
  by_cases hA1 : A = 0
  · rw [hA1]; positivity
  have hA2 : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA1)
  have h4 : A ^ 2 ≤ ‖f‖ ^ 2 * (2 * A) := by
    calc A ^ 2 ≤ (‖f‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hA0 h1 2
      _ = ‖f‖ ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-! ### Far regions -/

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- **Far regions are almost independent**: the product of the conditional expectations is close to the mean. -/
theorem far_KK (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A A' : Set (ι × Plane)), d₀ ≤ s → Covered p A →
    (∀ x ∈ A, ∀ y ∈ A', x.1 = y.1 → s ≤ dist x.2 y.2) → ‖(S.KE ω A).comp (S.KE ω A') - S.KE ω ∅‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.ce_sites T hIn (T.m / 2) (Clus.m_half T).1 (Clus.m_half T).2
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A A' hs hA hd => ?_⟩
  unfold ScalingSequence.KE
  have b1 := (Emb.opBdd_EB (S := S) A).comp (Emb.opBdd_EB A')
  rw [Ultra.map_comp _ _ (Emb.opBdd_EB A) (Emb.opBdd_EB A'), ← Ultra.map_sub _ _ b1 (Emb.opBdd_EB _)]
  refine Ultra.norm_map_le _ (b1.sub (Emb.opBdd_EB _)) _ (hω ?_)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  obtain ⟨hR, h1⟩ := h k hk
  have hU : Clus.Patched (S.R k) p (onRow (S.R k) A) := by
    have := Clus.Covered.patched hR hA (fun _ => 0)
    rwa [Clus.shiftSites_zero] at this
  have hap : Clus.Apart (S.R k) s (onRow (S.R k) A) (onRow (S.R k) A') := Clus.apart_of_dist hR fun x hx y hy hxy => hd _ hx.2 _ hy.2 hxy
  have h2 := (h1 ι p s _ _ (onRow (S.R k) (∅ : Set (ι × Plane))) hs hU hap).2
  have e0 : onRow (S.R k) (∅ : Set (ι × Plane)) = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hz.2
  rw [e0, Set.union_empty, Set.union_empty, ← e0, ← Clus.EB_eq, ← Clus.EB_eq, ← Clus.EB_eq] at h2
  exact h2

end

/-! ### Lattice points -/

/-- The ball of radius `r` about the point `σ z`. -/
def bal (σ : ℝ) (z : ℤ × ℤ) (r : ℝ) : Set Plane := {x | dist x (σ * z.1, σ * z.2) ≤ r}

theorem covered_bal (σ : ℝ) (z : ℤ × ℤ) (r : ℝ) : Covered (Fib.cnt r) (prodReg fun _ : Unit => bal σ z r) := by
  obtain ⟨c, hc⟩ := Fib.covered_dsk r
  refine ⟨fun j => ((c j).1, (c j).2 + (σ * z.1, σ * z.2)), fun x hx => ?_⟩
  have h1 : dist x.2 (σ * z.1, σ * z.2) ≤ r := hx
  obtain ⟨j, h2, h3⟩ := hc (x.1, x.2 - (σ * z.1, σ * z.2)) (by
    change dist (x.2 - (σ * z.1, σ * z.2)) 0 ≤ r
    rwa [dist_zero_right, ← dist_eq_norm])
  refine ⟨j, h2, ?_⟩
  have e : dist x.2 ((c j).2 + (σ * z.1, σ * z.2)) = dist (x.2 - (σ * z.1, σ * z.2)) (c j).2 := by
    rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  exact e.le.trans h3

/-- The weights `2^{-|u₁| - |u₂|}`. -/
noncomputable def wgt (u : ℤ × ℤ) : ℝ := (1 / 2 : ℝ) ^ u.1.natAbs * (1 / 2 : ℝ) ^ u.2.natAbs

theorem wgt_nonneg (u : ℤ × ℤ) : 0 ≤ wgt u := by unfold wgt; positivity

theorem wgt_summable : Summable wgt := by
  have h1 : Summable fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact h1.mul_of_nonneg h1 (fun _ => by positivity) fun _ => by positivity

/-- Different points of one class. -/
theorem class_far {σ r : ℝ} {N : ℕ} (hσ : 0 < σ) (h4 : 4 * r ≤ σ * N) {z w : ℤ × ℤ} {u : ℤ × ℤ} (h1 : z.1 - w.1 = N * u.1) (h2 : z.2 - w.2 = N * u.2) (hne : z ≠ w) :
    1 ≤ u.1.natAbs + u.2.natAbs ∧ ∀ x ∈ bal σ z r, ∀ y ∈ bal σ w r, σ * N * (u.1.natAbs + u.2.natAbs : ℕ) / 4 ≤ dist x y := by
  have hu : 1 ≤ u.1.natAbs + u.2.natAbs := by
    by_contra h
    have h5 : u.1 = 0 := by omega
    have h6 : u.2 = 0 := by omega
    rw [h5, mul_zero] at h1
    rw [h6, mul_zero] at h2
    exact hne (Prod.ext (by omega) (by omega))
  refine ⟨hu, fun x hx y hy => ?_⟩
  have hx' : dist x (σ * z.1, σ * z.2) ≤ r := hx
  have hy' : dist y (σ * w.1, σ * w.2) ≤ r := hy
  have e1 : ∀ a b c : ℤ, a - b = N * c → dist (σ * a) (σ * b) = σ * N * (c.natAbs : ℝ) := fun a b c h => by
    have h5 : (a : ℝ) - b = N * c := by exact_mod_cast h
    rw [Real.dist_eq, ← mul_sub, h5, abs_mul, abs_mul, abs_of_pos hσ, Nat.abs_cast, mul_assoc, Nat.cast_natAbs, Int.cast_abs]
  have h7 : dist ((σ * z.1, σ * z.2) : ℝ × ℝ) (σ * w.1, σ * w.2) = max (σ * N * (u.1.natAbs : ℝ)) (σ * N * (u.2.natAbs : ℝ)) := by
    rw [Prod.dist_eq, e1 _ _ _ h1, e1 _ _ _ h2]
  have h8 := dist_triangle4 ((σ * z.1, σ * z.2) : ℝ × ℝ) x y (σ * w.1, σ * w.2)
  rw [dist_comm _ x] at h8
  have h9 := le_max_left (σ * N * (u.1.natAbs : ℝ)) (σ * N * (u.2.natAbs : ℝ))
  have h10 := le_max_right (σ * N * (u.1.natAbs : ℝ)) (σ * N * (u.2.natAbs : ℝ))
  have h12 : 0 ≤ σ * N := by positivity
  have h13 : σ * N ≤ max (σ * N * (u.1.natAbs : ℝ)) (σ * N * (u.2.natAbs : ℝ)) := by
    rcases (by omega : 1 ≤ u.1.natAbs ∨ 1 ≤ u.2.natAbs) with h | h
    · exact (le_mul_of_one_le_right h12 (by exact_mod_cast h)).trans h9
    · exact (le_mul_of_one_le_right h12 (by exact_mod_cast h)).trans h10
  rw [h7] at h8
  have h14 : σ * N * ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) = σ * N * (u.1.natAbs : ℝ) + σ * N * (u.2.natAbs : ℝ) := by push_cast; ring
  rw [h14]
  linarith

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- **Bessel's inequality over the lattice points**, for one factor. -/
theorem ball_bessel (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ (σ r : ℝ) (N : ℕ), 0 < σ → 1 ≤ N → x₀ ≤ σ * N → 0 ≤ r → 4 * r ≤ σ * N → ∀ (G : Finset (ℤ × ℤ)) (f : S.KK ω Unit),
    S.KE ω ∅ f = 0 → ∑ z ∈ G, ‖S.KE ω (prodReg fun _ : Unit => bal σ z r) f‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 * ‖f‖ ^ 2 := by
  classical
  obtain ⟨C, d₀, hC, hd₀, hfar⟩ := far_KK (ω := ω) T hIn hω
  have hm := T.m_pos
  set K := ∑' u, wgt u with hK
  have hK0 : 0 ≤ K := tsum_nonneg wgt_nonneg
  -- the threshold
  have ev1 : ∀ᶠ x : ℝ in atTop, C * (9 * (1 + x) ^ 2) * Real.exp (-(T.m / 16 * x)) * K ≤ 1 := by
    have h1 : Tendsto (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-(T.m / 16 * x))) atTop (nhds 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ((tendsto_const_mul_atTop_of_pos (show 0 < T.m / 16 by positivity)).2 (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
      have h3 := h2.const_mul (Real.exp (T.m / 16) * (T.m / 16)⁻¹ ^ 2)
      rw [mul_zero] at h3
      refine h3.congr fun x => ?_
      simp only [Function.comp_apply, id]
      have e : Real.exp (-(T.m / 16 * (1 + x))) = Real.exp (-(T.m / 16 * x)) * Real.exp (-(T.m / 16)) := by rw [← Real.exp_add]; congr 1; ring
      have e' : Real.exp (T.m / 16) * Real.exp (-(T.m / 16)) = 1 := by rw [← Real.exp_add]; simp
      rw [e]
      calc _ = (Real.exp (T.m / 16) * Real.exp (-(T.m / 16))) * ((T.m / 16)⁻¹ * (T.m / 16)) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(T.m / 16 * x))) := by ring
        _ = _ := by rw [e', inv_mul_cancel₀ (by positivity)]; ring
    have h4 := h1.const_mul (C * 9 * K)
    rw [mul_zero] at h4
    filter_upwards [h4.eventually (ge_mem_nhds one_pos)] with x hx
    calc _ = C * 9 * K * ((1 + x) ^ 2 * Real.exp (-(T.m / 16 * x))) := by ring
      _ ≤ 1 := hx
  have ev2 : ∀ᶠ x : ℝ in atTop, Real.exp (-(T.m / 16 * x)) ≤ 1 / 2 := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos (show 0 < T.m / 16 by positivity)).2 tendsto_id)
    exact h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨max (4 * d₀) x₁, by linarith [le_max_left (4 * d₀) x₁], fun σ r N hσ hN hx hr h4 G f hf => ?_⟩
  obtain ⟨n1, n2⟩ := hx₁ (σ * N) ((le_max_right _ _).trans hx)
  have hd : 4 * d₀ ≤ σ * N := (le_max_left _ _).trans hx
  set x := σ * N with hxdef
  have hx0 : 0 ≤ x := by positivity
  set q := Real.exp (-(T.m / 16 * x)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  haveI : NeZero N := ⟨by omega⟩
  let P : ℤ × ℤ → S.KK ω Unit →L[ℂ] S.KK ω Unit := fun z => S.KE ω (prodReg fun _ : Unit => bal σ z r)
  -- the vectors of one class
  let dif : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun z w => ((z.1 - w.1) / N, (z.2 - w.2) / N)
  let cl : ℤ × ℤ → ZMod N × ZMod N := fun z => ((z.1 : ZMod N), (z.2 : ZMod N))
  have hdif : ∀ z w, cl z = cl w → z.1 - w.1 = N * (dif z w).1 ∧ z.2 - w.2 = N * (dif z w).2 := fun z w h => by
    have h1 : ((z.1 : ℤ) : ZMod N) = (w.1 : ℤ) := congrArg Prod.fst h
    have h2 : ((z.2 : ℤ) : ZMod N) = (w.2 : ℤ) := congrArg Prod.snd h
    exact ⟨(Int.mul_ediv_cancel' ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm)).symm, (Int.mul_ediv_cancel' ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2.symm)).symm⟩
  set B := C * (9 * (1 + x) ^ 2) * q with hB
  have hB0 : 0 ≤ B := by positivity
  have hBK : B * K ≤ 1 := n1
  have hcnt : (Fib.cnt r : ℝ) ≤ 9 * (1 + x) ^ 2 := (Fib.cnt_le hr).trans (by gcongr; linarith)
  have hclass : ∀ c, ∑ z ∈ G.filter (fun z => cl z = c), ‖P z f‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
    intro c
    set Gc := G.filter (fun z => cl z = c) with hGc
    have hmem : ∀ z ∈ Gc, ∀ w ∈ Gc, cl z = cl w := fun z hz w hw => (Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hw).2.symm
    refine almost_bessel P (S.KE ω ∅) Gc f (fun z w => if cl z = cl w then B * wgt (dif z w) else 0) (fun z a b => KE_inner _ a b) (fun z a => KE_idem _ a) (fun z => ?_) (fun z w => ?_) (fun z w => ?_) (fun z hz w hw hzw => ?_) fun z hz => ?_
    · rw [← hf]; exact KE_left (Set.empty_subset _) f
    · split_ifs; exacts [mul_nonneg hB0 (wgt_nonneg _), le_rfl]
    · by_cases h : cl z = cl w
      · rw [ite_eq_left h, ite_eq_left h.symm]
        obtain ⟨a1, a2⟩ := hdif z w h
        obtain ⟨b1, b2⟩ := hdif w z h.symm
        have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
        have c1 : (dif w z).1 = -(dif z w).1 := mul_left_cancel₀ hN' (by rw [← b1, mul_neg, ← a1]; ring)
        have c2 : (dif w z).2 = -(dif z w).2 := mul_left_cancel₀ hN' (by rw [← b2, mul_neg, ← a2]; ring)
        unfold wgt
        rw [c1, c2, Int.natAbs_neg, Int.natAbs_neg]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · have h := hmem z hz w hw
      simp only [ite_eq_left h]
      obtain ⟨a1, a2⟩ := hdif z w h
      obtain ⟨b1, b2⟩ := class_far hσ h4 a1 a2 hzw
      set n := (dif z w).1.natAbs + (dif z w).2.natAbs with hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast b1
      have h5 := hfar Unit (Fib.cnt r) (x * n / 4) (prodReg fun _ : Unit => bal σ z r) (prodReg fun _ : Unit => bal σ w r) (by nlinarith) (covered_bal σ z r) fun a ha b hb _ => b2 a.2 ha b.2 hb
      refine h5.trans ?_
      have h6 : Real.exp (-(T.m / 2 * (x * n / 4))) = q ^ n * q ^ n := by
        rw [← pow_add, hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h7 : q ^ n ≤ q := pow_le_of_le_one hq0.le (n2.trans (by norm_num)) (by omega)
      have h8 : q ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hq0.le n2 n
      have h9 : (1 / 2 : ℝ) ^ n = wgt (dif z w) := by rw [hn, pow_add]; rfl
      rw [h6]
      calc C * (Fib.cnt r : ℝ) * (q ^ n * q ^ n) ≤ C * (9 * (1 + x) ^ 2) * (q * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = B * wgt (dif z w) := by rw [h9, hB]; ring
    · -- the row sums
      have h5 : ∀ w ∈ Gc, (if z = w then 0 else if cl z = cl w then B * wgt (dif z w) else 0) ≤ B * wgt (dif z w) := fun w _ => by
        have := mul_nonneg hB0 (wgt_nonneg (dif z w))
        split_ifs <;> first | exact this | exact le_rfl
      refine (Finset.sum_le_sum h5).trans ?_
      have hinj : Set.InjOn (dif z) (Gc : Set (ℤ × ℤ)) := fun w hw w' hw' h => by
        obtain ⟨a1, a2⟩ := hdif z w (hmem z hz w hw)
        obtain ⟨b1, b2⟩ := hdif z w' (hmem z hz w' hw')
        rw [h] at a1 a2
        exact Prod.ext (by omega) (by omega)
      rw [← Finset.mul_sum, ← Finset.sum_image (f := wgt) hinj]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hB0) hBK
      exact wgt_summable.sum_le_tsum _ fun u _ => wgt_nonneg u
  rw [← Finset.sum_fiberwise G cl]
  refine (Finset.sum_le_sum fun c _ => hclass c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast; ring

end

end IsingCompleteness.FPair
