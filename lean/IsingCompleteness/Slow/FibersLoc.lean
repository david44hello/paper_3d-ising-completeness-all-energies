-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FibersBoost
public import IsingCompleteness.Slow.FibersReg
public import IsingCompleteness.Proofs.Basics

/-!
# Lemma 6.1: the generators of the boosts act on localized vectors

A localized vector `v` of bounded energy is `e^{-H} g` with a localized `g`. It is cut into shells, and on every shell the boosts can be differentiated.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

lemma Loc.mono {c q q' : ℝ} {w : S.KK ω Unit} (h : Loc c q w) (hq : q ≤ q') : Loc c q' w :=
  ⟨h.1.trans hq, fun s hs => (h.2 s hs).trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)⟩

/-- The derivative of the boosts at every rapidity. -/
lemma boost_deriv_all {j : Fin 2} {u w : T.H} (h : HasDerivAt (fun η => T.boost j η u) w 0) (η₀ : ℝ) : HasDerivAt (fun η => T.boost j η u) (T.boost j η₀ w) η₀ := by
  have h2 : HasDerivAt (fun η => T.boost j η u) w (η₀ - η₀) := by rwa [sub_self]
  have h3 : HasDerivAt (fun η => T.boost j (η - η₀) u) w η₀ := h2.comp_sub_const η₀ η₀
  have h4 := ((T.boost j η₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt η₀ h3
  have e : (fun η => T.boost j η u) = fun η => T.boost j η₀ (T.boost j (η - η₀) u) := by
    funext η; rw [← T.boost_add, add_sub_cancel]
  rw [e]
  exact h4

/-- **Lemma 6.1 for the boosts.** -/
lemma loc_deriv (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (y : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ (j : Fin 2) (v : T.H) (q : ℝ),
    Loc c q (inj Em v) → Cut T y v → ∃ w, HasDerivAt (fun η => T.boost j η v) w 0 ∧ Loc c' (C * q) (inj Em w) ∧ Cut T (3 * y) w := by
  obtain ⟨Λ, b, F, hΛ, hb, hF, hF1⟩ := exists_exp_cutoff (m := T.m) (y := y) T.m_pos
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := funOf_loc (ω := ω) hIn.lattice hω (half_pos T.m_pos) hb hΛ hF hc
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := shell_boost Em hIn hω
  obtain ⟨C₃, hC₃, h3⟩ := pow_mul_exp_le 5 (half_pos hc₁)
  -- the weights of the shells
  let σ : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 3 * Real.exp (-(c₁ / 2 * Real.sqrt n))
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => by positivity
  have hσ : Summable σ := by
    have h4 : Summable fun n : ℕ => C₃ * (1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      exact (by simpa using this : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2).mul_left C₃
    refine Summable.of_nonneg_of_le hσ0 (fun n => ?_) h4
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc σ n * ((n : ℝ) + 1) ^ 2 = (1 + (n : ℝ)) ^ 5 * Real.exp (-(c₁ / 2 * Real.sqrt n)) := by simp only [σ]; ring
      _ ≤ C₃ := h3 n (Nat.cast_nonneg n)
  set S₀ := ∑' n, σ n with hS₀
  have hS₀0 : 0 ≤ S₀ := tsum_nonneg hσ0
  set K := 2 * C₂ * C₁ * (Real.exp (c₂ / 2) + Real.exp (c₁ / 2)) with hK
  have hK0 : 0 < K := by positivity
  set c' := min c₂ (c₁ / 4) with hc'
  have hc'0 : 0 < c' := lt_min hc₂ (by positivity)
  have hKge : 2 * C₂ * C₁ ≤ K := le_mul_of_one_le_right (by positivity) (by linarith [Real.one_le_exp (show 0 ≤ c₂ / 2 by positivity), Real.exp_pos (c₁ / 2)])
  refine ⟨K * (S₀ + 1), c', by positivity, hc'0, fun j v q hv hcut => ?_⟩
  have hq : 0 ≤ q := hv.nonneg
  -- `v = e^{-H} g`
  set g := funOf F (KH S ω) (inj Em v) with hg
  have hgl : Loc c₁ (C₁ * q) g := h1 q _ hv
  have hHg : KH S ω g = inj Em v := by
    rw [hg, ← inj_funOf Em (half_pos T.m_pos) hF, ← inj_heat, heat_inv (gevrey_ofEnergy hF) hF1 hcut]
  -- the shells
  let e : ℕ → S.KK ω Unit := fun n => if n = 0 then 0 else S.KE ω (dsk n) g
  have he0 : e 0 = 0 := rfl
  have hes : ∀ n : ℕ, e (n + 1) = S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) g := fun n => ite_eq_right (Nat.succ_ne_zero n)
  let d : ℕ → S.KK ω Unit := fun n => e (n + 1) - e n
  have hdE : ∀ n, S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) (d n) = d n := by
    intro n
    have h4 : S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) (e (n + 1)) = e (n + 1) := by rw [hes]; exact (KE_comp (subset_refl _) g).2
    have h5 : S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) (e n) = e n := by
      cases n with
      | zero => rw [he0, map_zero]
      | succ n => rw [hes]; exact (KE_comp (dsk_mono (by push_cast; linarith)) g).2
    change S.KE ω _ (e (n + 1) - e n) = e (n + 1) - e n
    rw [map_sub, h4, h5]
  have hdn : ∀ n, ‖d n‖ ≤ 2 * C₁ * q * Real.exp (-(c₁ * Real.sqrt n)) := by
    intro n
    cases n with
    | zero =>
      change ‖e 1 - e 0‖ ≤ _
      rw [he0, sub_zero, hes 0]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      calc _ ≤ ‖g‖ := KE_norm _ _
        _ ≤ C₁ * q := hgl.1
        _ ≤ _ := by nlinarith [mul_nonneg hC₁.le hq]
    | succ n =>
      change ‖e (n + 1 + 1) - e (n + 1)‖ ≤ _
      rw [hes, hes]
      have h4 := hgl.2 ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
      have h5 : ‖g - S.KE ω (dsk ((n + 1 + 1 : ℕ) : ℝ)) g‖ ≤ ‖g - S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) g‖ := KE_compl_mono (dsk_mono (by push_cast; linarith)) g
      calc _ = ‖(g - S.KE ω (dsk ((n + 1 : ℕ) : ℝ)) g) - (g - S.KE ω (dsk ((n + 1 + 1 : ℕ) : ℝ)) g)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h4 (h5.trans h4))
        _ = _ := by ring
  have hexph : ∀ n : ℕ, Real.exp (-(c₁ * Real.sqrt n)) = Real.exp (-(c₁ / 2 * Real.sqrt n)) * Real.exp (-(c₁ / 2 * Real.sqrt n)) := fun n => by
    rw [← Real.exp_add]; congr 1; ring
  have hexp1 : ∀ n : ℕ, Real.exp (-(c₁ / 2 * Real.sqrt n)) ≤ 1 := fun n => Real.exp_le_one_iff.2 (by have := Real.sqrt_nonneg (n : ℝ); nlinarith)
  have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  -- the shells against the weights
  have hdσ : ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * ‖d n‖ ≤ 2 * C₁ * q * σ n := fun n => by
    calc ((n : ℝ) + 1) ^ 3 * ‖d n‖ ≤ ((n : ℝ) + 1) ^ 3 * (2 * C₁ * q * (Real.exp (-(c₁ / 2 * Real.sqrt n)) * 1)) := by
          refine mul_le_mul_of_nonneg_left ((hdn n).trans ?_) (by positivity)
          rw [hexph]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp1 n) (Real.exp_pos _).le) (by positivity)
      _ = _ := by simp only [σ]; ring
  have hdσ' : ∀ n, ‖d n‖ ≤ 2 * C₁ * q * σ n := fun n => le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hn1 n))) (hdσ n)
  have hdsum : Summable d := Summable.of_norm_bounded (hσ.mul_left _) hdσ'
  have hdg : HasSum d g := by
    have h4 : Tendsto (fun N => ∑ n ∈ Finset.range N, d n) atTop (nhds g) := by
      have h5 : ∀ N, ∑ n ∈ Finset.range N, d n = e N := fun N => by rw [Finset.sum_range_sub, he0, sub_zero]
      simp only [h5]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h6 : Tendsto (fun N : ℕ => C₁ * q * Real.exp (-(c₁ * Real.sqrt N))) atTop (nhds 0) := by
        have h7 : Tendsto (fun N : ℕ => c₁ * Real.sqrt N) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h7).const_mul (C₁ * q)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h6
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [hes, norm_sub_rev]; exact hgl.2 _ (Nat.cast_nonneg _)
    rw [← tendsto_nhds_unique hdsum.hasSum.tendsto_sum_nat h4]; exact hdsum.hasSum
  -- the vectors `e^{-H} d n`
  have hu : ∀ n, ∃ u : T.H, inj Em u = KH S ω (d n) := by
    intro n
    obtain ⟨Q, -, hQ, -⟩ := lim_compact Em hIn hω (ι := Unit) 1 one_pos (dsk ((n + 1 : ℕ) : ℝ)) (by
      refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := ((n + 1 : ℕ) : ℝ))).subset ?_
      rintro _ ⟨x, hx, rfl⟩; exact hx)
    refine ⟨un T (Q (d n)), ?_⟩
    rw [inj_un, hQ, hdE]; rfl
  choose u hu using hu
  have hw : ∀ n, ∃ w, HasDerivAt (fun η => T.boost j η (u n)) w 0 ∧ ‖w‖ ≤ C₂ * ((n + 1 : ℕ) : ℝ) * ‖d n‖ ∧
      ∀ s : ℝ, 0 ≤ s → ‖inj Em w - S.KE ω (dsk (((n + 1 : ℕ) : ℝ) + s)) (inj Em w)‖ ≤ C₂ * ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(c₂ * s)) * ‖d n‖ := fun n =>
    h2 (n + 1) (by omega) j (d n) (u n) (hdE n) (hu n)
  choose w hw1 hw2 hw3 using hw
  have hwσ : ∀ n, ‖w n‖ ≤ 2 * C₂ * C₁ * q * σ n := fun n => by
    have h4 : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by push_cast; exact le_self_pow₀ (hn1 n) (by norm_num)
    calc ‖w n‖ ≤ C₂ * ((n + 1 : ℕ) : ℝ) * ‖d n‖ := hw2 n
      _ ≤ C₂ * ((n : ℝ) + 1) ^ 3 * ‖d n‖ := by gcongr
      _ = C₂ * (((n : ℝ) + 1) ^ 3 * ‖d n‖) := by ring
      _ ≤ C₂ * (2 * C₁ * q * σ n) := mul_le_mul_of_nonneg_left (hdσ n) hC₂.le
      _ = _ := by ring
  have hwsum : Summable w := Summable.of_norm_bounded (hσ.mul_left _) hwσ
  -- the sum of the vectors
  have husum : Summable u := by
    refine Summable.of_norm_bounded (g := fun n => ‖KH S ω‖ * (2 * C₁ * q * σ n)) ((hσ.mul_left _).mul_left _) fun n => ?_
    rw [← (inj Em).norm_map, hu]
    exact ((KH S ω).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdσ' n) (norm_nonneg _))
  have huv : ∑' n, u n = v := by
    have h4 : HasSum (fun n => inj Em (u n)) (inj Em (∑' n, u n)) := (inj Em).toContinuousLinearMap.hasSum husum.hasSum
    have h5 : HasSum (fun n => inj Em (u n)) (inj Em v) := by simp only [hu]; rw [← hHg]; exact (KH S ω).hasSum hdg
    exact (inj Em).injective (h4.unique h5)
  have hder : HasDerivAt (fun η => T.boost j η v) (∑' n, w n) 0 := by
    have h4 := hasDerivAt_tsum (𝕜 := ℝ) (g := fun n η => T.boost j η (u n)) (g' := fun n η => T.boost j η (w n)) (u := fun n => 2 * C₂ * C₁ * q * σ n) (y₀ := 0) (hσ.mul_left _)
      (fun n η => boost_deriv_all (hw1 n) η) (fun n η => by rw [T.boost_norm]; exact hwσ n) (by simpa [T.boost_zero] using husum) 0
    have h5 : (fun η => ∑' n, T.boost j η (u n)) = fun η => T.boost j η v := by
      funext η; rw [← (T.boost j η).map_tsum husum, huv]
    rw [h5] at h4
    simpa [T.boost_zero] using h4
  refine ⟨_, hder, ⟨?_, fun s hs => ?_⟩, cut_deriv hcut hder⟩
  · rw [LinearIsometry.norm_map]
    calc ‖∑' n, w n‖ ≤ ∑' n, 2 * C₂ * C₁ * q * σ n := tsum_of_norm_bounded (hσ.mul_left _).hasSum hwσ
      _ = 2 * C₂ * C₁ * q * S₀ := tsum_mul_left
      _ ≤ K * q * (S₀ + 1) := by gcongr; linarith
      _ = _ := by ring
  · -- every shell stays localized
    have hterm : ∀ n, ‖inj Em (w n) - S.KE ω (dsk s) (inj Em (w n))‖ ≤ K * q * Real.exp (-(c' * Real.sqrt s)) * σ n := by
      intro n
      have hsqrt := Real.sqrt_nonneg s
      by_cases hns : ((n + 1 : ℕ) : ℝ) ≤ s / 2
      · have h4 := hw3 n (s - ((n + 1 : ℕ) : ℝ)) (by linarith)
        rw [add_sub_cancel] at h4
        have h5 : Real.exp (-(c₂ * (s - ((n + 1 : ℕ) : ℝ)))) ≤ Real.exp (c₂ / 2) * Real.exp (-(c' * Real.sqrt s)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h6 : Real.sqrt s ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (Real.sqrt s - 1), Real.sq_sqrt hs]
          have h7 : c' * Real.sqrt s ≤ c₂ * Real.sqrt s := mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt
          nlinarith
        calc _ ≤ C₂ * ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(c₂ * (s - ((n + 1 : ℕ) : ℝ)))) * ‖d n‖ := h4
          _ = C₂ * Real.exp (-(c₂ * (s - ((n + 1 : ℕ) : ℝ)))) * (((n : ℝ) + 1) ^ 3 * ‖d n‖) := by push_cast; ring
          _ ≤ C₂ * (Real.exp (c₂ / 2) * Real.exp (-(c' * Real.sqrt s))) * (2 * C₁ * q * σ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h5 hC₂.le) (hdσ n) (by positivity) (by positivity)
          _ = 2 * C₂ * C₁ * Real.exp (c₂ / 2) * (q * Real.exp (-(c' * Real.sqrt s)) * σ n) := by ring
          _ ≤ K * (q * Real.exp (-(c' * Real.sqrt s)) * σ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hσ0 n))
            rw [hK]; exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (c₁ / 2)]) (by positivity)
          _ = _ := by ring
      · have h5 : Real.exp (-(c₁ / 2 * Real.sqrt n)) ≤ Real.exp (c₁ / 2) * Real.exp (-(c' * Real.sqrt s)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h6 : Real.sqrt s ≤ 2 * Real.sqrt n + 2 := by
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            have h7 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
            have h8 : s < 2 * ((n : ℝ) + 1) := by have := not_le.1 hns; push_cast at this; linarith
            nlinarith [Real.sqrt_nonneg (n : ℝ)]
          have h7 : c' * Real.sqrt s ≤ c₁ / 4 * Real.sqrt s := mul_le_mul_of_nonneg_right (min_le_right _ _) hsqrt
          nlinarith
        have h4 : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by push_cast; exact le_self_pow₀ (hn1 n) (by norm_num)
        calc _ ≤ ‖w n‖ := (KE_compl_norm _ _).trans (LinearIsometry.norm_map _ _).le
          _ ≤ C₂ * ((n + 1 : ℕ) : ℝ) * ‖d n‖ := hw2 n
          _ ≤ C₂ * ((n : ℝ) + 1) ^ 3 * (2 * C₁ * q * (Real.exp (-(c₁ / 2 * Real.sqrt n)) * (Real.exp (c₁ / 2) * Real.exp (-(c' * Real.sqrt s))))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h4 hC₂.le) ((hdn n).trans ?_) (norm_nonneg _) (by positivity)
            rw [hexph]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) (by positivity)
          _ = 2 * C₂ * C₁ * Real.exp (c₁ / 2) * (q * Real.exp (-(c' * Real.sqrt s)) * σ n) := by simp only [σ]; ring
          _ ≤ K * (q * Real.exp (-(c' * Real.sqrt s)) * σ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hσ0 n))
            rw [hK]; exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (c₂ / 2)]) (by positivity)
          _ = _ := by ring
    let L : T.H →L[ℂ] S.KK ω Unit := (ContinuousLinearMap.id ℂ _ - S.KE ω (dsk s)).comp (inj Em).toContinuousLinearMap
    have hL : HasSum (fun n => inj Em (w n) - S.KE ω (dsk s) (inj Em (w n))) (inj Em (∑' n, w n) - S.KE ω (dsk s) (inj Em (∑' n, w n))) := L.hasSum hwsum.hasSum
    rw [← hL.tsum_eq]
    calc _ ≤ ∑' n, K * q * Real.exp (-(c' * Real.sqrt s)) * σ n := tsum_of_norm_bounded (hσ.mul_left _).hasSum hterm
      _ = K * q * Real.exp (-(c' * Real.sqrt s)) * S₀ := tsum_mul_left
      _ ≤ K * q * Real.exp (-(c' * Real.sqrt s)) * (S₀ + 1) := by gcongr; linarith
      _ = _ := by ring

/-- The operators from the ultraproduct whose values are localized, of bounded energy and orthogonal to the vacuum. -/
def Good : Set (S.KK ω Unit →L[ℂ] T.H) := {C | ∃ y c q : ℝ, 0 < c ∧ 0 ≤ q ∧ ∀ f, Loc c (q * ‖f‖) (inj Em (C f)) ∧ Cut T y (C f)}

/-- **The boosts can be differentiated any number of times on localized vectors.** -/
lemma good_smooth (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : BoostSmooth (Good Em) := by
  rintro A ⟨y, c, q, hc, hq, hA⟩ j
  obtain ⟨C, c', hC, hc', h⟩ := loc_deriv Em hIn hω y hc
  choose w hw1 hw2 hw3 using fun f => h j (A f) (q * ‖f‖) (hA f).1 (hA f).2
  have hadd : ∀ f f', w (f + f') = w f + w f' := fun f f' => by
    have h1 := (hw1 f).add (hw1 f')
    refine (hw1 (f + f')).unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_))
    simp [map_add]
  have hsmul : ∀ (r : ℂ) f, w (r • f) = r • w f := fun r f => by
    have h1 := (hw1 f).const_smul r
    refine (hw1 (r • f)).unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_))
    simp [map_smul]
  let A' : S.KK ω Unit →L[ℂ] T.H := LinearMap.mkContinuous ⟨⟨w, hadd⟩, hsmul⟩ (C * q) fun f => by
    have := (hw2 f).1
    rw [LinearIsometry.norm_map] at this
    calc ‖w f‖ ≤ C * (q * ‖f‖) := this
      _ = _ := by ring
  refine ⟨A', ⟨3 * y, c', C * q, hc', by positivity, fun f => ⟨?_, hw3 f⟩⟩, hw1⟩
  have := hw2 f
  rw [← mul_assoc] at this
  exact this

/-- **The operator `φ(H) E_B`** with values in the limit theory. -/
lemma exists_cluster (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {φ : ℝ → ℝ} {Λ a b : ℝ} (ha : 0 < a) (hφ : φ ∈ Gevrey Λ a b) (ρ : ℝ) :
    ∃ A : S.KK ω Unit →L[ℂ] T.H, IsCompactOperator A ∧ (∀ f, inj Em (A f) = funOf φ (KH S ω) (S.KE ω (dsk ρ) f)) ∧ A ∈ Good Em ∧ ∀ f, Cut T b (A f) := by
  obtain ⟨Q, hQc, hQ, -⟩ := lim_compact Em hIn hω (ι := Unit) 1 one_pos (dsk ρ) (by
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := ρ)).subset ?_
    rintro _ ⟨x, hx, rfl⟩; exact hx)
  set G : ℝ → ℝ := fun x => Real.exp x * φ x with hG
  have hGc : Continuous G := Real.continuous_exp.mul hφ.1.continuous
  have hGs : tsupport G ⊆ Set.Icc a b := (tsupport_mul_subset_right (f := Real.exp) (g := φ)).trans hφ.2.1
  have hG0 : ∀ x, x ∉ Set.Icc a b → G x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hGs h)
  have hGe : Continuous (ofEnergy G) := ofEnergy_continuous hGc (b := b) fun x hx => hG0 x fun h => absurd h.2 (not_le.2 hx)
  set B := funOf G (T.heat 1) with hB
  have hBs : ∀ v w : T.H, ⟪v, B w⟫_ℂ = ⟪B v, w⟫_ℂ := fun v w => by
    have h : IsSelfAdjoint B := cfc_predicate _ _
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 h]
  -- `B` vanishes on vectors without energies in `[a, b]`
  have hB0 : ∀ v : T.H, (∀ᵐ k ∂(T.spec v), k.2.2 ∉ Set.Icc a b) → B v = 0 := fun v hv => by
    have h1 := norm_cfc_sq hGe v
    have h2 : ∫ k, ofEnergy G (Real.exp (-k.2.2)) ^ 2 ∂(T.spec v) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv] with k hk
      unfold ofEnergy
      rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, hG0 _ hk]; simp
    rw [h2] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  have hcut : ∀ z, Cut T b (B z) := by
    intro z
    constructor
    · rw [hBs, hB0 T.vac, inner_zero_left]
      filter_upwards [Basics.spec_vac_energy_eq_zero (T := T)] with k hk
      rw [hk]; exact fun h => absurd h.1 (not_le.2 ha)
    · have hm := measurableSet_high b
      refine HR.spec_eq_zero T hm ?_
      set e := T.E {k : Vec3 | b < k.2.2} (B z) with he
      have hEe : T.E {k : Vec3 | b < k.2.2} e = e := by rw [he, ← T.E_inter _ _ hm hm, Set.inter_self]
      have h1 : T.spec e {k : Vec3 | b < k.2.2}ᶜ = 0 := HR.spec_null_of_fix T hm hEe disjoint_compl_right
      have h2 : B e = 0 := hB0 e (by
        have h3 : ∀ᵐ k ∂(T.spec e), b < k.2.2 := by rw [ae_iff]; exact h1
        filter_upwards [h3] with k hk using fun h => absurd h.2 (not_le.2 hk))
      have h3 : ⟪e, e⟫_ℂ = 0 := by
        conv_lhs => rw [he, T.E_symm _ hm, ← he, hEe, ← inner_conj_symm, hBs, h2, inner_zero_left, map_zero]
      exact inner_self_eq_zero.1 h3
  let A : S.KK ω Unit →L[ℂ] T.H := B.comp ((un T).toLinearIsometry.toContinuousLinearMap.comp Q)
  have hA : ∀ f, inj Em (A f) = funOf φ (KH S ω) (S.KE ω (dsk ρ) f) := by
    intro f
    have h1 : B (un T (Q f)) = un T (funOf G (T.stepH Unit) (Q f)) := (un_funOf hGe _).symm
    change inj Em (B (un T (Q f))) = _
    rw [h1, inj_un, Em.emb_fun Unit G _ hGc (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport G).trans hGs)) (hGs.trans fun x hx => lt_of_lt_of_le ha hx.1), hQ]
    have h2 := (funOf_exp (funOf_KH (ω := ω) hIn.lattice hω hGe).1 (F := φ) hGe fun x => rfl).2
    exact congrArg (fun L => L (S.KE ω (dsk ρ) f)) h2
  refine ⟨A, (hQc.clm_comp _).clm_comp _, hA, ?_, fun f => hcut _⟩
  obtain ⟨C, c', hC, hc', h⟩ := funOf_loc (ω := ω) hIn.lattice hω (Λ := max 1 |Λ|) (a := a) (b := max b (a + 1)) ha (lt_of_lt_of_le (by linarith) (le_max_right _ _)) (le_max_left _ _)
    (gevrey_mono (le_max_right _ _) le_rfl (le_max_left _ _) hφ) one_pos
  refine ⟨b, c', C * Real.exp (Real.sqrt ρ), hc', by positivity, fun f => ⟨?_, hcut _⟩⟩
  rw [hA]
  refine (h _ _ (loc_of_ball (ρ := ρ) (S.KE ω (dsk ρ) f) (KE_comp (subset_refl _) f).1)).mono ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (KE_norm _ _) (Real.exp_pos _).le) hC.le

end

end IsingCompleteness.Fib
