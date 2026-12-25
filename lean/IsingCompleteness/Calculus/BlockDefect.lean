-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockTame

/-!
# Small motions almost commute on localized vectors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

/-! ### The parameters are of second order -/

/-- An analytic function on a product that vanishes on both axes is of second order. -/
theorem second_order {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} (hf : AnalyticAt ℝ f 0) (h1 : ∀ p, f (p, 0) = 0)
    (h2 : ∀ q, f (0, q) = 0) : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ x, ‖x‖ ≤ ρ → |f x| ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have hO := hp.isBigO_sub_partialSum_pow 2
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hC
  let ℓ : E × F → ℝ := fun y => p 1 fun _ => y
  have hps : ∀ y, p.partialSum 2 y = p 0 (fun _ => y) + ℓ y := fun y => by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
  have hp0 : ∀ y, p 0 (fun _ => y) = 0 := fun y => by
    have h3 := hp.coeff_zero fun _ => y
    rw [h3]; exact h1 0
  have hadd : ∀ y y', ℓ (y + y') = ℓ y + ℓ y' := fun y y' => by
    have h3 := (p 1).map_update_add (fun _ => (0 : E × F)) 0 y y'
    have h4 : ∀ v : E × F, Function.update (fun _ : Fin 1 => (0 : E × F)) 0 v = fun _ => v := fun v => by
      funext i; rw [Subsingleton.elim i 0, Function.update_self]
    rwa [h4, h4, h4] at h3
  have hsmul : ∀ (c : ℝ) y, ℓ (c • y) = c * ℓ y := fun c y => by
    have h3 := (p 1).map_update_smul (fun _ => (0 : E × F)) 0 c y
    have h4 : ∀ v : E × F, Function.update (fun _ : Fin 1 => (0 : E × F)) 0 v = fun _ => v := fun v => by
      funext i; rw [Subsingleton.elim i 0, Function.update_self]
    rwa [h4, h4] at h3
  have hb : ∀ x, ‖x‖ < ρ → |f x - ℓ x| ≤ |C| * ‖x‖ ^ 2 := fun x hx => by
    have h3 := hball (y := x) (by rwa [dist_zero_right])
    rw [zero_add, hps, hp0, zero_add, Real.norm_eq_abs, norm_pow, norm_norm] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  -- the linear part vanishes on both axes
  have hax : ∀ v : E × F, (∀ t : ℝ, f (t • v) = 0) → ℓ v = 0 := fun v hv => by
    by_contra h0
    have h3 : 0 < |ℓ v| := abs_pos.2 h0
    set t := min (ρ / (2 * (1 + ‖v‖))) (|ℓ v| / (2 * (1 + |C| * ‖v‖ ^ 2))) with ht
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have h4 : ‖t • v‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h5 : t ≤ ρ / (2 * (1 + ‖v‖)) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg v]
    have h6 := hb _ h4
    rw [hv, zero_sub, abs_neg, hsmul, abs_mul, abs_of_pos ht0, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at h6
    have h7 : t ≤ |ℓ v| / (2 * (1 + |C| * ‖v‖ ^ 2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h7
    have h8 : |ℓ v| ≤ |C| * (t * ‖v‖ ^ 2) := by
      have h9 : t * |ℓ v| ≤ t * (|C| * (t * ‖v‖ ^ 2)) := h6.trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h9 ht0
    nlinarith [abs_nonneg C, sq_nonneg ‖v‖]
  have hℓ : ∀ x, ℓ x = 0 := fun x => by
    have h3 : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [h3, hadd, hax (x.1, 0) fun t => by rw [Prod.smul_mk, smul_zero]; exact h1 _, hax (0, x.2) fun t => by rw [Prod.smul_mk, smul_zero]; exact h2 _, add_zero]
  refine ⟨|C|, ρ / 2, abs_nonneg _, by linarith, fun x hx => ?_⟩
  have h3 := hb x (by linarith)
  rwa [hℓ, sub_zero] at h3

theorem rr_second : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ x, ‖x‖ ≤ ρ → ∀ κ, |rr x κ| ≤ C * ‖x‖ ^ 2 := by
  choose C ρ hC hρ h using fun κ : Fin 6 => second_order (rr_analytic κ) (fun p => by rw [rr_left]; rfl) fun q => by rw [rr_right]; rfl
  refine ⟨∑ κ, C κ, Finset.univ.inf' Finset.univ_nonempty ρ, Finset.sum_nonneg fun κ _ => hC κ, (Finset.lt_inf'_iff _).2 fun κ _ => hρ κ, fun x hx κ => ?_⟩
  refine (h κ x (hx.trans (Finset.inf'_le _ (Finset.mem_univ κ)))).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact Finset.single_le_sum (fun κ _ => hC κ) (Finset.mem_univ κ)

/-! ### Tame vectors -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **Localized vectors are tame**, for all six groups and all vectors of the orbit. -/
theorem orb_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) : ∃ C₁ ≥ 1, ∀ (s₀ : ℝ), 0 < s₀ → ∀ (n₁ N kmax : ℕ), ∃ C B L₀ : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L ≥ L₀, Big Y₀ (C₁ * s₀) L ∧ ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (z : ν → Plane) (ε : ℝ) (x : T.HH ν),
    Fintype.card ν ≤ n₁ → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ν) (Set.Iic Y₀) x → OnReg Em (balls z fun _ => s₀ * L) ε x →
      ∀ k ≤ kmax, ∀ y, Orb z L (sm L) x k y → ∀ j : ν × Fin 6, ‖y - smo (VV T Y₀ (C₁ * s₀) L z j) 0 y‖ ≤ C * (L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε) := by
  have hm := T.m_pos
  have hY0 : 0 < Y₀ := by linarith
  obtain ⟨C₁, hC₁, hcen⟩ := orb_centre Em hIn hω Y₀ hY₀
  refine ⟨C₁, hC₁, fun s₀ hs₀ n₁ N kmax => ?_⟩
  set n := 2000 * N with hn
  obtain ⟨C, B, L₁, hC, hB, hcen'⟩ := hcen s₀ hs₀ n₁ N (kmax + 4 * (n + 1))
  obtain ⟨c, hc, horb⟩ := orb_loc Em hIn hω Y₀ hY0 n₁
  obtain ⟨L₂, horb'⟩ := horb kmax
  have hCb : 0 < C₁ * s₀ := by positivity
  have ev1 : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ s₀ * L := by
    have h1 : Tendsto (fun L : ℝ => L ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop s₀⁻¹, eventually_gt_atTop 0] with L h2 hL
    have h3 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL]; norm_num
    have h4 : 1 ≤ s₀ * L ^ (1 / 2 : ℝ) := by rw [inv_le_iff_one_le_mul₀ hs₀] at h2; linarith
    calc L ^ (1 / 2 : ℝ) ≤ (s₀ * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) h4
      _ = s₀ * L := by rw [mul_assoc, h3]
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 * (s₀ * L) ≤ L ^ (1 + 2 * (1 / 1000) : ℝ) := by
    have h1 : Tendsto (fun L : ℝ => L ^ (2 * (1 / 1000) : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop (2 * s₀), eventually_gt_atTop 0] with L h2 hL
    rw [Real.rpow_add hL, Real.rpow_one]
    nlinarith
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((ev1.and ev2).and (big_ev Y₀ (C₁ * s₀) hY0 hCb))
  have hcG0 := cG_nonneg 0
  have hcG1 := cG_nonneg 1
  set Q := 36 * cG 1 * (C₁ * s₀) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C' := (1 + cG 0) * 10 ^ n * (Q ^ n + 12 ^ n * (1 + Q) ^ n * C) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C + C', B, max (max L₁ L₂) L₃, by positivity, hB, fun L hL => ?_⟩
  obtain ⟨⟨hρ, hρ2⟩, hbig⟩ := hL₃ L ((le_max_right _ _).trans hL)
  refine ⟨hbig, fun ν _ _ z ε x hν hε hx hE hreg k hk y hy j => ?_⟩
  have hL1 : 1 ≤ L := hbig.one
  have hL0 : 0 < L := by linarith
  obtain ⟨-, i2, -⟩ := horb' L (((le_max_right _ _).trans (le_max_left _ _)).trans hL) ν z (s₀ * L) ε x hν hρ hρ2 hε hx hE hreg k hk y hy
  set e := C * (L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε) with he
  have he0 : 0 ≤ e := by positivity
  have hbase := hcen' L (((le_max_left _ _).trans (le_max_left _ _)).trans hL) ν z ε x hν hε hx hE hreg
  have hrest : 0 ≤ L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε := by positivity
  obtain ⟨i, κ⟩ := j
  by_cases h3 : κ.1 < 3
  · have h4 := trans_tail T (Y := 2 * Y₀) (by linarith) z i κ h3 i2
    have h5 : VV T Y₀ (C₁ * s₀) L z (i, κ) = spd (elF T z (i, κ)) (4 * (2 * Y₀))⁻¹ := by
      unfold VV; congr 1; rw [lev, ite_eq_left h3]; congr 1; ring
    rw [h5, h4, sub_self, norm_zero]; positivity
  by_cases h5 : κ.1 < 5
  · have h6 := hbase k (by omega) y hy i κ (by omega)
    have h7 : VV T Y₀ (C₁ * s₀) L z (i, κ) = spd (elF T z (i, κ)) (C₁ * s₀ * L)⁻¹ := by
      unfold VV; congr 1; rw [lev, ite_eq_right h3, ite_eq_left h5]
    rw [h7]
    exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) hrest)
  · have hκ : κ = 5 := by omega
    subst hκ
    set β := L ^ (-(998 / 1000) : ℝ) / 4 with hβ
    set θ₁ := L ^ (-(3997 / 2000) : ℝ) with hθ₁
    have hβ0 : 0 < β := by have := Real.rpow_pos_of_pos hL0 (-(998 / 1000) : ℝ); positivity
    have hθ0 : 0 ≤ θ₁ := Real.rpow_nonneg hL0.le _
    have hτ1 : 1 ≤ tauL L := Real.one_le_rpow hL1 (by norm_num)
    have hθβ : θ₁ ≤ β / 4 := (le_mul_of_one_le_left hθ0 hτ1).trans hbig.ro
    have h7 : VV T Y₀ (C₁ * s₀) L z (i, 5) = spd (elF T z (i, 5)) θ₁ := by
      unfold VV; congr 1
    have hM : 0 < C₁ * s₀ * L := by positivity
    have h8 := orb_tameB (T := T) hbig i (M := C₁ * s₀ * L) (e := e) (kmax + 4 * (n + 1)) (fun k hk y hy κ hκ => hbase k hk y hy i κ hκ) (n + 1) k y (by omega) hy
    have h9 := rot_tail hβ0 hbig.be hM hθ0 hθβ (Or.inl rfl) (fun θ hθ => Or.inr ⟨θ, hθ, rfl⟩) n he0 h8
    rw [h7]
    refine h9.trans ?_
    have h10 : 9 * cG 1 * (θ₁ / β * (C₁ * s₀ * L)) = Q * L ^ (-(1 / 2000) : ℝ) := by
      have h11 : θ₁ / β * L = 4 * L ^ (-(1 / 2000) : ℝ) := by
        have h12 : (-(1 / 2000) : ℝ) = -(3997 / 2000) - -(998 / 1000) + 1 := by norm_num
        rw [h12, Real.rpow_add hL0, Real.rpow_sub hL0, Real.rpow_one, hβ, hθ₁]; field_simp
      calc _ = 9 * cG 1 * (C₁ * s₀) * (θ₁ / β * L) := by ring
        _ = _ := by rw [h11, hQ]; ring
    have h13 : L ^ (-(1 / 2000) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have h14 : 0 ≤ L ^ (-(1 / 2000) : ℝ) := Real.rpow_nonneg hL0.le _
    have h15 : (L ^ (-(1 / 2000) : ℝ)) ^ n = L ^ (-(N : ℝ)) := by
      rw [← Real.rpow_mul_natCast hL0.le]; congr 1; rw [hn]; push_cast; ring
    rw [h10, hy.norm, mul_pow, h15]
    have h16 : (1 + Q * L ^ (-(1 / 2000) : ℝ)) ^ n ≤ (1 + Q) ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have h17 : L ^ (-(N : ℝ)) * ‖x‖ ≤ L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε := le_add_of_nonneg_right (by positivity)
    calc (1 + cG 0) * 10 ^ n * (Q ^ n * L ^ (-(N : ℝ)) * ‖x‖ + 12 ^ n * (1 + Q * L ^ (-(1 / 2000) : ℝ)) ^ n * e)
        ≤ (1 + cG 0) * 10 ^ n * (Q ^ n * (L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε) + 12 ^ n * (1 + Q) ^ n * e) := by
          have h18 := mul_le_mul_of_nonneg_left h17 (pow_nonneg hQ0 n)
          rw [mul_assoc (Q ^ n)]
          gcongr
      _ = C' * (L ^ (-(N : ℝ)) * ‖x‖ + Real.exp (B * L ^ (1 / 25 : ℝ)) * ε) := by rw [hC', he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hrest

theorem lev_pos {Y₀ Cb L : ℝ} (hY : 0 < Y₀) (hC : 0 < Cb) (hL : 0 < L) (κ : Fin 6) : 0 < lev Y₀ Cb L κ := by
  unfold lev; split_ifs <;> positivity

/-- The ordered products, in units of the levels. -/
theorem prodV_lev {ν : Type} [Fintype ν] [DecidableEq ν] {Y₀ Cb L : ℝ} (hY : 0 < Y₀) (hC : 0 < Cb) (hL : 0 < L) (z : ν → Plane) (r : ν × Fin 6 → ℝ) (l : List (ν × Fin 6)) :
    prodV (elF T z) r l = prodV (VV T Y₀ Cb L z) (fun j => r j / lev Y₀ Cb L j.2) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [prodV, prodV, ih]
    congr 1
    change _ = (elF T z j).op (lev Y₀ Cb L j.2 * (r j / lev Y₀ Cb L j.2))
    rw [mul_div_cancel₀ _ (lev_pos hY hC hL j.2).ne']

/-- The parameters of a product of two motions, in units of the levels. -/
noncomputable def parR (Y₀ Cb L : ℝ) {n : ℕ} (a b : Fin n → Par) (j : Fin n × Fin 6) : ℝ :=
  (if j.2.1 < 3 then L * rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2 else rr (L⁻¹ • a j.1, L⁻¹ • b j.1) j.2) / lev Y₀ Cb L j.2

/-- **The product of two motions of all clusters**, in units of the levels, and the size of the parameters. -/
theorem expoN_two (Y₀ Cb : ℝ) (hY : 0 < Y₀) (hC : 0 < Cb) : ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (S : ScalingSequence) (T : ScalingLimit S) (n : ℕ) (z : Fin n → Plane) (a b : Fin n → Par), ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → ‖b‖ ≤ L ^ (1 / 1000 : ℝ) →
    (∀ x, T.expoN z L a (T.expoN z L b x) = T.expoN z L (a + b) (prodV (VV T Y₀ Cb L z) (parR Y₀ Cb L a b) ((List.finRange n).flatMap six) x)) ∧
      ∀ j, |parR Y₀ Cb L a b j| ≤ C * (L ^ (-(3 / 2000) : ℝ) * (max ‖a‖ ‖b‖) ^ 2) := by
  obtain ⟨ρ, hρ, hfac⟩ := expoN_factor
  obtain ⟨C, ρ', hC0, hρ', hsec⟩ := rr_second
  have ev : ∀ᶠ L : ℝ in atTop, L⁻¹ * L ^ (1 / 1000 : ℝ) ≤ min ρ ρ' := by
    have h1 : Tendsto (fun L : ℝ => L ^ (-(999 / 1000) : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
    filter_upwards [h1.eventually_le_const (lt_min hρ hρ'), eventually_gt_atTop 0] with L h2 hL
    have e : L⁻¹ * L ^ (1 / 1000 : ℝ) = L ^ (-(999 / 1000) : ℝ) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; norm_num
    rw [e]; exact h2
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ev
  refine ⟨C * (8 * Y₀ + Cb + 1), max L₁ 1, by positivity, fun L hL S T n z a b ha hb => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h1 := hL₁ L ((le_max_left _ _).trans hL)
  have hsm : ∀ a : Fin n → Par, ‖a‖ ≤ L ^ (1 / 1000 : ℝ) → ‖L⁻¹ • a‖ ≤ min ρ ρ' := fun a ha => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le]
    exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hL0.le)).trans h1
  refine ⟨fun x => ?_, fun j => ?_⟩
  · rw [hfac S T n z L a b hL0 ((hsm a ha).trans (min_le_left _ _)) ((hsm b hb).trans (min_le_left _ _)) x, prodV_lev hY hC hL0]
    rfl
  · obtain ⟨i, κ⟩ := j
    set M := max ‖a‖ ‖b‖ with hM
    have hM0 : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
    have h2 : ‖(L⁻¹ • a i, L⁻¹ • b i)‖ ≤ L⁻¹ * M := by
      rw [Prod.norm_def, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le]
      exact max_le (mul_le_mul_of_nonneg_left ((norm_le_pi_norm a i).trans (le_max_left _ _)) (inv_nonneg.2 hL0.le))
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm b i).trans (le_max_right _ _)) (inv_nonneg.2 hL0.le))
    have h3 : ‖(L⁻¹ • a i, L⁻¹ • b i)‖ ≤ ρ' := by
      rw [Prod.norm_def]
      exact max_le ((norm_le_pi_norm (L⁻¹ • a) i).trans ((hsm a ha).trans (min_le_right _ _))) ((norm_le_pi_norm (L⁻¹ • b) i).trans ((hsm b hb).trans (min_le_right _ _)))
    have h4 : |rr (L⁻¹ • a i, L⁻¹ • b i) κ| ≤ C * (L ^ (-2 : ℝ) * M ^ 2) := by
      refine (hsec _ h3 κ).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)) hC0)
      rw [mul_pow, Real.rpow_neg hL0.le, inv_pow]; norm_num
    have hp : ∀ e : ℝ, e ≤ -(3 / 2000) → L ^ e ≤ L ^ (-(3 / 2000) : ℝ) := fun e he => Real.rpow_le_rpow_of_exponent_le hL1 he
    unfold parR lev
    simp only
    have hCM : 0 ≤ C * M ^ 2 := by positivity
    by_cases h5 : κ.1 < 3
    · rw [ite_eq_left h5, ite_eq_left h5, div_inv_eq_mul, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (show 0 < 8 * Y₀ by positivity)]
      have h6 : L * L ^ (-2 : ℝ) = L ^ (-1 : ℝ) := by nth_rewrite 1 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; norm_num
      calc _ ≤ L * (C * (L ^ (-2 : ℝ) * M ^ 2)) * (8 * Y₀) := by gcongr
        _ = C * M ^ 2 * (8 * Y₀) * (L * L ^ (-2 : ℝ)) := by ring
        _ ≤ C * M ^ 2 * (8 * Y₀ + Cb + 1) * L ^ (-(3 / 2000) : ℝ) := by
          rw [h6]; exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCM) (hp _ (by norm_num)) (Real.rpow_nonneg hL0.le _) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h5, ite_eq_right h5]
      by_cases h7 : κ.1 < 5
      · rw [ite_eq_left h7, div_inv_eq_mul, abs_mul, abs_of_pos (show 0 < Cb * L by positivity)]
        have h6 : L * L ^ (-2 : ℝ) = L ^ (-1 : ℝ) := by nth_rewrite 1 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; norm_num
        calc _ ≤ (C * (L ^ (-2 : ℝ) * M ^ 2)) * (Cb * L) := by gcongr
          _ = C * M ^ 2 * Cb * (L * L ^ (-2 : ℝ)) := by ring
          _ ≤ C * M ^ 2 * (8 * Y₀ + Cb + 1) * L ^ (-(3 / 2000) : ℝ) := by
            rw [h6]; exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCM) (hp _ (by norm_num)) (Real.rpow_nonneg hL0.le _) (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right h7, abs_div, abs_of_pos (Real.rpow_pos_of_pos hL0 _), div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]
        have h6 : L ^ (-(3 / 2000) : ℝ) * L ^ (-(3997 / 2000) : ℝ) = L ^ (-2 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
        refine h4.trans ?_
        calc _ = C * M ^ 2 * L ^ (-2 : ℝ) := by ring
          _ ≤ C * M ^ 2 * (8 * Y₀ + Cb + 1) * L ^ (-2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCM (by linarith)) (Real.rpow_nonneg hL0.le _)
          _ = _ := by rw [← h6]; ring

end

end Blk

end IsingCompleteness
