-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneLim
public import IsingCompleteness.Calculus.StepsOneImage

/-!
# Functions of the total energies and momenta on blocks

`clean`: a state at the scale `L` is close to a vector that is a state at all scales `L' ≥ L`. `tot_block`: on such a vector the operators of one function `f (E, p, k)` at the scales `2^j L` differ by negligible errors, by `blk_vanish`, and their limit is an integral of translations. So the block of the function
`∫ h(a) e^{i(E a⁰ - p a)} da`, with the cutoffs, is the integral `∫ h(a) U(a) da` of the translations up to negligible errors.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter LimB Steps

section clean
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

theorem ev_wide (ε : ℝ) (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ ε * L ∧ 2 * stp L ≤ ε * L ∧ 0 ≤ stp L := by
  filter_upwards [ev_dom (1 / ε) 1 (1 / 4) (by norm_num) (by norm_num)] with L h
  have hL := h.1
  have hlog := Real.log_nonneg hL
  have h1 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h.2 hε.le
  rw [Real.rpow_one, ← mul_assoc, mul_one_div_cancel hε.ne', one_mul] at h2
  have h3 : stp L = L ^ (1 / 4 : ℝ) / 16 := rfl
  exact ⟨hL, by linarith, by rw [h3]; linarith, by rw [h3]; positivity⟩

/-- One vector: a localized vector of bounded energy at the scale `L` is close to a vector whose tails at all scales `L' ≥ L` are small. -/
theorem clean_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ : ℕ) (ε Y₁ Y₂ : ℝ) (hε : 0 < ε) (h1 : T.m ≤ Y₁) (h2 : Y₁ < Y₂) : ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (z : Fin n → Plane) (u : T.HH (Fin n)), n ≤ n₀ → T.Occupied u → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y₁) u →
    ∃ y : T.HH (Fin n), T.Occupied y ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic Y₂) y ∧ ‖y‖ ≤ ‖u‖ ∧ ‖u - y‖ ≤ tl Em (balls z fun _ => ε * L) u ∧ ∀ L' ≥ L, tl Em (balls z fun _ => 2 * ε * L') y ≤ 2 ^ n₀ * (2 * err L') * ‖u‖ := by
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  obtain ⟨Λ, F, hΛ, hF, hF01, hF1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) Y₁ Y₂ (by linarith) (by linarith) h2
  obtain ⟨C₄, c₄, d₄, hC₄, hc₄, h₄⟩ := K_fun_local (T := T) (ω := ω) hIn.lattice hω (T.m / 4) Y₂ hm4 (by linarith)
  obtain ⟨C₅, d₅, hC₅, hd₅, h₅⟩ := occ_local Em hIn hω
  have hev := ((ev_wide ε hε).and (ev_scale (max d₄ d₅))).and (((ev_cover n₀ (2 * ε)).and (ev_gevrey C₄ c₄ Λ hc₄)).and ((ev_dist C₅ (T.m / 2) (by positivity)).and (eventually_ge_atTop (Real.exp 1))))
  filter_upwards [eventually_forall_ge_atTop.2 hev] with L hall n z u hn hu hE
  rcases isEmpty_or_nonempty (Fin n) with hn0 | hn0
  · have h3 : ∀ (A : Set (Fin n × Plane)) (x : T.HH (Fin n)), tl Em A x = 0 := fun A x => by unfold tl; rw [empty_local, sub_self, norm_zero]
    refine ⟨u, hu, energiesIn_mono (Set.Iic_subset_Iic.2 h2.le) hE, le_rfl, ?_, fun L' _ => ?_⟩
    · rw [sub_self, norm_zero]; exact tl_nonneg Em _ _
    · rw [h3]; have := err_pos L'; positivity
  set A := balls z fun _ => ε * L with hA
  obtain ⟨x, hx, hxE⟩ := exists_low Em hIn hω hm4 hF (bounded_balls z fun _ => ε * L) (Em.emb _ u)
  have hff : funOf F (KH1 S ω (Fin n)) (Em.emb _ u) = Em.emb _ u := by
    rw [← emb_funOf Em hm4 hF, funOf_id hm4 hF (fun E h3 h4 => hF1 E ⟨h3, h4⟩) hu hE]
  have hxn : ‖x‖ ≤ ‖u‖ := by
    rw [← (Em.emb (Fin n)).norm_map x, hx, ← (Em.emb (Fin n)).norm_map u]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans (norm_KE_apply_le S _ _)
  refine ⟨T.occ x, occupied_occ T _ x, occ_energies hxE, (occ_norm_le T _ x).trans hxn, ?_, fun L' hL' => ?_⟩
  · have h3 : u - T.occ x = T.occ (u - x) := by rw [map_sub, show T.occ u = u from hu]
    rw [h3]
    refine (occ_norm_le T _ _).trans ?_
    rw [← (Em.emb (Fin n)).norm_map (u - x), map_sub, hx]
    have h4 : Em.emb (Fin n) u - funOf F (KH1 S ω (Fin n)) (S.KE ω A (Em.emb (Fin n) u)) = funOf F (KH1 S ω (Fin n)) (Em.emb (Fin n) u - S.KE ω A (Em.emb (Fin n) u)) := by rw [map_sub, hff]
    exact (le_of_eq (congrArg norm h4)).trans (funOf_K_norm (ι := Fin n) hIn.lattice hω hF01 (Em.emb (Fin n) u - S.KE ω A (Em.emb (Fin n) u)))
  · obtain ⟨⟨⟨hL1, hεL, hs, hs0⟩, -, hdd⟩, ⟨g₁, g₇⟩, g₈, g₉⟩ := hall L' hL'
    have hlog : 1 ≤ Real.log L' := (Real.le_log_iff_exp_le (by linarith)).2 g₉
    have hεLL : ε * L ≤ ε * L' := mul_le_mul_of_nonneg_left hL' hε.le
    set s := stp L' with hsd
    have hdd' : max d₄ d₅ ≤ s := hdd
    set A₂ := balls z fun _ => 2 * ε * L' with hA₂
    have hAA : A ⊆ A₂ := fun y hy => le_trans (show dist y.2 (z y.1) ≤ ε * L from hy) (by linarith)
    have hnA : nbhd s A ⊆ A₂ := (nbhd_balls z (ε * L) s).trans fun y hy => le_trans (show dist y.2 (z y.1) ≤ ε * L + s from hy) (by linarith)
    have hnnA : nbhd s (nbhd s A) ⊆ A₂ := by
      rintro y ⟨y', hy', hyy⟩
      have h3 : dist y' (z y.1) ≤ ε * L + s := nbhd_balls z (ε * L) s hy'
      have h4 := dist_triangle y.2 y' (z y.1)
      exact le_trans h4 (by linarith)
    obtain ⟨R, hR, hRn⟩ := covered_balls z (2 * ε * L') (by linarith)
    rw [Fintype.card_fin] at hRn
    have hRe : (R : ℝ) ≤ Real.exp (3 * L' ^ (1 / 40 : ℝ)) := by
      refine le_trans ?_ g₁
      have h4L : 1 ≤ 4 * L' := by linarith
      have hnN : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
      have hE1 : 1 ≤ Real.exp (L' ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
      have hmx : 2 * ε * L' ≤ max (2 * ε * L') 1 := le_max_left _ _
      have h0 : 0 ≤ 2 * ε * L' := by positivity
      calc (R : ℝ) ≤ 25 * (1 + 2 * ε * L') ^ 2 * n := hRn
        _ ≤ 25 * (1 + max (2 * ε * L') 1) ^ 2 * n₀ := by gcongr
        _ = n₀ * (25 * (1 + max (2 * ε * L') 1) ^ 2) * 1 * 1 := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
    have h3 : tl Em (nbhd s A) x ≤ err L' * ‖u‖ := by
      have h4 := h₄ (Fin n) R s Λ F A ((le_max_left _ _).trans hdd') hΛ hF (covered_mono hAA hR) (Em.emb _ u)
      rw [← hx, (Em.emb (Fin n)).norm_map] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact g₇ R s Λ (Nat.cast_nonneg _) hRe hΛ (le_mul_of_one_le_right (by linarith) hlog) le_rfl
    have h4 := h₅ (Fin n) R s (nbhd s A) x ((le_max_right _ _).trans hdd') (covered_mono hnA hR)
    rw [Fintype.card_fin] at h4
    refine (tl_mono Em hnnA _).trans (h4.trans ?_)
    have h5 : C₅ * R * Real.exp (-(T.m / 2 * s)) ≤ err L' := g₈ R s (Nat.cast_nonneg _) hRe le_rfl
    have h6 : (2 : ℝ) ^ n ≤ 2 ^ n₀ := pow_le_pow_right₀ (by norm_num) hn
    have he := err_pos L'
    have h7 : C₅ * R * Real.exp (-(T.m / 2 * s)) * ‖x‖ ≤ err L' * ‖u‖ := mul_le_mul h5 hxn (norm_nonneg _) he.le
    have h8 := tl_nonneg Em (nbhd s A) x
    have h9 : 0 ≤ C₅ * R * Real.exp (-(T.m / 2 * s)) * ‖x‖ := by positivity
    calc (2 : ℝ) ^ n * (C₅ * R * Real.exp (-(T.m / 2 * s)) * ‖x‖ + tl Em (nbhd s A) x) ≤ 2 ^ n₀ * (err L' * ‖u‖ + err L' * ‖u‖) := mul_le_mul h6 (add_le_add h7 h3) (by positivity) (by positivity)
      _ = _ := by ring

/-- **A state is close to a vector that is a state at all larger scales.** -/
theorem clean (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₀ : ℕ) (ε Y₁ Y₂ c : ℝ) (hε : 0 < ε) (h1 : T.m ≤ Y₁) (h2 : Y₁ < Y₂) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane) (q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ n₀ →
    IsState Em c L Y₁ q (ptReg z (ε * L)) v → ∃ y : T.Fam (Idx.pts W n), ‖v - y‖ ≤ 4 * q * sml c L ∧ ∀ L' ≥ L, IsState Em 1 L' Y₂ (3 * q) (ptReg z (2 * ε * L')) y := by
  have hev := ev_state (2 * ((2 ^ n₀ * 4) ^ 2)) 0 2 (by norm_num)
  filter_upwards [clean_one Em hIn hω n₀ ε Y₁ Y₂ hε h1 h2, eventually_forall_ge_atTop.2 hev] with L hone hall W n z q v hn hv
  have hL1 : 1 ≤ L := (hall L le_rfl).1
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu, hvq, hvt⟩ := pts_low (W := W) (n := n) Em hv
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  choose y hyo hyE hyn hyd hyt using fun w : W => hone n (z w) (u w) hn (hu w).1 (hu w).2
  let v' : Pl T W n := v
  have hun : ‖u‖ ≤ 2 * q := by
    have h3 := norm_sub_le v' (v' - u)
    rw [sub_sub_cancel] at h3
    have h4 : ‖v' - u‖ ≤ q * e := hvu
    have h5 : ‖v'‖ ≤ q := hvq
    nlinarith
  have hu2 : ∀ s : Finset W, ∑ w ∈ s, ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s => (fam_sum_sq_le u s).trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hyS : ∀ s : Finset W, ∑ w ∈ s, ‖y w‖ ^ 2 ≤ 4 * q ^ 2 := fun s => (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hyn w) 2).trans (hu2 s)
  let y' : Pl T W n := ⟨y, fam_mem hyS⟩
  have hut : ∀ s : Finset W, ∑ w ∈ s, tl Em (balls (z w) fun _ => ε * L) (u w) ^ 2 ≤ (2 * (q * e)) ^ 2 := fun s => by
    have h3 : ∀ w ∈ s, tl Em (balls (z w) fun _ => ε * L) (u w) ^ 2 ≤ 2 * tl Em (balls (z w) fun _ => ε * L) (v' w) ^ 2 + 2 * ‖(v' - u) w‖ ^ 2 := fun w _ => by
      have h4 := tl_le Em (balls (z w) fun _ => ε * L) (u w) (v' w)
      rw [norm_sub_rev, show ‖v' w - u w‖ = ‖(v' - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h4
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h4 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 : ∑ w ∈ s, tl Em (balls (z w) fun _ => ε * L) (v' w) ^ 2 ≤ (q * e) ^ 2 := hvt s
    have h5 := (fam_sum_sq_le (v' - u) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    calc _ ≤ 2 * (q * e) ^ 2 + 2 * (q * e) ^ 2 := by linarith
      _ = _ := by ring
  have huy : ‖u - y'‖ ≤ 2 * (q * e) := by
    refine fam_norm_le (by positivity) fun s => (Finset.sum_le_sum fun w _ => ?_).trans (hut s)
    rw [lp.coeFn_sub, Pi.sub_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hyd w) 2
  refine ⟨y', ?_, fun L' hL' => ?_⟩
  · have h3 : v' - y' = (v' - u) + (u - y') := by abel
    change ‖v' - y'‖ ≤ 4 * q * e
    rw [h3]
    have h4 : ‖v' - u‖ ≤ q * e := hvu
    have h5 : 0 ≤ q * e := by positivity
    calc _ ≤ q * e + 2 * (q * e) := (norm_add_le _ _).trans (add_le_add h4 huy)
      _ ≤ _ := by linarith
  · obtain ⟨hL'1, herr, hexp⟩ := hall L' hL'
    have hre := err_pos L'
    have hyn' : ‖y'‖ ≤ 3 * q := by
      refine le_trans (fam_norm_le (C := 2 * q) (by positivity) fun s => ?_) (by linarith)
      exact (hyS s).trans (le_of_eq (by ring))
    refine isState_of_approx Em (I := Idx.pts W n) (y := y') (a := 0) (b := 2 ^ n₀ * (2 * err L') * (2 * q)) (by positivity) hyo hyn' hyE le_rfl ((congrArg norm (sub_self (y' : Pl T W n))).trans norm_zero).le (fun s => ?_) ?_
    · have h3 : ∀ w ∈ s, tl Em (balls (z w) fun _ => 2 * ε * L') (y w) ^ 2 ≤ (2 ^ n₀ * (2 * err L')) ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (tl_nonneg Em _ _) (hyt w L' hL') 2
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (2 ^ n₀ * (2 * err L')) ^ 2 * (4 * q ^ 2) := mul_le_mul_of_nonneg_left (hu2 s) (sq_nonneg _)
        _ = _ := by ring
    · rw [zero_mul, Real.exp_zero, mul_one, show (2 : ℝ) / 2 = 1 by norm_num] at hexp
      have h4 := pow_le_pow_left₀ hre.le herr 2
      have h5 : 2 * (2 ^ n₀ * 4) ^ 2 * err L' ^ 2 ≤ Real.exp (-(1 * L' ^ (1 / 20 : ℝ))) ^ 2 := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hexp
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg q)
      have h7 : 0 ≤ q ^ 2 * Real.exp (-(1 * L' ^ (1 / 20 : ℝ))) ^ 2 := by positivity
      calc _ = q ^ 2 * (2 * (2 ^ n₀ * 4) ^ 2 * err L' ^ 2) := by ring
        _ ≤ q ^ 2 * Real.exp (-(1 * L' ^ (1 / 20 : ℝ))) ^ 2 := h6
        _ ≤ 9 * (q ^ 2 * Real.exp (-(1 * L' ^ (1 / 20 : ℝ))) ^ 2) := by linarith
        _ = _ := by ring

end clean

/-! ### The cutoffs -/

section cutoffs
variable {P : CalcParam} (𝒟 : OpData P) {n k : ℕ}

theorem cutf_one {l : Fin n → Pt} (h : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ / 2) : cutf 𝒟 n l = 1 := by
  have hm := P.m_pos
  have hY := Steps.Y_pos P
  unfold cutf
  rw [𝒟.χ_one n l h, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  have hE : ∀ j, 0 < (l j).1 := fun j => lt_trans (by linarith) (h.1 j).1
  have h1 : (l i).1 ≤ ∑ j, (l j).1 := Finset.single_le_sum (f := fun j => (l j).1) (fun j _ => (hE j).le) (Finset.mem_univ i)
  have h2 := h.2
  have h3 := (h.1 i).1
  have h4 := (h.1 i).2
  have h5 : (l i).1 ≤ 9 / 8 * P.Y := by linarith
  exact 𝒟.ρ_one _ (by linarith) (by linarith) (by nlinarith) (hk i)

theorem dbl_contDiff : ContDiff ℝ (⊤ : ℕ∞) (dbl (n := n)) := by
  refine contDiff_pi.2 fun i => ?_
  unfold dbl
  fun_prop

theorem cutf_dbl_ne {l : Fin n → Pt} (h : cutf 𝒟 n (dbl l) ≠ 0) : Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ := by
  refine ⟨room_congr (l := dbl l) (fun _ => rfl) (fun _ => rfl) (room_of_cutf 𝒟 n h), fun i => ?_⟩
  have h1 := (𝒟.ρ_zero _ ((cutf_ne 𝒟 n h).2 i)).2.2.2
  have h2 : ‖(2 : ℝ) • (l i).2.2‖ ≤ 𝒟.κ := h1
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  linarith [norm_nonneg (l i).2.2]

theorem cutf_dbl_compact : HasCompactSupport fun l => cutf 𝒟 n (dbl l) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → Pt) (8 * P.Y + 𝒟.κ)) fun l hl => ?_
  have h0 : cutf 𝒟 n (dbl l) ≠ 0 := hl
  have h := (cutf_ne 𝒟 n h0).2
  have h' := (cutf_dbl_ne 𝒟 h0).2
  have hY := Steps.Y_pos P
  have hκ := 𝒟.κ_pos
  have hm := P.m_pos
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨h1, h2, h3, -⟩ := 𝒟.ρ_zero _ (h i)
  have h1' : P.m / 8 ≤ (l i).1 := h1
  have h2' : (l i).1 ≤ 8 * P.Y := h2
  have h3' : ‖(l i).2.1‖ ≤ 8 * P.Y := h3
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨by linarith, by linarith [h' i]⟩⟩
  rw [Real.norm_of_nonneg (by linarith)]; linarith

/-- The cutoffs as a complex function. -/
noncomputable def cutC (𝒟 : OpData P) (n : ℕ) (l : Fin n → Pt) : ℂ := (cutf 𝒟 n l : ℂ)

theorem cutC_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cutC 𝒟 n) := Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟 n)

theorem cutC_compact : HasCompactSupport (cutC 𝒟 n) := (cutf_compact 𝒟 n).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

theorem cutC_ne {l : Fin n → Pt} (h : cutC 𝒟 n l ≠ 0) : cutf 𝒟 n l ≠ 0 := fun h0 => h (by unfold cutC; rw [h0]; simp)

/-- The function of the totals with the cutoffs. -/
noncomputable def tot (𝒟 : OpData P) (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) (l : Fin n → Pt) : ℂ := cutC 𝒟 n l * Gf h m l

theorem tot_contDiff (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) : ContDiff ℝ (⊤ : ℕ∞) (tot 𝒟 h m) := (cutC_contDiff 𝒟).mul (Gf_contDiff h m)

theorem tot_compact (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) : HasCompactSupport (tot 𝒟 h m) := (cutC_compact 𝒟).mul_right

/-- The change of the function of the totals if the scale is doubled. -/
noncomputable def totD (𝒟 : OpData P) (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) (l : Fin n → Pt) : ℂ := tot 𝒟 h m (dbl l) - tot 𝒟 h m l

theorem tot_dbl_compact (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) : HasCompactSupport fun l => tot 𝒟 h m (dbl l) := by
  have h1 : HasCompactSupport fun l => cutC 𝒟 n (dbl l) := (cutf_dbl_compact 𝒟).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  exact h1.mul_right

/-- Bounds that hold for all these functions. -/
theorem exists_dom (h : 𝓢(Fin k → Vec3, ℂ)) (n₀ : ℕ) : ∃ K : ℕ → ℝ, (∀ N, 0 ≤ K N) ∧ 𝒟.κ ≤ K 0 ∧ ∀ n ≤ n₀, ∀ N l, ‖iteratedFDeriv ℝ N (cutC 𝒟 n) l‖ ≤ K N ∧ ∀ m : Fin n → Fin k, ‖iteratedFDeriv ℝ N (tot 𝒟 h m) l‖ ≤ K N ∧ ‖iteratedFDeriv ℝ N (totD 𝒟 h m) l‖ ≤ K N := by
  have h1 := fun n : ℕ => dom (fun _ : Unit => cutC 𝒟 n) (fun _ => cutC_contDiff 𝒟) fun _ => cutC_compact 𝒟
  have h2 := fun n : ℕ => dom (fun m : Fin n → Fin k => tot 𝒟 h m) (fun m => tot_contDiff 𝒟 h m) fun m => tot_compact 𝒟 h m
  have h3 := fun n : ℕ => dom (fun m : Fin n → Fin k => totD 𝒟 h m) (fun m => ((tot_contDiff 𝒟 h m).comp dbl_contDiff).sub (tot_contDiff 𝒟 h m)) fun m => (tot_dbl_compact 𝒟 h m).sub (tot_compact 𝒟 h m)
  choose K₁ hK₁ b₁ using h1
  choose K₂ hK₂ b₂ using h2
  choose K₃ hK₃ b₃ using h3
  have hκ := 𝒟.κ_pos
  have h0 : ∀ n N, 0 ≤ K₁ n N + K₂ n N + K₃ n N := fun n N => add_nonneg (add_nonneg (hK₁ n N) (hK₂ n N)) (hK₃ n N)
  have hS : ∀ N, 0 ≤ ∑ n ∈ Finset.range (n₀ + 1), (K₁ n N + K₂ n N + K₃ n N) := fun N => Finset.sum_nonneg fun n _ => h0 n N
  refine ⟨fun N => 𝒟.κ + ∑ n ∈ Finset.range (n₀ + 1), (K₁ n N + K₂ n N + K₃ n N), fun N => by linarith [hS N], by linarith [hS 0], fun n hn N l => ?_⟩
  have h4 := Finset.single_le_sum (f := fun n => K₁ n N + K₂ n N + K₃ n N) (fun n _ => h0 n N) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have a1 := hK₁ n N
  have a2 := hK₂ n N
  have a3 := hK₃ n N
  exact ⟨(b₁ n N () l).trans (by linarith), fun m => ⟨(b₂ n N m l).trans (by linarith), (b₃ n N m l).trans (by linarith)⟩⟩

end cutoffs

/-! ### Integrals of translations -/

section integrals
variable {S : ScalingSequence} (T : ScalingLimit S) {ι : Type} [Fintype ι] {k : ℕ}

/-- `∫ h(a) U(a_{m i}) da`. -/
noncomputable def totI (h : 𝓢(Fin k → Vec3, ℂ)) (m : ι → Fin k) (x : T.HH ι) : T.HH ι := ∫ a, h a • mvH T (a ∘ m) x

theorem totI_int (h : 𝓢(Fin k → Vec3, ℂ)) (m : ι → Fin k) (x : T.HH ι) : Integrable fun a => h a • mvH T (a ∘ m) x := by
  have hc : Continuous fun a : Fin k → Vec3 => mvH T (a ∘ m) x := (mvH_cont T x).comp (by unfold Function.comp; fun_prop)
  exact (h.integrable.norm.mul_const ‖x‖).mono' (h.continuous.smul hc).aestronglyMeasurable (Eventually.of_forall fun a => by rw [norm_smul, mvH_norm])

theorem totI_sub (h : 𝓢(Fin k → Vec3, ℂ)) (m : ι → Fin k) (x y : T.HH ι) : totI T h m (x - y) = totI T h m x - totI T h m y := by
  unfold totI
  rw [← integral_sub (totI_int T h m x) (totI_int T h m y)]
  simp only [map_sub, smul_sub]

theorem totI_norm (h : 𝓢(Fin k → Vec3, ℂ)) (m : ι → Fin k) (x : T.HH ι) : ‖totI T h m x‖ ≤ (∫ a, ‖h a‖) * ‖x‖ := by
  unfold totI
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun a => by simp only [norm_smul, mvH_norm])))

end integrals

/-! ### The block of a function of the totals -/

theorem pow_scale {L : ℝ} (hL : 1 ≤ L) (N j : ℕ) : (2 ^ (j + 1) * L) ^ (-((N + 1 : ℕ) : ℝ)) ≤ (1 / 2) ^ (j + 1) * L ^ (-(N : ℝ)) := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_neg hL0.le, Real.rpow_natCast, one_div, inv_pow, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  rw [mul_pow]
  have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  exact mul_le_mul (le_self_pow₀ h2 (Nat.succ_ne_zero N)) (pow_le_pow_right₀ hL (Nat.le_succ N)) (by positivity) (by positivity)

section block
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- The operator of a matrix of functions on plain families. -/
noncomputable def blkD (T : ScalingLimit S) {W W' : Type} {n : ℕ} (z : W → Fin n → Plane) (L : ℝ) (F : W → W' → (Fin n → Pt) → ℂ) : Pl T W n →L[ℂ] Pl T W' n := blkOp T z L F

set_option maxHeartbeats 1600000 in
/-- **The block of a function of the total energies and momenta** is an integral of translations, up to a negligible error. -/
theorem tot_block (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ 𝒟 : OpData P, C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ c > 0, ∀ (N k : ℕ) (h : 𝓢(Fin k → Vec3, ℂ)), ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (W : Type) (n : ℕ) (z : W → Fin n → Plane)
    (m : W → Fin n → Fin k) (q : ℝ) (v x : Pl T W n), n ≤ P.n₀ → IsState Em c L (26 / 25 * P.Y) q (I := Idx.pts W n) (ptReg z (𝒟.ε₁ * L)) v → (∀ w, x w = totI T h (m w) (v w)) →
      ‖(blkD T z L (dg fun w => tot 𝒟 h (m w)) v) - x‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨Cv, hCv, hvan⟩ := blk_vanish Em hIn hω hm
  obtain ⟨Co, hCo, hone⟩ := blk_one Em hIn hω hm
  refine ⟨8 * Cv + 8 * Co, by linarith, fun 𝒟 hεκ c hc N k h => ?_⟩
  have hε := 𝒟.ε₁_pos
  have hκ := 𝒟.κ_pos
  have hm0 := P.m_pos
  have hY := Steps.Y_pos P
  have hεε : 2 * 𝒟.ε₁ ≤ P.ε₀ := by
    have h1 := 𝒟.small
    have h2 : 0 < 𝒟.κ * (1 + 1 / P.m) := by positivity
    linarith
  obtain ⟨K, hK0, hKκ, hK⟩ := exists_dom 𝒟 h P.n₀
  obtain ⟨C₂, L₂, h₂⟩ := hvan K P.n₀ (2 * 𝒟.ε₁) 1 (by positivity) hεε 1 one_pos (N + 1)
  obtain ⟨C₃, L₃, h₃⟩ := hone K P.n₀ (2 * 𝒟.ε₁) 1 (by positivity) hεε 1 one_pos 1
  obtain ⟨C₄, h₄⟩ := blk_apply (T := T) (P := P) K P.n₀
  set I₁ := ∫ a, ‖h a‖ with hI₁
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  have hYm : T.m ≤ 26 / 25 * P.Y := by rw [← hm]; linarith [P.Y_large]
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (((clean Em hIn hω P.n₀ 𝒟.ε₁ (26 / 25 * P.Y) (21 / 20 * P.Y) c hε hYm (by linarith) hc).and (ev_negl c hc N)).and (eventually_ge_atTop (max L₂ L₃)))
  refine ⟨2 * (|C₄| * 4 + 3 * |C₂| + 4 * I₁), L₀, by positivity, fun L hL W n z m q v x hn hv hx => ?_⟩
  obtain ⟨⟨hcl, hL1, hneg⟩, hLm⟩ := hL₀ L hL
  have hLL₂ : L₂ ≤ L := (le_max_left _ _).trans hLm
  have hLL₃ : L₃ ≤ L := (le_max_right _ _).trans hLm
  have hL0 : 0 < L := by linarith
  have hq := state_nonneg Em hv
  obtain ⟨y, hvy, hy⟩ : ∃ y : Pl T W n, ‖v - y‖ ≤ 4 * q * sml c L ∧ ∀ L' ≥ L, IsState Em 1 L' (21 / 20 * P.Y) (3 * q) (I := Idx.pts W n) (ptReg z (2 * 𝒟.ε₁ * L')) y := hcl W n z q v hn hv
  -- the scales
  have hsc : ∀ j : ℕ, L ≤ 2 ^ j * L := fun j => le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num))
  have hsc1 : ∀ j : ℕ, 1 ≤ 2 ^ j * L := fun j => hL1.trans (hsc j)
  have hgr : ∀ (j M : ℕ), (1 : ℝ) ≤ (2 ^ j * L) ^ (P.δ * M) := fun j M => Real.one_le_rpow (hsc1 j) (by have := P.δ_pos; positivity)
  have hbd : ∀ (j M : ℕ) (a : ℝ), a ≤ K M → a ≤ K M * 1 * (2 ^ j * L) ^ (P.δ * M) := fun j M a ha => by
    rw [mul_one]; exact ha.trans (le_mul_of_one_le_right (hK0 M) (hgr j M))
  set f : W → (Fin n → Pt) → ℂ := fun w => tot 𝒟 h (m w) with hf
  set g : W → (Fin n → Pt) → ℂ := fun w => totD 𝒟 h (m w) with hg
  have bf : ∀ j : ℕ, IsBlk P K (2 ^ j * L) 1 z z (dg f) := fun j => dg_isBlk z (by positivity) zero_le_one hK0 (fun w => tot_contDiff 𝒟 h (m w)) (fun w l hl => by
      have h1 := cutC_ne 𝒟 (left_ne_zero_of_mul hl)
      exact ⟨room_of_cutf 𝒟 n h1, fun i => ((𝒟.ρ_zero _ ((cutf_ne 𝒟 n h1).2 i)).2.2.2).trans hKκ⟩) fun M w l => hbd j M _ ((hK n hn M l).2 (m w)).1
  have bo : ∀ j : ℕ, IsBlk P K (2 ^ j * L) 1 z z (dg fun _ : W => cutC 𝒟 n) := fun j => dg_isBlk z (by positivity) zero_le_one hK0 (fun _ => cutC_contDiff 𝒟) (fun w l hl => by
      have h1 := cutC_ne 𝒟 hl
      exact ⟨room_of_cutf 𝒟 n h1, fun i => ((𝒟.ρ_zero _ ((cutf_ne 𝒟 n h1).2 i)).2.2.2).trans hKκ⟩) fun M w l => hbd j M _ (hK n hn M l).1
  have bg : ∀ j : ℕ, IsBlk P K (2 ^ j * L) 1 z z (dg g) := fun j => dg_isBlk z (by positivity) zero_le_one hK0 (fun w => ((tot_contDiff 𝒟 h (m w)).comp dbl_contDiff).sub (tot_contDiff 𝒟 h (m w))) (fun w l hl => by
      by_cases h1 : tot 𝒟 h (m w) l = 0
      · have h2 : tot 𝒟 h (m w) (dbl l) ≠ 0 := fun h2 => hl (by change tot 𝒟 h (m w) (dbl l) - tot 𝒟 h (m w) l = 0; rw [h1, h2, sub_zero])
        have h3 := cutf_dbl_ne 𝒟 (cutC_ne 𝒟 (left_ne_zero_of_mul h2))
        exact ⟨h3.1, fun i => (h3.2 i).trans hKκ⟩
      · have h3 := cutC_ne 𝒟 (left_ne_zero_of_mul h1)
        exact ⟨room_of_cutf 𝒟 n h3, fun i => ((𝒟.ρ_zero _ ((cutf_ne 𝒟 n h3).2 i)).2.2.2).trans hKκ⟩) fun M w l => hbd j M _ ((hK n hn M l).2 (m w)).2
  have hyj : ∀ j : ℕ, IsState Em 1 (2 ^ j * L) (21 / 20 * P.Y) (3 * q) (I := Idx.pts W n) (ptReg z (2 * 𝒟.ε₁ * (2 ^ j * L))) y := fun j => hy _ (hsc j)
  let B : ℕ → Pl T W n := fun j => blkD T z (2 ^ j * L) (dg f) y
  have hBw : ∀ j w, (B j) w = T.quant (z w) (2 ^ j * L) (f w) (y w) := fun j w => by
    exact (blk_diag (hsc1 j) (bf j) (fun w w' hw => dg_ne f hw) y w).trans (congrArg (fun F => T.quant (z w) (2 ^ j * L) F (y w)) (dg_self f w))
  -- one step
  have hstep : ∀ j, ‖B j - B (j + 1)‖ ≤ 3 * |C₂| * q * L ^ (-(N : ℝ)) * (1 / 2) ^ (j + 1) := fun j => by
    have e1 : B j - B (j + 1) = (blkD T z (2 ^ (j + 1) * L) (dg g) y) := by
      refine lp.ext (funext fun w => ?_)
      have h1 : (blkD T z (2 ^ (j + 1) * L) (dg g) y) w = T.quant (z w) (2 ^ (j + 1) * L) (g w) (y w) :=
        (blk_diag (hsc1 (j + 1)) (bg (j + 1)) (fun w w' hw => dg_ne g hw) y w).trans (congrArg (fun F => T.quant (z w) (2 ^ (j + 1) * L) F (y w)) (dg_self g w))
      rw [lp.coeFn_sub, Pi.sub_apply, hBw, hBw, h1, quant_dbl T (z w) (show 0 < 2 ^ j * L by positivity) (tot_contDiff 𝒟 h (m w)) (tot_compact 𝒟 h (m w)), show 2 * (2 ^ j * L) = 2 ^ (j + 1) * L by ring]
      exact (quant_sub T ((tot_contDiff 𝒟 h (m w)).comp dbl_contDiff) (tot_dbl_compact 𝒟 h (m w)) (tot_contDiff 𝒟 h (m w)) (tot_compact 𝒟 h (m w)) (z w) (2 ^ (j + 1) * L) (y w)).symm
    rw [e1]
    have h1 := h₂ (2 ^ (j + 1) * L) (hLL₂.trans (hsc _)) W W n z z (dg g) 1 (3 * q) y hn (bg (j + 1)) (hyj (j + 1)) fun w w' l hr hk => by
      by_cases hw : w = w'
      · subst hw
        rw [dg_self]
        have hk1 : ∀ i, 2 * ‖(l i).2.2‖ ≤ 𝒟.κ / 2 := fun i => by
          have h2 := hk i
          have h3 : 0 ≤ Co * 𝒟.ε₁ := by positivity
          nlinarith
        have c1 : cutf 𝒟 n l = 1 := cutf_one 𝒟 hr fun i => by linarith [hk1 i, norm_nonneg (l i).2.2]
        have c2 : cutf 𝒟 n (dbl l) = 1 := cutf_one 𝒟 (room_congr (fun _ => rfl) (fun _ => rfl) hr) fun i => by
          change ‖(2 : ℝ) • (l i).2.2‖ ≤ _
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; exact hk1 i
        change cutC 𝒟 n (dbl l) * Gf h (m w) (dbl l) - cutC 𝒟 n l * Gf h (m w) l = 0
        rw [Gf_congr h (m w) (l := dbl l) (l' := l) (fun _ => rfl) (fun _ => rfl), cutC, cutC, c1, c2, sub_self]
      · rw [dg_ne g hw]; rfl
    refine h1.trans ?_
    have h2 := pow_scale hL1 N j
    have h3 : 0 ≤ (2 ^ (j + 1) * L) ^ (-((N + 1 : ℕ) : ℝ)) := by positivity
    calc C₂ * 1 * (3 * q) * (2 ^ (j + 1) * L) ^ (-((N + 1 : ℕ) : ℝ)) ≤ |C₂| * 1 * (3 * q) * ((1 / 2) ^ (j + 1) * L ^ (-(N : ℝ))) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  set M := 3 * |C₂| * q * L ^ (-(N : ℝ)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hsum : ∀ j, ‖B 0 - B j‖ ≤ M * (1 - (1 / 2) ^ j) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : B 0 - B (j + 1) = (B 0 - B j) + (B j - B (j + 1)) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ((add_le_add ih (hstep j)).trans (le_of_eq ?_))
      rw [pow_succ]; ring
  have hsum' : ∀ j, ‖B 0 - B j‖ ≤ M := fun j => (hsum j).trans (mul_le_of_le_one_right hM0 (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ j by positivity]))
  -- the cutoffs act as the identity
  have hid : ∀ w, Zf T (cutC 𝒟 n) (y w) = y w := fun w => by
    have h1 : Tendsto (fun j : ℕ => (T.quant (z w) (2 ^ j * L) (cutC 𝒟 n) (y w) : T.HH (Fin n))) atTop (nhds (Zf T (cutC 𝒟 n) (y w))) := quant_lim T (cutC_contDiff 𝒟) (cutC_compact 𝒟) (z w) hL0 (y w)
    have h2 : Tendsto (fun j : ℕ => (T.quant (z w) (2 ^ j * L) (cutC 𝒟 n) (y w) : T.HH (Fin n))) atTop (nhds (y w)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have h3 : ∀ j : ℕ, ‖T.quant (z w) (2 ^ j * L) (cutC 𝒟 n) (y w) - y w‖ ≤ |C₃| * (3 * q) * ((1 / 2) ^ j * 1) := fun j => by
        have h4 := h₃ (2 ^ j * L) (hLL₃.trans (hsc _)) W n z (fun _ => cutC 𝒟 n) (3 * q) y (dg fun _ : W => cutC 𝒟 n) hn (bo j) (fun w w' hw => dg_ne _ hw) (fun w => dg_self _ w) (hyj j) fun w l hr hk => by
          unfold cutC
          rw [cutf_one 𝒟 hr fun i => ?_, Complex.ofReal_one]
          have h2 := hk i
          have h3 : 0 ≤ Cv * 𝒟.ε₁ := by positivity
          nlinarith
        have h5 : (blkD T z (2 ^ j * L) (dg fun _ : W => cutC 𝒟 n) y : Pl T W n) w = T.quant (z w) (2 ^ j * L) (cutC 𝒟 n) (y w) :=
          (blk_diag (hsc1 j) (bo j) (fun w w' hw => dg_ne _ hw) y w).trans (congrArg (fun F => T.quant (z w) (2 ^ j * L) F (y w)) (dg_self (fun _ : W => cutC 𝒟 n) w))
        have h6 := lp.norm_apply_le_norm (p := 2) (by norm_num) ((blkD T z (2 ^ j * L) (dg fun _ : W => cutC 𝒟 n) y : Pl T W n) - y) w
        rw [lp.coeFn_sub, Pi.sub_apply, h5] at h6
        refine h6.trans (h4.trans ?_)
        have h7 : (2 ^ j * L) ^ (-((1 : ℕ) : ℝ)) ≤ (1 / 2) ^ j * 1 := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_one, mul_inv, one_div, inv_pow]
          exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hL1) (by positivity)
        gcongr
        exact le_abs_self _
      have h4 : Tendsto (fun j : ℕ => |C₃| * (3 * q) * ((1 / 2 : ℝ) ^ j * 1)) atTop (nhds (|C₃| * (3 * q) * (0 * 1))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 1).const_mul _
      rw [zero_mul, mul_zero] at h4
      exact squeeze_zero (fun _ => norm_nonneg _) h3 h4
    exact tendsto_nhds_unique h1 h2
  have hlim : ∀ w, Tendsto (fun j => (B j) w) atTop (nhds (totI T h (m w) (y w))) := fun w => by
    have h1 := quant_lim T (tot_contDiff 𝒟 h (m w)) (tot_compact 𝒟 h (m w)) (z w) hL0 (y w)
    have h2 : Zf T (tot 𝒟 h (m w)) (y w) = totI T h (m w) (y w) := by
      have h3 := Zf_tot T h (m w) (cutC_contDiff 𝒟) (cutC_compact 𝒟) (y w)
      rw [hid w] at h3; exact h3
    rw [h2] at h1
    exact h1.congr fun j => (hBw j w).symm
  have hBy : ∀ s : Finset W, ∑ w ∈ s, ‖(B 0) w - totI T h (m w) (y w)‖ ^ 2 ≤ M ^ 2 := fun s => by
    have h1 : Tendsto (fun j => ∑ w ∈ s, ‖(B 0) w - (B j) w‖ ^ 2) atTop (nhds (∑ w ∈ s, ‖(B 0) w - totI T h (m w) (y w)‖ ^ 2)) :=
      tendsto_finsetSum _ fun w _ => ((tendsto_const_nhds.sub (hlim w)).norm).pow 2
    refine le_of_tendsto' h1 fun j => ?_
    have h2 := (fam_sum_sq_le (B 0 - B j) s).trans (pow_le_pow_left₀ (norm_nonneg _) (hsum' j) 2)
    exact h2
  -- the original vector
  have hB0 : (blkD T z L (dg f) v) - x = (blkD T z L (dg f) (v - y)) + (B 0 - x) := by
    have h1 : B 0 = (blkD T z L (dg f) y) := by change blkD T z (2 ^ 0 * L) (dg f) y = _; rw [pow_zero, one_mul]
    have h2 : (blkD T z L (dg f) (v - y)) = (blkD T z L (dg f) v) - (blkD T z L (dg f) y) := (blkD T z L (dg f)).map_sub v y
    rw [h1, h2]; abel
  set e := 4 * q * sml c L with he
  have he0 : 0 ≤ e := by have := sml_pos c L; positivity
  have b1 : ‖(blkD T z L (dg f) (v - y))‖ ≤ |C₄| * 4 * q * L ^ (-(N : ℝ)) := by
    have h1 := bf 0
    rw [pow_zero, one_mul] at h1
    have h2 := (h₄ L hL1 W W n z z (dg f) 1 hn h1).1
    have h3 : ‖blkD T z L (dg f)‖ ≤ |C₄| * L ^ (1 / 50 : ℝ) := by
      refine h2.trans ?_
      rw [mul_one]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hL1 (growth_le P)) (by positivity) (abs_nonneg _)
    calc _ ≤ |C₄| * L ^ (1 / 50 : ℝ) * (4 * q * sml c L) := (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans (mul_le_mul_of_nonneg_left hvy (by positivity))
      _ = |C₄| * 4 * q * (L ^ (1 / 50 : ℝ) * sml c L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hneg (by positivity)
  have heN : e ≤ 4 * q * L ^ (-(N : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hneg) (by positivity)
    exact le_mul_of_one_le_left (sml_pos c L).le (Real.one_le_rpow hL1 (by norm_num))
  have b2 : ‖B 0 - x‖ ≤ 2 * (M + I₁ * e) := by
    refine fam_norm_le (by positivity) fun s => ?_
    have h1 : ∀ w ∈ s, ‖(B 0 - x) w‖ ^ 2 ≤ 2 * ‖(B 0) w - totI T h (m w) (y w)‖ ^ 2 + 2 * (I₁ ^ 2 * ‖(v - y) w‖ ^ 2) := fun w _ => by
      have h2 : (B 0 - x) w = ((B 0) w - totI T h (m w) (y w)) + -(totI T h (m w) ((v - y) w)) := by
        rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hx w, totI_sub]; abel
      rw [h2]
      have h3 := norm_add_le ((B 0) w - totI T h (m w) (y w)) (-(totI T h (m w) ((v - y) w)))
      rw [norm_neg] at h3
      have h4 := h3.trans (add_le_add_right (totI_norm T h (m w) ((v - y) w)) _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ((sq_split _ _).trans (le_of_eq ?_))
      rw [mul_pow]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := (fam_sum_sq_le (v - y) s).trans (pow_le_pow_left₀ (norm_nonneg _) hvy 2)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg I₁)
    have h4 : 0 ≤ M * (I₁ * e) := by positivity
    calc _ ≤ 2 * M ^ 2 + 2 * (I₁ ^ 2 * e ^ 2) := add_le_add (mul_le_mul_of_nonneg_left (hBy s) (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ ≤ _ := by nlinarith [sq_nonneg M, sq_nonneg (I₁ * e)]
  rw [hB0]
  have hLN : 0 ≤ L ^ (-(N : ℝ)) := by positivity
  calc _ ≤ |C₄| * 4 * q * L ^ (-(N : ℝ)) + 2 * (M + I₁ * (4 * q * L ^ (-(N : ℝ)))) := (norm_add_le _ _).trans (add_le_add b1 (b2.trans (by gcongr)))
    _ ≤ _ := by
      rw [hM]
      have h1 : 0 ≤ |C₄| * 4 * q * L ^ (-(N : ℝ)) := by positivity
      nlinarith

end block

end StepsOne
end IsingCompleteness
