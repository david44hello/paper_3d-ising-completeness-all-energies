-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockFar
public import IsingCompleteness.Calculus.BlockStates

/-!
# Rotations of localized vectors at a fine level

A boost by the angle `β = L^{-498/1000}` keeps localized vectors localized (many steps of `boost_step`), so the other boost has the level `L` on the boosted vector. A rotation by `θ` is a product of boosts with the angles `β` and `θ / β`, so it changes the vector by at most `L |θ| / β`. This gives the product of
two motions up to `L^{-1/2 - 2/1000}`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

/-- A property that one small step keeps holds after many steps. -/
theorem group_steps {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (V : UGroup X) (x : X) (h β : ℝ) (P : ℕ → X → Prop) (h0 : P 0 x)
    (hs : ∀ (k : ℕ) (r t : ℝ), |r| ≤ β → |r| ≤ k * h → |t| ≤ h → P k (V.op r x) → P (k + 1) (V.op t (V.op r x))) : ∀ (k : ℕ) (t : ℝ), |t| ≤ β → |t| ≤ k * h → P k (V.op t x) := by
  intro k
  induction k with
  | zero =>
    intro t _ ht
    have : t = 0 := by
      have h1 : |t| ≤ 0 := by simpa using ht
      exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg t))
    rw [this, V.zero]; exact h0
  | succ k ih =>
    intro t hβ ht
    have hk : (0 : ℝ) < k + 1 := by positivity
    have e : t = t / (k + 1) + t * (k / (k + 1)) := by field_simp; ring
    have h1 : |t / (k + 1)| ≤ h := by
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      refine ht.trans (le_of_eq ?_); push_cast; ring
    have h2 : (k : ℝ) / (k + 1) ≤ 1 := (div_le_one hk).2 (by linarith)
    have h3 : (0 : ℝ) ≤ k / (k + 1) := by positivity
    have h4 : |t * (k / (k + 1))| ≤ β := by
      rw [abs_mul, abs_of_nonneg h3]; exact (mul_le_of_le_one_right (abs_nonneg t) h2).trans hβ
    have h5 : |t * (k / (k + 1))| ≤ k * h := by
      rw [abs_mul, abs_of_nonneg h3]
      have h6 := mul_le_mul_of_nonneg_right ht h3
      refine h6.trans (le_of_eq ?_)
      push_cast; field_simp
    have h7 := hs k _ _ h4 h5 h1 (ih _ h4 h5)
    have h8 : V.op t x = V.op (t / (k + 1)) (V.op (t * (k / (k + 1))) x) := by
      conv_lhs => rw [e, V.add]
      rfl
    rw [h8]; exact h7

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

include Em in
/-- The energies after a boost by the angle `L^{-498/1000}`. -/
theorem boost_energy (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : 0 < Y₀) (n₁ : ℕ) : ∃ L₀ ≥ 1, ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (j : Fin 2) (z : ι → Plane) (x : T.HH ι), Fintype.card ι ≤ n₁ →
    T.Occupied x → EnergiesIn (T.stepH ι) (Set.Iic Y₀) x → ∀ t, |t| ≤ L ^ (-(498 / 1000) : ℝ) → T.Occupied ((elF T z (i, if j = 0 then 3 else 4)).op t x) ∧ EnergiesIn (T.stepH ι) (Set.Iic (8 * Y₀)) ((elF T z (i, if j = 0 then 3 else 4)).op t x) := by
  obtain ⟨c, L₁, -, hst⟩ := expo_state Em hIn hω (8 * Y₀) n₁ (1 / 1000) (by norm_num) le_rfl
  refine ⟨max L₁ 1, le_max_right _ _, fun L hL ι _ _ i j z x hn hx hE t ht => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hst' := hst L ((le_max_left _ _).trans hL)
  set κ : Fin 6 := if j = 0 then 3 else 4 with hκ
  have hκ3 : ¬ κ.1 < 3 := by rw [hκ]; split_ifs <;> decide
  have hκ5 : κ.1 < 5 := by rw [hκ]; split_ifs <;> decide
  set g := 1 + L ^ (-(1 / 2) : ℝ) with hg
  have hs0 : 0 ≤ L ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL0.le _
  have hg1 : 1 ≤ g := by rw [hg]; linarith
  set h := L ^ (-(998 / 1000) : ℝ) with hh
  set m := ⌈L ^ (1 / 2 : ℝ)⌉₊ with hm
  have hm1 : L ^ (1 / 2 : ℝ) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ L ^ (1 / 2 : ℝ) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hL0.le _)).le
  have hgm : ∀ k ≤ m, g ^ k ≤ 8 := fun k hk => by
    have h1 : g ^ k ≤ Real.exp (L ^ (-(1 / 2) : ℝ)) ^ m := by
      refine (pow_le_pow_right₀ hg1 hk).trans (pow_le_pow_left₀ (by linarith) ?_ m)
      rw [hg, add_comm]; exact Real.add_one_le_exp _
    refine h1.trans ?_
    rw [← Real.exp_nat_mul]
    have h2 : (m : ℝ) * L ^ (-(1 / 2) : ℝ) ≤ 2 := by
      have h3 : L ^ (1 / 2 : ℝ) * L ^ (-(1 / 2) : ℝ) = 1 := by rw [← Real.rpow_add hL0]; norm_num
      have h4 : L ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hm2 hs0]
    refine (Real.exp_le_exp.2 h2).trans ?_
    have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h6 := Real.exp_one_lt_d9
    have h7 := Real.exp_pos 1
    rw [h5]; nlinarith
  have htm : |t| ≤ m * h := by
    refine ht.trans ?_
    have h1 : L ^ (-(498 / 1000) : ℝ) = L ^ (1 / 2 : ℝ) * h := by rw [hh, ← Real.rpow_add hL0]; norm_num
    rw [h1]; exact mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hL0.le _)
  have key := group_steps (elF T z (i, κ)) x h |t| (fun k y => k ≤ m → T.Occupied y ∧ EnergiesIn (T.stepH ι) (Set.Iic (g ^ k * Y₀)) y) (fun _ => ⟨hx, by simpa using hE⟩) (fun k r s _ _ hs ih hk => by
    obtain ⟨i1, i2⟩ := ih (by omega)
    set y := (elF T z (i, κ)).op r x with hy
    rw [elF_expoN z hL0.ne' i κ hκ5 s]
    have hpar : ∀ l, ‖(Pi.single i (parE L κ s) : ι → Par) l‖ ≤ L ^ (2 * (1 / 1000) : ℝ) := fun l => by
      by_cases hl : l = i
      · subst hl; rw [Pi.single_eq_same]
        refine parE_norm κ s hL0.le (fun h => absurd h hκ3) (fun _ => ?_) (Real.rpow_nonneg hL0.le _)
        have h1 : h * L = L ^ (2 * (1 / 1000) : ℝ) := by
          rw [hh]; nth_rewrite 2 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; norm_num
        rw [← h1]; exact mul_le_mul_of_nonneg_right hs hL0.le
      · rw [Pi.single_eq_of_ne hl, norm_zero]; exact Real.rpow_nonneg hL0.le _
    have hreg : OnReg Em (∅ : Set (ι × Plane)) ‖y‖ y := (norm_sub_KE_le S _ _).trans (le_of_eq ((Em.emb ι).norm_map y))
    obtain ⟨j1, j2, -⟩ := hst' ι ∅ z (Pi.single i (parE L κ s)) y ‖y‖ (g ^ k * Y₀) hn hpar (Set.empty_subset _) i1 (mul_le_mul_of_nonneg_right (hgm k (by omega)) hY₀.le) i2 hreg
    refine ⟨j1, ?_⟩
    have e : g ^ (k + 1) * Y₀ = g * (g ^ k * Y₀) := by rw [pow_succ]; ring
    rw [e]; exact j2) m t le_rfl htm le_rfl
  exact ⟨key.1, EnergiesIn.mono key.2 (mul_le_mul_of_nonneg_right (hgm m le_rfl) hY₀.le)⟩

/-- **A boost by the angle `L^{-498/1000}` keeps vectors localized.** -/
theorem boost_far (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) (s₀ : ℝ) (hs₀ : 0 < s₀) (N n₁ : ℕ) : ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (j : Fin 2) (z : ι → Plane) (ε : ℝ) (x : T.HH ι),
    Fintype.card ι ≤ n₁ → T.Occupied x → EnergiesIn (T.stepH ι) (Set.Iic Y₀) x → OnReg Em (balls z fun _ => s₀ * L) ε x → ∀ t, |t| ≤ L ^ (-(498 / 1000) : ℝ) →
      OnReg Em (balls z fun _ => 2 * (s₀ * L)) (ε + C * L ^ (-(N : ℝ)) * ‖x‖) ((elF T z (i, if j = 0 then 3 else 4)).op t x) := by
  have hm := T.m_pos
  have hY0 : 0 < Y₀ := by linarith
  obtain ⟨L₁, hL₁1, hen⟩ := boost_energy Em hIn hω Y₀ hY0 n₁
  obtain ⟨c, hc, hstep⟩ := boost_step Em hIn hω (8 * Y₀) (by linarith)
  obtain ⟨C, L₂, hC, hL₂, hstep'⟩ := hstep (N + 1) n₁
  set b := 2 * s₀ / c with hb
  have hb0 : 0 < b := by positivity
  -- the number of the steps
  have ev1 : ∀ᶠ L : ℝ in atTop, b * L ^ (502 / 1000 : ℝ) + 1 ≤ L ^ (6 / 10 : ℝ) := by
    have h1 : Tendsto (fun L : ℝ => L ^ (98 / 1000 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop (b + 1), eventually_ge_atTop 1] with L h2 hL
    have h3 : L ^ (6 / 10 : ℝ) = L ^ (98 / 1000 : ℝ) * L ^ (502 / 1000 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have h4 : 1 ≤ L ^ (502 / 1000 : ℝ) := Real.one_le_rpow hL (by norm_num)
    rw [h3]; nlinarith
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 * L ^ (85 / 100 : ℝ) ≤ s₀ * L := by
    have h1 : Tendsto (fun L : ℝ => L ^ (15 / 100 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop (2 / s₀), eventually_gt_atTop 0] with L h2 hL
    have h3 : L = L ^ (15 / 100 : ℝ) * L ^ (85 / 100 : ℝ) := by
      rw [← Real.rpow_add hL]; norm_num
    have h4 : 2 ≤ s₀ * L ^ (15 / 100 : ℝ) := by rw [div_le_iff₀ hs₀] at h2; linarith
    have h5 : 0 ≤ L ^ (85 / 100 : ℝ) := Real.rpow_nonneg hL.le _
    calc 2 * L ^ (85 / 100 : ℝ) ≤ s₀ * L ^ (15 / 100 : ℝ) * L ^ (85 / 100 : ℝ) := mul_le_mul_of_nonneg_right h4 h5
      _ = s₀ * L := by rw [mul_assoc, ← h3]
  have ev3 : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ s₀ * L := by
    filter_upwards [ev2, eventually_ge_atTop 1] with L h2 hL
    have h3 := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 2 : ℝ) ≤ 85 / 100)
    have h4 : 0 ≤ L ^ (85 / 100 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have ev4 : ∀ᶠ L : ℝ in atTop, 2 * (s₀ * L) ≤ L ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * s₀), eventually_gt_atTop 0] with L h2 hL
    have h3 : L ^ (2 : ℝ) = L * L := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [h3]; nlinarith
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((ev1.and ev2).and (ev3.and ev4))
  refine ⟨C, max (max L₁ L₂) L₃, hC, hL₁1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun L hL ι _ _ i j z ε x hn hx hE hreg t ht => ?_⟩
  have hLL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ L := le_trans hL₁1 hLL1
  have hL0 : 0 < L := by linarith
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hL₃ L ((le_max_right _ _).trans hL)
  have hstep'' := hstep' L (((le_max_right _ _).trans (le_max_left _ _)).trans hL)
  set ρ := s₀ * L with hρ
  have hρ0 : 0 < ρ := by positivity
  set d := L ^ (1 / 4 : ℝ) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg hL0.le _
  set h := c / (2 * ρ) with hh
  have hh0 : 0 < h := by positivity
  set m := ⌈b * L ^ (502 / 1000 : ℝ)⌉₊ with hm
  have hm1 : b * L ^ (502 / 1000 : ℝ) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ L ^ (6 / 10 : ℝ) := (Nat.ceil_lt_add_one (by positivity)).le.trans h1
  have hmd : ∀ k ≤ m, (k : ℝ) * (2 * d) ≤ ρ := fun k hk => by
    have h5 : (k : ℝ) ≤ L ^ (6 / 10 : ℝ) := (by exact_mod_cast hk : (k : ℝ) ≤ m).trans hm2
    have h6 : L ^ (6 / 10 : ℝ) * d = L ^ (85 / 100 : ℝ) := by rw [hd, ← Real.rpow_add hL0]; norm_num
    calc (k : ℝ) * (2 * d) ≤ L ^ (6 / 10 : ℝ) * (2 * d) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 * L ^ (85 / 100 : ℝ) := by rw [← h6]; ring
      _ ≤ ρ := h2
  have htm : L ^ (-(498 / 1000) : ℝ) ≤ m * h := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm1 hh0.le)
    have h5 : L ^ (502 / 1000 : ℝ) = L ^ (-(498 / 1000) : ℝ) * L := by nth_rewrite 3 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; norm_num
    rw [hb, hh, hρ, h5]; field_simp
  set δ := C * L ^ (-((N + 1 : ℕ) : ℝ)) * ‖x‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set V := elF T z (i, if j = 0 then 3 else 4) with hV
  have key := group_steps V x h (L ^ (-(498 / 1000) : ℝ)) (fun k y => k ≤ m → OnReg Em (balls z fun _ => ρ + k * (2 * d)) (ε + k * δ) y) (fun _ => by simpa using hreg) (fun k r s hr _ hs ih hk => by
    obtain ⟨i1, i2⟩ := hen L hLL1 ι i j z x hn hx hE r hr
    have i3 := ih (by omega)
    have h5 : (0 : ℝ) ≤ k * (2 * d) := by positivity
    have h6 := hmd k (by omega)
    have h7 : |s| * (ρ + k * (2 * d)) ≤ c := by
      calc |s| * (ρ + k * (2 * d)) ≤ h * (2 * ρ) := mul_le_mul hs (by linarith) (by linarith) hh0.le
        _ = c := by rw [hh]; field_simp
    have h8 := hstep'' ι i j z (ρ + k * (2 * d)) (ε + k * δ) s (V.op r x) hn (h3.trans (by linarith)) (by linarith) h7 i1 i2 i3
    rw [V.norm] at h8
    refine OnReg.mono Em h8 (balls_mono z (by push_cast; linarith)) (le_of_eq ?_)
    rw [hδ]; push_cast; ring) m t ht (ht.trans htm) le_rfl
  refine OnReg.mono Em key (balls_mono z (by linarith [hmd m le_rfl])) ?_
  have h9 : (m : ℝ) * δ ≤ C * L ^ (-(N : ℝ)) * ‖x‖ := by
    have h10 : (m : ℝ) ≤ L := hm2.trans ((Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (6 / 10 : ℝ) ≤ 1)).trans (Real.rpow_one L).le)
    have h11 : L * L ^ (-((N + 1 : ℕ) : ℝ)) = L ^ (-(N : ℝ)) := by
      nth_rewrite 1 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; congr 1; push_cast; ring
    calc (m : ℝ) * δ ≤ L * δ := mul_le_mul_of_nonneg_right h10 hδ0
      _ = C * (L * L ^ (-((N + 1 : ℕ) : ℝ))) * ‖x‖ := by rw [hδ]; ring
      _ = _ := by rw [h11]
  linarith

/-- **The elementary motions change localized vectors little**: translations by `t` at the level one, boosts at the level `L`, rotations at the level `L^{1498/1000}`. -/
theorem elem_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : T.m ≤ Y₀) (s₀ : ℝ) (hs₀ : 0 < s₀) (n₁ : ℕ) : ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (κ : Fin 6) (z : ι → Plane) (ε : ℝ) (x : T.HH ι),
    Fintype.card ι ≤ n₁ → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ι) (Set.Iic Y₀) x → OnReg Em (balls z fun _ => s₀ * L) ε x → ∀ t, (κ = 5 → |t| ≤ L ^ (-(498 / 1000) : ℝ) / 4) →
      ‖(elF T z (i, κ)).op t x - x‖ ≤ C * (‖x‖ * (L ^ (-1 : ℝ) + |t| * (if κ.1 < 3 then 1 else if κ.1 < 5 then L else L ^ (1498 / 1000 : ℝ))) + L ^ D * ε) := by
  have hm := T.m_pos
  have hY0 : 0 < Y₀ := by linarith
  obtain ⟨C₁, hC₁, hcen⟩ := centre_tail Em hIn hω (8 * Y₀) (by linarith)
  obtain ⟨C, D, L₁, hC, hD, hL₁, hcen'⟩ := hcen 1 n₁
  obtain ⟨L₂, hL₂, hen⟩ := boost_energy Em hIn hω Y₀ hY0 n₁
  obtain ⟨C₂, L₃, hC₂, hL₃, hfar⟩ := boost_far Em hIn hω Y₀ hY₀ s₀ hs₀ (1 + ⌈D⌉₊) n₁
  have hcG := cG_nonneg 1
  have ev3 : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ s₀ * L := by
    have h1 : Tendsto (fun L : ℝ => L ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_ge_atTop s₀⁻¹, eventually_gt_atTop 0] with L h2 hL
    have h3 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL]; norm_num
    have h4 : 1 ≤ s₀ * L ^ (1 / 2 : ℝ) := by rw [inv_le_iff_one_le_mul₀ hs₀] at h2; linarith
    calc L ^ (1 / 2 : ℝ) ≤ (s₀ * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) h4
      _ = s₀ * L := by rw [mul_assoc, h3]
  have ev4 : ∀ᶠ L : ℝ in atTop, 2 * (s₀ * L) ≤ L ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * s₀), eventually_gt_atTop 0] with L h2 hL
    have h3 : L ^ (2 : ℝ) = L * L := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [h3]; nlinarith
  have ev5 : ∀ᶠ L : ℝ in atTop, L ^ (-(498 / 1000) : ℝ) ≤ 1 / 4 := (tendsto_rpow_neg_atTop (by norm_num)).eventually_le_const (by norm_num)
  obtain ⟨L₄, hL₄⟩ := eventually_atTop.1 ((ev3.and ev4).and ev5)
  set M₀ := C₁ * (2 * s₀) with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set C' := 6 * (C * (1 + C₂)) + 9 * cG 1 * (M₀ + 8 * Y₀) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C', D, max (max L₁ L₂) (max L₃ L₄), hC'0, hD, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun L hL ι _ _ i κ z ε x hn hε hx hE hreg t ht => ?_⟩
  have hLL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLL2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLL3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := hL₁.trans hLL1
  have hL0 : 0 < L := by linarith
  obtain ⟨⟨h3, h4⟩, h5⟩ := hL₄ L (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
  have hsL : 0 < s₀ * L := by positivity
  have hLi : 0 < L ^ (-1 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hLD : 0 < L ^ D := Real.rpow_pos_of_pos hL0 _
  have hE' : EnergiesIn (T.stepH ι) (Set.Iic (8 * Y₀)) x := EnergiesIn.mono hE (by linarith)
  have hreg' : OnReg Em (balls z fun _ => 2 * (s₀ * L)) ε x := OnReg.mono Em hreg (balls_mono z (by linarith)) le_rfl
  have hMeq : C₁ * (2 * (s₀ * L)) = M₀ * L := by rw [hM₀]; ring
  -- the averages of the boosts
  have hb : ∀ (j : Fin 2) (ε' : ℝ) (y : T.HH ι), 0 ≤ ε' → T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic (8 * Y₀)) y → OnReg Em (balls z fun _ => 2 * (s₀ * L)) ε' y →
      ‖y - smo (spd (elF T z (i, if j = 0 then 3 else 4)) (M₀ * L)⁻¹) 0 y‖ ≤ C * (L ^ (-1 : ℝ) * ‖y‖ + L ^ D * ε') := fun j ε' y h0 h1 h2 h6 => by
    have h7 := hcen' L hLL1 ι i j z (2 * (s₀ * L)) ε' y hn (by linarith) h4 h0 h1 h2 h6
    rw [hMeq] at h7
    simpa using h7
  have hML : 0 < M₀ * L := by positivity
  set e := C * (1 + C₂) * (L ^ (-1 : ℝ) * ‖x‖ + L ^ D * ε) with he
  have hrest : 0 ≤ L ^ (-1 : ℝ) * ‖x‖ + L ^ D * ε := by positivity
  have hbx : ∀ j : Fin 2, ‖x - smo (spd (elF T z (i, if j = 0 then 3 else 4)) (M₀ * L)⁻¹) 0 x‖ ≤ e := fun j => by
    refine (hb j ε x hε hx hE' hreg').trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (by linarith)) hrest
  have he0 : 0 ≤ e := by positivity
  by_cases hκ3 : κ.1 < 3
  · -- translations
    rw [ite_eq_left hκ3, mul_one]
    have h6 := trans_tail T (Y := 2 * Y₀) (by linarith) z i κ hκ3 (EnergiesIn.mono hE (by linarith : Y₀ ≤ 2 * Y₀))
    have h7 := op_diff (spd (elF T z (i, κ)) (4 * (2 * Y₀))⁻¹) x (4 * (2 * Y₀) * t)
    have h8 : (spd (elF T z (i, κ)) (4 * (2 * Y₀))⁻¹).op (4 * (2 * Y₀) * t) = (elF T z (i, κ)).op t := by
      change (elF T z (i, κ)).op ((4 * (2 * Y₀))⁻¹ * (4 * (2 * Y₀) * t)) = _
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [h8, h6, sub_self, norm_zero, mul_zero, zero_add, abs_mul, abs_of_pos (by positivity : 0 < 4 * (2 * Y₀))] at h7
    refine h7.trans ?_
    have a1 : cG 1 * (8 * Y₀) ≤ C' := by
      have : 0 ≤ 6 * (C * (1 + C₂)) := by positivity
      have h9 : 0 ≤ cG 1 * (8 * Y₀) := by positivity
      have h10 : 0 ≤ cG 1 * M₀ := by positivity
      rw [hC']; linarith
    calc cG 1 * ‖x‖ * (4 * (2 * Y₀) * |t|) = cG 1 * (8 * Y₀) * (‖x‖ * |t|) := by ring
      _ ≤ C' * (‖x‖ * |t|) := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ C' * (‖x‖ * (L ^ (-1 : ℝ) + |t|) + L ^ D * ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hC'0
        have : 0 ≤ ‖x‖ * L ^ (-1 : ℝ) := by positivity
        have : 0 ≤ L ^ D * ε := by positivity
        linarith
  rw [ite_eq_right hκ3]
  have a2 : 6 * (C * (1 + C₂)) ≤ C' := by
    have : 0 ≤ 9 * cG 1 * (M₀ + 8 * Y₀) := by positivity
    rw [hC']; linarith
  have a3 : 9 * cG 1 * M₀ ≤ C' := by
    have h9 : 0 ≤ cG 1 * (8 * Y₀) := by positivity
    have h10 : 0 ≤ C * (1 + C₂) := by positivity
    rw [hC']; linarith
  -- the common end
  have hend : ∀ lev : ℝ, 0 ≤ lev → ‖(elF T z (i, κ)).op t x - x‖ ≤ 6 * e + 9 * cG 1 * ‖x‖ * (M₀ * (|t| * lev)) → ‖(elF T z (i, κ)).op t x - x‖ ≤ C' * (‖x‖ * (L ^ (-1 : ℝ) + |t| * lev) + L ^ D * ε) := fun lev hl h => by
    refine h.trans ?_
    have b1 : 6 * e ≤ C' * (L ^ (-1 : ℝ) * ‖x‖ + L ^ D * ε) := by
      rw [he, ← mul_assoc, ← mul_assoc, ← mul_assoc] at *
      exact mul_le_mul_of_nonneg_right (by linarith) hrest
    have b2 : 9 * cG 1 * M₀ * (‖x‖ * (|t| * lev)) ≤ C' * (‖x‖ * (|t| * lev)) := mul_le_mul_of_nonneg_right a3 (by positivity)
    calc 6 * e + 9 * cG 1 * ‖x‖ * (M₀ * (|t| * lev)) = 6 * e + 9 * cG 1 * M₀ * (‖x‖ * (|t| * lev)) := by ring
      _ ≤ C' * (L ^ (-1 : ℝ) * ‖x‖ + L ^ D * ε) + C' * (‖x‖ * (|t| * lev)) := add_le_add b1 b2
      _ = _ := by ring
  by_cases hκ5 : κ.1 < 5
  · -- boosts
    rw [ite_eq_left hκ5]
    refine hend L hL0.le ?_
    have h6 : ∃ j : Fin 2, κ = if j = 0 then 3 else 4 := by
      have : κ = 3 ∨ κ = 4 := by omega
      rcases this with h | h
      · exact ⟨0, by rw [h]; rfl⟩
      · exact ⟨1, by rw [h]; rfl⟩
    obtain ⟨j, hj⟩ := h6
    have h7 := op_diff (spd (elF T z (i, κ)) (M₀ * L)⁻¹) x (M₀ * L * t)
    have h8 : (spd (elF T z (i, κ)) (M₀ * L)⁻¹).op (M₀ * L * t) = (elF T z (i, κ)).op t := by
      change (elF T z (i, κ)).op ((M₀ * L)⁻¹ * (M₀ * L * t)) = _
      rw [← mul_assoc, inv_mul_cancel₀ hML.ne', one_mul]
    rw [h8, abs_mul, abs_of_pos hML] at h7
    have h9 := hbx j
    rw [← hj] at h9
    have h10 : 0 ≤ cG 1 * ‖x‖ * (M₀ * (|t| * L)) := by positivity
    calc _ ≤ 2 * e + cG 1 * ‖x‖ * (M₀ * L * |t|) := h7.trans (by linarith)
      _ = 2 * e + cG 1 * ‖x‖ * (M₀ * (|t| * L)) := by ring
      _ ≤ _ := by linarith
  · -- rotations
    rw [ite_eq_right hκ5]
    have hκ : κ = 5 := by omega
    subst hκ
    refine hend _ (Real.rpow_nonneg hL0.le _) ?_
    set β := L ^ (-(498 / 1000) : ℝ) with hβ
    have hβ0 : 0 < β := Real.rpow_pos_of_pos hL0 _
    set y := (elF T z (i, 3)).op β x with hy
    obtain ⟨i1, i2⟩ := hen L hLL2 ι i 0 z x hn hx hE β (abs_of_pos hβ0).le
    have i3 := hfar L hLL3 ι i 0 z ε x hn hx hE hreg β (abs_of_pos hβ0).le
    have hyn : ‖y‖ = ‖x‖ := (elF T z (i, 3)).norm β x
    set ε' := ε + C₂ * L ^ (-((1 + ⌈D⌉₊ : ℕ) : ℝ)) * ‖x‖ with hε'
    have hε'0 : 0 ≤ ε' := by positivity
    have h6 : ‖y - smo (spd (elF T z (i, 4)) (M₀ * L)⁻¹) 0 y‖ ≤ e := by
      refine (hb 1 ε' y hε'0 i1 i2 i3).trans ?_
      rw [hyn]
      have h7 : L ^ D * L ^ (-((1 + ⌈D⌉₊ : ℕ) : ℝ)) ≤ L ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hL0]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        push_cast
        linarith [Nat.le_ceil D]
      have h8 : L ^ D * ε' ≤ L ^ D * ε + C₂ * (L ^ (-1 : ℝ) * ‖x‖) := by
        calc L ^ D * ε' = L ^ D * ε + C₂ * (L ^ D * L ^ (-((1 + ⌈D⌉₊ : ℕ) : ℝ))) * ‖x‖ := by rw [hε']; ring
          _ ≤ L ^ D * ε + C₂ * L ^ (-1 : ℝ) * ‖x‖ := by gcongr
          _ = _ := by ring
      have h9 : 0 ≤ C₂ * (L ^ D * ε) := by positivity
      rw [he, mul_assoc C]
      refine mul_le_mul_of_nonneg_left ?_ hC
      linarith
    have h7 := rot_diff T z i hβ0 h5 (ht rfl) hML x (fun κ hκ => by
      rcases hκ with rfl | rfl
      · exact hbx 0
      · exact hbx 1) h6
    refine h7.trans (le_of_eq ?_)
    have h8 : β⁻¹ * L = L ^ (1498 / 1000 : ℝ) := by
      rw [hβ, ← Real.rpow_neg hL0.le]; nth_rewrite 2 [← Real.rpow_one L]; rw [← Real.rpow_add hL0]; norm_num
    rw [← h8, div_eq_mul_inv]; ring

end

end Blk

end IsingCompleteness
