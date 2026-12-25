-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockCentre
public import IsingCompleteness.Calculus.BlockRot
public import IsingCompleteness.Calculus.BlockTrans

/-!
# The vectors that are reached by few small motions

They stay localized (`expo_state` in `Calculus/Frame.lean`), so the averages of the boosts at the level of the radius change them only by a negligible part. The elementary motions are products of at most four small motions.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-- The vectors `G(a_1) ⋯ G(a_k) x` with `‖a_i‖ ≤ s`. -/
inductive Orb {ν : Type} [Fintype ν] (z : ν → Plane) (L s : ℝ) (x : T.HH ν) : ℕ → T.HH ν → Prop
  | zero : Orb z L s x 0 x
  | succ {k : ℕ} {y : T.HH ν} (a : ν → Par) : Orb z L s x k y → (∀ i, ‖a i‖ ≤ s) → Orb z L s x (k + 1) (T.expoN z L a y)

variable {ν : Type} [Fintype ν] {z : ν → Plane} {L s : ℝ} {x : T.HH ν}

theorem Orb.norm {k : ℕ} {y : T.HH ν} (h : Orb z L s x k y) : ‖y‖ = ‖x‖ := by
  induction h with
  | zero => rfl
  | succ a _ _ ih => rw [expoN_norm, ih]

theorem expoN_zero (z : ν → Plane) (L : ℝ) : T.expoN z L 0 = ContinuousLinearMap.id ℂ (T.HH ν) := by
  rw [ScalingLimit.expoN, ← HT.map_id]
  refine congrArg HT.map (funext fun i => ?_)
  have h := T.expo_trans (z i) L 0
  rw [T.U_zero] at h
  exact h

theorem Orb.pad {k : ℕ} {y : T.HH ν} (hs : 0 ≤ s) (h : Orb z L s x k y) (m : ℕ) : Orb z L s x (k + m) y := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have h1 := Orb.succ 0 ih fun i => by simpa using hs
    rw [expoN_zero] at h1
    exact h1

/-! ### The elementary motions -/

variable [DecidableEq ν]

theorem expoN_single (z : ν → Plane) (L : ℝ) (i : ν) (p : Par) : T.expoN z L (Pi.single i p) = atF T i (T.expo (z i) L p) := by
  rw [ScalingLimit.expoN, atF]
  refine congrArg HT.map (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same, Function.update_self]
  · rw [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    have h := T.expo_trans (z j) L 0
    rw [T.U_zero] at h
    exact h

/-- The parameter of the elementary motion `κ < 5`. -/
noncomputable def parE (L : ℝ) (κ : Fin 6) (t : ℝ) : Par := if κ.1 < 3 then (t • dirT κ, 0) else if κ = 3 then (0, (t * L, 0)) else (0, (0, t * L))

theorem elF_expoN (z : ν → Plane) (hL : L ≠ 0) (i : ν) (κ : Fin 6) (hκ : κ.1 < 5) (t : ℝ) : (elF T z (i, κ)).op t = T.expoN z L (Pi.single i (parE L κ t)) := by
  rw [expoN_single, elF, facG_op]
  congr 1
  by_cases h3 : κ.1 < 3
  · rw [parE, ite_eq_left h3, elG_trans T (z i) κ h3, T.expo_trans]
  · have h : κ = 3 ∨ κ = 4 := by omega
    have key : ∀ j : Fin 2, (elG T (z i) (if j = 0 then 3 else 4)).op t = T.expo (z i) L (0, if j = 0 then (t * L, 0) else (0, t * L)) := fun j => by
      rw [T.expo_boost, mul_div_cancel_right₀ _ hL, elG_op, ← T.mot_boost, grp_conj T (.boost _ _)]
      refine congrArg T.mot (funext fun x => ?_)
      fin_cases j <;> rfl
    rcases h with rfl | rfl
    · exact key 0
    · exact key 1

theorem dirT_norm (κ : Fin 6) : ‖dirT κ‖ ≤ 1 := by
  unfold dirT
  split <;> simp [Prod.norm_def]

theorem parE_norm (κ : Fin 6) (t : ℝ) (hL : 0 ≤ L) (hs1 : κ.1 < 3 → |t| ≤ s) (hs2 : ¬ κ.1 < 3 → |t| * L ≤ s) (hs : 0 ≤ s) : ‖parE L κ t‖ ≤ s := by
  unfold parE
  split_ifs with h1 h2
  · rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs]
    exact max_le ((mul_le_of_le_one_right (abs_nonneg _) (dirT_norm κ)).trans (hs1 h1)) hs
  · have h3 := hs2 h1
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
    simp only [max_le_iff]
    exact ⟨hs, h3, hs⟩
  · have h3 := hs2 h1
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
    simp only [max_le_iff]
    exact ⟨hs, hs, h3⟩

theorem Orb.elem {k : ℕ} {y : T.HH ν} (h : Orb z L s x k y) (hL : 0 < L) (hs : 0 ≤ s) (i : ν) (κ : Fin 6) (hκ : κ.1 < 5) (t : ℝ) (hs1 : κ.1 < 3 → |t| ≤ s) (hs2 : ¬ κ.1 < 3 → |t| * L ≤ s) :
    Orb z L s x (k + 1) ((elF T z (i, κ)).op t y) := by
  rw [elF_expoN z hL.ne' i κ hκ t]
  refine Orb.succ _ h fun j => ?_
  by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same]; exact parE_norm κ t hL.le hs1 hs2 hs
  · rw [Pi.single_eq_of_ne hj, norm_zero]; exact hs

/-- A small rotation is a product of four small motions. -/
theorem Orb.rot {k : ℕ} {y : T.HH ν} (h : Orb z L s x k y) (hL : 0 < L) (hs : 0 ≤ s) (i : ν) {θ β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 4) (hθ : |θ| ≤ β / 4) (hβL : 4 * β * L ≤ s) (hθL : 4 * (|θ| / β) * L ≤ s) :
    Orb z L s x (k + 4) ((elF T z (i, 5)).op θ y) := by
  obtain ⟨a, b, d, hr, hb, hd, ha⟩ := rot_unequal θ β hβ hβ1 hθ
  rw [elF_rot T z i hr]
  have h0 : 0 ≤ |θ| / β := by positivity
  have h3 : ¬ (3 : Fin 6).1 < 3 := by decide
  have h4 : ¬ (4 : Fin 6).1 < 3 := by decide
  have ha' : |a| * L ≤ s := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le) hβL
    have h5 : |a| ≤ |a + β| + β := by
      have := abs_sub (a + β) β
      rw [add_sub_cancel_right, abs_of_pos hβ] at this; exact this
    have h6 : 4 * θ ^ 2 / β ≤ β := by
      rw [div_le_iff₀ hβ, ← sq_abs]
      nlinarith [abs_nonneg θ]
    linarith
  have hb' : |b| * L ≤ s := le_trans (mul_le_mul_of_nonneg_right (by linarith) hL.le) hθL
  have hd' : |d| * L ≤ s := le_trans (mul_le_mul_of_nonneg_right (hd.trans (le_of_eq (by ring))) hL.le) hθL
  have hβ' : |β| * L ≤ s := by
    rw [abs_of_pos hβ]; refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hL.le) hβL
  exact (((h.elem hL hs i 4 (by decide) d (fun h => absurd h h4) fun _ => hd').elem hL hs i 3 (by decide) β (fun h => absurd h h3) fun _ => hβ').elem hL hs i 4 (by decide) b (fun h => absurd h h4) fun _ => hb').elem
    hL hs i 3 (by decide) a (fun h => absurd h h3) fun _ => ha'

/-! ### Localization -/

variable (Em : T.Embedding ω)

theorem EnergiesIn.mono {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {a b : ℝ} {f : X} (h : EnergiesIn A (Set.Iic a) f) (hab : a ≤ b) : EnergiesIn A (Set.Iic b) f :=
  fun g hg h0 => h g hg fun E hE => h0 E (le_trans hE hab)

/-- The exponent of the small motions. -/
noncomputable def sm (L : ℝ) : ℝ := L ^ (2 * (1 / 1000 : ℝ))

theorem sm_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ sm L := Real.rpow_nonneg hL _

omit [Fintype ν] [DecidableEq ν] in
/-- **Few small motions keep vectors localized.** -/
theorem orb_loc (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ : ℝ) (hY₀ : 0 < Y₀) (n₁ : ℕ) : ∃ c > 0, ∀ kmax : ℕ, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (z : ν → Plane) (ρ ε : ℝ) (x : T.HH ν),
    Fintype.card ν ≤ n₁ → L ^ (1 / 2 : ℝ) ≤ ρ → 2 * ρ ≤ L ^ (1 + 2 * (1 / 1000 : ℝ)) → 0 ≤ ε → T.Occupied x → EnergiesIn (T.stepH ν) (Set.Iic Y₀) x → OnReg Em (balls z fun _ => ρ) ε x →
      ∀ k ≤ kmax, ∀ y, Orb z L (sm L) x k y → T.Occupied y ∧ EnergiesIn (T.stepH ν) (Set.Iic (2 * Y₀)) y ∧
        OnReg Em (balls z fun _ => 2 * ρ) (Real.exp (k * L ^ (1 / 25 : ℝ)) * (ε + k * (Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖x‖))) y := by
  obtain ⟨c, L₁, hc, hst⟩ := expo_state Em hIn hω (2 * Y₀) n₁ (1 / 1000) (by norm_num) le_rfl
  refine ⟨c, hc, fun kmax => ?_⟩
  have ev1 : ∀ᶠ L : ℝ in atTop, (1 + L ^ (-(1 / 2) : ℝ)) ^ kmax ≤ 2 := by
    have h1 : Tendsto (fun L : ℝ => (1 + L ^ (-(1 / 2) : ℝ)) ^ kmax) atTop (nhds ((1 + 0) ^ kmax)) := ((tendsto_rpow_neg_atTop (by norm_num)).const_add 1).pow kmax
    rw [add_zero, one_pow] at h1
    exact (h1.eventually_lt_const one_lt_two).mono fun L h => h.le
  have ev2 : ∀ᶠ L : ℝ in atTop, (kmax : ℝ) ≤ L ^ (1 / 4 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨max (max L₁ L₂) 1, fun L hL ν _ _ z ρ ε x hν hρ hρ2 hε hx hE hreg => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨h2, hk4⟩ := hL₂ L (((le_max_right _ _).trans (le_max_left _ _)).trans hL)
  have hst' := hst L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
  set d := L ^ (1 / 4 : ℝ) with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hL0 _
  have hkd : ∀ k ≤ kmax, (k : ℝ) * d ≤ ρ := fun k hk => by
    have h3 : d * d = L ^ (1 / 2 : ℝ) := by rw [hd, ← Real.rpow_add hL0]; norm_num
    have h4 : (k : ℝ) ≤ kmax := by exact_mod_cast hk
    calc (k : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right (h4.trans hk4) hd0.le
      _ ≤ ρ := h3.le.trans hρ
  set g := 1 + L ^ (-(1 / 2) : ℝ) with hg
  have hg1 : 1 ≤ g := by rw [hg]; linarith [Real.rpow_nonneg hL0.le (-(1 / 2) : ℝ)]
  have hgk : ∀ k ≤ kmax, g ^ k ≤ 2 := fun k hk => (pow_le_pow_right₀ hg1 hk).trans h2
  set E := Real.exp (L ^ (1 / 25 : ℝ)) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  set η := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hη
  have key : ∀ k ≤ kmax, ∀ y, Orb z L (sm L) x k y → T.Occupied y ∧ EnergiesIn (T.stepH ν) (Set.Iic (g ^ k * Y₀)) y ∧ OnReg Em (balls z fun _ => ρ + k * d) (E ^ k * (ε + k * (η * ‖x‖))) y := by
    intro k
    induction k with
    | zero =>
      intro _ y hy
      cases hy
      refine ⟨hx, by simpa using hE, by simpa using hreg⟩
    | succ k ih =>
      intro hk y hy
      cases hy with
      | @succ _ y' a hy' ha =>
        obtain ⟨i1, i2, i3⟩ := ih (by omega) y' hy'
        have hsub : balls z (fun _ => ρ + k * d) ⊆ balls z fun _ => L ^ (1 + 2 * (1 / 1000 : ℝ)) := balls_mono z (by linarith [hkd k (by omega)])
        obtain ⟨j1, j2, j3⟩ := hst' ν (balls z fun _ => ρ + k * d) z a y' _ (g ^ k * Y₀) hν ha hsub i1 (mul_le_mul_of_nonneg_right (hgk k (by omega)) hY₀.le) i2 i3
        refine ⟨j1, ?_, ?_⟩
        · have e : g ^ (k + 1) * Y₀ = g * (g ^ k * Y₀) := by rw [pow_succ]; ring
          rw [e]; exact j2
        · refine OnReg.mono Em j3 ((nbhd_balls z _ _).trans (balls_mono z (by push_cast; linarith))) ?_
          rw [hy'.norm]
          have h5 : η * ‖x‖ ≤ E ^ (k + 1) * (η * ‖x‖) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hE1)
          calc E * (E ^ k * (ε + k * (η * ‖x‖))) + η * ‖x‖ ≤ E * (E ^ k * (ε + k * (η * ‖x‖))) + E ^ (k + 1) * (η * ‖x‖) := by linarith
            _ = _ := by push_cast; ring
  intro k hk y hy
  obtain ⟨i1, i2, i3⟩ := key k hk y hy
  refine ⟨i1, EnergiesIn.mono i2 (mul_le_mul_of_nonneg_right (hgk k hk) hY₀.le), OnReg.mono Em i3 (balls_mono z (by linarith [hkd k hk])) (le_of_eq ?_)⟩
  rw [Real.exp_nat_mul]

end

end Blk

end IsingCompleteness
