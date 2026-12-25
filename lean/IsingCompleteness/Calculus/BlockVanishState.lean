-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockVanishRot

/-!
# Localized vectors under small motions of all six generators

`Lev Em y Yb r E N u`: the vector `u` of `n` clusters is occupied, has energies at most `Yb`, norm at most `N`, and its part outside of the balls of radius `r` about the points `y` is at most `E`. The motions `R(s ζ)`, `|ζ| ≤ 1`, `s = L ^ (-2 + 1/1000)`, in the directions of the six
generators keep this property with slightly worse numbers, and they change the vector by little.
-/

@[expose] public section

namespace IsingCompleteness.Van
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant LimB Steps

/-! ### Numbers -/

theorem rpow_le_rpow_of {L a b : ℝ} (hL : 1 ≤ L) (h : a ≤ b) : L ^ a ≤ L ^ b := Real.rpow_le_rpow_of_exponent_le hL h

/-- Exponentially small numbers are negligible. -/
theorem ev_negl (K c a b N : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hab : b < a) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Real.exp (K * L ^ b) * Real.exp (-(c * L ^ a)) ≤ L ^ (-N) := by
  filter_upwards [ev_dom ((|K| + |N|) / c) a b hb hab] with L h
  have hL : 1 ≤ L := h.1
  have hL0 : 0 < L := by linarith
  refine ⟨hL, ?_⟩
  have hlog := Real.log_nonneg hL
  have hLb : 0 ≤ L ^ b := Real.rpow_nonneg hL0.le _
  rw [← Real.exp_add, Real.rpow_def_of_pos hL0 (-N)]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left h.2 hc.le
  have h2 : c * ((|K| + |N|) / c * (1 + Real.log L + L ^ b)) = (|K| + |N|) * (1 + Real.log L + L ^ b) := by field_simp
  rw [h2] at h1
  have h3 : K * L ^ b ≤ |K| * L ^ b := mul_le_mul_of_nonneg_right (le_abs_self K) hLb
  have h4 : Real.log L * N ≤ |N| * Real.log L := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self N) hlog
  nlinarith [mul_nonneg (abs_nonneg K) hlog, mul_nonneg (abs_nonneg N) hLb, abs_nonneg K, abs_nonneg N]

theorem ev_rpow (K a : ℝ) (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ K ≤ L ^ a :=
  (eventually_ge_atTop 1).and ((tendsto_rpow_atTop ha).eventually_ge_atTop K)

/-- The numbers of the levels. -/
theorem ev_lev (K : ℕ) (s₀ : ℝ) (hs : 0 < s₀) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ (1 + L ^ (-(1 / 2) : ℝ)) ^ K ≤ 2 ∧ s₀ * L + K * L ^ (1 / 4 : ℝ) ≤ L ^ (1 + 2 * (1 / 1000) : ℝ) ∧ s₀ * L + K * L ^ (1 / 4 : ℝ) ≤ (s₀ + 1) * L := by
  have h1 : Tendsto (fun L : ℝ => (1 + L ^ (-(1 / 2) : ℝ)) ^ K) atTop (nhds ((1 + 0) ^ K)) := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_add 1).pow K
  rw [add_zero, one_pow] at h1
  filter_upwards [h1.eventually_le_const (by norm_num : (1 : ℝ) < 2), ev_rpow (s₀ + 1) (2 * (1 / 1000)) (by norm_num), ev_rpow K (3 / 4) (by norm_num)] with L a1 a2 a3
  have hL0 : 0 < L := by linarith [a2.1]
  have h2 : (K : ℝ) * L ^ (1 / 4 : ℝ) ≤ L := by
    calc (K : ℝ) * L ^ (1 / 4 : ℝ) ≤ L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by gcongr; exact a3.2
      _ = L := by rw [← Real.rpow_add hL0]; norm_num
  have h3 : s₀ * L + K * L ^ (1 / 4 : ℝ) ≤ (s₀ + 1) * L := by linarith
  refine ⟨a2.1, a1, h3.trans ?_, h3⟩
  rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left a2.2 hL0.le

/-- The numbers of the rapidities. -/
theorem ev_rap : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (3 / 2000 : ℝ) + 2 ≤ L ^ (2 * (1 / 1000) : ℝ) ∧ (2 : ℝ) ≤ L := by
  filter_upwards [ev_dom 2 (2 * (1 / 1000)) (3 / 2000) (by norm_num) (by norm_num), eventually_ge_atTop 2] with L h h2
  have hlog := Real.log_nonneg h.1
  have : 0 ≤ L ^ (3 / 2000 : ℝ) := Real.rpow_nonneg (by linarith [h.1]) _
  exact ⟨h.1, by linarith [h.2], h2⟩

/-! ### The levels -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- A localized vector with bounded energies. -/
structure Lev {ι : Type} [Fintype ι] (y : ι → Plane) (Yb r E N : ℝ) (u : T.HH ι) : Prop where
  occ : T.Occupied u
  en : EnergiesIn (T.stepH ι) (Set.Iic Yb) u
  loc : OnReg Em (balls y fun _ => r) E u
  nm : ‖u‖ ≤ N

variable {Em} {ι : Type} [Fintype ι] {y : ι → Plane}

theorem Lev.E_nonneg {Yb r E N : ℝ} {u : T.HH ι} (h : Lev Em y Yb r E N u) : 0 ≤ E := (norm_nonneg _).trans h.loc
theorem Lev.N_nonneg {Yb r E N : ℝ} {u : T.HH ι} (h : Lev Em y Yb r E N u) : 0 ≤ N := (norm_nonneg _).trans h.nm

theorem balls_mono {r r' : ℝ} (h : r ≤ r') : (balls y fun _ => r) ⊆ balls y fun _ => r' := fun x hx => by
  have h1 : dist x.2 (y x.1) ≤ r := hx
  exact h1.trans h

theorem Lev.mono {Yb Yb' r r' E E' N N' : ℝ} {u : T.HH ι} (h : Lev Em y Yb r E N u) (h1 : Yb ≤ Yb') (h2 : r ≤ r') (h3 : E ≤ E') (h4 : N ≤ N') : Lev Em y Yb' r' E' N' u where
  occ := h.occ
  en := fun g hg h0 => h.en g hg fun e he => h0 e (le_trans he h1)
  loc := (norm_sub_KE_mono S (balls_mono h2) _).trans (h.loc.trans h3)
  nm := h.nm.trans h4

theorem Lev.sub {Yb r E E' N N' : ℝ} {u w : T.HH ι} (h : Lev Em y Yb r E N u) (h' : Lev Em y Yb r E' N' w) : Lev Em y Yb r (E + E') (N + N') (u - w) where
  occ := by
    have h1 : T.occ u = u := h.occ
    have h2 : T.occ w = w := h'.occ
    change T.occ (u - w) = u - w
    rw [map_sub, h1, h2]
  en := fun g hg h0 => by rw [map_sub, h.en g hg h0, h'.en g hg h0, sub_zero]
  loc := by
    have e : Em.emb ι (u - w) - S.KE ω (balls y fun _ => r) (Em.emb ι (u - w)) = (Em.emb ι u - S.KE ω (balls y fun _ => r) (Em.emb ι u)) - (Em.emb ι w - S.KE ω (balls y fun _ => r) (Em.emb ι w)) := by
      simp only [map_sub]; abel
    change ‖_‖ ≤ _
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add h.loc h'.loc)
  nm := (norm_sub_le _ _).trans (add_le_add h.nm h'.nm)

/-- Averages of localized vectors. -/
theorem Lev.average {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {Yb r E N : ℝ} {υ : Z → ℝ} {w : Z → T.HH ι} (hυ : ∀ ζ, 0 ≤ υ ζ) (hυ1 : ∫ ζ, υ ζ ∂μ = 1) (hυi : Integrable υ μ) (hi : Integrable (fun ζ => υ ζ • w ζ) μ)
    (h : ∀ ζ, υ ζ ≠ 0 → Lev Em y Yb r E N (w ζ)) : Lev Em y Yb r E N (∫ ζ, υ ζ • w ζ ∂μ) := by
  have key : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (A : T.HH ι →L[ℂ] X) (e : ℝ), (∀ ζ, υ ζ ≠ 0 → ‖A (w ζ)‖ ≤ e) → ‖A (∫ ζ, υ ζ • w ζ ∂μ)‖ ≤ e := fun {X} _ _ _ A e hA => by
    rw [← A.integral_comp_comm hi]
    have h1 : ∫ ζ, υ ζ * e ∂μ = e := by rw [integral_mul_const, hυ1, one_mul]
    rw [← h1]
    refine norm_integral_le_of_norm_le (hυi.mul_const e) (Eventually.of_forall fun ζ => ?_)
    rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hυ ζ)]
    by_cases h0 : υ ζ = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hA ζ h0) (hυ ζ)
  refine ⟨?_, fun g hg h0 => ?_, ?_, ?_⟩
  · have h1 := key (T.occ - ContinuousLinearMap.id ℂ _) 0 fun ζ hζ => by
      have : T.occ (w ζ) = w ζ := (h ζ hζ).occ
      simp [this]
    have h2 := norm_le_zero_iff.1 h1
    exact sub_eq_zero.1 h2
  · exact norm_le_zero_iff.1 (key (cfc g (T.stepH ι)) 0 fun ζ hζ => by rw [(h ζ hζ).en g hg h0, norm_zero])
  · exact key ((ContinuousLinearMap.id ℂ _ - S.KE ω (balls y fun _ => r)).comp (Em.emb ι).toContinuousLinearMap) E fun ζ hζ => (h ζ hζ).loc
  · exact key (ContinuousLinearMap.id ℂ _) N fun ζ hζ => (h ζ hζ).nm

variable (Em) (y) in
/-- The levels at the scale `L`: after `k` small motions. -/
def LevK (L Y₀ s₀ E N : ℝ) (k : ℕ) (u : T.HH ι) : Prop :=
  Lev Em y (Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k) (s₀ * L + k * L ^ (1 / 4 : ℝ)) (Real.exp (2 * k * L ^ (1 / 25 : ℝ)) * E) N u

theorem LevK.mono {L Y₀ s₀ E N : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y₀) (hE : 0 ≤ E) {k k' : ℕ} (hk : k ≤ k') {u : T.HH ι} (h : LevK Em y L Y₀ s₀ E N k u) : LevK Em y L Y₀ s₀ E N k' u := by
  have hL0 : 0 < L := by linarith
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Lev.mono h ?_ ?_ ?_ le_rfl
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.rpow_nonneg hL0.le _)) hk) hY
  · gcongr
  · gcongr

theorem LevK.sub {L Y₀ s₀ E E' N N' : ℝ} {k : ℕ} {u w : T.HH ι} (h : LevK Em y L Y₀ s₀ E N k u) (h' : LevK Em y L Y₀ s₀ E' N' k w) : LevK Em y L Y₀ s₀ (E + E') (N + N') k (u - w) := by
  have := Lev.sub h h'
  rw [← mul_add] at this
  exact this

variable (Em) in
/-- **One small motion.** -/
theorem levK_expo (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ s₀ : ℝ) (hY : 0 < Y₀) (hs : 0 < s₀) (K n₁ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (y : ι → Plane) (E N : ℝ) (k : ℕ) (u : T.HH ι) (a : ι → Vec3 × (ℝ × ℝ)),
    Fintype.card ι ≤ n₁ → k ≤ K → (∀ i, ‖a i‖ ≤ L ^ (2 * (1 / 1000) : ℝ)) → Real.exp (-(c * L ^ (1 / 20 : ℝ))) * N ≤ E → LevK Em y L Y₀ s₀ E N k u → LevK Em y L Y₀ s₀ E N (k + 1) ((HT.map fun i => T.expo (y i) L (a i)) u) := by
  classical
  obtain ⟨c, L₀, hc, hst⟩ := expo_state Em hIn hω (2 * Y₀) n₁ (1 / 1000) (by norm_num) le_rfl
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, ev_lev K s₀ hs] with L hL hnum ι _ y E N k u a hcard hk ha hE hu
  obtain ⟨hL1, hn1, hn2, -⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  have hE0 : 0 ≤ E := (mul_nonneg (Real.exp_pos _).le hN).trans hE
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  have h14 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL0.le _
  have hq : 1 ≤ 1 + L ^ (-(1 / 2) : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg hL0.le _)
  have h1 := hst L hL ι (balls y fun _ => s₀ * L + k * L ^ (1 / 4 : ℝ)) y a u (Real.exp (2 * k * L ^ (1 / 25 : ℝ)) * E) (Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k) hcard ha
    (balls_mono ((by gcongr : s₀ * L + k * L ^ (1 / 4 : ℝ) ≤ s₀ * L + K * L ^ (1 / 4 : ℝ)).trans hn2)) hu.occ (by
      calc Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k ≤ Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ K := by gcongr
        _ ≤ Y₀ * 2 := by gcongr
        _ = 2 * Y₀ := mul_comm _ _) hu.en hu.loc
  obtain ⟨h2, h3, h4⟩ := h1
  have hiso : ‖(HT.map fun i => T.expo (y i) L (a i)) u‖ = ‖u‖ := HT.norm_map_of_isometry (fun i => T.expo (y i) L (a i)) (fun i x => T.expo_norm _ _ _ x) u
  refine ⟨h2, ?_, ?_, by rw [hiso]; exact hu.nm⟩
  · have e : Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ (k + 1) = (1 + L ^ (-(1 / 2) : ℝ)) * (Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k) := by rw [pow_succ]; ring
    rw [e]; exact h3
  · refine ((norm_sub_KE_mono S ?_ _).trans h4).trans ?_
    · rintro x ⟨x', hx', hd⟩
      have a1 : dist x' (y x.1) ≤ s₀ * L + k * L ^ (1 / 4 : ℝ) := hx'
      change dist x.2 (y x.1) ≤ s₀ * L + ((k + 1 : ℕ) : ℝ) * L ^ (1 / 4 : ℝ)
      push_cast
      linarith [dist_triangle x.2 x' (y x.1)]
    · set q := L ^ (1 / 25 : ℝ) with hq'
      have hq1 : 1 ≤ q := Real.one_le_rpow hL1 (by norm_num)
      have b1 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) * ‖u‖ ≤ Real.exp (2 * k * q) * E := by
        calc _ ≤ Real.exp (-(c * L ^ (1 / 20 : ℝ))) * N := mul_le_mul_of_nonneg_left hu.nm (Real.exp_pos _).le
          _ ≤ E := hE
          _ ≤ _ := le_mul_of_one_le_left hE0 (Real.one_le_exp (by positivity))
      have b2 : Real.exp q + 1 ≤ Real.exp (2 * q) := by
        have b3 : 2 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
        rw [two_mul, Real.exp_add]; nlinarith
      have b4 : 0 ≤ Real.exp (2 * k * q) * E := by positivity
      calc _ ≤ Real.exp q * (Real.exp (2 * k * q) * E) + Real.exp (2 * k * q) * E := by linarith
        _ = (Real.exp q + 1) * (Real.exp (2 * k * q) * E) := by ring
        _ ≤ Real.exp (2 * q) * (Real.exp (2 * k * q) * E) := mul_le_mul_of_nonneg_right b2 b4
        _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ) * q) * E := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- The size of the small averages in units of `1 / L`. -/
noncomputable def sig (L : ℝ) : ℝ := L ^ (-1 + 1 / 1000 : ℝ)

theorem coord_le (ξ : E₁) {b : ℝ} (h : ‖ξ‖ ≤ b) : ‖ξ.1‖ ≤ b ∧ |ξ.2.1| ≤ b ∧ |ξ.2.2.1| ≤ b ∧ |ξ.2.2.2| ≤ b := by
  have h1 := norm_fst_le ξ
  have h2 := norm_snd_le ξ
  have h3 := norm_fst_le ξ.2
  have h4 := norm_snd_le ξ.2
  have h5 := norm_fst_le ξ.2.2
  have h6 := norm_snd_le ξ.2.2
  rw [Real.norm_eq_abs] at h3 h5 h6
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem norm_left_param (t : ℝ) : ‖(((0 : Vec3), (t, (0 : ℝ))) : Vec3 × (ℝ × ℝ))‖ = |t| := by
  change max ‖(0 : Vec3)‖ (max ‖t‖ ‖(0 : ℝ)‖) = |t|
  rw [norm_zero, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg t), max_eq_right (abs_nonneg t)]

theorem norm_right_param (t : ℝ) : ‖(((0 : Vec3), ((0 : ℝ), t)) : Vec3 × (ℝ × ℝ))‖ = |t| := by
  change max ‖(0 : Vec3)‖ (max ‖(0 : ℝ)‖ ‖t‖) = |t|
  rw [norm_zero, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg t), max_eq_right (abs_nonneg t)]

variable (Em) in
set_option maxHeartbeats 1000000 in
/-- **One motion in the directions of all six generators.** The vector stays localized and changes by little. -/
theorem R_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y₀ s₀ : ℝ) (hY : 0 < Y₀) (hs : 0 < s₀) (K n : ℕ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ (hL : L ≠ 0) (y : Fin n → Plane) (E N : ℝ) (k : ℕ) (u : T.HH (Fin n)) (ζ : Fin n → E₁),
    k + 7 ≤ K → ‖ζ‖ ≤ 1 → Real.exp (-(c * L ^ (1 / 20 : ℝ))) * N ≤ E → LevK Em y L Y₀ s₀ E N k u → LevK Em y L Y₀ s₀ E N (k + 7) ((Gam T y L hL).R ((L⁻¹ * sig L) • ζ) u) ∧
      ‖(Gam T y L hL).R ((L⁻¹ * sig L) • ζ) u - u‖ ≤ C * (L ^ (-(1 / 2000) : ℝ) * ‖u‖ + (Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * E + ((s₀ + 1) * L) ^ 2 * Real.exp (-(c * Real.sqrt ((s₀ + 1) * L))) * ‖u‖)) := by
  obtain ⟨c₁, hc₁, hexpo⟩ := levK_expo Em hIn hω Y₀ s₀ hY hs K n
  obtain ⟨C₂, c₂, r₂, hC₂, hc₂, hr₂, hbo⟩ := boost_first Em hIn hω (2 * Y₀) n
  obtain ⟨C₃, hC₃, htr⟩ := trans_first n T.m_pos (show 0 < 2 * Y₀ by positivity)
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  refine ⟨5 * (C₂ * (2 * (s₀ + 1)) + C₂) + C₃, c, by positivity, hc0, ?_⟩
  filter_upwards [hexpo, ev_lev K s₀ hs, ev_rap, ev_rpow r₂ 1 one_pos] with L hexpo hnum hrap hr₂L hL y E N k u ζ hk hζ hE hu
  obtain ⟨hL1, hn1, hn2, hn3⟩ := hnum
  obtain ⟨-, hrap1, hL2⟩ := hrap
  have hL0 : 0 < L := by linarith
  have hN := Lev.N_nonneg hu
  have hE0 : 0 ≤ E := (mul_nonneg (Real.exp_pos _).le hN).trans hE
  have h20 : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0.le _
  have hE1 : Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) * N ≤ E := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hN) hE
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) h20
  -- the numbers
  set β := L ^ (-1 + 3 / 2000 : ℝ) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hL0 _
  have hβ1 : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hσ0 : 0 < sig L := Real.rpow_pos_of_pos hL0 _
  have hσ1 : sig L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set s := sig L / L with hsd
  have hs1 : s ≤ 1 / 2 := by
    rw [hsd, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  set h := 2 * s / β with hh
  have hh1 : h = 2 * L ^ (-1 - 1 / 2000 : ℝ) := by
    rw [hh, hsd, sig, hβ]
    have e1 : L ^ (-1 + 1 / 1000 : ℝ) = L ^ (-1 - 1 / 2000 : ℝ) * L ^ (-1 + 3 / 2000 : ℝ) * L := by
      rw [← Real.rpow_add hL0]
      conv_rhs => rw [← Real.rpow_add_one hL0.ne']
      norm_num
    rw [e1]
    field_simp
  have hh0 : 0 < h := by rw [hh1]; positivity
  have hhL : L * h = 2 * L ^ (-(1 / 2000) : ℝ) := by
    rw [hh1]
    have : L ^ (-(1 / 2000) : ℝ) = L ^ (-1 - 1 / 2000 : ℝ) * L := by rw [← Real.rpow_add_one hL0.ne']; norm_num
    rw [this]; ring
  have hκ1 : L ^ (-(1 / 2000) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hβL : L * β = L ^ (3 / 2000 : ℝ) := by
    rw [hβ]
    nth_rewrite 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL0]; norm_num
  have hbig : L * (β + h) ≤ L ^ (2 * (1 / 1000) : ℝ) := by rw [mul_add, hβL, hhL]; linarith
  have hσh : sig L / L ≤ h := by
    rw [hh, le_div_iff₀ hβ0]
    have : 0 ≤ s := by positivity
    change s * β ≤ 2 * s
    nlinarith
  -- the coordinates
  set ξ : Fin n → E₁ := sig L • ζ with hξ
  have hξn : ∀ i, ‖ξ i‖ ≤ sig L := fun i => by
    have h1 : ξ i = sig L • ζ i := rfl
    rw [h1, norm_smul, Real.norm_of_nonneg hσ0.le]
    exact mul_le_of_le_one_right hσ0.le ((norm_le_pi_norm ζ i).trans hζ)
  have hξc := fun i => coord_le (ξ i) (hξn i)
  have hw : ∀ i, |(ξ i).2.2.2 / L| ≤ s := fun i => by rw [abs_div, abs_of_pos hL0]; exact div_le_div_of_nonneg_right (hξc i).2.2.2 hL0.le
  have hrb := fun i => rapid_bound hβ0 hβ1 (hw i) hs1
  have hth : Real.tanh β ≠ 0 := ((half_pos hβ0).trans_le (tanh_ge hβ0 hβ1).1).ne'
  have e0 : (L⁻¹ * sig L) • ζ = L⁻¹ • ξ := by rw [hξ, smul_smul]
  rw [e0, Gam_R_eq y hL ξ hth u]
  -- one boost of a localized vector
  set R := (s₀ + 1) * L with hR
  have hRL : L ≤ R := by rw [hR]; nlinarith
  have hR2 : r₂ ≤ R := hr₂L.2.trans ((Real.rpow_one L).le.trans hRL)
  set Er := Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * E + R ^ 2 * Real.exp (-(c * Real.sqrt R)) * ‖u‖ with hEr
  have hEr0 : 0 ≤ Er := by positivity
  set B := C₂ * (2 * (s₀ + 1)) * (L ^ (-(1 / 2000) : ℝ) * ‖u‖) + C₂ * Er with hB
  have hstep : ∀ (j : Fin 2) (k' : ℕ) (η : Fin n → ℝ) (v : T.HH (Fin n)), k' ≤ K → (∀ i, |η i| ≤ β + h) → LevK Em y L Y₀ s₀ E N k' v → LevK Em y L Y₀ s₀ E N (k' + 1) (T.boostH j y η v) := fun j k' η v hk' hη hv => by
    rw [boostH_expo hL j y η]
    refine hexpo (Fin n) y E N k' v _ (by simp) hk' (fun i => ?_) hE1 hv
    refine le_trans ?_ hbig
    have h1 : |L * η i| ≤ L * (β + h) := by rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left (hη i) hL0.le
    split_ifs
    · rw [norm_left_param]; exact h1
    · rw [norm_right_param]; exact h1
  have hYk : ∀ k' : ℕ, k' ≤ K → Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k' ≤ 2 * Y₀ := fun k' hk' => by
    have hq : 1 ≤ 1 + L ^ (-(1 / 2) : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg hL0.le _)
    calc Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ k' ≤ Y₀ * (1 + L ^ (-(1 / 2) : ℝ)) ^ K := by gcongr
      _ ≤ Y₀ * 2 := by gcongr
      _ = 2 * Y₀ := mul_comm _ _
  have hfd : ∀ (j : Fin 2) (k' : ℕ) (η : Fin n → ℝ) (v : T.HH (Fin n)), k' ≤ K → (∀ i, |η i| ≤ h) → ‖v‖ = ‖u‖ → LevK Em y L Y₀ s₀ E N k' v → ‖T.boostH j y η v - v‖ ≤ B := fun j k' η v hk' hη hvn hv => by
    have hkK : (k' : ℝ) ≤ K := by exact_mod_cast hk'
    have h14 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL0.le _
    have h25 : 0 ≤ L ^ (1 / 25 : ℝ) := Real.rpow_nonneg hL0.le _
    have hv' : Lev Em y (2 * Y₀) R (Real.exp (2 * K * L ^ (1 / 25 : ℝ)) * E) N v := Lev.mono hv (hYk k' hk') ((by gcongr : s₀ * L + k' * L ^ (1 / 4 : ℝ) ≤ s₀ * L + K * L ^ (1 / 4 : ℝ)).trans hn3) (by gcongr) le_rfl
    refine (hbo (Fin n) y R _ h j η v (by simp) hR2 hh0 hη hv'.occ hv'.en hv'.loc).trans ?_
    have e1 : C₂ * (h * R) * ‖v‖ = C₂ * (2 * (s₀ + 1)) * (L ^ (-(1 / 2000) : ℝ) * ‖u‖) := by
      rw [hvn, hR]
      calc C₂ * (h * ((s₀ + 1) * L)) * ‖u‖ = C₂ * ((s₀ + 1) * (L * h)) * ‖u‖ := by ring
        _ = _ := by rw [hhL]; ring
    rw [e1, hvn, hB, hEr]
    have h5 : Real.exp (-(c₂ * Real.sqrt R)) ≤ Real.exp (-(c * Real.sqrt R)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
    gcongr
  have hB0 : 0 ≤ B := by positivity
  -- the seven motions
  set η₁ : Fin n → ℝ := fun i => alR ((ξ i).2.2.2 / L) β
  set η₂ : Fin n → ℝ := fun _ => β
  set η₃ : Fin n → ℝ := fun i => xxR ((ξ i).2.2.2 / L) β
  set η₄ : Fin n → ℝ := fun i => yyR ((ξ i).2.2.2 / L) β
  set η₅ : Fin n → ℝ := fun i => (ξ i).2.2.1 / L
  set η₆ : Fin n → ℝ := fun i => (ξ i).2.1 / L
  have b1 : ∀ i, |η₁ i| ≤ h := fun i => (hrb i).1
  have b3 : ∀ i, |η₃ i| ≤ h := fun i => (hrb i).2.1
  have b4 : ∀ i, |η₄ i + η₂ i| ≤ h := fun i => (hrb i).2.2
  have b4' : ∀ i, |η₄ i| ≤ β + h := fun i => by
    have h1 := abs_le.1 (b4 i)
    have h2 : η₂ i = β := rfl
    rw [h2] at h1
    rw [abs_le]; constructor <;> linarith
  have b5 : ∀ i, |η₅ i| ≤ h := fun i => by
    refine le_trans ?_ hσh
    change |(ξ i).2.2.1 / L| ≤ _
    rw [abs_div, abs_of_pos hL0]; exact div_le_div_of_nonneg_right (hξc i).2.2.1 hL0.le
  have b6 : ∀ i, |η₆ i| ≤ h := fun i => by
    refine le_trans ?_ hσh
    change |(ξ i).2.1 / L| ≤ _
    rw [abs_div, abs_of_pos hL0]; exact div_le_div_of_nonneg_right (hξc i).2.1 hL0.le
  have big : ∀ {x : ℝ}, x ≤ h → x ≤ β + h := fun hx => by linarith
  set u₁ := T.boostH 0 y η₁ u with hu₁
  set u₂ := T.boostH 1 y η₂ u₁ with hu₂
  set u₃ := T.boostH 0 y η₃ u₂ with hu₃
  set u₄ := T.boostH 1 y η₄ u₃ with hu₄
  set u₅ := T.boostH 1 y η₅ u₄ with hu₅
  set u₆ := T.boostH 0 y η₆ u₅ with hu₆
  have l₁ := hstep 0 k η₁ u (by omega) (fun i => big (b1 i)) hu
  have l₂ := hstep 1 (k + 1) η₂ u₁ (by omega) (fun i => by change |β| ≤ _; rw [abs_of_pos hβ0]; linarith) l₁
  have l₃ := hstep 0 (k + 2) η₃ u₂ (by omega) (fun i => big (b3 i)) l₂
  have l₄ := hstep 1 (k + 3) η₄ u₃ (by omega) b4' l₃
  have l₅ := hstep 1 (k + 4) η₅ u₄ (by omega) (fun i => big (b5 i)) l₄
  have l₆ := hstep 0 (k + 5) η₆ u₅ (by omega) (fun i => big (b6 i)) l₅
  have n₁ : ‖u₁‖ = ‖u‖ := boostH_norm _ _ _ _
  have n₂ : ‖u₂‖ = ‖u‖ := (boostH_norm _ _ _ _).trans n₁
  have n₃ : ‖u₃‖ = ‖u‖ := (boostH_norm _ _ _ _).trans n₂
  have n₄ : ‖u₄‖ = ‖u‖ := (boostH_norm _ _ _ _).trans n₃
  have n₅ : ‖u₅‖ = ‖u‖ := (boostH_norm _ _ _ _).trans n₄
  have n₆ : ‖u₆‖ = ‖u‖ := (boostH_norm _ _ _ _).trans n₅
  have hσκ : sig L ≤ L ^ (-(1 / 2000) : ℝ) := rpow_le_rpow_of hL1 (by norm_num)
  constructor
  · have e1 : (HT.map fun i => T.U (ξ i).1) = HT.map fun i => T.expo (y i) L ((ξ i).1, 0) := by congr 1; funext i; rw [T.expo_trans]
    rw [e1]
    refine hexpo (Fin n) y E N (k + 6) u₆ _ (by simp) (by omega) (fun i => ?_) hE1 l₆
    have h1 : ‖(((ξ i).1, 0) : Vec3 × (ℝ × ℝ))‖ = ‖(ξ i).1‖ := by rw [Prod.norm_def]; simp
    rw [h1]
    exact ((hξc i).1.trans hσ1).trans (Real.one_le_rpow hL1 (by norm_num))
  · have d₁ : ‖u₁ - u‖ ≤ B := hfd 0 k η₁ u (by omega) b1 rfl hu
    have d₃ : ‖u₃ - u₂‖ ≤ B := hfd 0 (k + 2) η₃ u₂ (by omega) b3 n₂ l₂
    have d₄ : ‖T.boostH 1 y (fun i => η₄ i + η₂ i) u - u‖ ≤ B := hfd 1 k _ u (by omega) b4 rfl hu
    have d₅ : ‖u₅ - u₄‖ ≤ B := hfd 1 (k + 4) η₅ u₄ (by omega) b5 n₄ l₄
    have d₆ : ‖u₆ - u₅‖ ≤ B := hfd 0 (k + 5) η₆ u₅ (by omega) b6 n₅ l₅
    have d₇ : ‖HT.map (fun i => T.U (ξ i).1) u₆ - u₆‖ ≤ C₃ * (L ^ (-(1 / 2000) : ℝ) * ‖u‖) := by
      refine (htr S T rfl _ u₆ (fun i => (ξ i).1) (sig L) ?_ (fun i => (hξc i).1) l₆.occ l₆.en).trans ?_
      · exact (hYk (k + 6) (by omega)).trans_lt (by linarith)
      · rw [n₆, mul_assoc]; gcongr
    have d₄' : ‖u₄ - u‖ ≤ B + B + B := by
      have e1 : u₄ - u = T.boostH 1 y η₄ (u₃ - u₂) + T.boostH 1 y (fun i => η₄ i + η₂ i) (u₁ - u) + (T.boostH 1 y (fun i => η₄ i + η₂ i) u - u) := by
        rw [map_sub, map_sub, hu₄, hu₂, boostH_add]; abel
      rw [e1]
      refine (norm_add₃_le).trans ?_
      rw [boostH_norm, boostH_norm]
      linarith
    have e2 : HT.map (fun i => T.U (ξ i).1) u₆ - u = (HT.map (fun i => T.U (ξ i).1) u₆ - u₆) + (u₆ - u₅) + (u₅ - u₄) + (u₄ - u) := by abel
    rw [e2]
    have hfin : ‖(HT.map (fun i => T.U (ξ i).1) u₆ - u₆) + (u₆ - u₅) + (u₅ - u₄) + (u₄ - u)‖ ≤ C₃ * (L ^ (-(1 / 2000) : ℝ) * ‖u‖) + B + B + (B + B + B) :=
      (norm_add₄_le).trans (by linarith)
    refine hfin.trans ?_
    set q := L ^ (-(1 / 2000) : ℝ) * ‖u‖ with hq
    have hq0 : 0 ≤ q := by positivity
    have c1 : 0 ≤ C₂ * (2 * (s₀ + 1)) * Er := by positivity
    have c2 : 0 ≤ C₂ * q := by positivity
    have c3 : 0 ≤ C₃ * Er := by positivity
    rw [hB]
    nlinarith

end

end IsingCompleteness.Van
