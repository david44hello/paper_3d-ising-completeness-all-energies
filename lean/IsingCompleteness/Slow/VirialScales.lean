-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.Defs

/-!
# The numbers of a tower
-/

@[expose] public section

namespace IsingCompleteness
open Filter

namespace Virial

theorem ev_exp (a C : ℝ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, C * t ^ a ≤ Real.exp (b * t ^ g) := by
  have h1 : Tendsto (fun t : ℝ => t ^ g) atTop atTop := tendsto_rpow_atTop hg
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / g) b hb).comp h1
  have h3 : ∀ᶠ t : ℝ in atTop, (t ^ g) ^ (a / g) * Real.exp (-b * t ^ g) < 1 / (|C| + 1) := h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h3, eventually_gt_atTop 0] with t ht ht0
  have h4 : (t ^ g) ^ (a / g) = t ^ a := by
    rw [← Real.rpow_mul ht0.le]
    congr 1
    field_simp
  rw [h4, lt_div_iff₀ (by positivity)] at ht
  have h5 : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  have h6 : Real.exp (-b * t ^ g) * Real.exp (b * t ^ g) = 1 := by
    rw [← Real.exp_add]
    simp
  have h7 : 0 < Real.exp (b * t ^ g) := Real.exp_pos _
  have h8 : t ^ a * Real.exp (-b * t ^ g) * (|C| + 1) * Real.exp (b * t ^ g) = t ^ a * (|C| + 1) := by
    calc _ = t ^ a * (|C| + 1) * (Real.exp (-b * t ^ g) * Real.exp (b * t ^ g)) := by ring
      _ = _ := by rw [h6, mul_one]
  have h9 : t ^ a * (|C| + 1) ≤ Real.exp (b * t ^ g) := by
    rw [← h8]
    calc _ ≤ 1 * Real.exp (b * t ^ g) := mul_le_mul_of_nonneg_right ht.le h7.le
      _ = _ := one_mul _
  nlinarith [le_abs_self C]

theorem ev_log (C : ℝ) {g : ℝ} (hg : 0 < g) : ∀ᶠ t : ℝ in atTop, C * Real.log t ≤ t ^ g := by
  have h1 := (isLittleO_log_rpow_atTop hg).bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
  have h2 : 0 ≤ Real.log t := Real.log_nonneg ht1
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at ht
  nlinarith [le_abs_self C]

theorem ev_all {p : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, p t) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, p t := by
  obtain ⟨t₀, ht⟩ := eventually_atTop.1 h
  exact ⟨max t₀ 1, le_max_right _ _, fun t h => ht t ((le_max_left _ _).trans h)⟩

/-- The next scale is the smallest number `2^j L` with the property. -/
theorem nextScale_spec {L : ℝ} (hL : 1 ≤ L) (X : ℝ) : ∃ j : ℕ, nextScale L X = 2 ^ j * L ∧ X ≤ Real.exp ((2 ^ j * L) ^ (1 / 100 : ℝ)) ∧ ∀ i : ℕ, X ≤ Real.exp ((2 ^ i * L) ^ (1 / 100 : ℝ)) → j ≤ i := by
  have hne : {k : ℕ | X ≤ Real.exp ((2 ^ k * L) ^ (1 / 100 : ℝ))}.Nonempty := by
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * L) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
    have h2 := (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (y := (1 / 100 : ℝ)) (by norm_num)).comp h1)).eventually_ge_atTop X
    obtain ⟨k, hk⟩ := h2.exists
    exact ⟨k, hk⟩
  exact ⟨_, rfl, Nat.sInf_mem hne, fun i hi => Nat.sInf_le hi⟩

theorem le_nextScale {L : ℝ} (hL : 1 ≤ L) (X : ℝ) : L ≤ nextScale L X := by
  obtain ⟨j, hj, -⟩ := nextScale_spec hL X
  rw [hj]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)

theorem dyadic_lt {L : ℝ} (hL : 1 ≤ L) {j k : ℕ} : (2 : ℝ) ^ k * L < 2 ^ j * L ↔ k < j := by
  rw [mul_lt_mul_iff_left₀ (by linarith : (0 : ℝ) < L)]
  exact pow_lt_pow_iff_right₀ one_lt_two

/-- The tower for the threshold `M`: the scales above `M`. -/
noncomputable def scalesM (C₃ L M : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n + 1, X => if nextScale L X ≤ M then [] else nextScale L X ^ 3 :: scalesM C₃ L M n (C₃ * nextScale L X ^ 3)

theorem scalesM_self (C₃ L : ℝ) (n : ℕ) (X : ℝ) : scalesM C₃ L L n X = scales C₃ L n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [scalesM, scales, ih]

theorem scalesM_nil {C₃ L M : ℝ} {n : ℕ} {X : ℝ} (h : nextScale L X ≤ M) : scalesM C₃ L M n X = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [scalesM, h]

theorem scalesM_cons {C₃ L M : ℝ} {n : ℕ} {X : ℝ} (h : M < nextScale L X) : scalesM C₃ L M (n + 1) X = nextScale L X ^ 3 :: scalesM C₃ L M n (C₃ * nextScale L X ^ 3) := by
  simp [scalesM, not_le.2 h]

/-- The potential that bounds all products over a tower. -/
noncomputable def Gf (x : ℝ) : ℝ := 2 - 1 / Real.log x

/-- What is used of the numbers `x = nextScale L X`. -/
structure ScaleFacts (C₃ D δ r x : ℝ) : Prop where
  one : 1 ≤ x
  log : 3 ≤ Real.log x
  half : C₃ * x ^ 3 ≤ Real.exp ((x / 2) ^ (1 / 100 : ℝ))
  sqrt : C₃ * x ^ 3 ≤ Real.exp ((Real.sqrt x / 2) ^ (1 / 100 : ℝ))
  rate : (x ^ 2) ^ (1 / 20 : ℝ) ≤ r * (x ^ 3) ^ (1 / 20 : ℝ)
  size : D * (x ^ 3) ^ (-(1 / 2) : ℝ) ≤ 1 / (3 * Real.log x)
  norm : D * (x ^ 3) ^ (-(δ / 4)) ≤ 1 / (3 * Real.log x)
  room : Real.exp (x ^ (1 / 100 : ℝ)) + (x ^ 3) ^ (1 / 4 : ℝ) ≤ Real.exp (2 * (x ^ 3) ^ (1 / 100 : ℝ))
  room' : Real.exp ((2 * x) ^ (1 / 100 : ℝ)) + x ^ (1 / 4 : ℝ) ≤ Real.exp (2 * x ^ (1 / 100 : ℝ))
  cube : x ^ 3 ≤ Real.exp ((x ^ 3) ^ (1 / 100 : ℝ))
  jump : (2 * x) ^ 3 ≤ Real.exp (x ^ (1 / 40 : ℝ))
  dbl : 2 * x ≤ Real.exp (x ^ (1 / 40 : ℝ))

theorem ev_facts (C₃ D : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) : ∀ᶠ x : ℝ in atTop, ScaleFacts C₃ D δ r x := by
  have hc : 0 < (1 / 2 : ℝ) ^ (1 / 100 : ℝ) := by positivity
  have e1 := ev_exp 3 C₃ hc (show (0 : ℝ) < 1 / 100 by norm_num)
  have e2 := ev_exp 3 C₃ hc (show (0 : ℝ) < 1 / 200 by norm_num)
  have e3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop (1 / r)
  have e4 := ev_log (3 * |D|) (show (0 : ℝ) < 3 / 2 by norm_num)
  have e5 := ev_log (3 * |D|) (show (0 : ℝ) < 3 * (δ / 4) by positivity)
  have e6 := ev_exp (3 / 4) 1 (show (0 : ℝ) < 1 / 100 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)
  have e8 := ev_exp 3 1 one_pos (show (0 : ℝ) < 3 / 100 by norm_num)
  have e9 := ev_exp 3 8 one_pos (show (0 : ℝ) < 1 / 40 by norm_num)
  have e10 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop 100
  have e7 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, eventually_ge_atTop 1] with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hx
  have hx0 : 0 < x := by linarith
  have n3 : ∀ y : ℝ, (x ^ 3) ^ y = x ^ (3 * y) := fun y => by rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx0.le]; norm_num
  have p3 : x ^ (3 : ℝ) = x ^ 3 := by rw [← Real.rpow_natCast x 3]; norm_num
  have hlog : 0 < Real.log x := by linarith
  rw [p3] at e1 e2 e8 e9
  have a100 : (100 : ℝ) ≤ x ^ (1 / 100 : ℝ) := e10
  have hexp : ∀ y : ℝ, 1 ≤ y → Real.exp y + Real.exp (1 / 100 * x ^ (1 / 100 : ℝ)) ≤ Real.exp (y + 1 / 100 * x ^ (1 / 100 : ℝ)) := fun y hy => by
    set z := 1 / 100 * x ^ (1 / 100 : ℝ) with hz
    have hz1 : 1 ≤ z := by simp only [hz]; linarith
    have b1 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have b2 : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    rw [Real.exp_add]
    nlinarith
  have q1 : x ^ (3 / 4 : ℝ) ≤ Real.exp (1 / 100 * x ^ (1 / 100 : ℝ)) := by linarith
  refine ⟨hx, e7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (x / 2) ^ (1 / 100 : ℝ) = (1 / 2 : ℝ) ^ (1 / 100 : ℝ) * x ^ (1 / 100 : ℝ) := by rw [← Real.mul_rpow (by norm_num) hx0.le]; congr 1; ring
    rw [this]; exact e1
  · have : (Real.sqrt x / 2) ^ (1 / 100 : ℝ) = (1 / 2 : ℝ) ^ (1 / 100 : ℝ) * x ^ (1 / 200 : ℝ) := by
      have h1 : x ^ (1 / 200 : ℝ) = Real.sqrt x ^ (1 / 100 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
      rw [h1, ← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg x)]; congr 1; ring
    rw [this]; exact e2
  · have h1 : (x ^ 2) ^ (1 / 20 : ℝ) = x ^ (1 / 10 : ℝ) := by rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
    have h2 : (x ^ 3) ^ (1 / 20 : ℝ) = x ^ (1 / 20 : ℝ) * x ^ (1 / 10 : ℝ) := by rw [n3, ← Real.rpow_add hx0]; norm_num
    rw [h1, h2, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rwa [div_le_iff₀ hr, mul_comm] at e3
  · have h1 : (x ^ 3) ^ (-(1 / 2) : ℝ) = (x ^ (3 / 2 : ℝ))⁻¹ := by rw [n3, ← Real.rpow_neg hx0.le]; norm_num
    have h2 : 0 < x ^ (3 / 2 : ℝ) := by positivity
    rw [h1, ← div_eq_mul_inv, div_le_div_iff₀ h2 (by positivity)]
    nlinarith [le_abs_self D]
  · have h1 : (x ^ 3) ^ (-(δ / 4)) = (x ^ (3 * (δ / 4)))⁻¹ := by rw [n3, ← Real.rpow_neg hx0.le]; congr 1; ring
    have h2 : 0 < x ^ (3 * (δ / 4)) := by positivity
    rw [h1, ← div_eq_mul_inv, div_le_div_iff₀ h2 (by positivity)]
    nlinarith [le_abs_self D]
  · have h1 : (x ^ 3) ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by rw [n3]; norm_num
    rw [h1]
    refine (add_le_add le_rfl q1).trans ((hexp _ (by linarith)).trans (Real.exp_le_exp.2 ?_))
    have h2 : x ^ (1 / 100 : ℝ) ≤ (x ^ 3) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow hx0.le (le_self_pow₀ hx (by norm_num)) (by norm_num)
    linarith
  · have h1 : (2 * x) ^ (1 / 100 : ℝ) ≤ 3 / 2 * x ^ (1 / 100 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
        _ ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : x ^ (1 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have h3 : (100 : ℝ) ≤ (2 * x) ^ (1 / 100 : ℝ) := a100.trans (Real.rpow_le_rpow hx0.le (by linarith) (by norm_num))
    refine (add_le_add le_rfl (h2.trans q1)).trans ((hexp _ (by linarith)).trans (Real.exp_le_exp.2 ?_))
    linarith
  · have h1 : (x ^ 3) ^ (1 / 100 : ℝ) = x ^ (3 / 100 : ℝ) := by rw [n3]; norm_num
    rw [h1]; simpa only [one_mul] using e8
  · rw [one_mul] at e9
    calc (2 * x) ^ 3 = 8 * x ^ 3 := by ring
      _ ≤ _ := e9
  · rw [one_mul] at e9
    have : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
    linarith

theorem Gf_one_le {x : ℝ} (h : 3 ≤ Real.log x) : 1 + 1 / (3 * Real.log x) ≤ Gf x := by
  have hx : 0 < Real.log x := by linarith
  have h1 : 1 / Real.log x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h
  have h2 : 1 / (3 * Real.log x) = 1 / 3 * (1 / Real.log x) := by field_simp
  unfold Gf
  rw [h2]
  linarith

theorem Gf_ge_one {x : ℝ} (h : 3 ≤ Real.log x) : 1 ≤ Gf x := by
  have : 0 ≤ 1 / (3 * Real.log x) := by positivity
  linarith [Gf_one_le h]

theorem Gf_le_two {x : ℝ} (h : 3 ≤ Real.log x) : Gf x ≤ 2 := by
  have : 0 ≤ 1 / Real.log x := by positivity
  unfold Gf; linarith

theorem Gf_step {x x' : ℝ} (h : 3 ≤ Real.log x) (h' : 3 ≤ Real.log x') (h0 : 0 < x') (hx : x' ^ 2 ≤ x) : (1 + 1 / (3 * Real.log x)) * Gf x' ≤ Gf x := by
  have h1 : 2 * Real.log x' ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow, Nat.cast_two] at this
  have h2 : 2 * (1 / Real.log x) ≤ 1 / Real.log x' := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  set a := 1 / Real.log x with ha
  have h3 : 0 < a := by positivity
  have h4 : 1 / (3 * Real.log x) = 1 / 3 * a := by simp only [ha]; field_simp
  unfold Gf
  rw [h4, ← ha]
  nlinarith

/-- The next number of a tower. -/
theorem next_facts {C₃ D δ r L X : ℝ} {k : ℕ} (hL : 1 ≤ L) (hF : ScaleFacts C₃ D δ r (nextScale L X)) (hk : 2 ^ k * L < nextScale L X) :
    2 ^ k * L ≤ nextScale L X / 2 ∧ nextScale L (C₃ * nextScale L X ^ 3) ≤ nextScale L X / 2 ∧ (2 ^ k * L < nextScale L (C₃ * nextScale L X ^ 3) → nextScale L (C₃ * nextScale L X ^ 3) ^ 2 ≤ nextScale L X) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨j, hj, -, -⟩ := nextScale_spec hL X
  set x := nextScale L X with hx
  obtain ⟨j', hj', hj1, hj2⟩ := nextScale_spec hL (C₃ * x ^ 3)
  rw [hj, dyadic_lt hL] at hk
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hx2 : x / 2 = 2 ^ i * L := by rw [hj, pow_succ]; ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [hx2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hL0.le
  · rw [hx2, hj']
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hj2 i ?_)) hL0.le
    rw [← hx2]
    exact hF.half
  · by_contra hlt
    rw [hj', dyadic_lt hL] at h
    obtain ⟨i', rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
    have h1 : Real.sqrt x ≤ 2 ^ (i' + 1) * L := by
      rw [Real.sqrt_le_left (by positivity), ← hj']
      exact (not_le.1 hlt).le
    have h2 : Real.sqrt x / 2 ≤ 2 ^ i' * L := by rw [pow_succ] at h1; linarith
    have h3 := hj2 i' (hF.sqrt.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by positivity) h2 (by norm_num))))
    omega

theorem pot_end {a G c : ℝ} (hG : 0 < G) (h : a ≤ G) (hc : 0 ≤ c) : a * (c / G) ≤ c := by
  have h1 : a * (c / G) = c * (a / G) := by ring
  rw [h1]
  exact mul_le_of_le_one_right hc ((div_le_one hG).2 h)

theorem pot_step {a G G' c : ℝ} (hG : 0 < G) (hG' : 0 < G') (h : a * G' ≤ G) (hc : 0 ≤ c) : a * (c / G) ≤ c / G' := by
  rw [← mul_div_assoc, div_le_div_iff₀ hG hG']
  nlinarith

/-- The potential for the errors of the evolution in time. -/
noncomputable def Ef (D M x e : ℝ) : ℝ := Gf x * (e + D * (2 / M ^ 3 - 1 / x ^ 3))

theorem cube_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 1 / b ^ 3 ≤ 1 / a ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hab 3)

theorem Ef_aux {D M x e : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (hx : M ≤ x) (he : 0 ≤ e) : 0 ≤ D * (1 / x ^ 3) ∧ D * (1 / x ^ 3) ≤ D * (2 / M ^ 3 - 1 / x ^ 3) ∧ 0 ≤ e + D * (2 / M ^ 3 - 1 / x ^ 3) := by
  have h1 := cube_inv hM hx
  have hx0 : 0 < x := by linarith
  have h2 : 2 / M ^ 3 = 1 / M ^ 3 + 1 / M ^ 3 := by ring
  have h3 : D * (1 / x ^ 3) ≤ D * (2 / M ^ 3 - 1 / x ^ 3) := mul_le_mul_of_nonneg_left (by linarith) hD
  have h4 : 0 ≤ D * (1 / x ^ 3) := by positivity
  exact ⟨h4, h3, by linarith⟩

theorem Ef_end {D M x e η : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (hx : M ≤ x) (he : 0 ≤ e) (hη : 0 ≤ η) (hG : 1 + η ≤ Gf x) : (1 + η) * e + D / x ^ 3 ≤ Ef D M x e := by
  obtain ⟨h1, h2, h3⟩ := Ef_aux hD hM hx he
  have h4 : D / x ^ 3 = D * (1 / x ^ 3) := by ring
  have h5 : (1 + η) * e + D / x ^ 3 ≤ (1 + η) * (e + D * (2 / M ^ 3 - 1 / x ^ 3)) := by
    rw [h4, mul_add]
    have := mul_nonneg hη (h1.trans h2)
    linarith
  exact h5.trans (mul_le_mul_of_nonneg_right hG h3)

theorem Ef_step {D M x x' e η : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (hx' : M ≤ x') (hx : x' ≤ x / 2) (he : 0 ≤ e) (hη : 0 ≤ η) (hG' : 0 ≤ Gf x') (hG : (1 + η) * Gf x' ≤ Gf x) : Ef D M x' ((1 + η) * e + D / x ^ 3) ≤ Ef D M x e := by
  have hx'0 : 0 < x' := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨h1, h2, h3⟩ := Ef_aux (x := x) hD hM (by linarith) he
  have h4 : D / x ^ 3 = D * (1 / x ^ 3) := by ring
  have h5 : 2 * (1 / x ^ 3) ≤ 1 / x' ^ 3 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h6 := pow_le_pow_left₀ hx'0.le hx 3
    have h7 : (x / 2) ^ 3 = x ^ 3 / 8 := by ring
    rw [h7] at h6
    have := pow_pos hx0 3
    linarith
  have h8 : D * (2 * (1 / x ^ 3)) ≤ D * (1 / x' ^ 3) := mul_le_mul_of_nonneg_left h5 hD
  have h9 : (1 + η) * e + D / x ^ 3 + D * (2 / M ^ 3 - 1 / x' ^ 3) ≤ (1 + η) * (e + D * (2 / M ^ 3 - 1 / x ^ 3)) := by
    have := mul_nonneg hη (h1.trans h2)
    rw [h4]
    linarith
  unfold Ef
  calc _ ≤ Gf x' * ((1 + η) * (e + D * (2 / M ^ 3 - 1 / x ^ 3))) := mul_le_mul_of_nonneg_left h9 hG'
    _ = ((1 + η) * Gf x') * (e + D * (2 / M ^ 3 - 1 / x ^ 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG h3

theorem Ef_le {D M x e : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (hx : M ≤ x) (he : 0 ≤ e) (hG : Gf x ≤ 2) : Ef D M x e ≤ 2 * e + 4 * D / M ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := Ef_aux hD hM hx he
  have h4 : 4 * D / M ^ 3 = 2 * (D * (2 / M ^ 3)) := by ring
  unfold Ef
  rw [h4]
  have h5 : D * (2 / M ^ 3 - 1 / x ^ 3) ≤ D * (2 / M ^ 3) := by rw [mul_sub]; linarith
  calc _ ≤ 2 * (e + D * (2 / M ^ 3 - 1 / x ^ 3)) := mul_le_mul_of_nonneg_right hG h3
    _ ≤ _ := by linarith

/-- The potential, for all numbers `x`. -/
noncomputable def Ed (D M x e : ℝ) : ℝ := by classical exact if M < x then Ef D M x e else e

theorem Ed_of_lt {D M x e : ℝ} (h : M < x) : Ed D M x e = Ef D M x e := by unfold Ed; rw [ite_eq_left h]

theorem Ed_of_le {D M x e : ℝ} (h : x ≤ M) : Ed D M x e = e := by unfold Ed; rw [ite_eq_right (not_lt.2 h)]

theorem Ed_le {D M x e : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (he : 0 ≤ e) (hG : Gf x ≤ 2) : Ed D M x e ≤ 2 * e + 4 * D / M ^ 3 := by
  rcases lt_or_ge M x with h | h
  · rw [Ed_of_lt h]; exact Ef_le hD hM h.le he hG
  · rw [Ed_of_le h]
    have : 0 ≤ 4 * D / M ^ 3 := by positivity
    linarith

theorem le_Ed {D M x e : ℝ} (hD : 0 ≤ D) (hM : 0 < M) (he : 0 ≤ e) (hG : 1 ≤ Gf x) : e ≤ Ed D M x e := by
  rcases lt_or_ge M x with h | h
  · rw [Ed_of_lt h]
    obtain ⟨h1, h2, h3⟩ := Ef_aux hD hM h.le he
    unfold Ef
    calc e ≤ e + D * (2 / M ^ 3 - 1 / x ^ 3) := by linarith
      _ ≤ _ := le_mul_of_one_le_left h3 hG
  · rw [Ed_of_le h]

/-- One step of the recursion for the errors. -/
theorem Ed_step {C₃ D δ r L X e : ℝ} {k : ℕ} (hD : 0 ≤ D) (hL : 1 ≤ L) (hF : ScaleFacts C₃ D δ r (nextScale L X)) (hF' : ScaleFacts C₃ D δ r (nextScale L (C₃ * nextScale L X ^ 3))) (hk : 2 ^ k * L < nextScale L X) (he : 0 ≤ e) :
    Ed D (2 ^ k * L) (nextScale L (C₃ * nextScale L X ^ 3)) ((1 + 1 / (3 * Real.log (nextScale L X))) * e + D / nextScale L X ^ 3) ≤ Ed D (2 ^ k * L) (nextScale L X) e := by
  obtain ⟨n1, n2, n3⟩ := next_facts hL hF hk
  have hM0 : 0 < 2 ^ k * L := by positivity
  have hη : 0 ≤ 1 / (3 * Real.log (nextScale L X)) := by have := hF.log; positivity
  rw [Ed_of_lt hk]
  rcases lt_or_ge (2 ^ k * L) (nextScale L (C₃ * nextScale L X ^ 3)) with h | h
  · rw [Ed_of_lt h]
    exact Ef_step hD hM0 h.le n2 he hη (by linarith [Gf_ge_one hF'.log]) (Gf_step hF.log hF'.log (by linarith [hF'.one]) (n3 h))
  · rw [Ed_of_le h]
    exact Ef_end hD hM0 hk.le he hη (Gf_one_le hF.log)

end Virial

end IsingCompleteness
