-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersCollar

/-!
# Clusters: an empty collar (Proposition 3.3), the constants
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

theorem ev_lin (A : ℝ) {B α β : ℝ} (hB : 0 < B) (h : α < β) : ∀ᶠ u : ℝ in atTop, A * Real.exp (α * u) ≤ B * Real.exp (β * u) := by
  have h1 : Tendsto (fun u : ℝ => A * Real.exp (-((β - α) * u))) atTop (nhds (A * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop (by linarith)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hB] with u hu
  have e : Real.exp (α * u) = Real.exp (-((β - α) * u)) * Real.exp (β * u) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le

theorem ev_quad {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hc : 0 < c) (a β : ℝ) :
    ∀ᶠ u : ℝ in atTop, A * (Real.exp (a * u) * Real.exp (-(c * u ^ 2))) ≤ B * Real.exp (β * u) := by
  filter_upwards [ev_lin A hB (show β - 1 < β by linarith), eventually_ge_atTop (max 0 ((a - β + 1) / c))] with u h1 h2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) h1
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : 0 ≤ u := (le_max_left _ _).trans h2
  have h4 : a - β + 1 ≤ u * c := (div_le_iff₀ hc).1 ((le_max_right _ _).trans h2)
  nlinarith

/-- All smallness conditions for large `u = ρ^{1/4}`. -/
theorem collar_numbers {C₁ C₂ P₀ γ y N d₁ d₂ : ℝ} {n₀ q : ℕ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hP : 0 < P₀) (hγ : 0 < γ) (hq : 0 < q)
    (hΔ : y < (n₀ + 1) * γ) : ∃ K₁ u₀ : ℝ, 0 < K₁ ∧ 1 ≤ u₀ ∧ ∀ u ≥ u₀, 16 ≤ u ^ 2 ∧ d₂ ≤ u ^ 2 / (16 * q) ∧ d₁ ≤ u ^ 2 / 2 ∧ d₁ ≤ 2 * (K₁ * u) ∧
      4 * (C₁ * P₀ * Real.exp ((2 - 2 * γ * K₁) * u)) ≤ 1 ∧
      3 * ((n₀ + 1 : ℕ) : ℝ) * (2 * C₁ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / 2 * u ^ 2)))) ≤ 1 ∧
      2 * (q : ℝ) ^ 2 * (C₂ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / (16 * q) * u ^ 2)))) ≤ 1 / 2 * Real.exp (-(N * u)) ∧
      (2 * (4 * (C₁ * P₀ * Real.exp ((2 - 2 * γ * K₁) * u))) ^ (n₀ + 1) +
        2 * 2 ^ (n₀ + 1) * (6 * ((n₀ + 1 : ℕ) : ℝ) * (2 * C₁ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / 2 * u ^ 2)))))) +
        2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * (C₂ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / (16 * q) * u ^ 2)))))) ≤
        (1 / (2 * P₀ ^ q * Real.exp y) * Real.exp (-((N + 2 * q + y * K₁) * u))) ^ 2 := by
  have hΔ' : 0 < (n₀ + 1) * γ - y := by linarith
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  set K₁ := (|N| + 2 * q + n₀ + 2) / ((n₀ + 1) * γ - y) + 2 / γ with hK
  have hK1 : 0 < K₁ := by positivity
  have hKγ : 2 ≤ K₁ * γ := by
    have h1 : 2 / γ ≤ K₁ := le_add_of_nonneg_left (by positivity)
    rwa [div_le_iff₀ hγ] at h1
  have hKΔ : |N| + 2 * q + n₀ + 2 ≤ K₁ * ((n₀ + 1) * γ - y) := by
    have h1 : (|N| + 2 * q + n₀ + 2) / ((n₀ + 1) * γ - y) ≤ K₁ := le_add_of_nonneg_right (by positivity)
    rwa [div_le_iff₀ hΔ'] at h1
  set θ := 1 / (2 * P₀ ^ q * Real.exp y) with hθ
  have hθ0 : 0 < θ := by positivity
  set b := N + 2 * q + y * K₁ with hb
  have hθ3 : 0 < θ ^ 2 / 3 := by positivity
  have sqlim : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have e1 := sqlim.eventually_ge_atTop 16
  have e2 := (sqlim.atTop_div_const (by positivity : (0 : ℝ) < 16 * q)).eventually_ge_atTop d₂
  have e3 := (sqlim.atTop_div_const (by positivity : (0 : ℝ) < 2)).eventually_ge_atTop d₁
  have e4 := ((tendsto_id.const_mul_atTop hK1).const_mul_atTop (by positivity : (0 : ℝ) < 2)).eventually_ge_atTop d₁
  have e5 := ev_lin (4 * (C₁ * P₀)) (one_pos) (show 2 - 2 * γ * K₁ < 0 by nlinarith)
  have e6 := ev_quad (A := 3 * ((n₀ + 1 : ℕ) : ℝ) * (2 * C₁ * P₀)) (by positivity) one_pos (by positivity : 0 < γ / 2) 2 0
  have e7 := ev_quad (A := 2 * (q : ℝ) ^ 2 * (C₂ * P₀)) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < γ / (16 * q)) 2 (-N)
  have hexp : (((n₀ + 1 : ℕ) : ℝ)) * (2 - 2 * γ * K₁) < -(2 * b) := by
    have h1 := le_abs_self N
    push_cast
    rw [hb]
    nlinarith
  have e8 := ev_lin (2 * (4 * (C₁ * P₀)) ^ (n₀ + 1)) hθ3 hexp
  have e9 := ev_quad (A := 2 * 2 ^ (n₀ + 1) * (6 * ((n₀ + 1 : ℕ) : ℝ) * (2 * C₁ * P₀))) (by positivity) hθ3 (by positivity : 0 < γ / 2) 2 (-(2 * b))
  have e10 := ev_quad (A := 2 ^ (n₀ + 1) * (2 * ((2 * q + 1) * (C₂ * P₀)))) (by positivity) hθ3 (by positivity : 0 < γ / (16 * q)) 2 (-(2 * b))
  obtain ⟨u₀, hu₀⟩ := (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and e10))))))))).exists_forall_of_atTop
  refine ⟨K₁, max 1 u₀, hK1, le_max_left _ _, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hu₀ u ((le_max_right _ _).trans hu)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul, Real.exp_zero, mul_one] at h5
    linarith
  · rw [zero_mul, Real.exp_zero, mul_one] at h6
    linarith
  · rw [neg_mul] at h7
    linarith
  · have k1 : (4 * (C₁ * P₀ * Real.exp ((2 - 2 * γ * K₁) * u))) ^ (n₀ + 1) =
        (4 * (C₁ * P₀)) ^ (n₀ + 1) * Real.exp (((n₀ + 1 : ℕ) : ℝ) * (2 - 2 * γ * K₁) * u) := by
      rw [show 4 * (C₁ * P₀ * Real.exp ((2 - 2 * γ * K₁) * u)) = (4 * (C₁ * P₀)) * Real.exp ((2 - 2 * γ * K₁) * u) by ring, mul_pow,
        ← Real.exp_nat_mul]
      congr 2; ring
    have k2 : (θ * Real.exp (-(b * u))) ^ 2 = 3 * (θ ^ 2 / 3 * Real.exp (-(2 * b) * u)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * -(b * u) = -(2 * b) * u := by push_cast; ring
      rw [this]; ring
    rw [k1, k2]
    linarith

section final
variable {S : ScalingSequence} (T : ScalingLimit S)

set_option maxHeartbeats 1000000 in
-- one long estimate with many constants
theorem prop_collars' (hIn : LatticeInputs T) (γ y : ℝ) (n₀ n₁ q : ℕ) (N : ℝ) (hγ : 0 < γ) (hγm : γ < T.m) (hy : 0 < y) (hn : y < (n₀ + 1) * γ)
    (hq : 2 * n₀ < q) : ∃ (C ρ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι] (ρ r : ℝ) (Cs : Fin q → Set (ι × Plane)) (w : ι → Plane)
      (f : S.L2 ι k), Fintype.card ι ≤ n₁ → ρ₀ ≤ ρ → r ≤ Real.exp (ρ ^ (1 / 4 : ℝ)) →
      (∀ z : ι × Plane, {j : Fin q | ∃ x ∈ Cs j, x.1 = z.1 ∧ dist x.2 z.2 ≤ Real.sqrt ρ}.ncard ≤ 2) →
      EnergiesIn (S.step1 ι k) (Set.Iic y) f →
      ‖(List.ofFn fun j => 1 - S.EB k (Cs j)ᶜ).prod f‖ ≤
        C * ‖f - S.EB k {x | dist x.2 (w x.1) ≤ r} f‖ + Real.exp (-(N * ρ ^ (1 / 4 : ℝ))) * ‖f‖ := by
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, h₁⟩ := mix_sites T hIn γ hγ hγm
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, h₂⟩ := ql T hIn γ hγ hγm
  obtain ⟨k₃, h₃⟩ := row_facts T hIn
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  set P₀ : ℝ := 36 * n₁ + 1 with hP₀
  have hP : 0 < P₀ := by positivity
  obtain ⟨K₁, u₀, hK₁, hu₀, hnum⟩ := collar_numbers (N := N) (d₁ := d₁) (d₂ := d₂) hC₁ hC₂ hP hγ hq0 hn
  refine ⟨2, u₀ ^ 4, max k₁ (max k₂ k₃), two_pos, ?_⟩
  intro k hk ι _ ρ r Cs w f hcard hρ hr hthin hE
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : k₂ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₃ : k₃ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hMix : MixAt S k C₁ d₁ γ := (h₁ k hk₁).2
  have hf := h₃ k hk₃ ι
  have hu₀0 : 0 ≤ u₀ := by linarith
  have hρ0 : 0 ≤ ρ := (by positivity : 0 ≤ u₀ ^ 4).trans hρ
  set u := ρ ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hρ0 _
  have hu4 : u ^ 4 = ρ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hρ0]; norm_num
  have huu : u₀ ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu0 ?_
    rw [hu4]; exact hρ
  have hsq : Real.sqrt ρ = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hnum u huu
  have hu1 : 1 ≤ u := hu₀.trans huu
  -- the region
  set s := u ^ 2 / (16 * q) with hs
  have hs0 : 0 ≤ s := by positivity
  have hqs : q * s = u ^ 2 / 16 := by rw [hs]; field_simp
  set r' := Real.exp u with hr'
  have hr'1 : 1 ≤ r' := Real.one_le_exp hu0
  have hur : u ^ 2 / 2 ≤ r' := by
    have := Real.pow_div_factorial_le_exp u hu0 2
    simpa using this
  let M : Set (ι × Plane) := {x | dist x.2 (w x.1) ≤ r' + q * s}
  let B : ℕ → Set (ι × Plane) := fun m => {x | x ∈ M ∧ dist x.2 (w x.1) ≤ r' + m * s}
  set m₀ := ⌈r' + q * s⌉₊ with hm₀
  have hcov0 : Covered (Fintype.card ι) {x : ι × Plane | x.2 = w x.1} :=
    covered_of_fintype (fun i => (i, w i)) fun x hx => ⟨x.1, rfl, by rw [show x.2 = w x.1 from hx, dist_self]; exact zero_le_one⟩
  set p := Fintype.card ι * (2 * m₀ + 1) ^ 2 with hp
  have hMp : Covered p M := by
    obtain ⟨z, hz⟩ := Covered.nbhd' hcov0 (Nat.le_ceil (r' + q * s))
    exact ⟨z, fun x hx => hz x ⟨w x.1, rfl, hx⟩⟩
  have hpP : (p : ℝ) ≤ P₀ * Real.exp (2 * u) := by
    have a1 : (m₀ : ℝ) ≤ r' + q * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have a2 : ((2 * m₀ + 1 : ℕ) : ℝ) ≤ 6 * r' := by push_cast; linarith
    have a3 : ((2 * m₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (6 * r') ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) a2 2
    have a4 : (Fintype.card ι : ℝ) ≤ n₁ := by exact_mod_cast hcard
    have a5 : r' ^ 2 = Real.exp (2 * u) := by rw [hr', ← Real.exp_nat_mul]; norm_num
    rw [hp]; push_cast at a3 ⊢
    calc (Fintype.card ι : ℝ) * (2 * m₀ + 1) ^ 2 ≤ n₁ * (6 * r') ^ 2 := mul_le_mul a4 a3 (by positivity) (by positivity)
      _ = 36 * n₁ * Real.exp (2 * u) := by rw [mul_pow, a5]; ring
      _ ≤ P₀ * Real.exp (2 * u) := by rw [hP₀]; nlinarith [Real.exp_pos (2 * u)]
  -- the constants
  set κ := C₂ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / (16 * q) * u ^ 2))) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hQ : QlOn S k M s κ := by
    intro A hA X X' hXX hfar v hv
    obtain ⟨z, hz⟩ := hMp
    refine (((h₂ k hk₂).2 ι p s A g2 ⟨z, fun x hx => hz x (hA hx)⟩).1 X X' hXX hfar v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have e : γ * s = γ / (16 * q) * u ^ 2 := by rw [hs]; ring
    rw [e, hκ]
    calc C₂ * p * Real.exp (-(γ / (16 * q) * u ^ 2)) ≤ C₂ * (P₀ * Real.exp (2 * u)) * Real.exp (-(γ / (16 * q) * u ^ 2)) := by gcongr
      _ = _ := by ring
  set δT := C₁ * P₀ * Real.exp ((2 - 2 * γ * K₁) * u) with hδT
  set δd := 2 * C₁ * P₀ * (Real.exp (2 * u) * Real.exp (-(γ / 2 * u ^ 2))) with hδd
  set n := ⌈K₁ * u⌉₊ with hndef
  have hKu : 0 < K₁ * u := by positivity
  have hn1 : K₁ * u ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ K₁ * u + 1 := (Nat.ceil_lt_add_one hKu.le).le
  have hn0 : 0 < n := Nat.ceil_pos.2 hKu
  have c1 : C₁ * p * Real.exp (-(γ * ((2 * n : ℕ) : ℝ))) ≤ δT := by
    have a1 : Real.exp (-(γ * ((2 * n : ℕ) : ℝ))) ≤ Real.exp (-(2 * γ * K₁ * u)) := by
      refine Real.exp_le_exp.2 ?_
      push_cast; nlinarith
    calc C₁ * p * Real.exp (-(γ * ((2 * n : ℕ) : ℝ))) ≤ C₁ * (P₀ * Real.exp (2 * u)) * Real.exp (-(2 * γ * K₁ * u)) := by gcongr
      _ = C₁ * P₀ * (Real.exp (2 * u) * Real.exp (-(2 * γ * K₁ * u))) := by ring
      _ = δT := by rw [hδT, ← Real.exp_add]; congr 2; ring
  have c2 : C₁ * ((p + p : ℕ) : ℝ) * Real.exp (-(γ * (2 * (u ^ 2 / 4)))) ≤ δd := by
    have e : γ * (2 * (u ^ 2 / 4)) = γ / 2 * u ^ 2 := by ring
    rw [e, hδd]; push_cast
    calc C₁ * ((p : ℝ) + p) * Real.exp (-(γ / 2 * u ^ 2)) ≤ C₁ * (P₀ * Real.exp (2 * u) + P₀ * Real.exp (2 * u)) * Real.exp (-(γ / 2 * u ^ 2)) := by gcongr
      _ = _ := by ring
  have key := collar_fixed (B := B) (n := n) (δT := δT) (δd := δd) (R₀ := u ^ 2 / 4) hMix hC₁.le hf hq0 hq hMp hs0 hQ hκ0 (by nlinarith)
    (Cs := Cs) (by intro z; rw [show 4 * (u ^ 2 / 4) = Real.sqrt ρ by rw [hsq]; ring]; exact hthin z) (fun m x hx => hx.1)
    (fun m x hx y' hy' hd => ⟨hx, by
      have h5 : dist y' (w x.1) ≤ r' + m * s := hy'.2
      have h6 := dist_triangle x.2 y' (w x.1)
      push_cast; linarith⟩)
    (fun m hm x y' hy' hd => by
      have h5 : dist y' (w x.1) ≤ r' + m * s := hy'.2
      have h6 := dist_triangle x.2 y' (w x.1)
      have h7 : ((m : ℝ) + 1) * s ≤ q * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hs0
      show dist x.2 (w x.1) ≤ r' + q * s
      linarith)
    (by linarith) hn0 (by push_cast; linarith) c1 c2 g5 g6 hE
  refine key.trans ?_
  -- the ball
  have hball : ‖f - S.EB k (B 0) f‖ ≤ ‖f - S.EB k {x | dist x.2 (w x.1) ≤ r} f‖ := by
    refine near_of_fix (B 0) (EB_mono S k ?_ f)
    intro x hx
    have h5 : dist x.2 (w x.1) ≤ r' := le_trans hx hr
    have h6 : 0 ≤ (q : ℝ) * s := by positivity
    refine ⟨?_, ?_⟩
    · show dist x.2 (w x.1) ≤ r' + q * s
      linarith
    · show dist x.2 (w x.1) ≤ r' + ((0 : ℕ) : ℝ) * s
      simp only [Nat.cast_zero, zero_mul, add_zero]; exact h5
  refine add_le_add (mul_le_mul_of_nonneg_left hball two_pos.le) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  set θ := 1 / (2 * P₀ ^ q * Real.exp y) with hθ
  have hθ0 : 0 < θ := by positivity
  have c3 := Real.sqrt_le_sqrt g8
  rw [Real.sqrt_sq (by positivity)] at c3
  have c4 : Real.exp (y * n) ≤ Real.exp (y * K₁ * u) * Real.exp y := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have c5 : (p : ℝ) ^ q ≤ P₀ ^ q * Real.exp (2 * q * u) := by
    calc (p : ℝ) ^ q ≤ (P₀ * Real.exp (2 * u)) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hpP q
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have c6 := mul_le_mul c5 (mul_le_mul c3 c4 (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
  have c7 : P₀ ^ q * Real.exp (2 * q * u) * (θ * Real.exp (-((N + 2 * q + y * K₁) * u)) * (Real.exp (y * K₁ * u) * Real.exp y)) =
      1 / 2 * Real.exp (-(N * u)) := by
    have a1 : Real.exp (2 * q * u) * Real.exp (-((N + 2 * q + y * K₁) * u)) * Real.exp (y * K₁ * u) = Real.exp (-(N * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have a2 : P₀ ^ q * θ * Real.exp y = 1 / 2 := by rw [hθ]; field_simp
    calc _ = (P₀ ^ q * θ * Real.exp y) * (Real.exp (2 * q * u) * Real.exp (-((N + 2 * q + y * K₁) * u)) * Real.exp (y * K₁ * u)) := by ring
      _ = _ := by rw [a1, a2]
  rw [c7] at c6
  linarith

end final

end Clus

end IsingCompleteness
