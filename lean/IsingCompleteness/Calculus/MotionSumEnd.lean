-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionSum
public import IsingCompleteness.Calculus.MotionFrame

/-!
# The end of the proof of `parts_sum`

The case without factors, and the numbers.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- A product map keeps the constants. -/
theorem KRead.one (hω : (ω : Filter ℕ) ≤ atTop) {ν κ : Type} [Fintype ν] [Fintype κ] {β : ν → κ} {C P D : ℝ} {B : Set (ν × Plane)} (h : KRead T ω C β P D B) : S.Kread ω β B (Kone ω S ν) = Kone ω S κ := by
  obtain ⟨k₀, hk⟩ := h.read
  unfold Kone ScalingSequence.Kread
  rw [Ultra.map_mk _ h.opBdd _ bdd_oneN]
  refine Ultra.mk_congr _ _ (h.opBdd.apply bdd_oneN) bdd_oneN (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_ge hω k₀] with k hk'
  symm
  rw [norm_eq_zero, sub_eq_zero]
  have h1 := (hk k hk').1.2 (fun _ => (1 : ℂ)) measurable_const ⟨1, fun _ => by simp⟩ (S.oneN ν k) ?_
  · refine Lp.ext (h1.trans ?_)
    refine EventuallyEq.symm (indicatorConstLp_coeFn.trans (Eventually.of_forall fun σ => ?_))
    simp
  · refine indicatorConstLp_coeFn.trans (Eventually.of_forall fun σ => ?_)
    simp

variable {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} {C d₀ P d : ℝ}

/-- The decomposition if there are no factors. -/
theorem decomp_empty (hω : (ω : Filter ℕ) ≤ atTop) [IsEmpty ι] (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (v : T.HH ι) :
    ∃ y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1), (∀ s, T.Occupied (y s)) ∧ (∀ s, ‖y s‖ ≤ ‖v‖) ∧ (∀ s, ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ≤ 0) ∧
      ‖Em.emb ι v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))‖ ≤ 0 := by
  have hs : ∀ s : Nm 𝒯 ι 𝒩 n₀, IsEmpty (Fin s.1) := fun s => ⟨fun i => isEmptyElim (s.2.1 i).1⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • T.vacN ι = v := by
    have h1 : Submodule.span ℂ (Set.range (HT.tp : (∀ _ : ι, T.H) → T.HH ι)) = Submodule.span ℂ {T.vacN ι} := by
      congr 1
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact congrArg HT.tp (funext fun i => isEmptyElim i)
      · rintro rfl
        exact ⟨_, rfl⟩
    have h2 := HT.dense_tp (E := fun _ : ι => T.H)
    rw [h1, (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h2
    exact Submodule.mem_span_singleton.1 (h2.symm ▸ Submodule.mem_top)
  have hK : ∀ s : Nm 𝒯 ι 𝒩 n₀, Kn S ω s (Em.emb _ (c • T.vacN (Fin s.1))) = c • Kone ω S ι := fun s => by
    rw [map_smul, map_smul, emb_vacN, show Kn S ω s (Kone ω S (Fin s.1)) = Kone ω S ι from (h.kread s).one hω]
  refine ⟨fun s => c • T.vacN (Fin s.1), fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · have := hs s
    exact map_empty _ _
  · have := hs s
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _)
    unfold ScalingLimit.vacN
    rw [HT.norm_tp, HT.norm_tp, Finset.prod_of_isEmpty, Finset.prod_of_isEmpty]
  · rw [map_smul, map_smul, emb_vacN, KE_one, sub_self, norm_zero]
  · obtain ⟨s₀, -⟩ := exists_name (𝒩 := 𝒩) (n₀ := n₀) ∅ (by simp)
    have h1 := sum_same_eq s₀
    have h2 : ∀ t : Nm 𝒯 ι 𝒩 n₀, SameCells t s₀ := fun t => by
      have := hs t
      have := hs s₀
      unfold SameCells
      rw [Set.range_eq_empty, Set.range_eq_empty]
    rw [Finset.sum_congr rfl fun t _ => if_pos (h2 t)] at h1
    rw [Finset.sum_congr rfl fun s _ => congrArg (fun z => (wgt s : ℂ) • z) (hK s), ← Finset.sum_smul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul, map_smul, emb_vacN, sub_self, norm_zero]

/-! ### The numbers -/

/-- The numbers of `parts_sum`. `x` stands for `d^{1/10}`. -/
theorem sum_numbers (n₀ : ℕ) (C K c m : ℝ) (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hm : 0 < m) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, ∀ s N : ℝ, s ≤ Real.exp x → 0 ≤ N → N ≤ Real.exp x →
    let P := 49 * (1 + max s 0) ^ 2 * (n₀ + N + 1)
    let M := ((n₀ : ℝ) + 1) * (N + 1) ^ n₀
    1 + 4 * M ≤ Real.exp (x ^ (10 / 9 : ℝ)) ∧ K * P * Real.exp (-(c * (x ^ 10 / 16))) ≤ 1 ∧
      (1 + 4 * M) ^ 2 * (2 * (K * P * Real.exp (-(c * (x ^ 5 / 4)))) + 2 ^ (n₀ + 1) * (C * P * Real.exp (-(m / 6 * x ^ 10)))) ≤ Real.exp (-(1 * x ^ (10 / 3 : ℝ))) := by
  obtain ⟨K₁, hK₁, h1⟩ := poly_le_exp (1 + 4 * ((n₀ + 1) * 2 ^ n₀)) (by positivity) 0
  obtain ⟨K₂, hK₂, h2⟩ := poly_le_exp (49 * 2 ^ 2 * (n₀ + 2)) (by positivity) 0
  obtain ⟨K₄, hK₄, h4⟩ := poly_le_exp K hK.le 0
  obtain ⟨K₅, hK₅, h5⟩ := poly_le_exp (2 * K + 2 ^ (n₀ + 1) * C) (by positivity) 0
  set K₃ := K₁ + n₀ with hK₃
  set c₅ := min (c / 4) (m / 6) with hc₅
  have hc₅0 : 0 < c₅ := lt_min (by positivity) (by positivity)
  refine ⟨max 1 (max ((max K₃ 1) ^ (9 : ℕ)) (max ((K₄ + K₂ + 3) / (c / 16)) ((2 * K₃ + (K₅ + K₂ + 3) + 1) / c₅))), le_max_left _ _, fun x hx s N hs hN0 hN => ?_⟩
  intro P M
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx3 : (max K₃ 1) ^ (9 : ℕ) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx4 : (K₄ + K₂ + 3) / (c / 16) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hx5 : (2 * K₃ + (K₅ + K₂ + 3) + 1) / c₅ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hx0 : 0 ≤ x := by linarith
  have hE : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have h1' : 1 + 4 * ((n₀ + 1) * 2 ^ n₀) ≤ Real.exp (K₁ * x) := by simpa using h1 x hx1
  have h2' : 49 * 2 ^ 2 * ((n₀ : ℝ) + 2) ≤ Real.exp (K₂ * x) := by simpa using h2 x hx1
  have h4' : K ≤ Real.exp (K₄ * x) := by simpa using h4 x hx1
  have h5' : 2 * K + 2 ^ (n₀ + 1) * C ≤ Real.exp (K₅ * x) := by simpa using h5 x hx1
  have hen : ∀ n : ℕ, Real.exp x ^ n = Real.exp (n * x) := fun n => (Real.exp_nat_mul x n).symm
  have hM0 : 0 ≤ M := by positivity
  have hM : 1 + 4 * M ≤ Real.exp (K₃ * x) := by
    have e1 : (N + 1) ^ n₀ ≤ 2 ^ n₀ * Real.exp x ^ n₀ := by rw [← mul_pow]; gcongr; linarith
    have e2 : 1 ≤ Real.exp x ^ n₀ := one_le_pow₀ hE
    calc 1 + 4 * M ≤ 1 * Real.exp x ^ n₀ + 4 * ((n₀ + 1) * (2 ^ n₀ * Real.exp x ^ n₀)) := by
          have : M ≤ (n₀ + 1) * (2 ^ n₀ * Real.exp x ^ n₀) := mul_le_mul_of_nonneg_left e1 (by positivity)
          linarith
      _ = (1 + 4 * ((n₀ + 1) * 2 ^ n₀)) * Real.exp x ^ n₀ := by ring
      _ ≤ Real.exp (K₁ * x) * Real.exp x ^ n₀ := by gcongr
      _ = _ := by rw [hen, ← Real.exp_add, hK₃]; congr 1; ring
  have hP0 : 0 ≤ P := by positivity
  have hP : P ≤ Real.exp ((K₂ + 3) * x) := by
    have e1 : 1 + max s 0 ≤ 2 * Real.exp x := by
      have : max s 0 ≤ Real.exp x := max_le hs (Real.exp_pos x).le
      linarith
    have e2 : (n₀ : ℝ) + N + 1 ≤ (n₀ + 2) * Real.exp x := by nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
    have e3 : 0 ≤ 1 + max s 0 := by linarith [le_max_right s 0]
    calc P ≤ 49 * (2 * Real.exp x) ^ 2 * ((n₀ + 2) * Real.exp x) := by
          change 49 * (1 + max s 0) ^ 2 * (n₀ + N + 1) ≤ _
          gcongr
      _ = 49 * 2 ^ 2 * (n₀ + 2) * Real.exp x ^ 3 := by ring
      _ ≤ Real.exp (K₂ * x) * Real.exp x ^ 3 := by gcongr
      _ = _ := by rw [hen, ← Real.exp_add]; congr 1; push_cast; ring
  have h45 : x ^ 5 ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
  have h02 : x ≤ x ^ 9 := le_self_pow₀ hx1 (by norm_num)
  refine ⟨hM.trans (Real.exp_le_exp.2 ?_), ?_, ?_⟩
  · have e1 : max K₃ 1 ≤ x ^ (1 / 9 : ℝ) := by
      calc max K₃ 1 = ((max K₃ 1) ^ (9 : ℕ)) ^ (1 / 9 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hx3 (by norm_num)
    calc K₃ * x ≤ x ^ (1 / 9 : ℝ) * x := by gcongr; exact (le_max_left _ _).trans e1
      _ = x ^ (1 / 9 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by linarith)]; norm_num
  · have e1 : K₄ + K₂ + 3 ≤ x * (c / 16) := (div_le_iff₀ (by positivity)).1 hx4
    calc K * P * Real.exp (-(c * (x ^ 10 / 16))) ≤ Real.exp (K₄ * x) * Real.exp ((K₂ + 3) * x) * Real.exp (-(c * (x ^ 10 / 16))) := by gcongr
      _ = Real.exp (K₄ * x + (K₂ + 3) * x + -(c * (x ^ 10 / 16))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by
          have e2 : (K₄ + K₂ + 3) * x ≤ x * (c / 16) * x ^ 9 := mul_le_mul e1 h02 hx0 (by positivity)
          have e3 : x * (c / 16) * x ^ 9 = c * (x ^ 10 / 16) := by ring
          linarith)
      _ = 1 := Real.exp_zero
  · have e1 : 2 * K₃ + (K₅ + K₂ + 3) + 1 ≤ x * c₅ := (div_le_iff₀ hc₅0).1 hx5
    have e2 : Real.exp (-(c * (x ^ 5 / 4))) ≤ Real.exp (-(c₅ * x ^ 5)) := Real.exp_le_exp.2 (by
      have : c₅ * x ^ 5 ≤ c / 4 * x ^ 5 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      linarith)
    have e3 : Real.exp (-(m / 6 * x ^ 10)) ≤ Real.exp (-(c₅ * x ^ 5)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul (min_le_right _ _) h45 (by positivity) (by positivity)))
    have e4 : x ^ (10 / 3 : ℝ) ≤ x ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc (1 + 4 * M) ^ 2 * (2 * (K * P * Real.exp (-(c * (x ^ 5 / 4)))) + 2 ^ (n₀ + 1) * (C * P * Real.exp (-(m / 6 * x ^ 10))))
        ≤ Real.exp (K₃ * x) ^ 2 * (2 * (K * P * Real.exp (-(c₅ * x ^ 5))) + 2 ^ (n₀ + 1) * (C * P * Real.exp (-(c₅ * x ^ 5)))) := by gcongr
      _ = Real.exp (K₃ * x) ^ 2 * ((2 * K + 2 ^ (n₀ + 1) * C) * P * Real.exp (-(c₅ * x ^ 5))) := by ring
      _ ≤ Real.exp (K₃ * x) ^ 2 * (Real.exp (K₅ * x) * Real.exp ((K₂ + 3) * x) * Real.exp (-(c₅ * x ^ 5))) := by gcongr
      _ = Real.exp (2 * (K₃ * x) + (K₅ * x + (K₂ + 3) * x + -(c₅ * x ^ 5))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by
          have e5 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
          have e6 : (2 * K₃ + (K₅ + K₂ + 3) + 1) * x ^ 4 ≤ x * c₅ * x ^ 4 := mul_le_mul_of_nonneg_right e1 (by positivity)
          have e7 : (2 * K₃ + (K₅ + K₂ + 3)) * x ≤ (2 * K₃ + (K₅ + K₂ + 3)) * x ^ 4 := mul_le_mul_of_nonneg_left e5 (by positivity)
          have e8 : x * c₅ * x ^ 4 = c₅ * x ^ 5 := by ring
          linarith)

set_option maxHeartbeats 1600000 in
-- one long estimate with many constants
/-- **A state on the cells is the sum of its parts**: `parts_sum` of `Calculus/Frame.lean`. -/
theorem parts_sum (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ n₁ : ℕ) (hn : Y < (n₀ + 1) * T.m) : ∃ c d₀ C : ℝ, 0 < c ∧ ∀ (𝒯 : Cutting) (s d ε : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)) (v : T.HH ι),
    d₀ ≤ d → s ≤ Real.exp (d ^ (1 / 10 : ℝ)) → 𝒯.Fits s d → (𝒩.card : ℝ) ≤ Real.exp (d ^ (1 / 10 : ℝ)) → Fintype.card ι ≤ n₁ →
      T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y) v → OnReg Em {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ ∀ y, dist x.2 y ≤ d / 8 → y ∈ 𝒯.D c} ε v →
        ‖v - ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell v)‖ ≤ C * Real.exp (d ^ (1 / 9 : ℝ)) * ε + Real.exp (-(c * d ^ (1 / 3 : ℝ))) * ‖v‖ := by
  have hlat := hIn.lattice
  have hm := T.m_pos
  obtain ⟨C, d₁, d₀, hC, hd₁, hd₁₀, H⟩ := partsOK (S := S) (T := T) (ω := ω) hlat hω n₀
  have hRA : ReadAll T ω C d₁ := by
    let 𝒯₀ : Cutting := { Z := Empty, D := fun _ => ∅, z := fun z => z.elim }
    exact (H 𝒯₀ 0 d₀ Empty ∅ le_rfl (Real.exp_pos _).le ⟨fun c => c.elim, fun c => c.elim⟩ (by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le)).1.reads
  obtain ⟨K, c, r₀, hK, hc, hr₀, Hd⟩ := decomp Em hIn hω Y n₀ hn hC hRA
  obtain ⟨x₀, hx₀, hnum⟩ := sum_numbers n₀ C K c T.m hC hK hc hm
  refine ⟨1, max d₀ (max (16 * r₀) (x₀ ^ 10)), 1, one_pos, fun 𝒯 s d ε ι _ _ 𝒩 v hd hs hfit h𝒩 _ ho hE hreg => ?_⟩
  have hdd₀ : d₀ ≤ d := (le_max_left _ _).trans hd
  have hdr : 16 * r₀ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdx : x₀ ^ 10 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hd1 : 1 ≤ d := (one_le_pow₀ hx₀).trans hdx
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨x, hx1, hx, hdx10⟩ := exists_v d hd1
  have hx0 : 0 ≤ x := by linarith
  have hxx : x₀ ≤ x := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hx0 (by rw [← hdx10]; exact hdx)
  have hOK := (H 𝒯 s d ι 𝒩 hdd₀ (exp_two_le d hd0 hs) hfit (exp_two_le d hd0 h𝒩)).1
  rw [← hx] at hs h𝒩
  clear hx
  obtain ⟨n1, n2, n3⟩ := hnum x hxx s 𝒩.card hs (Nat.cast_nonneg _) h𝒩
  have e9 : d ^ (1 / 9 : ℝ) = x ^ (10 / 9 : ℝ) := by rw [hdx10, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have e3 : d ^ (1 / 3 : ℝ) = x ^ (10 / 3 : ℝ) := by rw [hdx10, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have es : Real.sqrt (d / 16) = x ^ 5 / 4 := by
    rw [hdx10, show x ^ 10 / 16 = (x ^ 5 / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [e9, e3]
  set P : ℝ := 49 * (1 + max s 0) ^ 2 * (n₀ + 𝒩.card + 1) with hP
  set M : ℝ := ((n₀ : ℝ) + 1) * (𝒩.card + 1) ^ n₀ with hM
  have hP0 : 0 ≤ P := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hW : ∑ t : Nm 𝒯 ι 𝒩 n₀, wgt t ≤ M := sum_wgt_le
  have hW0 : 0 ≤ ∑ t : Nm 𝒯 ι 𝒩 n₀, wgt t := Finset.sum_nonneg fun s _ => wgt_nonneg s
  set θ := K * P * Real.exp (-(c * (x ^ 5 / 4))) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hε : 0 ≤ ε := (norm_nonneg _).trans hreg
  have h2 : (1 : ℝ) ≤ 2 ^ (n₀ + 1) := one_le_pow₀ (by norm_num)
  have hV := norm_nonneg v
  obtain ⟨y, hyo, hyN, hyτ, hyη⟩ : ∃ y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1), (∀ s, T.Occupied (y s)) ∧ (∀ s, ‖y s‖ ≤ 2 ^ (n₀ + 1) * ‖v‖) ∧ (∀ s, ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ≤ θ * ‖v‖) ∧
      ‖Em.emb ι v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))‖ ≤ ε + θ * (1 + M) * ‖v‖ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · obtain ⟨y, h3, h4, h5, h6⟩ := decomp_empty Em hω hOK v
      exact ⟨y, h3, fun s => (h4 s).trans (le_mul_of_one_le_left hV h2), fun s => (h5 s).trans (by positivity), h6.trans (by positivity)⟩
    · obtain ⟨y, h3, h4, h5, h6⟩ := Hd 𝒯 ι 𝒩 P d (d / 16) (fun c => {x | ∀ y, dist x y ≤ d / 8 → y ∈ 𝒯.D c}) v ε hOK (by linarith) (by linarith) (by rw [hdx10]; exact n2)
        (fun c x ⟨y, hy, hxy⟩ => hy x (by rw [dist_comm]; linarith)) hι ho hE hreg
      rw [es] at h5 h6
      refine ⟨y, h3, h4, h5, h6.trans ?_⟩
      gcongr
  refine (parts_core Em hlat hω hOK v y hW hyo hyN hyτ hyη (by positivity)).trans ?_
  have hρ : rd T C P d = C * P * Real.exp (-(T.m / 6 * x ^ 10)) := by unfold rd; rw [← hdx10]
  rw [← hρ] at n3
  have hρ0 : 0 ≤ rd T C P d := hOK.rd_nonneg
  generalize rd T C P d = ρ at n3 hρ0 ⊢
  generalize ‖v‖ = V at hV ⊢
  generalize (2 : ℝ) ^ (n₀ + 1) = Q at n3 h2 ⊢
  have f1 : ε + θ * (1 + M) * V + M * (2 * (2 * (ε + θ * (1 + M) * V) + (θ * V + ρ * (Q * V) + 4 * ρ * (M * (Q * V))))) =
      (1 + 4 * M) * ε + (θ * ((1 + M) * (1 + 4 * M) + 2 * M) + Q * ρ * (2 * M + 8 * M ^ 2)) * V := by ring
  rw [f1, one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right n1 hε) (mul_le_mul_of_nonneg_right (le_trans ?_ n3) hV)
  have f2 : θ * ((1 + M) * (1 + 4 * M) + 2 * M) ≤ θ * (2 * (1 + 4 * M) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hθ0
  have f3 : Q * ρ * (2 * M + 8 * M ^ 2) ≤ Q * ρ * (1 + 4 * M) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  calc _ ≤ θ * (2 * (1 + 4 * M) ^ 2) + Q * ρ * (1 + 4 * M) ^ 2 := add_le_add f2 f3
    _ = _ := by ring

end

end IsingCompleteness.Mot
