-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsPosMat
public import IsingCompleteness.Calculus.StepsPosBes

/-!
# One cutting: positivity and the sharp bound of the norm

`⟨z, opCut Ψ v⟩ = ∑_n ⟨ana_n z, F_n (ana_n v)⟩ / n!` exactly, with the blocks `F_n` of the symbol. With `z = v` this gives positivity. With `z = opCut Ψ v`, which is a state again, the inequality of Cauchy and Schwarz and `bessel` for `z` and for `v` give the norm with the sharp constant.
No condition on the choices `ε₁` and `κ` is needed.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsPos
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB Steps

section tools
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem cellReg_eq {𝒯 : Cutting} {I : Idx} (𝒩 : Lists 𝒯 I) (r : ℝ) : cellReg 𝒯 𝒩 r = fun w => inner 𝒯 (𝒩 w) r Set.univ :=
  funext fun w => (Set.inter_eq_left.2 fun _ _ => Set.mem_univ _).symm

theorem inner_anti {𝒯 : Cutting} {ι : Type} (𝒩 : Finset (ι × 𝒯.Z)) {r r' : ℝ} (h : r' ≤ r) (X : Set Plane) : inner 𝒯 𝒩 r X ⊆ inner 𝒯 𝒩 r' Set.univ := by
  rintro x ⟨⟨c, hc, hx⟩, -⟩
  exact ⟨⟨c, hc, fun y hy => hx y (hy.trans h)⟩, Set.mem_univ _⟩

/-- A state with another size: the size is at least the norm, and the exponent of the errors is smaller. -/
theorem state_resize {I : Idx} {c c₁ L Y q q₁ : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hn : ‖v‖ ≤ q₁) (he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q₁ * Real.exp (-(c₁ * L ^ (1 / 20 : ℝ)))) :
    IsState Em c₁ L Y q₁ B v := by
  have hq := state_nonneg Em h
  obtain ⟨u, hu, hvu⟩ := h.energy
  exact ⟨h.occupied, ⟨u, hu, hvu.trans he⟩, hn, h.summable, h.tail.trans (pow_le_pow_left₀ (by positivity) he 2)⟩

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have hm := P.m_pos
  have hY := Y_pos P
  have h0 : 0 < P.Y / P.m := by positivity
  have h1 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
  have h2 := P.δ_small
  have h3 := P.δ_pos
  nlinarith

/-- The inequality of Cauchy and Schwarz with weights. -/
theorem cs_weight {α : Type} (s : Finset α) (w a b : α → ℝ) (hw : ∀ i, 0 ≤ w i) {U V : ℝ} (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hU : ∑ i ∈ s, w i * a i ^ 2 ≤ U ^ 2) (hV : ∑ i ∈ s, w i * b i ^ 2 ≤ V ^ 2) :
    ∑ i ∈ s, w i * (a i * b i) ≤ U * V := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (r := fun i => w i * (a i * b i)) (f := fun i => w i * a i ^ 2) (g := fun i => w i * b i ^ 2)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) fun i _ => by ring
  have h1 : (∑ i ∈ s, w i * (a i * b i)) ^ 2 ≤ (U * V) ^ 2 := by
    refine h.trans ?_
    rw [mul_pow]
    exact mul_le_mul hU hV (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)
  exact abs_le_of_sq_le_sq' h1 (mul_nonneg hU0 hV0) |>.2

/-- The synthesis, tested with a vector. -/
theorem syn_inner {𝒯 : Cutting} {J : Idx} {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {n : ℕ} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (z : T.Fam J) (y : T.Fam (Idx.pts (NIx 𝒯 𝒩 n) n)) :
    ⟪z, syn Em 𝒟 hm h hn y⟫_ℂ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ⟪ana Em 𝒟 hm h hn z, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, syn_adjoint, _root_.smul_apply, inner_smul_left, map_inv₀, Complex.conj_natCast]
  push_cast; rfl

/-- **The operator of a cutting, tested with a vector.** -/
theorem cut_inner {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (h' : FrameB Em P.n₀ 𝒩') {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J}
    (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) (z : T.Fam J) (v : T.Fam I) :
    (⟪z, opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v⟫_ℂ).re = ∑ n : Fin (P.n₀ + 1), ((n : ℕ).factorial : ℝ)⁻¹ *
      (⟪ana Em 𝒟 hm h' (Nat.lt_succ_iff.1 n.2) z, blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm h (Nat.lt_succ_iff.1 n.2) v)⟫_ℂ).re := by
  rw [opCut_eq_sum Em 𝒟 hm h h' hL hΨ, _root_.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : cutN Em 𝒟 hm h h' (Nat.lt_succ_iff.1 n.2) L Ψ v = syn Em 𝒟 hm h' (Nat.lt_succ_iff.1 n.2) (blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm h (Nat.lt_succ_iff.1 n.2) v)) := rfl
  rw [e, syn_inner, Complex.re_ofReal_mul]

/-- The parts of a state on the cells are states near the base points. -/
theorem ana_ready (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (q : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 8) Set.univ) v →
      IsState Em (c / 2) L (21 / 20 * P.Y) (Real.sqrt (2 * P.n₀.factorial) * q) (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (P.ε₀ * L)) (ana Em 𝒟 hm hb hn v) := by
  filter_upwards [ana_state Em 𝒟 hIn hω hm c hc, ev_margin, ev_gain P.Y (21 / 20) (Y_pos P) (by norm_num)] with L hana hmar hgain
  intro 𝒯 I 𝒩 hb n hn q v hfit hcard hv
  obtain ⟨hL1, hlog, hs0, hs, hs3⟩ := hmar
  have hL0 : 0 ≤ L := by linarith
  have h1 := hana 𝒯 I 𝒩 hb n hn (L ^ (1 / 3 : ℝ) / 8) (41 / 40 * P.Y) q Set.univ v hfit hcard (by linarith) le_rfl hv
  exact state_mono Em h1 hL0 le_rfl (hgain _ le_rfl).2 le_rfl fun w => reg_pt 𝒟 hL0 (by linarith) _ hfit w

/-- **Positivity** for one cutting. -/
theorem pos_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (A q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 →
    IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ∀ Ψ : Sym I I, IsSym P K L A Ψ → Ψ.Nonneg P → -(C * A * q ^ 2 * L ^ (-(P.δ / 2))) ≤ (⟪v, opCut Em 𝒟 𝒯 L 𝒩 𝒩 Ψ v⟫_ℂ).re := by
  intro c hc
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨C₀, L₀, hpos⟩ := blk_nonneg Em hIn hω hm K' P.n₀ (c / 2) (half_pos hc)
  obtain ⟨L₄, -, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  set f₀ : ℝ := 2 * P.n₀.factorial with hf₀
  have hf0 : 0 ≤ f₀ := by positivity
  refine ⟨(P.n₀ + 1) * (|C₀| * f₀), by positivity, ?_⟩
  filter_upwards [ana_ready Em 𝒟 hIn hω hm c hc, eventually_ge_atTop L₀, eventually_ge_atTop L₄, eventually_ge_atTop 1] with L hana hL0 hL4 hL1
  intro 𝒯 I 𝒩 A q v hfit h𝒩 hv Ψ hΨ hΨ0
  rw [cellReg_eq] at hv
  have hb := (hfr L hL4).2 𝒯 I 𝒩 hfit h𝒩
  have hA := hΨ.amp
  have hLp : 0 < L := by linarith
  set Δ := L ^ (-(P.δ / 2)) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  rw [cut_inner Em 𝒟 hm hb hb hL1 hΨ v v]
  have h1 : ∀ n : Fin (P.n₀ + 1), -(|C₀| * f₀ * A * q ^ 2 * Δ) ≤ ((n : ℕ).factorial : ℝ)⁻¹ *
      (⟪ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v, blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)⟫_ℂ).re := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    have h2 := hpos L hL0 (NIx 𝒯 𝒩 n) n (fun x => nbase x) (blkF 𝒟 L Ψ) A _ _ hn (hK' L A 𝒯 I I 𝒩 𝒩 Ψ n hL1 hn hΨ) (hana 𝒯 I 𝒩 hb n hn q v hfit h𝒩 hv) fun l X a => blkF_nonneg 𝒟 hΨ0 l X a
    have hfac : (1 : ℝ) ≤ (n : ℕ).factorial := by exact_mod_cast (n : ℕ).factorial_pos
    have hi1 : ((n : ℕ).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
    have hi0 : 0 ≤ ((n : ℕ).factorial : ℝ)⁻¹ := by positivity
    have h3 : C₀ * A * (Real.sqrt (2 * P.n₀.factorial) * q) ^ 2 * L ^ (-(P.δ / 2)) ≤ |C₀| * f₀ * A * q ^ 2 * Δ := by
      rw [sqrt_mul_sq (by positivity)]
      calc C₀ * A * (2 * P.n₀.factorial * q ^ 2) * L ^ (-(P.δ / 2)) = C₀ * (f₀ * A * q ^ 2 * Δ) := by rw [hf₀, hΔ]; ring
        _ ≤ |C₀| * (f₀ * A * q ^ 2 * Δ) := mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
        _ = _ := by ring
    set B := |C₀| * f₀ * A * q ^ 2 * Δ with hB
    have hB0 : 0 ≤ B := by positivity
    have h4 : -B ≤ (⟪ana Em 𝒟 hm hb hn v, blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm hb hn v)⟫_ℂ).re := (neg_le_neg h3).trans h2
    calc -B ≤ ((n : ℕ).factorial : ℝ)⁻¹ * -B := by
          have := mul_le_of_le_one_left hB0 hi1
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hi0
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun n _ => h1 n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- If `t² ≤ d t + (t + 2 d) M`, then `t ≤ M + 3 d`. -/
theorem quad_le {t M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (h : t ^ 2 ≤ d * t + (t + 2 * d) * M) : t ≤ M + 3 * d := by
  by_contra hc
  push Not at hc
  have h1 : 0 < t := by linarith
  have h2 : (M + 3 * d) * t < t * t := mul_lt_mul_of_pos_right hc h1
  have h3 : d * M ≤ d * t := mul_le_mul_of_nonneg_left (by linarith) hd
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The norm** for one cutting, with the sharp constant. -/
theorem norm_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J) (A q : ℝ) (v : T.Fam I),
    CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → Short L 𝒩' → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ∀ (Ψ : Sym I J) (s : ℝ), IsSym P K L A Ψ → Ψ.SupLE P s → ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v‖ ≤ (s + C * A * L ^ (-(P.δ / 4))) * q := by
  intro c hc
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨C₁, L₁, hnorm⟩ := blk_norm Em hIn hω hm K' P.n₀ (c / 4) (by positivity)
  obtain ⟨c', hc', himg⟩ := Steps.image_state Em 𝒟 hIn hω hm K c hc
  obtain ⟨C₂, L₂, himg⟩ := himg 1
  obtain ⟨C₃, L₃, -, hC₃, hbd⟩ := opCut_bound Em 𝒟 hIn hω hm K
  obtain ⟨L₄, -, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  have hY0 := Y_pos P
  set f₀ : ℝ := 2 * P.n₀.factorial with hf₀
  have hf0 : 0 ≤ f₀ := by positivity
  set c₅ := min c c' with hc₅
  have hc₅0 : 0 < c₅ := lt_min hc hc'
  refine ⟨3 * |C₁| + 2 * C₃ + 3 * |C₂|, by positivity, ?_⟩
  filter_upwards [ana_ready Em 𝒟 hIn hω hm c hc, bessel Em 𝒟 hIn hω hm c₅ hc₅0, ev_margin, ev_inv ((P.n₀ + 1) * f₀) (c / 2) (half_pos hc), Real.tendsto_log_atTop.eventually_ge_atTop 100,
    eventually_ge_atTop (max L₁ (max L₂ (max L₃ L₄)))] with L hana hbes hmar hnum hlog hLm
  intro 𝒯 I J 𝒩 𝒩' A q v hfit h𝒩 h𝒩' hv Ψ s hΨ hs
  obtain ⟨hL1, -, hs0, hstp, hs3⟩ := hmar
  have hnum := hnum.2
  have hLL1 : L₁ ≤ L := (le_max_left _ _).trans hLm
  have hLL2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLL3 : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLm))
  have hLL4 : L₄ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLm))
  have hLp : 0 < L := by linarith
  rw [cellReg_eq] at hv
  obtain ⟨hLe, hfr⟩ := hfr L hLL4
  have hb := hfr 𝒯 I 𝒩 hfit h𝒩
  have hb' := hfr 𝒯 J 𝒩' hfit h𝒩'
  have hA := hΨ.amp
  have hq := state_nonneg Em hv
  have hs0' := hs.1
  set Δ := L ^ (-(P.δ / 4)) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set z := opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v with hz
  -- a large constant `s`
  have hbd1 := (hbd L hLL3 L 𝒯 I J 𝒩 𝒩' Ψ A le_rfl hLe hfit h𝒩 h𝒩' hΨ).1
  have hz1 : ‖z‖ ≤ C₃ * A * L ^ (1 / 50 : ℝ) * q := (ContinuousLinearMap.le_of_opNorm_le _ hbd1 v).trans (mul_le_mul_of_nonneg_left hv.norm (by positivity))
  rcases le_total (C₃ * A * L ^ (1 / 50 : ℝ)) s with hcase | hcase
  · exact hz1.trans (mul_le_mul_of_nonneg_right (hcase.trans (le_add_of_nonneg_right (by positivity))) hq)
  have hδ := delta_le P
  have hLi : L⁻¹ ≤ Δ := by
    rw [← Real.rpow_neg_one, hΔ]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLi50 : L ^ (1 / 50 : ℝ) * L⁻¹ ≤ Δ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hLp, hΔ]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLi0 : 0 < L⁻¹ := inv_pos.2 hLp
  have hLi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  -- the image is a state
  obtain ⟨y, hy, hzy⟩ := himg L hLL2 𝒯 I J 𝒩 𝒩' Ψ A (L ^ (1 / 3 : ℝ) / 8) q (41 / 40 * P.Y) v Set.univ hfit h𝒩 h𝒩' hΨ le_rfl le_rfl hv
  set Q := C₂ * A * q with hQ
  have hQ0 : 0 ≤ Q := state_nonneg Em hy
  have hQle : Q ≤ |C₂| * A * q := by rw [hQ]; gcongr; exact le_abs_self C₂
  have hzy' : ‖z - y‖ ≤ Q * L⁻¹ := by
    rw [Nat.cast_one, Real.rpow_neg_one] at hzy; exact hzy
  have hyE : (1 + 1 / (2 * Real.log L)) * (41 / 40 * P.Y) ≤ 21 / 20 * P.Y := by
    have h1 : 1 / (2 * Real.log L) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hL20 : (0 : ℝ) ≤ L := hLp.le
  have hr4 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  have hm1 : mrg L ≤ L ^ (1 / 3 : ℝ) / 8 - 2 * L ^ (1 / 4 : ℝ) := by unfold mrg; linarith
  have hm2 : mrg L ≤ L ^ (1 / 3 : ℝ) / 8 := by unfold mrg; linarith
  have hyS := state_mono Em (c' := c₅) (B' := fun z => inner 𝒯 (𝒩' z) (mrg L) Set.univ) hy hL20 (min_le_right _ _) le_rfl le_rfl fun w => inner_anti _ hm1 _
  have hvS := state_mono Em (c' := c₅) (B' := fun w => inner 𝒯 (𝒩 w) (mrg L) Set.univ) hv hL20 (min_le_left _ _) le_rfl le_rfl fun w => inner_anti _ hm2 _
  have hyB := hbes 𝒯 J 𝒩' hb' _ Q y hfit h𝒩' hyE hyS
  have hvB := hbes 𝒯 I 𝒩 hb _ q v hfit h𝒩 (show 41 / 40 * P.Y ≤ 21 / 20 * P.Y by linarith) hvS
  -- the blocks
  set θ := Real.sqrt f₀ * Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : (P.n₀ + 1) * θ ^ 2 ≤ (L⁻¹) ^ 2 := by
    have e : θ ^ 2 = f₀ * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
      rw [hθ, sqrt_mul_sq hf0, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [e, ← mul_assoc]; exact hnum
  set M₁ := s + |C₁| * A * Δ with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  let av : Fin (P.n₀ + 1) → ℝ := fun n => ‖ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v‖
  let ay : Fin (P.n₀ + 1) → ℝ := fun n => ‖ana Em 𝒟 hm hb' (Nat.lt_succ_iff.1 n.2) y‖
  let bn : Fin (P.n₀ + 1) → ℝ := fun n => ‖blkOp T (W' := NIx 𝒯 𝒩' n) (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L Ψ) (ana Em 𝒟 hm hb (Nat.lt_succ_iff.1 n.2) v)‖
  let wn : Fin (P.n₀ + 1) → ℝ := fun n => ((n : ℕ).factorial : ℝ)⁻¹
  have hw0 : ∀ n, 0 ≤ wn n := fun n => by positivity
  have hw1 : ∀ n, wn n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast (n : ℕ).factorial_pos)
  have hvB' : ∑ n, wn n * av n ^ 2 ≤ ‖v‖ ^ 2 + (q * L⁻¹) ^ 2 := hvB
  have hyB' : ∑ n, wn n * ay n ^ 2 ≤ ‖y‖ ^ 2 + (Q * L⁻¹) ^ 2 := hyB
  have hbn : ∀ n, bn n ^ 2 ≤ M₁ ^ 2 * (av n ^ 2 + (θ * q) ^ 2) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    set qn := Real.sqrt (av n ^ 2 + (θ * q) ^ 2) with hqn
    have hqn0 : 0 ≤ qn := Real.sqrt_nonneg _
    have hqn2 : qn ^ 2 = av n ^ 2 + (θ * q) ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : av n ≤ qn := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (θ * q)])
    have h2 : θ * q ≤ qn := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (av n)])
    have hst := hana 𝒯 I 𝒩 hb n hn q v hfit h𝒩 hv
    have h3 := state_resize Em (c₁ := c / 4) (q₁ := qn) hst h1 (by
      have e : Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) = Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) * Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      rw [e]
      calc Real.sqrt (2 * P.n₀.factorial) * q * (Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) * Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ)))) = θ * q * Real.exp (-(c / 4 * L ^ (1 / 20 : ℝ))) := by rw [hθ, hf₀]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have h4 := hnorm L hLL1 (NIx 𝒯 𝒩 n) (NIx 𝒯 𝒩' n) n (fun x => nbase x) (fun x => nbase x) (blkF 𝒟 L Ψ) A qn s _ hn (hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL1 hn hΨ) h3 hs0' fun l X X' a => blkF_sup 𝒟 hs l X X' a
    have h5 : bn n ≤ M₁ * qn := h4.trans (mul_le_mul_of_nonneg_right (by rw [hM₁]; gcongr; exact le_abs_self C₁) hqn0)
    calc bn n ^ 2 ≤ (M₁ * qn) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ = _ := by rw [mul_pow, hqn2]
  set M := M₁ * (q * (1 + 2 * L⁻¹)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hV : ∑ n, wn n * bn n ^ 2 ≤ M ^ 2 := by
    have h1 : ∀ n, wn n * bn n ^ 2 ≤ M₁ ^ 2 * (wn n * av n ^ 2 + (θ * q) ^ 2) := fun n => by
      calc wn n * bn n ^ 2 ≤ wn n * (M₁ ^ 2 * (av n ^ 2 + (θ * q) ^ 2)) := mul_le_mul_of_nonneg_left (hbn n) (hw0 n)
        _ = M₁ ^ 2 * (wn n * av n ^ 2 + wn n * (θ * q) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (hw1 n)) _) (sq_nonneg _)
    refine (Finset.sum_le_sum fun n _ => h1 n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM, mul_pow M₁]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hθ2 (sq_nonneg q)
    have h3 : ‖v‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv.norm 2
    push_cast
    calc _ ≤ ‖v‖ ^ 2 + (q * L⁻¹) ^ 2 + ((P.n₀ : ℝ) + 1) * (θ * q) ^ 2 := add_le_add_left hvB' _
      _ ≤ q ^ 2 + (q * L⁻¹) ^ 2 + q ^ 2 * (L⁻¹) ^ 2 := by linarith
      _ ≤ (q * (1 + 2 * L⁻¹)) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg q) hLi0.le, mul_nonneg (sq_nonneg q) (sq_nonneg L⁻¹)]
  have hU : ∑ n, wn n * ay n ^ 2 ≤ (‖y‖ + Q * L⁻¹) ^ 2 := by
    refine hyB'.trans ?_
    have h1 : 0 ≤ ‖y‖ * (Q * L⁻¹) := by positivity
    linarith [show (‖y‖ + Q * L⁻¹) ^ 2 = ‖y‖ ^ 2 + (Q * L⁻¹) ^ 2 + 2 * (‖y‖ * (Q * L⁻¹)) by ring]
  -- the product with the approximant of the image
  have hyz : (⟪y, z⟫_ℂ).re ≤ (‖y‖ + Q * L⁻¹) * M := by
    rw [hz, cut_inner Em 𝒟 hm hb hb' hL1 hΨ y v]
    refine le_trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) (hw0 n)) ?_
    exact cs_weight Finset.univ wn ay bn hw0 (by positivity) hM0 hU hV
  have hyn : ‖y‖ ≤ ‖z‖ + Q * L⁻¹ := by
    have h1 := norm_sub_le z (z - y)
    rw [sub_sub_cancel] at h1
    linarith
  have hzz : ‖z‖ ^ 2 ≤ Q * L⁻¹ * ‖z‖ + (‖z‖ + 2 * (Q * L⁻¹)) * M := by
    have h1 : ‖z‖ ^ 2 = (⟪z - y, z⟫_ℂ).re + (⟪y, z⟫_ℂ).re := by
      rw [← Complex.add_re, ← inner_add_left, sub_add_cancel, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (⟪z - y, z⟫_ℂ).re ≤ Q * L⁻¹ * ‖z‖ := (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hzy' (norm_nonneg _)))
    have h3 : (‖y‖ + Q * L⁻¹) * M ≤ (‖z‖ + 2 * (Q * L⁻¹)) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    linarith
  have hfin := quad_le hM0 (by positivity) hzz
  refine hfin.trans ?_
  -- the numbers
  have k1 : s * L⁻¹ ≤ C₃ * A * Δ := by
    calc s * L⁻¹ ≤ C₃ * A * L ^ (1 / 50 : ℝ) * L⁻¹ := mul_le_mul_of_nonneg_right hcase hLi0.le
      _ = C₃ * A * (L ^ (1 / 50 : ℝ) * L⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLi50 (by positivity)
  have k2 : |C₁| * A * Δ * L⁻¹ ≤ |C₁| * A * Δ := mul_le_of_le_one_right (by positivity) hLi1
  have k3 : Q * L⁻¹ ≤ |C₂| * A * Δ * q := by
    calc Q * L⁻¹ ≤ |C₂| * A * q * Δ := mul_le_mul hQle hLi hLi0.le (by positivity)
      _ = _ := by ring
  have k4 : M₁ * (1 + 2 * L⁻¹) ≤ s + 2 * (C₃ * A * Δ) + 3 * (|C₁| * A * Δ) := by
    calc M₁ * (1 + 2 * L⁻¹) = s + |C₁| * A * Δ + 2 * (s * L⁻¹) + 2 * (|C₁| * A * Δ * L⁻¹) := by rw [hM₁]; ring
      _ ≤ _ := by linarith
  have k5 := mul_le_mul_of_nonneg_right k4 hq
  calc M + 3 * (Q * L⁻¹) = M₁ * (1 + 2 * L⁻¹) * q + 3 * (Q * L⁻¹) := by rw [hM]; ring
    _ ≤ (s + 2 * (C₃ * A * Δ) + 3 * (|C₁| * A * Δ)) * q + 3 * (|C₂| * A * Δ * q) := by linarith
    _ = _ := by ring

end tools

end StepsPos
end IsingCompleteness
