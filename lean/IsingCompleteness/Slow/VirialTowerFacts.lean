-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialTower

/-!
# Towers: norms, states and the evolution in time
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- The tower with the threshold `M`. -/
noncomputable def tw (𝒞 : Calculus Em P) (Z : Cut) (C₃ L M : ℝ) (n : ℕ) (X : ℝ) {I : Idx} (B : Reg I) : Tower T I := 𝒞.tower Z C₃ (scalesM C₃ L M n X) I B

theorem tw_nil {C₃ L M : ℝ} {n : ℕ} {X : ℝ} (h : nextScale L X ≤ M) {I : Idx} (B : Reg I) : tw 𝒞 Z C₃ L M n X B = ⟨I, B, ContinuousLinearMap.id ℂ _⟩ := by
  unfold tw; rw [scalesM_nil h]; rfl

theorem tw_cons {C₃ L M : ℝ} {n : ℕ} {X : ℝ} (h : M < nextScale L X) {I : Idx} (B : Reg I) : tw 𝒞 Z C₃ L M (n + 1) X B =
    ⟨(tw 𝒞 Z C₃ L M n (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I)).J, (tw 𝒞 Z C₃ L M n (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I)).reg,
      (tw 𝒞 Z C₃ L M n (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I)).map.comp (cutOp 𝒞 Z L X B)⟩ := by
  unfold tw; rw [scalesM_cons h]; rfl

/-- What a tower does with vectors near two states. -/
structure TowerFacts (Em : T.Embedding ω) (P : CalcParam) (D L M X : ℝ) {I J : Idx} (B : Reg I) (reg : Reg J) (map : T.Fam I →L[ℂ] T.Fam J) : Prop where
  ball : Ball (Real.exp (M ^ (1 / 100 : ℝ))) reg
  pair : ∀ v v' u u' d e, 0 ≤ d → 0 ≤ e → TS Em P L M X B u → TS Em P L M X B u' → ‖v - u‖ ≤ d → ‖v' - u'‖ ≤ d → ‖u' - T.evolF I 1 u‖ ≤ e →
    ∃ x x', IsState Em 1 M (P.Y / 2) 4 reg x ∧ IsState Em 1 M (P.Y / 2) 4 reg x' ∧ ‖map v - x‖ ≤ Ed D M (nextScale L X) d ∧ ‖map v' - x'‖ ≤ Ed D M (nextScale L X) d ∧ ‖x' - T.evolF J 1 x‖ ≤ Ed D M (nextScale L X) e

theorem ball_next {L M X : ℝ} (hL : 1 ≤ L) (hM : nextScale L X ≤ M) {I : Idx} {B : Reg I} (hB : Ball X B) : Ball (Real.exp (M ^ (1 / 100 : ℝ))) B := fun w => by
  obtain ⟨z, hz⟩ := hB w
  refine ⟨z, fun x hx => ?_⟩
  obtain ⟨j, hj, hj', -⟩ := nextScale_spec hL X
  rw [← hj] at hj'
  have h1 : dist x.2 (z x.1) ≤ X := hz hx
  exact h1.trans (hj'.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by linarith [le_nextScale hL X]) hM (by norm_num))))

theorem facts_id {D L M X : ℝ} (hL : 1 ≤ L) (hM : nextScale L X ≤ M) {I : Idx} {B : Reg I} (hB : Ball X B) : TowerFacts Em P D L M X B B (ContinuousLinearMap.id ℂ (T.Fam I)) := by
  refine ⟨ball_next hL hM hB, fun v v' u u' d e _ _ hu hu' hv hv' he => ⟨u, u', hu.1 hM, hu'.1 hM, ?_, ?_, ?_⟩⟩
  · rw [Ed_of_le hM]; exact hv
  · rw [Ed_of_le hM]; exact hv'
  · rw [Ed_of_le hM]; exact he

/-- An operator of norm at most `1 + η` on a vector near a state. -/
theorem op_near {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) {g d ε : ℝ} (hA : ‖A‖ ≤ g) {v u : X} {x : Y} (hv : ‖v - u‖ ≤ d) (hu : ‖A u - x‖ ≤ ε) : ‖A v - x‖ ≤ g * d + ε := by
  have h1 : A v - x = A (v - u) + (A u - x) := by rw [map_sub]; abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((A.le_opNorm _).trans ?_) hu)
  exact mul_le_mul hA hv (norm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans hA)

/-- One more step at the beginning of a tower. -/
theorem facts_cons {C₃ D r L₀ L X : ℝ} (hD : 0 ≤ D) (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {k : ℕ} (hk : 2 ^ k * L < nextScale L X) {I : Idx} {B : Reg I} (hB : Ball X B)
    {J : Idx} {reg : Reg J} {map : T.Fam I.split →L[ℂ] T.Fam J} (ih' : TowerFacts Em P D L (2 ^ k * L) (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I) reg map) :
    TowerFacts Em P D L (2 ^ k * L) X B reg (map.comp (cutOp 𝒞 Z L X B)) := by
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hFx := hF _ (hL.trans (le_nextScale hL1 X))
  have hF' := hF _ (hL.trans (le_nextScale hL1 (C₃ * nextScale L X ^ 3)))
  have hη : 0 ≤ 1 / (3 * Real.log (nextScale L X)) := by have := hFx.log; positivity
  have hρ : 0 ≤ D / nextScale L X ^ 3 := div_nonneg hD (pow_nonneg (by linarith [hFx.one]) 3)
  refine ⟨ih'.ball, fun v v' u u' d e hd he hu hu' hv hv' heu => ?_⟩
  obtain ⟨x, x', hx, hx', h1, h1', h2⟩ := step_pair 𝒞 hD hK hL₀ hF hL hB hk hu hu' heu
  have hn := step_norm 𝒞 hK hL₀ hF hL hB
  have b1 := op_near _ hn hv h1
  have b1' := op_near _ hn hv' h1'
  obtain ⟨y, y', hy, hy', c1, c1', c2⟩ := ih'.pair (cutOp 𝒞 Z L X B v) (cutOp 𝒞 Z L X B v') x x' _ _ (by positivity) (by positivity) hx hx' b1 b1' h2
  exact ⟨y, y', hy, hy', c1.trans (Ed_step hD hL1 hFx hF' hk hd), c1'.trans (Ed_step hD hL1 hFx hF' hk hd), c2.trans (Ed_step hD hL1 hFx hF' hk he)⟩

/-- **The tower** on vectors near states, and its evolution in time. -/
theorem tower_facts {C₃ D r L₀ L : ℝ} (hD : 0 ≤ D) (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) (k n : ℕ) :
    ∀ (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ n * (2 ^ k * L) → Ball X B → TowerFacts Em P D L (2 ^ k * L) X B (tw 𝒞 Z C₃ L (2 ^ k * L) n X B).reg (tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map := by
  have hL1 : 1 ≤ L := hL₀.trans hL
  induction n with
  | zero =>
    intro X I B hn hB
    have hn' : nextScale L X ≤ 2 ^ k * L := by simpa using hn
    rw [tw_nil 𝒞 hn']
    dsimp only
    exact facts_id hL1 hn' hB
  | succ n ih =>
    intro X I B hn hB
    rcases le_or_gt (nextScale L X) (2 ^ k * L) with hk | hk
    · rw [tw_nil 𝒞 hk]
      dsimp only
      exact facts_id hL1 hk hB
    · obtain ⟨n1, n2, n3⟩ := next_facts hL1 (hF _ (hL.trans (le_nextScale hL1 X))) hk
      rw [tw_cons 𝒞 hk]
      dsimp only
      exact facts_cons 𝒞 hD hK hL₀ hF hL hk hB (ih (C₃ * nextScale L X ^ 3) I.split (splitReg C₃ (nextScale L X ^ 3) I) (by rw [pow_succ] at hn; linarith) (ball_splitReg _ _ I))

/-! ### Half of the threshold -/

/-- The value of a function on the image of a tower. -/
noncomputable def valT (M : ℝ) {I : Idx} (r : Tower T I) (f : ∀ n, (Fin n → Pt) → ℝ) (v : T.Fam I) : ℝ := qf 𝒞 M r.reg f (r.map v)

/-- **One additional cut** changes the value of a function little. -/
theorem exists_cut_value (h : CutFits Z P c C) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) {Df Lf : ℝ} (hDf : 0 ≤ Df) (hLf : 1 ≤ Lf) (hb : FormBounds 𝒞 K s 1 Df Lf) : ∃ D' L' : ℝ, 0 ≤ D' ∧ Df ≤ D' ∧ Lf ≤ L' ∧ 3 ≤ Real.log L' ∧
    ∀ M ≥ L', ∀ (I : Idx) (B : Reg I) (v u : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), (2 * M) ^ 3 ≤ Real.exp (M ^ (1 / 40 : ℝ)) → 2 * M ≤ Real.exp (M ^ (1 / 40 : ℝ)) → RF P.m P.Y K s (2 * M) A f → IsCell M B → IsCell M (splitReg C₃ ((2 * M) ^ 3) I) → IsState Em 1 M (P.Y / 2) 4 B u → ‖v - u‖ ≤ d → d ≤ 1 →
      ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I)‖ ≤ 2 → (∃ x, IsState Em 1 M (P.Y / 2) 4 (splitReg C₃ ((2 * M) ^ 3) I) x ∧ ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) u - x‖ ≤ 4 / M) →
        |qf 𝒞 M (splitReg C₃ ((2 * M) ^ 3) I) f (𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) v) - qf 𝒞 (2 * M) B f v| ≤ D' * A * (M ^ (-(1 / 2) : ℝ) + d) := by
  obtain ⟨C₁, L₁, h1⟩ := split_value 𝒞 h C₃ hC₃ K 1 one_pos
  refine ⟨16 * |C₁| + 4 * Df, max (max Lf L₁) (Real.exp 3), by positivity, by linarith [abs_nonneg C₁], (le_max_left _ _).trans (le_max_left _ _), ?_, fun M hM I B v u A d f hM3 hM2 hf hB hB' hu hv hd hop hx => ?_⟩
  · have := Real.log_le_log (Real.exp_pos 3) (le_max_right (max Lf L₁) (Real.exp 3))
    rwa [Real.log_exp] at this
  have hMf : Lf ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM1 : L₁ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM0 : 1 ≤ M := hLf.trans hMf
  have hlog : 1 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hM)
    rw [Real.log_exp] at this; linarith
  have hY := P.m_pos.trans_le P.Y_large
  have hA := hf.amp
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hv
  have hfM : RF P.m P.Y K s M A f := hf.scale (P.ε₀_pos.le.trans hs) (by linarith) (by linarith)
  have hv5 := Near.norm_le ⟨u, hu, hv⟩ hd
  set op := 𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) with hopd
  have hop1 : ∀ y : T.Fam I, ‖y‖ ≤ 5 → ‖op y‖ ≤ 10 := fun y hy => (op.le_opNorm y).trans (by nlinarith [norm_nonneg y, ContinuousLinearMap.opNorm_nonneg op])
  have hu5 : ‖u‖ ≤ 5 := hu.norm.trans (by norm_num)
  have a1 := hb.close M hMf _ _ (op v) (op u) A f hfM hB' (hop1 v hv5) (hop1 u hu5)
  have a1' : ‖op v - op u‖ ≤ 2 * d := by
    rw [← map_sub]
    exact (op.le_opNorm _).trans (mul_le_mul hop hv (norm_nonneg _) zero_le_two)
  have hYl : (1 + 1 / Real.log M) * (P.Y / 2) ≤ P.Y := by
    have : 1 / Real.log M ≤ 1 := by rw [div_le_one (by linarith)]; exact hlog
    nlinarith
  have hlog0 : 0 ≤ 1 / Real.log M := by positivity
  obtain ⟨x, hx, hx'⟩ := hx
  have hM8 : M ≤ (2 * M) ^ 3 := by nlinarith [sq_nonneg M, mul_self_nonneg (M - 1)]
  have a2 := h1 M hM1 ((2 * M) ^ 3) A (fun n l => ((f n l : ℝ) : ℂ)) I B u (P.Y / 2) 4 hM8 hM3 (rf_isFun (hfM.mono (fun _ => le_rfl) hs (by linarith) le_rfl) hM0) hB hB' hYl hu
    ⟨x, state_weaken hx le_rfl (by nlinarith) (by norm_num), hx'.trans (by rw [Real.rpow_neg_one, div_eq_mul_inv])⟩
  have a2' : |qf 𝒞 M (splitReg C₃ ((2 * M) ^ 3) I) f (op u) - qf 𝒞 M B f u| ≤ C₁ * A * M ^ (-(1 / 2) : ℝ) * 4 ^ 2 := by
    unfold qf
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans a2
  have a3 := hb.scale M hMf (2 * M) I B u A 0 f (by linarith) hM2 hf hB zero_le_one ⟨u, hu, by simp⟩
  have a4 := hb.close (2 * M) (by linarith) _ _ u v A f hf (cell_mono hB (by linarith) (by linarith)) (hu5.trans (by norm_num)) (hv5.trans (by norm_num))
  rw [norm_sub_rev] at a4
  set p : ℝ := M ^ (-(1 / 2) : ℝ) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (by linarith) _
  have hp1 : 1 / M ≤ p := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM0 (by norm_num)
  have b1 : Df * A * ‖op v - op u‖ ≤ Df * A * (2 * d) := by gcongr
  have b2 : C₁ * A * p * 4 ^ 2 ≤ |C₁| * A * p * 4 ^ 2 := by gcongr; exact le_abs_self _
  have b3 : Df * A * (1 / M + 0) ≤ Df * A * p := by rw [add_zero]; gcongr
  have b4 : Df * A * ‖v - u‖ ≤ Df * A * d := by gcongr
  have b5 : 0 ≤ 16 * |C₁| * A * d + 3 * Df * A * p + Df * A * d := by positivity
  have b6 : (16 * |C₁| + 4 * Df) * A * (p + d) = Df * A * (2 * d) + |C₁| * A * p * 4 ^ 2 + Df * A * p + Df * A * d + (16 * |C₁| * A * d + 3 * Df * A * p + Df * A * d) := by ring
  have q1 := abs_le.1 a1
  have q2 := abs_le.1 a2'
  have q3 := abs_le.1 a3
  have q4 := abs_le.1 a4
  rw [b6, abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- The tower with half of the threshold gives nearly the same value. -/
theorem threshold {C₃ D r L₀ L : ℝ} (hD : 0 ≤ D) (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hF1 : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ 1 x) (hDL : D ≤ L₀) (hL : L₀ ≤ L)
    {K : ℕ → ℝ} {s Df Lf : ℝ} (hLf : Lf ≤ L₀) (hb : FormBounds 𝒞 K s 1 Df Lf) {D' : ℝ} (hDD : Df ≤ D') (hD0 : 0 ≤ Df)
    (hcut : ∀ M ≥ L₀, ∀ (I : Idx) (B : Reg I) (v u : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), (2 * M) ^ 3 ≤ Real.exp (M ^ (1 / 40 : ℝ)) → 2 * M ≤ Real.exp (M ^ (1 / 40 : ℝ)) → RF P.m P.Y K s (2 * M) A f → IsCell M B → IsCell M (splitReg C₃ ((2 * M) ^ 3) I) → IsState Em 1 M (P.Y / 2) 4 B u → ‖v - u‖ ≤ d → d ≤ 1 →
      ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I)‖ ≤ 2 → (∃ x, IsState Em 1 M (P.Y / 2) 4 (splitReg C₃ ((2 * M) ^ 3) I) x ∧ ‖𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) u - x‖ ≤ 4 / M) →
        |qf 𝒞 M (splitReg C₃ ((2 * M) ^ 3) I) f (𝒞.op ((2 * M) ^ 3) B (Z.splitSym ((2 * M) ^ 3) I) v) - qf 𝒞 (2 * M) B f v| ≤ D' * A * (M ^ (-(1 / 2) : ℝ) + d))
    (k n : ℕ) : ∀ (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ n * (2 ^ k * L) → Ball X B → ∀ (v u : T.Fam I) (d : ℝ), 0 ≤ d → TS Em P L (2 ^ k * L) X B u → ‖v - u‖ ≤ d → Ed D (2 ^ k * L) (nextScale L X) d ≤ 1 →
      ∀ (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s (2 * (2 ^ k * L)) A f →
        |valT 𝒞 (2 ^ k * L) (tw 𝒞 Z C₃ L (2 ^ k * L) n X B) f v - valT 𝒞 (2 * (2 ^ k * L)) (tw 𝒞 Z C₃ L (2 * (2 ^ k * L)) n X B) f v| ≤ D' * A * ((2 ^ k * L) ^ (-(1 / 2) : ℝ) + Ed D (2 ^ k * L) (nextScale L X) d) := by
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hML : L ≤ 2 ^ k * L := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hM0 : 0 < 2 ^ k * L := by linarith
  have hMF := hF1 _ (hL.trans hML)
  have hroom := hMF.room'
  have h2k : 2 * (2 ^ k * L) = 2 ^ (k + 1) * L := by rw [pow_succ]; ring
  -- the case without a cut
  have base : ∀ (n : ℕ) (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ k * L → Ball X B → ∀ (v u : T.Fam I) (d : ℝ), 0 ≤ d → TS Em P L (2 ^ k * L) X B u → ‖v - u‖ ≤ d → Ed D (2 ^ k * L) (nextScale L X) d ≤ 1 →
      ∀ (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s (2 * (2 ^ k * L)) A f →
        |valT 𝒞 (2 ^ k * L) (tw 𝒞 Z C₃ L (2 ^ k * L) n X B) f v - valT 𝒞 (2 * (2 ^ k * L)) (tw 𝒞 Z C₃ L (2 * (2 ^ k * L)) n X B) f v| ≤ D' * A * ((2 ^ k * L) ^ (-(1 / 2) : ℝ) + Ed D (2 ^ k * L) (nextScale L X) d) := by
    intro n X I B hn hB v u d hd hu hv hE A f hf
    rw [tw_nil 𝒞 hn, tw_nil 𝒞 (hn.trans (by linarith)), Ed_of_le hn]
    rw [Ed_of_le hn] at hE
    have hA := hf.amp
    have hc : IsCell (2 ^ k * L) B := (ball_next hL1 hn hB).isCell (Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hM0.le (1 / 100 : ℝ)]))
    have h1 := hb.scale (2 ^ k * L) (hLf.trans (hL.trans hML)) (2 * (2 ^ k * L)) I B v A d f (by linarith) hMF.dbl hf hc hE ⟨u, hu.1 hn, hv⟩
    rw [abs_sub_comm] at h1
    refine le_trans h1 ?_
    have hp1 : 1 / (2 ^ k * L) ≤ (2 ^ k * L) ^ (-(1 / 2) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (hL1.trans hML) (by norm_num)
    have : 0 ≤ 1 / (2 ^ k * L) := by positivity
    have hD'0 : 0 ≤ D' := hD0.trans hDD
    gcongr
  induction n with
  | zero => exact fun X I B hn hB => base 0 X I B (by simpa using hn) hB
  | succ n ih =>
    intro X I B hn hB v u d hd hu hv hE A f hf
    rcases le_or_gt (nextScale L X) (2 ^ k * L) with hk | hk
    · exact base (n + 1) X I B hk hB v u d hd hu hv hE A f hf
    have hFx := hF _ (hL.trans (le_nextScale hL1 X))
    have hF' := hF _ (hL.trans (le_nextScale hL1 (C₃ * nextScale L X ^ 3)))
    obtain ⟨n1, n2, n3⟩ := next_facts hL1 hFx hk
    have hnorm := step_norm 𝒞 hK hL₀ hF hL hB
    obtain ⟨x, hx, hx'⟩ := step_state 𝒞 hK hL₀ hF hL hB hk hu
    have hη : 0 ≤ 1 / (3 * Real.log (nextScale L X)) := by have := hFx.log; positivity
    have hη1 : 1 / (3 * Real.log (nextScale L X)) ≤ 1 := by have := hFx.log; rw [div_le_one (by positivity)]; linarith
    have hx3 : 0 < nextScale L X ^ 3 := pow_pos (by linarith [hFx.one]) 3
    have hx4 : D / 4 / nextScale L X ^ 3 ≤ D / nextScale L X ^ 3 := div_le_div_of_nonneg_right (by linarith) hx3.le
    have hA := hf.amp
    rcases le_or_gt (nextScale L X) (2 * (2 ^ k * L)) with hk2 | hk2
    · -- the last cut is the only one
      have hxM : nextScale L X = 2 * (2 ^ k * L) := by linarith
      have hnext : nextScale L (C₃ * nextScale L X ^ 3) ≤ 2 ^ k * L := by linarith
      rw [tw_cons 𝒞 hk, tw_nil 𝒞 hnext, tw_nil 𝒞 hk2]
      change |qf 𝒞 (2 ^ k * L) (splitReg C₃ (nextScale L X ^ 3) I) f (cutOp 𝒞 Z L X B v) - qf 𝒞 (2 * (2 ^ k * L)) B f v| ≤ _
      have hdE := le_Ed (D := D) (x := nextScale L X) hD hM0 hd (Gf_ge_one hFx.log)
      have hxs := hx.1 hnext
      have hxball := (ball_next (M := 2 ^ k * L) hL1 hnext (ball_splitReg C₃ (nextScale L X ^ 3) I)).isCell (L := 2 ^ k * L) (Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hM0.le (1 / 100 : ℝ)]))
      have hXball : IsCell (2 ^ k * L) B := by
        refine (ball_next (M := 2 * (2 ^ k * L)) hL1 hk2 hB).isCell ?_
        have : 0 ≤ (2 ^ k * L) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
        linarith
      have hus : IsState Em 1 (2 ^ k * L) (P.Y / 2) 4 B u := by
        have hY := P.m_pos.trans_le P.Y_large
        have hG := Gf_ge_one hFx.log
        refine state_weaken (hu.2 hk) ?_ (div_le_self (by linarith) hG) (div_le_self (by norm_num) hG)
        rw [one_mul, one_mul]
        exact Real.rpow_le_rpow hM0.le (hk.le.trans (le_self_pow₀ hFx.one (by norm_num))) (by norm_num)
      have hxd : ‖cutOp 𝒞 Z L X B u - x‖ ≤ 4 / (2 ^ k * L) := by
        refine (hx'.trans hx4).trans ?_
        rw [hxM, div_le_div_iff₀ (by positivity) hM0]
        have hDM : D ≤ 2 ^ k * L := hDL.trans (hL.trans hML)
        have : D * (2 ^ k * L) ≤ (2 ^ k * L) * (2 ^ k * L) := mul_le_mul_of_nonneg_right hDM hM0.le
        nlinarith [hL1.trans hML, mul_pos hM0 hM0]
      have key := hcut (2 ^ k * L) (hL.trans hML) I B v u A d f hMF.jump hMF.dbl hf hXball
      rw [← hxM] at key
      have key2 := key hxball hus hv (hdE.trans hE) (hnorm.trans (by linarith)) ⟨x, hxs, hxd⟩
      rw [← hxM]
      refine le_trans key2 ?_
      have hD'0 : 0 ≤ D' := hD0.trans hDD
      gcongr
    · -- both towers begin with the same cut
      rw [tw_cons 𝒞 hk, tw_cons 𝒞 hk2]
      have hEs := Ed_step hD hL1 hFx hF' hk hd
      have key := ih (C₃ * nextScale L X ^ 3) I.split (splitReg C₃ (nextScale L X ^ 3) I) (by rw [pow_succ] at hn; linarith) (ball_splitReg _ _ I) (cutOp 𝒞 Z L X B v) x _ (by positivity) hx
        (op_near _ hnorm hv (hx'.trans hx4)) (hEs.trans hE) A f hf
      refine le_trans key ?_
      have hD'0 : 0 ≤ D' := hD0.trans hDD
      gcongr

end

end Virial

end IsingCompleteness
