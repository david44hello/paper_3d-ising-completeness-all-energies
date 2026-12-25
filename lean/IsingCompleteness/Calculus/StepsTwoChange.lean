-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoCutoff

/-!
# Two cuttings: change of the cutoffs in the functions

`cut_energy`: on states with total energies at most `21/20 Y₀` a block may be cut at the energy `23/20 Y₀`. `cutoff_change`: the functions of a symbol for two sets of parameters and cutoffs give the same operator on such states.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-- A cutoff of the total energy, on bounded sets of the variables. -/
theorem exists_eg {Y₀ : ℝ} (hY : 0 < Y₀) (R : ℝ) (n : ℕ) : ∃ g : (Fin n → Pt) → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ l, ‖l‖ ≤ R → ∑ i, (l i).1 ≤ 23 / 20 * Y₀ → g l = 1) ∧ ∀ l, 29 / 25 * Y₀ ≤ ∑ i, (l i).1 → g l = 0 := by
  let B : ContDiffBump (0 : Fin n → Pt) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun l => ((Real.smoothTransition (116 - 100 * ((∑ i, (l i).1) / Y₀)) * B l : ℝ) : ℂ), ?_, ?_, fun l h1 h2 => ?_, fun l h1 => ?_⟩
  · refine Complex.ofRealCLM.contDiff.comp (ContDiff.mul (Real.smoothTransition.contDiff.comp ?_) B.contDiff)
    fun_prop
  · have h : HasCompactSupport fun l => Real.smoothTransition (116 - 100 * ((∑ i, (l i).1) / Y₀)) * B l := B.hasCompactSupport.mul_left
    exact h.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  · have h3 : (∑ i, (l i).1) / Y₀ ≤ 23 / 20 := by rw [div_le_iff₀ hY]; exact h2
    change ((Real.smoothTransition (116 - 100 * ((∑ i, (l i).1) / Y₀)) * B l : ℝ) : ℂ) = 1
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 116 - 100 * ((∑ i, (l i).1) / Y₀) by linarith), B.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; change ‖l‖ ≤ |R| + 1; linarith [le_abs_self R])]
    simp
  · have h3 : 29 / 25 ≤ (∑ i, (l i).1) / Y₀ := by rw [le_div_iff₀ hY]; exact h1
    change ((Real.smoothTransition (116 - 100 * ((∑ i, (l i).1) / Y₀)) * B l : ℝ) : ℂ) = 0
    rw [Real.smoothTransition.zero_of_nonpos (show 116 - 100 * ((∑ i, (l i).1) / Y₀) ≤ 0 by linarith)]
    simp

section diag
variable {P : CalcParam} {W : Type} {n : ℕ}

open Classical in
/-- The diagonal matrix of one function. -/
noncomputable def dgF (W : Type) (f : (Fin n → Pt) → ℂ) (w w' : W) : (Fin n → Pt) → ℂ := if w = w' then f else fun _ => 0

theorem dgF_isBlk {f : (Fin n → Pt) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : ℕ → ℝ} (hK0 : ∀ N, 0 ≤ K N) (hK : ∀ N l, ‖iteratedFDeriv ℝ N f l‖ ≤ K N) (hs : ∀ l, f l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ K 0) {L : ℝ} (hL : 1 ≤ L) (z : W → Fin n → Plane) :
    IsBlk P K L 1 z z (dgF W f) := by
  classical
  have hL0 : 0 < L := by linarith
  have hδ := P.δ_pos
  have h1 : ∀ w, dgF W f w w = f := fun w => ite_eq_left rfl
  have h2 : ∀ w w', w ≠ w' → dgF W f w w' = fun _ => 0 := fun w w' h => ite_eq_right h
  have hd : ∀ N w w' l, ‖iteratedFDeriv ℝ N (dgF W f w w') l‖ ≤ if w = w' then K N else 0 := fun N w w' l => by
    split_ifs with h
    · subst h; rw [h1]; exact hK N l
    · rw [h2 w w' h]; simp
  have hb : ∀ N : ℕ, K N ≤ K N * 1 * L ^ (P.δ * N) := fun N => by
    rw [mul_one]; exact le_mul_of_one_le_right (hK0 N) (Real.one_le_rpow hL (by positivity))
  refine ⟨hL0, zero_le_one, fun w w' h0 => ?_, fun w w' => ?_, fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · by_contra hc; exact h0 (h2 w w' fun e => hc (by rw [e]))
  · by_cases h : w = w'
    · subst h; rw [h1]; exact hf
    · rw [h2 w w' h]; exact contDiff_const
  · by_cases h : w = w'
    · subst h; rw [h1] at h0; exact hs l h0
    · rw [h2 w w' h] at h0; exact absurd rfl h0
  · refine (Finset.sum_le_sum fun w' _ => hd N w w' l).trans (le_trans ?_ (hb N))
    rw [Finset.sum_ite_eq]; split_ifs
    · exact le_rfl
    · exact hK0 N
  · refine (Finset.sum_le_sum fun w _ => hd N w w' l).trans (le_trans ?_ (hb N))
    rw [Finset.sum_ite_eq']; split_ifs
    · exact le_rfl
    · exact hK0 N

end diag

section cut
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- **A block may be cut at a smaller total energy**, on states of low energy. -/
theorem cut_energy (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {P P₀ : CalcParam} (hm : P.m = T.m) (h₀m : P₀.m = P.m) (h₀Y : P₀.Y ≤ P.Y) (K : ℕ → ℝ) (s : ℝ) (hs : 0 < s) (hsε : s ≤ P.ε₀) (hsε₀ : s ≤ P₀.ε₀)
    (g : ∀ n : ℕ, (Fin n → Pt) → ℂ) (hg : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n) ∧ HasCompactSupport (g n)) (hg1 : ∀ n l, ‖l‖ ≤ radB P K → ∑ i, (l i).1 ≤ 23 / 20 * P₀.Y → g n l = 1) (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ) (z : W → Fin n → Plane) (z' : W' → Fin n → Plane)
      (G : W → W' → (Fin n → Pt) → ℂ) (A q : ℝ) (v : T.Fam (Idx.pts W n)), n ≤ P.n₀ → IsBlk P K L A z z' G → IsState Em c L (21 / 20 * P₀.Y) q (ptReg z (s * L)) v → ‖blkOp T z L G v - blkOp T z L (fun w w' l => g n l * G w w' l) v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  have hm0 := P.m_pos
  have hY0 := Blk.Y_pos P₀
  have hgrow := growth_le P
  obtain ⟨C₀, hC₀, hone⟩ := blk_one Em hIn hω (P := P₀) (h₀m.trans hm)
  obtain ⟨P₂, hm₂, hY₂, hδ₂, 𝒟₂, hκ₂⟩ := exists_big P₀ (2 * (C₀ * s)) (by positivity)
  -- the derivatives of the cutoffs
  have hcs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => (cutf 𝒟₂ n l : ℂ) := fun n => Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟₂ n)
  have hcc : ∀ n, HasCompactSupport fun l : Fin n → Pt => (cutf 𝒟₂ n l : ℂ) := fun n => (cutf_compact 𝒟₂ n).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  choose Gc hGc0 hGc using fun n => exists_deriv_bound (hcs n) (hcc n)
  choose Gg hGg0 hGg using fun n => exists_deriv_bound (hg n).1 (hg n).2
  set K₁ : ℕ → ℝ := fun N => 𝒟₂.κ + ∑ n ∈ Finset.range (P.n₀ + 1), Gc n N with hK₁
  set K₂ : ℕ → ℝ := fun N => |K N| + ∑ n ∈ Finset.range (P.n₀ + 1), |mulK K (Gg n) N| with hK₂
  set K₃ : ℕ → ℝ := fun N => |K₁ N| + |K₂ N| with hK₃
  have hκ0 := 𝒟₂.κ_pos
  have hK₁0 : ∀ N, 0 ≤ K₁ N := fun N => add_nonneg hκ0.le (Finset.sum_nonneg fun n _ => hGc0 n N)
  have hmem : ∀ n ≤ P.n₀, n ∈ Finset.range (P.n₀ + 1) := fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le hn)
  obtain ⟨Ca, L₁, hone⟩ := hone K₁ P.n₀ s 1 hs hsε₀ c hc (N + 1)
  obtain ⟨Cd, L₂, hdis⟩ := blk_disjoint Em hIn hω hm K₃ P.n₀ c hc N
  obtain ⟨Cn, hnorm⟩ := blk_apply (T := T) (P := P) K₂ P.n₀
  refine ⟨Cd + |Cn| * |Ca|, max (max L₁ L₂) 1, fun L hL W W' n z z' G A q v hn hG hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hA := hG.amp
  have hq := tw_state_nonneg Em hv
  have hR0 : ∀ l : Fin n → Pt, (cutf 𝒟₂ n l : ℂ) ≠ 0 → cutf 𝒟₂ n l ≠ 0 := fun l h0 e => h0 (by rw [e]; simp)
  have hk₂ : ∀ l : Fin n → Pt, cutf 𝒟₂ n l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K₁ 0 := fun l h0 i =>
    (𝒟₂.ρ_zero _ ((cutf_ne 𝒟₂ n h0).2 i)).2.2.2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => hGc0 n 0))
  have hKb : ∀ N l, ‖iteratedFDeriv ℝ N (fun l : Fin n → Pt => (cutf 𝒟₂ n l : ℂ)) l‖ ≤ K₁ N := fun N l =>
    (hGc n N l).trans ((Finset.single_le_sum (f := fun n => Gc n N) (fun n _ => hGc0 n N) (hmem n hn)).trans (le_add_of_nonneg_left hκ0.le))
  -- the cutoff as a block for both sets of parameters
  have hF₀ : IsBlk P₀ K₁ L 1 z z (dgF W fun l => (cutf 𝒟₂ n l : ℂ)) := dgF_isBlk (hcs n) hK₁0 hKb (fun l h0 => ⟨by
    have := room_of_cutf 𝒟₂ n (hR0 l h0); rwa [hm₂, hY₂] at this, hk₂ l (hR0 l h0)⟩) hL1 z
  have hF : IsBlk P K₁ L 1 z z (dgF W fun l => (cutf 𝒟₂ n l : ℂ)) := dgF_isBlk (hcs n) hK₁0 hKb (fun l h0 => ⟨by
    have := room_of_cutf 𝒟₂ n (hR0 l h0)
    rw [hm₂, hY₂, h₀m] at this
    exact ⟨this.1, this.2.trans_le (mul_le_mul_of_nonneg_left h₀Y (by norm_num))⟩, hk₂ l (hR0 l h0)⟩) hL1 z
  -- the difference as a block
  have hD : IsBlk P K₂ L A z z' (fun w w' l => G w w' l - g n l * G w w' l) := isBlk_mono (fun N => add_le_add_right (Finset.single_le_sum (f := fun n => |mulK K (Gg n) N|) (fun n _ => abs_nonneg _) (hmem n hn)) _)
    (isBlk_sub hG (isBlk_mulfun hG hL1 (hg n).1 (hGg0 n) (hGg n)))
  rw [blkOp_sub T hG (isBlk_mulfun hG hL1 (hg n).1 (hGg0 n) (hGg n)) v hD]
  set D := blkOp T z L (fun w w' l => G w w' l - g n l * G w w' l) with hDdef
  set F₁ := blkOp T z L (dgF W fun l => (cutf 𝒟₂ n l : ℂ)) with hF₁
  have e1 : D v = D (F₁ v) - D (F₁ v - v) := by rw [map_sub, sub_sub_cancel]
  have b1 : ‖F₁ v - v‖ ≤ Ca * q * L ^ (-((N + 1 : ℕ) : ℝ)) := hone L hLa W n z (fun _ l => (cutf 𝒟₂ n l : ℂ)) q v _ hn hF₀ (fun w w' h => ite_eq_right h) (fun w => ite_eq_left rfl) hv fun w l hl hk => by
    rw [cutf_one 𝒟₂ (by rw [hm₂, hY₂]; exact hl) fun i => (hk i).trans (by rw [hκ₂]; linarith)]; simp
  have hvP : IsState Em c L (21 / 20 * P.Y) q (ptReg z (P.ε₀ * L)) v := tw_state_mono Em hv hL0.le le_rfl (by linarith) le_rfl fun w x hx => le_trans hx (mul_le_mul_of_nonneg_right hsε hL0.le)
  have b2 : ‖D (F₁ v)‖ ≤ Cd * 1 * A * q * L ^ (-(N : ℝ)) := by
    refine hdis L hLb W W W' n z z z' _ _ 1 A q v hn (isBlk_mono (fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hF) (isBlk_mono (fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hD) hvP fun w w' w'' l => ?_
    have hco : Continuous fun l : Fin n → Pt => ∑ i, (l i).1 := by fun_prop
    by_cases hl : ∑ i, (l i).1 < 23 / 20 * P₀.Y
    · left
      filter_upwards [hco.continuousAt.eventually_lt continuousAt_const hl] with l' hl'
      by_cases h0 : G w' w'' l' = 0
      · rw [h0]; ring
      · rw [hg1 n l' (hG.mat.supp w' w'' l' h0) hl'.le]; ring
    · right
      have h1 : 8 / 7 * P₀.Y < ∑ i, (l i).1 := by linarith [not_lt.1 hl]
      filter_upwards [continuousAt_const.eventually_lt hco.continuousAt h1] with l' hl'
      have h2 : cutf 𝒟₂ n l' = 0 := by
        by_contra h0
        have h3 := (cutf_ne 𝒟₂ n h0).1.2
        rw [hY₂] at h3; linarith
      unfold dgF; split_ifs
      · change (cutf 𝒟₂ n l' : ℂ) = 0
        rw [h2]; simp
      · rfl
  have b3 : ‖D (F₁ v - v)‖ ≤ |Cn| * |Ca| * A * q * L ^ (-(N : ℝ)) := by
    have h1 := (hnorm L hL1 W W' n z z' _ A hn hD).1
    have h2 : L ^ (5 * (P.n₀ : ℝ) * P.δ) ≤ L := by
      calc _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    have h3 : L * L ^ (-((N + 1 : ℕ) : ℝ)) = L ^ (-(N : ℝ)) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; push_cast; ring
    have h4 : 0 ≤ L ^ (-((N + 1 : ℕ) : ℝ)) := by positivity
    calc ‖D (F₁ v - v)‖ ≤ (Cn * A * L ^ (5 * (P.n₀ : ℝ) * P.δ)) * ‖F₁ v - v‖ := D.le_of_opNorm_le h1 _
      _ ≤ (|Cn| * A * L) * (|Ca| * q * L ^ (-((N + 1 : ℕ) : ℝ))) := by
          refine mul_le_mul ?_ (b1.trans ?_) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) h2 (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hq) h4
      _ = |Cn| * |Ca| * A * q * (L * L ^ (-((N + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [h3]
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add b2 b3).trans (le_of_eq ?_))
  ring

/-- A block for smaller energies and faster growth. -/
theorem isBlk_down {P P₀ : CalcParam} (hδ : P.δ ≤ P₀.δ) {K : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P K L A z z' F) (hL : 1 ≤ L)
    (hR : ∀ w w' l, F w w' l ≠ 0 → Room P₀.m P₀.Y (1 / 6) l) : IsBlk P₀ (fun N => |K N|) L A z z' F := by
  have hA := h.amp
  have hb : ∀ N : ℕ, K N * A * L ^ (P.δ * N) ≤ |K N| * A * L ^ (P₀.δ * N) := fun N =>
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))) (by positivity) (by positivity)
  exact ⟨h.scale_pos, hA, h.base, h.smooth, fun w w' l hl => ⟨hR w w' l hl, fun i => ((h.supp w w' l hl).2 i).trans (le_abs_self _)⟩, fun N w l s => (h.row N w l s).trans (hb N), fun N w' l s => (h.col N w' l s).trans (hb N)⟩

/-- **The functions with different cutoffs give the same operator** on states of low energy. The constant `C₀` depends on the parameters `P₀`, whose energies are at most those of `P` and `P'` and whose growth is at least that of `P` and `P'`. -/
theorem cutoff_change (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (P₀ : CalcParam) (h₀ : P₀.m = T.m) : ∃ C₀ ≥ 1, ∀ (P P' P₁ P₁' : CalcParam) (𝒟₁ : OpData P₁) (𝒟₁' : OpData P₁'), P.m = T.m → P'.m = T.m → P₁.m = P.m → P₁.Y = P.Y → P₁.δ = P.δ → P₁'.m = P'.m → P₁'.Y = P'.Y → P₁'.δ = P'.δ →
    P₀.Y ≤ P.Y → P₀.Y ≤ P'.Y → P.δ ≤ P₀.δ → P'.δ ≤ P₀.δ → ∀ (K : ℕ → ℝ) (s : ℝ), 0 < s → s ≤ P.ε₀ → s ≤ P'.ε₀ → s ≤ P₀.ε₀ → C₀ * s ≤ 𝒟₁.κ / 2 → C₀ * s ≤ 𝒟₁'.κ / 2 → ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯₁ : Cutting) (I J : Idx) (𝒩₁ : ∀ w : I.W, Finset (I.ι w × 𝒯₁.Z))
      (ℳ₂ : ∀ z : J.W, Finset (J.ι z × 𝒯₁.Z)) (Ψ : Sym I J) (A q : ℝ) (n : ℕ) (v : T.Fam (Idx.pts (NIx 𝒯₁ 𝒩₁ n) n)), n ≤ P.n₀ → n ≤ P'.n₀ → IsSym P K L A Ψ → IsSym P' K L A Ψ → IsState Em c L (21 / 20 * P₀.Y) q (ptReg (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) (s * L)) v →
        ‖blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟₁ L Ψ : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → _) v - blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (blkF 𝒟₁' L Ψ : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → _) v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hvan⟩ := blk_vanish Em hIn hω h₀
  refine ⟨C₀, hC₀, fun P P' P₁ P₁' 𝒟₁ 𝒟₁' hm hm' e₁ e₂ e₃ e₁' e₂' e₃' hY hY' hδ hδ' K s hs hsP hsP' hsP₀ hκ hκ' c hc N => ?_⟩
  have hY0 := Blk.Y_pos P₀
  obtain ⟨Kb, hKb⟩ := exists_isBlkB 𝒟₁ K P.n₀
  obtain ⟨Kb', hKb'⟩ := exists_isBlkB 𝒟₁' K P'.n₀
  choose g hg hgc hg1 hg0 using fun n => exists_eg hY0 (max (radB P Kb) (radB P' Kb')) n
  choose Gg hGg0 hGg using fun n => exists_deriv_bound (hg n) (hgc n)
  obtain ⟨Ca, L₁, h1⟩ := cut_energy Em hIn hω (P := P) (P₀ := P₀) hm (h₀.trans hm.symm) hY Kb s hs hsP hsP₀ g (fun n => ⟨hg n, hgc n⟩) (fun n l hl => hg1 n l (hl.trans (le_max_left _ _))) c hc N
  obtain ⟨Cb, L₂, h2⟩ := cut_energy Em hIn hω (P := P') (P₀ := P₀) hm' (h₀.trans hm'.symm) hY' Kb' s hs hsP' hsP₀ g (fun n => ⟨hg n, hgc n⟩) (fun n l hl => hg1 n l (hl.trans (le_max_right _ _))) c hc N
  set K₃ : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (P.n₀ + 1), (|(|mulK Kb (Gg n) N|)| + |(|mulK Kb' (Gg n) N|)|) with hK₃
  obtain ⟨Cc, L₃, h3⟩ := hvan K₃ P.n₀ s 1 hs hsP₀ c hc N
  refine ⟨Ca + Cc + Cb, max (max L₁ L₂) (max L₃ 1), fun L hL 𝒯₁ I J 𝒩₁ ℳ₂ Ψ A q n v hn hn' hΨ hΨ' hv => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  set G : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → (Fin n → Pt) → ℂ := blkF 𝒟₁ L Ψ with hGdef
  set H : NIx 𝒯₁ 𝒩₁ n → NIx 𝒯₁ ℳ₂ n → (Fin n → Pt) → ℂ := blkF 𝒟₁' L Ψ with hHdef
  have hG : IsBlk P Kb L A (fun x => nbase x) (fun y => nbase y) G := isBlk_congr e₁ e₂ e₃ (hKb L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn (symB_of e₁ e₂ e₃ hΨ))
  have hH : IsBlk P' Kb' L A (fun x => nbase x) (fun y => nbase y) H := isBlk_congr e₁' e₂' e₃' (hKb' L A 𝒯₁ I J 𝒩₁ ℳ₂ Ψ n hL1 hn' (symB_of e₁' e₂' e₃' hΨ'))
  have hroom : ∀ {Q : CalcParam} {l : Fin n → Pt}, Q.m = T.m → Room Q.m Q.Y (1 / 6) l → g n l ≠ 0 → Room P₀.m P₀.Y (1 / 6) l := fun {Q l} hQ hl h0 => by
    refine ⟨by rw [h₀, ← hQ]; exact hl.1, ?_⟩
    by_contra hc
    exact h0 (hg0 n l (by linarith [not_lt.1 hc]))
  have hgG := isBlk_down hδ (isBlk_mulfun hG hL1 (hg n) (hGg0 n) (hGg n)) hL1 fun w w' l h0 => hroom hm (hG.supp w w' l (right_ne_zero_of_mul h0)).1 (left_ne_zero_of_mul h0)
  have hgH := isBlk_down hδ' (isBlk_mulfun hH hL1 (hg n) (hGg0 n) (hGg n)) hL1 fun w w' l h0 => hroom hm' (hH.supp w w' l (right_ne_zero_of_mul h0)).1 (left_ne_zero_of_mul h0)
  have hD := isBlk_mono (K' := K₃) (fun N => Finset.single_le_sum (f := fun n => |(|mulK Kb (Gg n) N|)| + |(|mulK Kb' (Gg n) N|)|) (fun n _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (isBlk_sub hgG hgH)
  have b1 := h1 L hLa _ _ n _ _ G A q v hn hG hv
  have b2 := h2 L hLb _ _ n _ _ H A q v hn' hH hv
  have b3 := h3 L hLc _ _ n _ _ _ A q v hn hD hv fun w w' l hl hk => by
    by_cases hi : ids w.2 = ids w'.2
    · have c1 : cutf 𝒟₁ n l = 1 := cutf_one 𝒟₁ (by rw [e₁, e₂, hm, ← h₀]; exact ⟨hl.1, hl.2.trans_le (mul_le_mul_of_nonneg_left hY (by norm_num))⟩) fun i => (hk i).trans hκ
      have c2 : cutf 𝒟₁' n l = 1 := cutf_one 𝒟₁' (by rw [e₁', e₂', hm', ← h₀]; exact ⟨hl.1, hl.2.trans_le (mul_le_mul_of_nonneg_left hY' (by norm_num))⟩) fun i => (hk i).trans hκ'
      rw [hGdef, hHdef, blkF_eq_blk 𝒟₁ hi, blkF_eq_blk 𝒟₁' hi, blk_eq, blk_eq, c1, c2, sub_self]
    · rw [hGdef, hHdef, blkF_eq_zero 𝒟₁ hi, blkF_eq_zero 𝒟₁' hi, sub_self]
  rw [← blkOp_sub T hgG hgH v hD] at b3
  have e4 : blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L G v - blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L H v = (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L G v - blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (fun w w' l => g n l * G w w' l) v) +
      (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (fun w w' l => g n l * G w w' l) v - blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (fun w w' l => g n l * H w w' l) v) - (blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L H v - blkOp T (fun x : NIx 𝒯₁ 𝒩₁ n => nbase x) L (fun w w' l => g n l * H w w' l) v) := by abel
  rw [e4]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b3)) b2).trans (le_of_eq ?_))
  ring

end cut

end Steps
end IsingCompleteness
