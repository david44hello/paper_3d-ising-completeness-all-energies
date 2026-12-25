-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Steps
public import IsingCompleteness.Calculus.StepsCompSym

/-!
# The product of the blocks of two symbols

The product of the matrices of two symbols is the matrix of the product of the symbols, up to the cutoffs, which appear squared. The cutoffs are one where the clusters are.
-/

@[expose] public section

namespace IsingCompleteness.StepsComp
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Steps

/-! ### The product of the matrices -/

section mul
variable {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J J' : Idx} {n : ℕ} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {𝒩'' : ∀ z : J'.W, Finset (J'.ι z × 𝒯.Z)}

/-- **The matrix of the product.** -/
theorem blkMul_eq {K : ℕ → ℝ} {L A A' : ℝ} {Ψ : Sym I J} {Φ : Sym J J'} (hΨ : IsSym P K L A Ψ) (hΦ : IsSym P K L A' Φ) (hR : Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ) (w : NIx 𝒯 𝒩 n) (x : NIx 𝒯 𝒩'' n) (l : Fin n → Pt) :
    blkMul (blkF 𝒟 L Φ : NIx 𝒯 𝒩' n → NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ) (blkF 𝒟 L Ψ) w x l = (cutf 𝒟 n l : ℂ) * blkF 𝒟 L (Φ.comp Ψ) w x l := by
  unfold blkMul
  by_cases hwx : ids w.2 = ids x.2
  swap
  · rw [blkF_eq_zero 𝒟 hwx, mul_zero]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_cases h1 : ids w.2 = ids y.2
    · rw [blkF_eq_zero 𝒟 (x := y) (y := x) fun h2 => hwx (h1.trans h2), zero_mul]
    · rw [blkF_eq_zero 𝒟 h1, mul_zero]
  rw [blkF_eq_blk 𝒟 hwx, Steps.blk_eq]
  by_cases hc : cutf 𝒟 n l = 0
  · rw [hc, Complex.ofReal_zero, zero_mul]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_cases h1 : ids w.2 = ids y.2
    · rw [blkF_eq_blk 𝒟 h1, Steps.blk_eq, hc, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [blkF_eq_zero 𝒟 h1, mul_zero]
  have hl : Room P.m P.Y (1 / 6) (cfg L (nbase w) l) := (room_cfg n).2 (room_of_cutf 𝒟 n hc)
  rw [(comp_sum hΨ hΦ w.1 x.1 w.2.fac x.2.fac hl).2, ← tsum_mul_left, ← tsum_mul_left]
  have key : ∀ y : NIx 𝒯 𝒩' n, ids w.2 = ids y.2 → blkF 𝒟 L Φ y x l * blkF 𝒟 L Ψ w y l =
      (cutf 𝒟 n l : ℂ) * ((cutf 𝒟 n l : ℂ) * term Φ Ψ w.1 x.1 w.2.fac x.2.fac ⟨y.1, y.2.fac⟩ (cfg L (nbase w) l)) := fun y hy => by
    have hb : nbase y = nbase w := (base_of_ids hy).symm
    rw [blkF_eq_blk 𝒟 (x := y) (y := x) (hy.symm.trans hwx), blkF_eq_blk 𝒟 hy, Steps.blk_eq, Steps.blk_eq, hb]
    unfold term
    ring
  -- every label in between with a nonzero term is a name
  have hname : ∀ p : Function.support fun p : Σ y : J.W, (Fin n → J.ι y) => (cutf 𝒟 n l : ℂ) * ((cutf 𝒟 n l : ℂ) * term Φ Ψ w.1 x.1 w.2.fac x.2.fac p (cfg L (nbase w) l)),
      ∃ q : Names 𝒯 (𝒩' p.1.1) n, q.fac = p.1.2 ∧ ids q = ids w.2 := fun p => by
    have h1 : term Φ Ψ w.1 x.1 w.2.fac x.2.fac p.1 (cfg L (nbase w) l) ≠ 0 := fun h => p.2 (by simp only [h, mul_zero])
    have h2 : Ψ w.1 p.1.1 n w.2.fac p.1.2 (cfg L (nbase w) l) ≠ 0 := fun h => h1 (by unfold term; rw [h, mul_zero])
    have h3 : 𝒟.blk L (nbase w) (Ψ w.1 p.1.1 n w.2.fac p.1.2) l ≠ 0 := by
      rw [Steps.blk_eq]; exact mul_ne_zero (by exact_mod_cast hc) h2
    exact target_name 𝒟 hΨ w.2 p.1.2 h3 (hR w.1 p.1.1 n w.2.fac (ids w.2) p.1.2 l (fun i => w.2.2.2 i) h3)
  choose q hq1 hq2 using hname
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => (⟨p.1.1, q p⟩ : NIx 𝒯 𝒩' n)) (fun p p' h => ?_) (fun y hy => ?_) fun p => ?_
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    refine Subtype.ext ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain ⟨⟨a', b'⟩, hp'⟩ := p'
    change a = a' at h1
    subst h1
    have h3 := eq_of_heq h2
    have h4 : b = b' := by
      have h5 := hq1 ⟨⟨a, b⟩, hp⟩
      have h6 := hq1 ⟨⟨a, b'⟩, hp'⟩
      rw [h3] at h5
      exact h5.symm.trans h6
    exact congrArg (Sigma.mk a) h4
  · have hy1 : blkF 𝒟 L Φ y x l * blkF 𝒟 L Ψ w y l ≠ 0 := hy
    have hy2 : ids w.2 = ids y.2 := by
      by_contra h
      exact hy1 (by rw [blkF_eq_zero 𝒟 h, mul_zero])
    rw [key y hy2] at hy1
    refine ⟨⟨⟨y.1, y.2.fac⟩, hy1⟩, ?_⟩
    have h1 := hq1 ⟨⟨y.1, y.2.fac⟩, hy1⟩
    have h2 := hq2 ⟨⟨y.1, y.2.fac⟩, hy1⟩
    exact congrArg (Sigma.mk y.1) (names_ext h1 (h2.trans hy2))
  · have h1 := key ⟨p.1.1, q p⟩ (hq2 p).symm
    refine h1.trans ?_
    have h2 := hq1 p
    change _ = (cutf 𝒟 n l : ℂ) * ((cutf 𝒟 n l : ℂ) * term Φ Ψ w.1 x.1 w.2.fac x.2.fac ⟨p.1.1, p.1.2⟩ (cfg L (nbase w) l))
    rw [← h2]

end mul

/-! ### Products with a fixed function -/

section fixed
variable {P : CalcParam}

/-- A smooth function with bounded derivatives may be multiplied to the matrix of a block. -/
theorem isBlk_mul (g : ∀ n : ℕ, (Fin n → Pt) → ℂ) (hg : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) (hG : ∀ n N : ℕ, ∃ G : ℝ, ∀ l, ‖iteratedFDeriv ℝ N (g n) l‖ ≤ G) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ K' : ℕ → ℝ, ∀ (L A : ℝ) (W W' : Type) (n : ℕ)
    (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ), 1 ≤ L → n ≤ n₁ → IsBlk P K L A z z' F → IsBlk P K' L A z z' fun w w' l => g n l * F w w' l := by
  choose G hG using hG
  have hG0 : ∀ n N, 0 ≤ G n N := fun n N => (norm_nonneg _).trans (hG n N 0)
  set Gm : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (n₁ + 1), G n N with hGm
  have hGm0 : ∀ N, 0 ≤ Gm N := fun N => Finset.sum_nonneg fun n _ => hG0 n N
  set Q : ℕ → ℝ := fun N => ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (Gm i * |K (N - i)|) with hQ
  have hQ0 : ∀ N, 0 ≤ Q N := fun N => Finset.sum_nonneg fun i _ => by have := hGm0 i; positivity
  refine ⟨fun N => |K 0| + Q N, fun L A W W' n z z' F hL hn h => ?_⟩
  have hA := h.amp
  have hδ := P.δ_pos
  have hL0 : 0 < L := h.scale_pos
  have hGn : ∀ N l, ‖iteratedFDeriv ℝ N (g n) l‖ ≤ Gm N := fun N l => (hG n N l).trans (Finset.single_le_sum (f := fun n => G n N) (fun n _ => hG0 n N) (Finset.mem_range.2 (by omega)))
  have hd : ∀ N w w' l, ‖iteratedFDeriv ℝ N (fun l => g n l * F w w' l) l‖ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Gm i * ‖iteratedFDeriv ℝ (N - i) (F w w') l‖ := fun N w w' l =>
    (norm_iteratedFDeriv_mul_le (hg n) (h.smooth w w') l (n := N) (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGn i l) (Nat.cast_nonneg _)) (norm_nonneg _))
  -- the sums over one index
  have hsum : ∀ (N : ℕ) {α : Type} (s : Finset α) (f : α → ℕ → ℝ), (∀ i, ∑ a ∈ s, f a i ≤ K i * A * L ^ (P.δ * i)) → ∑ a ∈ s, ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Gm i * f a (N - i) ≤ (|K 0| + Q N) * A * L ^ (P.δ * N) := by
    intro N α s f hf
    rw [Finset.sum_comm]
    calc ∑ i ∈ Finset.range (N + 1), ∑ a ∈ s, (N.choose i : ℝ) * Gm i * f a (N - i) ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (Gm i * |K (N - i)|) * (A * L ^ (P.δ * N)) := Finset.sum_le_sum fun i _ => by
          rw [← Finset.mul_sum]
          have h1 : K (N - i) * A * L ^ (P.δ * (N - i : ℕ)) ≤ |K (N - i)| * (A * L ^ (P.δ * N)) := by
            rw [mul_assoc]
            have h2 : L ^ (P.δ * (N - i : ℕ)) ≤ L ^ (P.δ * N) := Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) hδ.le)
            exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h2 hA) (by positivity) (abs_nonneg _)
          calc _ ≤ (N.choose i : ℝ) * Gm i * (|K (N - i)| * (A * L ^ (P.δ * N))) := mul_le_mul_of_nonneg_left ((hf _).trans h1) (mul_nonneg (Nat.cast_nonneg _) (hGm0 i))
            _ = _ := by ring
      _ = Q N * (A * L ^ (P.δ * N)) := by rw [← Finset.sum_mul]
      _ ≤ (|K 0| + Q N) * (A * L ^ (P.δ * N)) := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (K 0)]) (by positivity)
      _ = _ := by ring
  refine ⟨hL0, hA, fun w w' h0 => h.base w w' fun h1 => h0 (by funext l; simp [h1]), fun w w' => (hg n).mul (h.smooth w w'), fun w w' l h0 => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · obtain ⟨h1, h2⟩ := h.supp w w' l (right_ne_zero_of_mul h0)
    exact ⟨h1, fun i => (h2 i).trans ((le_abs_self _).trans (by linarith [hQ0 0]))⟩
  · exact (Finset.sum_le_sum fun w' _ => hd N w w' l).trans (hsum N s (fun w' i => ‖iteratedFDeriv ℝ i (F w w') l‖) fun i => h.row i w l s)
  · exact (Finset.sum_le_sum fun w _ => hd N w w' l).trans (hsum N s (fun w i => ‖iteratedFDeriv ℝ i (F w w') l‖) fun i => h.col i w' l s)

/-- The derivatives of the cutoffs are bounded. -/
theorem cutf_deriv (𝒟 : OpData P) (n N : ℕ) : ∃ G : ℝ, ∀ l, ‖iteratedFDeriv ℝ N (fun l : Fin n → Pt => (cutf 𝒟 n l : ℂ) - 1) l‖ ≤ G := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun l : Fin n → Pt => (cutf 𝒟 n l : ℂ) := Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟 n)
  have hc : HasCompactSupport fun l : Fin n → Pt => (cutf 𝒟 n l : ℂ) := (cutf_compact 𝒟 n).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  obtain ⟨G, hG⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) N).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨G + ‖iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (1 : ℂ)) 0‖, fun l => ?_⟩
  have h1 : iteratedFDeriv ℝ N (fun l : Fin n → Pt => (cutf 𝒟 n l : ℂ) - 1) l = iteratedFDeriv ℝ N (fun l : Fin n → Pt => (cutf 𝒟 n l : ℂ)) l - iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (1 : ℂ)) l :=
    iteratedFDeriv_sub_apply (hs.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const
  have h2 : ‖iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (1 : ℂ)) l‖ = ‖iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (1 : ℂ)) 0‖ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [iteratedFDeriv_const_of_ne hN.ne']; rfl
  rw [h1, ← h2]
  exact (norm_sub_le _ _).trans (add_le_add (hG l) le_rfl)

end fixed

/-! ### Sums of blocks -/

section add
variable {S : ScalingSequence} (T : ScalingLimit S) {P : CalcParam}

theorem quant_add {ν : Type} [Fintype ν] {F G : (ν → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (ht : HasCompactSupport G) (z : ν → Plane) (L : ℝ) (x : T.HH ν) :
    T.quant z L (fun l => F l + G l) x = T.quant z L F x + T.quant z L G x := by
  rw [quant_apply T hF hs, quant_apply T hG ht, quant_apply T (hF.add hG) (hs.add ht), ← integral_add (expoN_integrable T hF hs z L x) (expoN_integrable T hG ht z L x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [← add_smul]
  congr 1
  unfold hatF
  rw [← mul_add, ← integral_add]
  · congr 1
    exact integral_congr_ae (Eventually.of_forall fun l => add_mul _ _ _)
  · exact ((hF.continuous.mul (by unfold phase; fun_prop)).integrable_of_hasCompactSupport hs.mul_right)
  · exact ((hG.continuous.mul (by unfold phase; fun_prop)).integrable_of_hasCompactSupport ht.mul_right)

theorem blkOp_add {K₁ K₂ : ℕ → ℝ} {L A₁ A₂ : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F₁ F₂ : W → W' → (Fin n → Pt) → ℂ} (hL : 1 ≤ L) (h1 : IsBlk P K₁ L A₁ z z' F₁) (h2 : IsBlk P K₂ L A₂ z z' F₂) :
    blkOp T z L (fun w w' l => F₁ w w' l + F₂ w w' l) = blkOp T z L F₁ + blkOp T z L F₂ := by
  obtain ⟨C₁, hC₁⟩ := blk_apply (T := T) (P := P) K₁ n
  obtain ⟨C₂, hC₂⟩ := blk_apply (T := T) (P := P) K₂ n
  refine matOp_eq fun v w' => ?_
  obtain ⟨a1, a2, -⟩ := (hC₁ L hL W W' n z z' F₁ A₁ le_rfl h1).2 v w'
  obtain ⟨b1, b2, -⟩ := (hC₂ L hL W W' n z z' F₂ A₂ le_rfl h2).2 v w'
  have e : ∀ w, T.quant (z w) L (fun l => F₁ w w' l + F₂ w w' l) (v w) = T.quant (z w) L (F₁ w w') (v w) + T.quant (z w) L (F₂ w w') (v w) := fun w =>
    quant_add T (h1.smooth w w') (h1.mat.compact w w') (h2.smooth w w') (h2.mat.compact w w') _ _ _
  have hs := (a1.hasSum.add b1.hasSum).congr_fun fun w => e w
  rw [← a2, ← b2] at hs
  exact ⟨hs.summable, hs.tsum_eq.symm⟩

end add

/-! ### The product of the blocks on a state -/

section prod
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **The squares of the cutoffs do not matter.** -/
theorem blk_square (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₁ ≥ 1, ∀ (𝒟 : OpData P), C₁ * 𝒟.ε₁ ≤ 𝒟.κ → ∀ (K : ℕ → ℝ), ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J J' : Idx) (𝒩 : Lists 𝒯 I) (𝒩' : Lists 𝒯 J)
    (𝒩'' : Lists 𝒯 J') (Ψ : Sym I J) (Φ : Sym J J') (A A' q : ℝ) (n : ℕ) (u : T.Fam (Idx.pts (NIx 𝒯 𝒩 n) n)), n ≤ P.n₀ → IsSym P K L A Ψ → IsSym P K L A' Φ → Reach 𝒟 𝒯 L 𝒩 𝒩' Ψ →
      IsState Em c L (21 / 20 * P.Y) q (ptReg (fun x : NIx 𝒯 𝒩 n => nbase x) (𝒟.ε₁ * L)) u →
        ‖blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkMul (blkF 𝒟 L Φ : NIx 𝒯 𝒩' n → NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ) (blkF 𝒟 L Ψ)) u - blkOp T (fun x : NIx 𝒯 𝒩 n => nbase x) L (blkF 𝒟 L (Φ.comp Ψ) : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ) u‖ ≤
          C * (A * A') * q * L ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, hv⟩ := blk_vanish Em hIn hω hm
  refine ⟨2 * C₁, by linarith, fun 𝒟 h𝒟 K c hc N => ?_⟩
  have hε := 𝒟.ε₁_pos
  have hκ := 𝒟.κ_pos
  have hm0 := P.m_pos
  have hY := Steps.Y_pos P
  have hmY := P.Y_large
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 (compK K) P.n₀
  obtain ⟨K₂, hK₂⟩ := isBlk_mul (P := P) (fun n l => (cutf 𝒟 n l : ℂ) - 1) (fun n => (Complex.ofRealCLM.contDiff.comp (cutf_contDiff 𝒟 n)).sub contDiff_const) (cutf_deriv 𝒟) K' P.n₀
  have hεε : 𝒟.ε₁ ≤ P.ε₀ := by
    have h1 := 𝒟.small
    have h2 : 0 < 𝒟.κ * (1 + 1 / P.m) := by positivity
    linarith
  obtain ⟨C, L₀, h⟩ := hv K₂ P.n₀ 𝒟.ε₁ 1 hε hεε c hc N
  refine ⟨C, max L₀ 1, fun L hL 𝒯 I J J' 𝒩 𝒩' 𝒩'' Ψ Φ A A' q n u hn hΨ hΦ hR hu => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hF := hK' L (A * A') 𝒯 I J' 𝒩 𝒩'' (Φ.comp Ψ) n hL1 hn (isSym_comp hΨ hΦ)
  have hD := hK₂ L (A * A') _ _ n _ _ _ hL1 hn hF
  have e : (blkMul (blkF 𝒟 L Φ : NIx 𝒯 𝒩' n → NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ) (blkF 𝒟 L Ψ) : NIx 𝒯 𝒩 n → NIx 𝒯 𝒩'' n → (Fin n → Pt) → ℂ) =
      fun w x l => ((cutf 𝒟 n l : ℂ) - 1) * blkF 𝒟 L (Φ.comp Ψ) w x l + blkF 𝒟 L (Φ.comp Ψ) w x l := by
    funext w x l
    rw [blkMul_eq 𝒟 hΨ hΦ hR]; ring
  rw [e, blkOp_add T hL1 hD hF, _root_.add_apply, add_sub_cancel_right]
  refine h L ((le_max_left _ _).trans hL) _ _ n _ _ _ (A * A') q u hn hD hu fun w x l hr hk => ?_
  have h1 : cutf 𝒟 n l = 1 := by
    unfold cutf
    rw [𝒟.χ_one n l hr, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨h2, h3⟩ := hr.1 i
    have h4 : ∀ j, 0 < (l j).1 := fun j => lt_trans (by linarith) (hr.1 j).1
    have h5 : (l i).1 ≤ ∑ c, (l c).1 := Finset.single_le_sum (f := fun c => (l c).1) (fun j _ => (h4 j).le) (Finset.mem_univ i)
    have h6 := hr.2
    refine 𝒟.ρ_one _ (by linarith) (by linarith) (by linarith) ((hk i).trans (by linarith))
  rw [h1]; simp

end prod

end IsingCompleteness.StepsComp
