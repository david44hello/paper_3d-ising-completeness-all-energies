-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsEnds
public import IsingCompleteness.Calculus.StepsFam
public import IsingCompleteness.Calculus.StepsFourier
public import IsingCompleteness.Calculus.StepsNames

/-!
# The operator of a cutting as a product: analysis, blocks, synthesis

`ana` maps a family to the family of its parts with `n` clusters, `syn` puts a family of parts together. The operator of a symbol for a cutting is the sum over `n` of `syn ∘ blkOp ∘ ana`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Sums over the names -/

section sums

theorem sum_sigma_le {α : Type} {β : α → Type} [∀ a, Fintype (β a)] (s : Finset (Σ a, β a)) (f : (Σ a, β a) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s' : Finset α, ∑ x ∈ s, f x ≤ ∑ a ∈ s', ∑ b, f ⟨a, b⟩ := by
  classical
  refine ⟨s.image Sigma.fst, ?_⟩
  rw [Finset.sum_sigma']
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩) fun x _ _ => hf x

variable {𝒯 : Cutting} {κ : Type} [Fintype κ] {𝒩 : Finset (κ × 𝒯.Z)} {n : ℕ}

/-- The sum over the names with given cells is the sum over the factors, if the terms without a name vanish. -/
theorem sum_targets {X : Type} [AddCommMonoid X] (c : Fin n → 𝒯.Z) (G : (Fin n → κ) → X) (hG : ∀ t, G t ≠ 0 → ∃ q : Names 𝒯 (ι := κ) 𝒩 n, q.fac = t ∧ ids q = c) :
    ∑ q : Names 𝒯 (ι := κ) 𝒩 n, (if c = ids q then G q.fac else 0) = ∑ t, G t := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_of_injOn (fun q => q.fac) (fun q hq q' hq' h => ?_) (fun q _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun t _ ht => ?_) fun q _ => rfl
  · exact names_ext h ((Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.symm.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2)
  · by_contra h0
    obtain ⟨q, h1, h2⟩ := hG t h0
    exact ht ⟨q, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm⟩), h1⟩

end sums

/-! ### The target names -/

section targets
variable {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {n : ℕ}

/-- The position of a cluster is close to its base point. -/
theorem cfg_near {L : ℝ} (hL : 0 < L) (z : Fin n → Plane) {l : Fin n → Pt} (h : cutf 𝒟 n l ≠ 0) (i : Fin n) : ‖(cfg L z l i).2.2 - !₂[(z i).1, (z i).2]‖ ≤ 8 * 𝒟.κ / P.m * L := by
  obtain ⟨h1, -, -, h4⟩ := 𝒟.ρ_zero _ ((cutf_ne 𝒟 n h).2 i)
  have hm := P.m_pos
  have hE : 0 < (l i).1 := by linarith
  have e : (cfg L z l i).2.2 - !₂[(z i).1, (z i).2] = (L / (l i).1) • (l i).2.2 := by unfold cfg ptAt; exact add_sub_cancel_left _ _
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc L / (l i).1 * ‖(l i).2.2‖ ≤ L / (P.m / 8) * 𝒟.κ := by gcongr
    _ = _ := by field_simp

/-- Two clusters in one cell have the same old factor if and only if they have the same new factor. So the new factors and the cells are a name. -/
theorem target_name {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hΨ : IsSym P K L A Ψ) {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} {w : I.W} {z : J.W}
    (p : Names 𝒯 (𝒩 w) n) (t : Fin n → J.ι z) {l : Fin n → Pt} (hl : 𝒟.blk L p.base (Ψ w z n p.fac t) l ≠ 0) (hR : ∀ i, (t i, (p.1 i).2) ∈ 𝒩' z) :
    ∃ q : Names 𝒯 (𝒩' z) n, q.fac = t ∧ ids q = ids p := by
  refine ⟨⟨fun i => (t i, (p.1 i).2), fun i j hij => ?_, hR⟩, rfl, rfl⟩
  by_contra hne
  obtain ⟨h1, h2⟩ := blk_ne 𝒟 n hl
  have hij' : (t i, (p.1 i).2) = (t j, (p.1 j).2) := hij
  have ht : t i = t j := (Prod.ext_iff.1 hij').1
  have hc : (p.1 i).2 = (p.1 j).2 := (Prod.ext_iff.1 hij').2
  have ho : p.fac i ≠ p.fac j := fun h => hne (p.2.1 (Prod.ext h hc))
  have hL := hΨ.scale_pos
  have hsep := hΨ.sep w z n p.fac t _ ((room_cfg n).2 (room_of_cutf 𝒟 n h1)) h2 i j fun h => ho (h.2 ht)
  have hb : p.base i = p.base j := congrArg 𝒯.z hc
  have hi := cfg_near 𝒟 hL p.base h1 i
  have hj := cfg_near 𝒟 hL p.base h1 j
  rw [← hb] at hj
  have h3 : ‖(cfg L p.base l i).2.2 - (cfg L p.base l j).2.2‖ ≤ 8 * 𝒟.κ / P.m * L + 8 * 𝒟.κ / P.m * L := by
    rw [← sub_sub_sub_cancel_right _ _ !₂[(p.base i).1, (p.base i).2]]
    exact (norm_sub_le _ _).trans (add_le_add hi hj)
  have h4 := hsep.trans h3
  have hκ := 𝒟.κ_pos
  have hm := P.m_pos
  have hs := 𝒟.small
  have he := P.ε₀_small
  have hε := 𝒟.ε₁_pos
  have h5 : 100 * (𝒟.κ / P.m) ≤ P.ε₀ := by
    have : 𝒟.κ * (1 + 1 / P.m) = 𝒟.κ + 𝒟.κ / P.m := by ring
    rw [this] at hs; linarith
  have h6 : 0 < 𝒟.κ / P.m := by positivity
  have h7 : P.ε₂ * L ≤ 16 * (𝒟.κ / P.m) * L := by
    calc P.ε₂ * L ≤ _ := h4
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_right h7 hL
  linarith

end targets

/-! ### Analysis and synthesis -/

section frames
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {𝒯 : Cutting}

/-- The two bounds for the parts of a cutting, for every number of clusters up to `N₀`. -/
structure FrameB (N₀ : ℕ) {I : Idx} (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) : Prop where
  parts : ∀ n ≤ N₀, ∀ w, Fintype.card (I.ι w) ≤ N₀ → ∀ v : T.HH (I.ι w), ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell v‖ ^ 2 ≤ 2 * n.factorial * ‖v‖ ^ 2
  synth : ∀ n ≤ N₀, ∀ w, Fintype.card (I.ι w) ≤ N₀ → ∀ y : Names 𝒯 (𝒩 w) n → T.HH (Fin n), (∀ p, T.Occupied (y p)) →
    ‖∑ p, Em.readH p.fac p.cell (y p)‖ ^ 2 ≤ 2 * n.factorial * ∑ p, ‖y p‖ ^ 2

theorem numbers_frame (ε d₀ : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L₁ ≥ L₀, d₀ ≤ L₁ ^ (1 / 3 : ℝ) ∧ Real.exp (L₁ ^ (1 / 40 : ℝ)) ≤ Real.exp ((L₁ ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) ∧
    ∀ L : ℝ, 0 ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → ε * L ≤ Real.exp ((L₁ ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop d₀
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 120 by norm_num)).eventually_ge_atTop (max 2 |ε|)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max L₀ 1, le_max_right _ _, fun L₁ hL₁ => ?_⟩
  obtain ⟨h3, h4⟩ := hL₀ L₁ ((le_max_left _ _).trans hL₁)
  have hL1 : 1 ≤ L₁ := (le_max_right _ _).trans hL₁
  have h0 : 0 ≤ L₁ := zero_le_one.trans hL1
  set x := L₁ ^ (1 / 120 : ℝ) with hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans h4
  have hxe : |ε| ≤ x := (le_max_right _ _).trans h4
  have e1 : L₁ ^ (1 / 40 : ℝ) = x ^ 3 := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have e2 : (L₁ ^ (1 / 3 : ℝ)) ^ (1 / 10 : ℝ) = x ^ 4 := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_mul h0]; norm_num
  rw [e1, e2]
  have h5 : x ^ 3 + x ≤ x ^ 4 := by nlinarith [pow_pos (by linarith : 0 < x) 3, pow_pos (by linarith : 0 < x) 2]
  refine ⟨h3, Real.exp_le_exp.2 (by linarith), fun L hL hLe => ?_⟩
  calc ε * L ≤ |ε| * Real.exp (x ^ 3) := mul_le_mul (le_abs_self _) hLe hL (abs_nonneg _)
    _ ≤ Real.exp x * Real.exp (x ^ 3) := by
        refine mul_le_mul_of_nonneg_right (hxe.trans ?_) (Real.exp_pos _).le
        linarith [Real.add_one_le_exp x]
    _ ≤ Real.exp (x ^ 4) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-- The bounds hold for every cutting that fits to the scale. -/
theorem exists_frameB (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L₁ ≥ L₀, ∀ (L : ℝ) (𝒯 : Cutting) (I : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)),
    0 ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → 𝒯.Fits (ε * L) (L₁ ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L₁ ^ (1 / 40 : ℝ))) → FrameB Em N₀ 𝒩 := by
  classical
  obtain ⟨d₁, h₁⟩ := synthesis_le Em hIn hω N₀ N₀
  obtain ⟨d₂, h₂⟩ := parts_le Em hIn hω N₀ N₀
  obtain ⟨L₀, hL₀, h⟩ := numbers_frame ε (max d₁ d₂)
  refine ⟨L₀, hL₀, fun L₁ hL₁ L 𝒯 I 𝒩 hL hLe hfit hcard => ?_⟩
  obtain ⟨hd, he, hs⟩ := h L₁ hL₁
  have hs' := hs L hL hLe
  constructor
  · intro n hn w hw v
    have h3 := h₂ 𝒯 _ _ (I.ι w) (𝒩 w) ((le_max_right _ _).trans hd) hs' hfit ((hcard w).trans he) hw v
    have h4 := (Finset.single_le_sum (f := fun n : Fin (N₀ + 1) => ((n : ℕ).factorial : ℝ)⁻¹ * ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell v‖ ^ 2)
      (fun n _ => by positivity) (Finset.mem_univ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (N₀ + 1)))).trans h3
    have hf : (0 : ℝ) < n.factorial := by positivity
    change ((n.factorial : ℝ))⁻¹ * _ ≤ _ at h4
    rw [inv_mul_le_iff₀ hf] at h4
    linarith
  · intro n hn w hw y hy
    set n' : Fin (N₀ + 1) := ⟨n, Nat.lt_succ_of_le hn⟩ with hn'
    set Y : ∀ n : Fin (N₀ + 1), Names 𝒯 (𝒩 w) n → T.HH (Fin n) := Function.update (fun _ _ => 0) n' y with hY
    have hYn : Y n' = y := Function.update_self _ _ _
    have hY0 : ∀ m, m ≠ n' → Y m = fun _ => 0 := fun m hm => Function.update_of_ne hm _ _
    have h3 := h₁ 𝒯 _ _ (I.ι w) (𝒩 w) ((le_max_left _ _).trans hd) hs' hfit ((hcard w).trans he) hw Y fun m p => by
      by_cases hm : m = n'
      · subst hm; rw [hYn]; exact hy p
      · rw [hY0 m hm]; exact map_zero _
    rw [Finset.sum_eq_single n' (fun m _ hm => by rw [hY0 m hm]; simp) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single n' (fun m _ hm => by rw [hY0 m hm]; simp) (fun h => absurd (Finset.mem_univ _) h), hYn] at h3
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow] at h3
    change ((n.factorial : ℝ))⁻¹ ^ 2 * _ ≤ 2 * (((n.factorial : ℝ))⁻¹ * _) at h3
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
    calc _ ≤ _ := h3
      _ = _ := by field_simp; rfl

end frames

section anasyn
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {n : ℕ}

theorem ana_bound {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (v : T.Fam I) (s : Finset (NIx 𝒯 𝒩 n)) :
    ∑ x ∈ s, ‖Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1))‖ ^ 2 ≤ (Real.sqrt (2 * n.factorial) * ‖v‖) ^ 2 := by
  obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => ‖Em.part x.2.fac x.2.cell (𝒟.ends T (I.ι x.1) (v x.1))‖ ^ 2) fun x => sq_nonneg _
  refine hs'.trans ?_
  have h1 : ∀ w ∈ s', ∑ p : Names 𝒯 (𝒩 w) n, ‖Em.part p.fac p.cell (𝒟.ends T (I.ι w) (v w))‖ ^ 2 ≤ 2 * n.factorial * ‖v w‖ ^ 2 := fun w _ => by
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · refine (h.parts n hn w hw _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (norm_nonneg _) (ends_norm_le 𝒟 _ _) 2
    · rw [ends_zero 𝒟 _ hm (not_le.1 hw)]
      simp only [_root_.zero_apply, map_zero, norm_zero]
      rw [Finset.sum_eq_zero fun p _ => by norm_num]
      positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (fam_sum_sq_le v s') (by positivity)

/-- The family of the parts with `n` clusters, after the first step. -/
noncomputable def ana {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : T.Fam I →L[ℂ] T.Fam (Idx.pts (NIx 𝒯 𝒩 n) n) :=
  famOp (E := fun w : I.W => T.HH (I.ι w)) (F := fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n))
    (fun x => ((Em.part x.2.fac x.2.cell).comp ((𝒟.ends T (I.ι x.1)).comp (lp.evalCLM ℂ (fun w : I.W => T.HH (I.ι w)) 2 x.1))).toLinearMap)
    (Real.sqrt (2 * n.factorial)) (ana_bound Em 𝒟 hm h hn) (Real.sqrt_nonneg _)

theorem ana_norm {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : ‖ana Em 𝒟 hm h hn‖ ≤ Real.sqrt (2 * n.factorial) :=
  famOp_norm _ _ _ _

/-- The component of the synthesis. -/
noncomputable def synL {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (n : ℕ) (z : J.W) : (Names 𝒯 (𝒩 z) n → T.HH (Fin n)) →ₗ[ℂ] T.HH (J.ι z) where
  toFun y := ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q, Em.readH q.fac q.cell (T.occ (y q)))
  map_add' u v := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c u := by
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

theorem synL_bound {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (z : J.W) (y : Names 𝒯 (𝒩 z) n → T.HH (Fin n)) :
    ‖synL Em 𝒟 (𝒩 := 𝒩) n z y‖ ^ 2 ≤ 2 * ∑ q, ‖y q‖ ^ 2 := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  by_cases hz : Fintype.card (J.ι z) ≤ P.n₀
  · have h1 := h.synth n hn z hz (fun q => T.occ (y q)) fun q => occupied_occ T _ _
    have h2 : ∑ q, ‖T.occ (y q)‖ ^ 2 ≤ ∑ q, ‖y q‖ ^ 2 := Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (occ_norm_le T _ _) 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (ends_norm_le 𝒟 (J.ι z) (∑ q, Em.readH q.fac q.cell (T.occ (y q)))) 2
    have hS : 0 ≤ ∑ q, ‖y q‖ ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
    change ‖((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q, Em.readH q.fac q.cell (T.occ (y q)))‖ ^ 2 ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ 2 * n.factorial * ∑ q, ‖y q‖ ^ 2 := h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ ≤ (n.factorial : ℝ) ^ 2 * (2 * ∑ q, ‖y q‖ ^ 2) := by nlinarith [mul_nonneg hS (by linarith : (0 : ℝ) ≤ n.factorial)]
  · have e : synL Em 𝒟 (𝒩 := 𝒩) n z y = 0 := by
      change ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) _ = 0
      rw [ends_zero 𝒟 _ hm (not_le.1 hz), _root_.zero_apply, smul_zero]
    rw [e, norm_zero, zero_pow two_ne_zero]; positivity

theorem syn_bound {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : lp (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2) (s : Finset J.W) :
    ∑ z ∈ s, ‖synL Em 𝒟 (𝒩 := 𝒩) n z fun q => y ⟨z, q⟩‖ ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
  classical
  refine (Finset.sum_le_sum fun z _ => synL_bound Em 𝒟 hm h hn z _).trans ?_
  rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by norm_num), Finset.sum_sigma' s (fun _ => Finset.univ) fun z q => ‖y ⟨z, q⟩‖ ^ 2]
  exact mul_le_mul_of_nonneg_left (fam_sum_sq_le y _) (by norm_num)

/-- The vector with given parts with `n` clusters, with the last step. -/
noncomputable def syn {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : T.Fam (Idx.pts (NIx 𝒯 𝒩 n) n) →L[ℂ] T.Fam J :=
  famOp (E := fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) (F := fun z : J.W => T.HH (J.ι z))
    (fun z => (synL Em 𝒟 (𝒩 := 𝒩) n z) ∘ₗ LinearMap.pi fun q => (lp.evalCLM ℂ (fun _ : NIx 𝒯 𝒩 n => T.HH (Fin n)) 2 ⟨z, q⟩).toLinearMap)
    (Real.sqrt 2) (syn_bound Em 𝒟 hm h hn) (Real.sqrt_nonneg _)

theorem syn_apply {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) (y : T.Fam (Idx.pts (NIx 𝒯 𝒩 n) n)) (z : J.W) :
    (syn Em 𝒟 hm h hn y) z = ((n.factorial : ℂ)⁻¹) • 𝒟.ends T (J.ι z) (∑ q : Names 𝒯 (𝒩 z) n, Em.readH q.fac q.cell (T.occ (y ⟨z, q⟩ : T.HH (Fin n)))) := rfl

theorem syn_norm {𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (hm : P.m = T.m) (h : FrameB Em P.n₀ 𝒩) (hn : n ≤ P.n₀) : ‖syn Em 𝒟 hm h hn‖ ≤ Real.sqrt 2 :=
  famOp_norm _ _ _ _

end anasyn

end Steps
end IsingCompleteness
