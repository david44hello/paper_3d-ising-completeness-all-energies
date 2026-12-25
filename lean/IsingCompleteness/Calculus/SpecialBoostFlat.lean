-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostBlk
public import IsingCompleteness.Calculus.StepsCompImage
public import IsingCompleteness.Calculus.SpecialFam

/-!
# The matrix of a flat symbol, with any cutoff

The matrix `gF g L Ψ` of a symbol with a smooth cutoff `g` of compact support in the domain of the symbols. For a flat symbol its derivatives have bounds without growth in the scale (`flat_mat`). With the cutoff `cutf` of the calculus it is `Steps.blkF`. There is a wider cutoff that is one near the
support of `cutf` (`wide_exists`); with it the matrix is locally constant wherever the symbol is, near the support of `cutf`.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps Blk
open scoped BigOperators Topology Manifold ContDiff
open MeasureTheory Filter

/-! ### Cutoffs -/

section cut
variable {P : CalcParam} {n : ℕ}

/-- A smooth cutoff with compact support in the domain of the symbols. -/
structure Cf (P : CalcParam) {n : ℕ} (g : (Fin n → Pt) → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  compact : HasCompactSupport g
  sub : tsupport g ⊆ {l | Room P.m P.Y (1 / 6) l}

theorem cutf_cf (𝒟 : OpData P) (n : ℕ) : Cf P (cutf 𝒟 n) := by
  refine ⟨cutf_contDiff 𝒟 n, cutf_compact 𝒟 n, fun l hl => ?_⟩
  by_contra h
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
  filter_upwards [eventually_not_room P.m_pos (Steps.Y_pos P) h] with l' hl'
  by_contra h0
  exact hl' (cutf_ne 𝒟 n h0).1

theorem Cf.sub_cf {g g' : (Fin n → Pt) → ℝ} (h : Cf P g) (h' : Cf P g') : Cf P (fun l => g l - g' l) := by
  refine ⟨h.smooth.sub h'.smooth, h.compact.sub h'.compact, fun l hl => ?_⟩
  by_contra hr
  have h1 : l ∉ tsupport g := fun h0 => hr (h.sub h0)
  have h2 : l ∉ tsupport g' := fun h0 => hr (h'.sub h0)
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hl
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1, notMem_tsupport_iff_eventuallyEq.1 h2] with l' h3 h4
  change g l' - g' l' = 0
  rw [h3, h4]; simp

/-- **A wider cutoff**, which is one near the support of the cutoff of the calculus. -/
theorem wide_exists (𝒟 : OpData P) (n : ℕ) : ∃ g : (Fin n → Pt) → ℝ, Cf P g ∧ ∀ l ∈ tsupport (cutf 𝒟 n), ∀ᶠ l' in 𝓝 l, g l' = 1 := by
  obtain ⟨X, hX, h1, h2⟩ := exists_compact_between (cutf_compact 𝒟 n).isCompact (isOpen_room (n := n) (m := P.m) (Y := P.Y) (1 / 6)) (cutf_cf 𝒟 n).sub
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, Fin n → Pt) (isClosed_tsupport (cutf 𝒟 n)) h1
  have hs : tsupport (f : (Fin n → Pt) → ℝ) ⊆ X := closure_minimal (fun l hl => by_contra fun h => hl (hf0 l h)) hX.isClosed
  refine ⟨f, ⟨f.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact hX fun l hl => by_contra fun h => hl (hf0 l h), hs.trans h2⟩, fun l hl => ?_⟩
  exact hf1.filter_mono (nhds_le_nhdsSet hl)

end cut

/-! ### The function of one entry -/

section entry
variable {P : CalcParam} {n : ℕ}

/-- The function that is quantized for a symbol, with the cutoff `g`. -/
noncomputable def gB (g : (Fin n → Pt) → ℝ) (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) (l : Fin n → Pt) : ℂ := (g l : ℂ) * F (cfg L z l)

theorem gB_eq_lift (g : (Fin n → Pt) → ℝ) (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) : gB g L z F = fun l => (g l : ℂ) * (lift L z F ∘ slow) l := by
  funext l; rw [gB, Function.comp_apply, lift_slow]

theorem gB_zero {g : (Fin n → Pt) → ℝ} (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ) {l : Fin n → Pt} (h : l ∉ tsupport g) : gB g L z F =ᶠ[𝓝 l] fun _ => 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with l' hl'
  change (g l' : ℂ) * _ = 0
  rw [hl']; simp

theorem gB_smooth {g : (Fin n → Pt) → ℝ} (hg : Cf P g) (L : ℝ) (z : Fin n → Plane) {F : (Fin n → Pt) → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l}) : ContDiff ℝ (⊤ : ℕ∞) (gB g L z F) := by
  refine contDiff_iff_contDiffAt.2 fun l => ?_
  by_cases h : l ∈ tsupport g
  · rw [gB_eq_lift]
    have ho := isOpen_room (n := n) (m := P.m) (Y := P.Y) (1 / 6)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (lift L z F ∘ slow) {l | Room P.m P.Y (1 / 6) l} :=
      (lift_contDiffOn L z hF).comp (slow_contDiffOn.mono fun l hl i => (half_pos P.m_pos).trans (Steps.Room.pos P.m_pos (by norm_num) hl i))
        fun l hl => room_congr (fun _ => rfl) (fun _ => rfl) hl
    exact (Complex.ofRealCLM.contDiff.comp hg.smooth).contDiffAt.mul (h1.contDiffAt (ho.mem_nhds (hg.sub h)))
  · exact contDiffAt_const.congr_of_eventuallyEq (gB_zero L z F h)

set_option maxHeartbeats 800000 in
/-- The derivatives of the quantized function are bounded by the derivatives of the symbol. -/
theorem gB_deriv_le {g : (Fin n → Pt) → ℝ} (hcf : Cf P g) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (z : Fin n → Plane) (F : (Fin n → Pt) → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) F {l | Room P.m P.Y (1 / 6) l} → ∀ l,
    (¬ Room P.m P.Y (1 / 6) l → ‖iteratedFDeriv ℝ N (gB g L z F) l‖ = 0) ∧
      ‖iteratedFDeriv ℝ N (gB g L z F) l‖ ≤ C * ∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l) := by
  set g₁ : (Fin n → Pt) → ℂ := fun l => (g l : ℂ) with hg₁
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g₁ := Complex.ofRealCLM.contDiff.comp hcf.smooth
  have hgc : HasCompactSupport g₁ := hcf.compact.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hsup : tsupport g₁ = tsupport g := by
    unfold tsupport
    congr 1
    ext l; simp [hg₁]
  set V : Set (Fin n → Pt) := {l | ∀ i, 0 < (l i).1} with hV
  have hVo : IsOpen V := by
    have : V = ⋂ i, {l | 0 < (l i).1} := by ext l; simp [hV]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
  set W : Set (Fin n → Pt) := {l | Room P.m P.Y (1 / 6) l} with hW
  have hWo : IsOpen W := isOpen_room (1 / 6)
  have hWV : W ⊆ V := fun l hl i => (half_pos P.m_pos).trans (Steps.Room.pos P.m_pos (by norm_num) hl i)
  have hKV : tsupport g₁ ⊆ V := by rw [hsup]; exact hcf.sub.trans hWV
  have hG : ∀ i : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ l, ‖iteratedFDeriv ℝ i g₁ l‖ ≤ G := fun i => by
    obtain ⟨G, hG⟩ := (hgc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous (hgs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨G, (norm_nonneg _).trans (hG 0), hG⟩
  have hD : ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ l ∈ tsupport g₁, ‖iteratedFDeriv ℝ i (slow (n := n)) l‖ ≤ D := fun i => by
    have h1 : ContinuousOn (iteratedFDeriv ℝ i (slow (n := n))) V :=
      (slow_contDiffOn.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hVo.uniqueDiffOn).congr fun l hl =>
        (iteratedFDerivWithin_of_isOpen i hVo hl).symm
    obtain ⟨D, hD⟩ := hgc.isCompact.exists_bound_of_continuousOn (h1.mono hKV)
    exact ⟨max D 0, le_max_right _ _, fun l hl => (hD l hl).trans (le_max_left _ _)⟩
  choose G hG0 hG using hG
  choose D hD0 hD using hD
  set D₁ : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), D i with hD₁
  have hD₁1 : 1 ≤ D₁ := by rw [hD₁]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (N + 1)) => hD0 i]
  have hDi : ∀ i ≤ N, D i ≤ D₁ := fun i hi => by
    have := Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi) : i ∈ Finset.range (N + 1))
    rw [hD₁]; linarith
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * ((N - i).factorial * D₁ ^ (N - i)) :=
    Finset.sum_nonneg fun i _ => by have := hG0 i; positivity
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * G i * ((N - i).factorial * D₁ ^ (N - i)), hC0, fun L z F hF l => ?_⟩
  have hsn : 0 ≤ ∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l) := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hzero : l ∉ tsupport g → ‖iteratedFDeriv ℝ N (gB g L z F) l‖ = 0 := fun h => by
    rw [((gB_zero L z F h).iteratedFDeriv ℝ N).eq_of_nhds]
    simp
  refine ⟨fun h => hzero fun h0 => h (hcf.sub h0), ?_⟩
  by_cases hl : l ∈ tsupport g
  swap
  · rw [hzero hl]; positivity
  have hr : l ∈ W := hcf.sub hl
  have hl' : l ∈ tsupport g₁ := by rw [hsup]; exact hl
  have hmap : Set.MapsTo (slow (n := n)) W W := fun l hl => room_congr (fun _ => rfl) (fun _ => rfl) hl
  have hlift := lift_contDiffOn L z hF
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) (lift L z F ∘ slow) W := hlift.comp (slow_contDiffOn.mono hWV) hmap
  have hcomp : ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j (lift L z F ∘ slow) W l‖ ≤ j.factorial * (∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l)) * D₁ ^ j := fun j hj => by
    refine norm_iteratedFDerivWithin_comp_le hlift (slow_contDiffOn.mono hWV) (by exact_mod_cast le_top) hWo.uniqueDiffOn hWo.uniqueDiffOn hmap hr (fun i hi => ?_) fun i hi1 hi => ?_
    · rw [iteratedFDerivWithin_of_isOpen i hWo (hmap hr), ← symDeriv_cfg]
      exact Finset.single_le_sum (f := fun i => symDeriv L i F (cfg L z l)) (fun i _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    · rw [iteratedFDerivWithin_of_isOpen i hWo hr]
      refine (hD i l hl').trans ((hDi i (hi.trans hj)).trans ?_)
      calc D₁ = D₁ ^ 1 := (pow_one _).symm
        _ ≤ D₁ ^ i := pow_le_pow_right₀ hD₁1 hi1
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := N) hgs.contDiffOn hh hWo.uniqueDiffOn hr (by exact_mod_cast le_top)
  rw [gB_eq_lift, ← iteratedFDerivWithin_of_isOpen N hWo hr, Finset.sum_mul]
  refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
  have h1 : ‖iteratedFDerivWithin ℝ i g₁ W l‖ ≤ G i := by rw [iteratedFDerivWithin_of_isOpen i hWo hr]; exact hG i l
  calc (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i g₁ W l‖ * ‖iteratedFDerivWithin ℝ (N - i) (lift L z F ∘ slow) W l‖
      ≤ (N.choose i : ℝ) * G i * ((N - i).factorial * (∑ i ∈ Finset.range (N + 1), symDeriv L i F (cfg L z l)) * D₁ ^ (N - i)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hcomp _ (Nat.sub_le _ _)) (norm_nonneg _) (by have := hG0 i; positivity)
    _ = _ := by ring

end entry

/-! ### The matrix -/

section matrix
variable {𝒯 : Cutting} {I J : Idx} {n : ℕ}

/-- The matrix of a symbol with the cutoff `g`. -/
noncomputable def gF (g : (Fin n → Pt) → ℝ) (L : ℝ) (Ψ : Sym I J) {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (l : Fin n → Pt) : ℂ :=
  if ids x.2 = ids y.2 then gB g L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) l else 0

variable {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}

theorem gF_pos {g : (Fin n → Pt) → ℝ} {L : ℝ} {Ψ : Sym I J} {x : NIx 𝒯 𝒩 n} {y : NIx 𝒯 𝒩' n} (h : ids x.2 = ids y.2) : gF g L Ψ x y = gB g L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) := funext fun _ => if_pos h

theorem gF_neg {g : (Fin n → Pt) → ℝ} {L : ℝ} {Ψ : Sym I J} {x : NIx 𝒯 𝒩 n} {y : NIx 𝒯 𝒩' n} (h : ids x.2 ≠ ids y.2) : gF g L Ψ x y = fun _ => 0 := funext fun _ => if_neg h

theorem gF_ne {g : (Fin n → Pt) → ℝ} {L : ℝ} {Ψ : Sym I J} {x : NIx 𝒯 𝒩 n} {y : NIx 𝒯 𝒩' n} {l : Fin n → Pt} (h : gF g L Ψ x y l ≠ 0) : ids x.2 = ids y.2 ∧ g l ≠ 0 ∧ Ψ x.1 y.1 n x.2.fac y.2.fac (cfg L (nbase x) l) ≠ 0 := by
  by_cases hi : ids x.2 = ids y.2
  · rw [gF_pos hi] at h
    refine ⟨hi, fun h0 => h ?_, fun h0 => h ?_⟩
    · change (g l : ℂ) * _ = 0
      rw [h0]; simp
    · change _ * Ψ x.1 y.1 n x.2.fac y.2.fac (cfg L (nbase x) l) = 0
      rw [h0, mul_zero]
  · exact absurd (congrFun (gF_neg (g := g) (L := L) (Ψ := Ψ) hi) l) h

end matrix

section flat
variable {P : CalcParam}

/-- The radius of the supports. -/
theorem cf_radius (g : ∀ n : ℕ, (Fin n → Pt) → ℝ) (hg : ∀ n, Cf P (g n)) (n₁ : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ n ≤ n₁, ∀ l, g n l ≠ 0 → ‖l‖ ≤ R := by
  have h : ∀ n, ∃ R : ℝ, 0 ≤ R ∧ ∀ l, g n l ≠ 0 → ‖l‖ ≤ R := fun n => by
    obtain ⟨R, hR⟩ := (hg n).compact.isCompact.isBounded.subset_closedBall (0 : Fin n → Pt)
    refine ⟨max R 0, le_max_right _ _, fun l hl => ?_⟩
    have h1 := hR (subset_tsupport _ hl)
    rw [mem_closedBall_zero_iff] at h1
    exact h1.trans (le_max_left _ _)
  choose R hR0 hR using h
  refine ⟨∑ n ∈ Finset.range (n₁ + 1), R n, Finset.sum_nonneg fun n _ => hR0 n, fun n hn l hl => (hR n l hl).trans ?_⟩
  exact Finset.single_le_sum (f := R) (fun n _ => hR0 n) (Finset.mem_range.2 (by omega))

set_option maxHeartbeats 1600000 in
/-- **The matrix of a flat symbol has bounds without growth.** -/
theorem flat_mat (g : ∀ n : ℕ, (Fin n → Pt) → ℝ) (hg : ∀ n, Cf P (g n)) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ (R : ℝ) (K' : ℕ → ℝ), 0 ≤ R ∧ (∀ N, 0 ≤ K' N) ∧ ∀ (L : ℝ) (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (n : ℕ),
    n ≤ n₁ → IsSym P K L 1 Ψ → Flat P K L 1 Ψ → IsMat R K' 1 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF (g n) L Ψ) := by
  choose C hC0 hC using fun n N => gB_deriv_le (hg n) N
  obtain ⟨R, hR0, hR⟩ := cf_radius g hg n₁
  set D : ℕ → ℝ := fun N => (∑ n ∈ Finset.range (n₁ + 1), C n N) * ∑ i ∈ Finset.range (N + 1), |K i| with hD
  have hS0 : ∀ N, 0 ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := fun N => Finset.sum_nonneg fun n _ => hC0 n N
  have hD0 : ∀ N, 0 ≤ D N := fun N => mul_nonneg (hS0 N) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine ⟨R, D, hR0, hD0, fun L 𝒯 I J 𝒩 𝒩' Ψ n hn hΨ hf => ?_⟩
  have hsum : ∀ N : ℕ, C n N * ((∑ i ∈ Finset.range (N + 1), |K i|) * 1) ≤ D N * 1 * 1 ^ N := fun N => by
    have h2 : C n N ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := Finset.single_le_sum (f := fun n => C n N) (fun n _ => hC0 n N) (Finset.mem_range.2 (by omega))
    rw [one_pow, mul_one, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hterm : ∀ (N : ℕ) (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (l : Fin n → Pt), ‖iteratedFDeriv ℝ N (gF (g n) L Ψ x y) l‖ =
      if ids x.2 = ids y.2 then ‖iteratedFDeriv ℝ N (gB (g n) L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac)) l‖ else 0 := fun N x y l => by
    split_ifs with h
    · rw [gF_pos h]
    · rw [gF_neg h]; simp
  refine ⟨one_pos, zero_le_one, fun x y h => ?_, fun x y => ?_, fun x y l h => hR n hn l (gF_ne h).2.1, fun N x l s => ?_, fun N y l s => ?_⟩
  · by_contra hc
    exact h (gF_neg fun hi => hc (base_of_ids hi))
  · by_cases h : ids x.2 = ids y.2
    · rw [gF_pos h]; exact gB_smooth (hg n) L _ (hΨ.smooth _ _ _ _ _)
    · rw [gF_neg h]; exact contDiff_const
  · simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun y => if ids y.2 = ids x.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase x) l) else 0) fun y _ => ?_).trans
      ((sum_deriv_le s (ids x.2) (fun z t i => symDeriv L i (Ψ x.1 z n x.2.fac t) (cfg L (nbase x) l)) (fun _ _ _ => norm_nonneg _) N (C n N) 1 K (fun _ => 1) (hC0 n N) (fun _ => zero_le_one) (fun _ _ => le_rfl)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · rw [if_pos h, if_pos h.symm]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [if_neg h, if_neg fun h' => h h'.symm]
    · exact hf.1 i x.1 n x.2.fac _ ((room_cfg n).2 hr) s'
  · simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun x => if ids x.2 = ids y.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase y) l) else 0) fun x _ => ?_).trans
      ((sum_deriv_le s (ids y.2) (fun w o i => symDeriv L i (Ψ w y.1 n o y.2.fac) (cfg L (nbase y) l)) (fun _ _ _ => norm_nonneg _) N (C n N) 1 K (fun _ => 1) (hC0 n N) (fun _ => zero_le_one) (fun _ _ => le_rfl)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · have hb : nbase x = nbase y := base_of_ids h
        rw [if_pos h, if_pos h, ← hb]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [if_neg h, if_neg h]
    · exact hf.2 i y.1 n y.2.fac _ ((room_cfg n).2 hr) s'

/-- The same bounds in the form of the calculus for blocks. -/
theorem mat_blk {R : ℝ} {K' : ℕ → ℝ} (hR : 0 ≤ R) (hK : ∀ N, 0 ≤ K' N) {g : ∀ n : ℕ, (Fin n → Pt) → ℝ} (hg : ∀ n, Cf P (g n)) {L : ℝ} (hL : 1 ≤ L) {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}
    {Ψ : Sym I J} {n : ℕ} (h : IsMat R K' 1 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF (g n) L Ψ)) :
    IsBlk P (fun N => R + K' N) L 1 (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (gF (g n) L Ψ) := by
  have hδ := P.δ_pos
  have hb : ∀ N : ℕ, K' N * 1 * 1 ^ N ≤ (R + K' N) * 1 * L ^ (P.δ * N) := fun N => by
    have h1 : 1 ≤ L ^ (P.δ * N) := Real.one_le_rpow hL (by positivity)
    have h2 := hK N
    rw [one_pow, mul_one, mul_one, mul_one]
    calc K' N ≤ (R + K' N) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  refine ⟨by linarith, zero_le_one, h.base, h.smooth, fun x y l h0 => ⟨(hg n).sub (subset_tsupport _ (gF_ne h0).2.1), fun i => ?_⟩, fun N x l s => (h.row N x l s).trans (hb N), fun N y l s => (h.col N y l s).trans (hb N)⟩
  have h1 := h.supp x y l h0
  have h2 : ‖(l i).2.2‖ ≤ ‖l‖ := ((norm_snd_le (l i).2).trans (norm_snd_le (l i))).trans (norm_le_pi_norm l i)
  exact (h2.trans h1).trans (by linarith [hK 0])

/-- The base points of the entries that do not vanish are near the origin, if the symbol lives near the origin. -/
theorem gF_near {g : ∀ n : ℕ, (Fin n → Pt) → ℝ} (hg : ∀ n, Cf P (g n)) {R K₀ L : ℝ} (hR0 : 0 ≤ R) (hL : 0 < L) {𝒯 : Cutting} {I J : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)}
    {Ψ : Sym I J} {n : ℕ} (hR : ∀ l, g n l ≠ 0 → ‖l‖ ≤ R) (hK : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ K₀ * L)
    (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (h : gF (g n) L Ψ x y ≠ 0) (i : Fin n) : ‖nbase x i‖ ≤ (|K₀| + 2 * R / P.m) * L := by
  obtain ⟨l, hl⟩ : ∃ l, gF (g n) L Ψ x y l ≠ 0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  obtain ⟨-, h1, h2⟩ := gF_ne hl
  have hr : Room P.m P.Y (1 / 6) l := (hg n).sub (subset_tsupport _ h1)
  have hm := P.m_pos
  have hE : P.m / 2 < (l i).1 := Steps.Room.pos hm (by norm_num) hr i
  have hE0 : 0 < (l i).1 := by linarith
  have h3 := hK _ _ _ _ _ _ ((room_cfg n).2 hr) h2 i
  change ‖!₂[(nbase x i).1, (nbase x i).2] + (L / (l i).1) • (l i).2.2‖ ≤ K₀ * L at h3
  have h4 : ‖(l i).2.2‖ ≤ R := (((norm_snd_le (l i).2).trans (norm_snd_le (l i))).trans (norm_le_pi_norm l i)).trans (hR l h1)
  have h5 : ‖(L / (l i).1) • (l i).2.2‖ ≤ 2 * R / P.m * L := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc L / (l i).1 * ‖(l i).2.2‖ ≤ L / (P.m / 2) * R := by gcongr
      _ = _ := by field_simp
  have h6 : ‖(!₂[(nbase x i).1, (nbase x i).2] : Graf.V2)‖ ≤ (|K₀| + 2 * R / P.m) * L := by
    have e : (!₂[(nbase x i).1, (nbase x i).2] : Graf.V2) = (!₂[(nbase x i).1, (nbase x i).2] + (L / (l i).1) • (l i).2.2) - (L / (l i).1) • (l i).2.2 := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self K₀) hL.le)) h5).trans (le_of_eq (by ring)))
  have h7 := PiLp.norm_apply_le (!₂[(nbase x i).1, (nbase x i).2] : Graf.V2) 0
  have h8 := PiLp.norm_apply_le (!₂[(nbase x i).1, (nbase x i).2] : Graf.V2) 1
  exact norm_prod_le_iff.2 ⟨h7.trans h6, h8.trans h6⟩

/-- The matrix of a diagonal symbol is diagonal. -/
theorem gF_diag {g : ∀ n : ℕ, (Fin n → Pt) → ℝ} {L : ℝ} {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} {n : ℕ} (x y : NIx 𝒯 𝒩 n) (hxy : x ≠ y) : gF (g n) L (Sym.diag f) x y = 0 := by
  classical
  funext l
  by_contra h
  obtain ⟨h1, -, h2⟩ := gF_ne h
  obtain ⟨w, p⟩ := x
  obtain ⟨w', q⟩ := y
  by_cases hw : w = w'
  · subst hw
    rw [Spc.diag_self] at h2
    by_cases hf : p.fac = q.fac ∧ Function.Surjective p.fac
    · exact hxy (congrArg (Sigma.mk w) (names_ext hf.1 h1))
    · exact h2 (if_neg hf)
  · exact h2 (Spc.diag_ne f hw _ _ _ _)

/-- **Where the function is not zero near `l`, the rows of the symbol are locally constant.** -/
theorem gF_row (𝒟 : OpData P) {g : ∀ n : ℕ, (Fin n → Pt) → ℝ} (hg1 : ∀ n, ∀ l ∈ tsupport (cutf 𝒟 n), ∀ᶠ l' in 𝓝 l, g n l' = 1) {L : ℝ} {𝒯 : Cutting} {I : Idx} {𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {Ψ : Sym I I}
    {ξ : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ} (h : ∀ w z n o t l, Room P.m P.Y (1 / 6) l → (∀ᶠ l' in 𝓝 l, Ψ w z n o t l' = Ψ w z n o t l) ∨ ∀ᶠ l' in 𝓝 l, ξ w n o l' = 1) {n : ℕ} (x : NIx 𝒯 𝒩 n) (l : Fin n → Pt) :
    (∀ y : NIx 𝒯 𝒩 n, ∀ᶠ l' in 𝓝 l, gF (g n) L Ψ x y l' = gF (g n) L Ψ x y l) ∨ ∀ᶠ l' in 𝓝 l, gF (cutf 𝒟 n) L (Sym.diag fun w n o l => 1 - ξ w n o l) x x l' = 0 := by
  classical
  by_cases hl : l ∈ tsupport (cutf 𝒟 n)
  swap
  · refine Or.inr ?_
    rw [gF_pos rfl]
    exact gB_zero L _ _ hl
  have hr : Room P.m P.Y (1 / 6) l := (cutf_cf 𝒟 n).sub hl
  have hcont : Tendsto (cfg L (nbase x)) (𝓝 l) (𝓝 (cfg L (nbase x) l)) := StepsComp.cfg_continuousAt L _ fun i => ((half_pos P.m_pos).trans (Steps.Room.pos P.m_pos (by norm_num) hr i)).ne'
  by_cases hx : ∀ᶠ l' in 𝓝 (cfg L (nbase x) l), ξ x.1 n x.2.fac l' = 1
  · refine Or.inr ((hcont.eventually hx).mono fun l' hl' => ?_)
    rw [gF_pos rfl]
    change _ * Sym.diag (fun w n o l => 1 - ξ w n o l) x.1 x.1 n x.2.fac x.2.fac (cfg L (nbase x) l') = 0
    rw [Spc.diag_self]
    split_ifs
    · rw [hl', sub_self, mul_zero]
    · rw [mul_zero]
  · refine Or.inl fun y => ?_
    by_cases hi : ids x.2 = ids y.2
    swap
    · rw [gF_neg hi]; exact Eventually.of_forall fun _ => rfl
    have h1 := (h x.1 y.1 n x.2.fac y.2.fac _ ((room_cfg n).2 hr)).resolve_right hx
    have h2 := (hg1 n l hl).self_of_nhds
    filter_upwards [hcont.eventually h1, hg1 n l hl] with l' h3 h4
    rw [gF_pos hi]
    change (g n l' : ℂ) * _ = (g n l : ℂ) * _
    rw [h3, h4, h2]

end flat

end IsingCompleteness.Bst
