-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth functions with bounded derivatives on an open set

Tools for `Velocity/Limits.lean`: `CB f U` says that `f` is smooth on `U` and that every derivative is bounded there. The class is closed under
composition, sums, products and derivatives, and a family `Φ (h, ·)` is Lipschitz in the parameter `h` together with all derivatives.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open Set Filter

section
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `f` is smooth on `U` and all derivatives are bounded on `U`. -/
def CB (f : E → F) (U : Set E) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ x ∈ U, ‖iteratedFDeriv ℝ N f x‖ ≤ C

variable {f g : E → F} {U V : Set E}

theorem CB.mono (h : CB f U) (hV : V ⊆ U) : CB f V :=
  ⟨h.1.mono hV, fun N => (h.2 N).imp fun _ hC x hx => hC x (hV hx)⟩

theorem CB.congr (h : CB f U) (hU : IsOpen U) (hfg : EqOn g f U) : CB g U := by
  refine ⟨h.1.congr hfg, fun N => (h.2 N).imp fun C hC x hx => ?_⟩
  have : g =ᶠ[nhds x] f := hfg.eventuallyEq_of_mem (hU.mem_nhds hx)
  rw [this.iteratedFDeriv ℝ N |>.eq_of_nhds]
  exact hC x hx

theorem CB.union (hU : IsOpen U) (hV : IsOpen V) (h : CB f U) (h' : CB f V) : CB f (U ∪ V) := by
  refine ⟨fun x hx => ?_, fun N => ?_⟩
  · rcases hx with hx | hx
    · exact (h.1.contDiffAt (hU.mem_nhds hx)).contDiffWithinAt
    · exact (h'.1.contDiffAt (hV.mem_nhds hx)).contDiffWithinAt
  · obtain ⟨C, hC⟩ := h.2 N
    obtain ⟨D, hD⟩ := h'.2 N
    refine ⟨max C D, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hC x hx).trans (le_max_left _ _)
    · exact (hD x hx).trans (le_max_right _ _)

/-- One bound for all derivatives up to the order `N`. -/
theorem CB.bound (h : CB f U) (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  choose C hC using h.2
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |C i|, ?_, fun i hi x hx => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (N + 1), |C i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 : |C i| ≤ ∑ i ∈ Finset.range (N + 1), |C i| :=
      Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 := le_abs_self (C i)
    linarith [hC i x hx]

theorem cb_const (c : F) (U : Set E) : CB (fun _ : E => c) U := by
  refine ⟨contDiffOn_const, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨‖c‖, fun x _ => by simp⟩
  · refine ⟨0, fun x _ => ?_⟩
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.pos_iff_ne_zero.1 hN) c]
    simp

/-- A smooth function on an open set has bounded derivatives on every subset of a compact part. -/
theorem cb_of_compact {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hU : U ⊆ K) (h : ContDiffOn ℝ (⊤ : ℕ∞) f O) : CB f U := by
  refine ⟨h.mono (hU.trans hKO), fun N => ?_⟩
  have h1 : ContinuousOn (iteratedFDeriv ℝ N f) O := by
    have h2 := h.continuousOn_iteratedFDerivWithin (m := N) (by exact_mod_cast le_top) hO.uniqueDiffOn
    exact h2.congr fun x hx => (iteratedFDerivWithin_of_isOpen N hO hx).symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hKO)
  exact ⟨C, fun x hx => hC x (hU hx)⟩

theorem CB.comp {g : F → G} {f : E → F} {V : Set F} (hg : CB g V) (hf : CB f U) (hU : IsOpen U) (hV : IsOpen V) (hm : MapsTo f U V) :
    CB (fun x => g (f x)) U := by
  refine ⟨hg.1.comp hf.1 hm, fun N => ?_⟩
  obtain ⟨C, hC1, hC⟩ := hg.bound N
  obtain ⟨D, hD1, hD⟩ := hf.bound N
  refine ⟨N.factorial * C * D ^ N, fun x hx => ?_⟩
  have key := norm_iteratedFDerivWithin_comp_le (n := N) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hg.1 hf.1 (by exact_mod_cast le_top) hV.uniqueDiffOn
    hU.uniqueDiffOn hm hx (C := C) (D := D) (fun i hi => ?_) (fun i h1 hi => ?_)
  · rwa [iteratedFDerivWithin_of_isOpen N hU hx] at key
  · rw [iteratedFDerivWithin_of_isOpen i hV (hm hx)]
    exact hC i hi _ (hm hx)
  · rw [iteratedFDerivWithin_of_isOpen i hU hx]
    exact (hD i hi x hx).trans (le_self_pow₀ hD1 (Nat.one_le_iff_ne_zero.1 h1))

theorem CB.clm (L : F →L[ℝ] G) (hf : CB f U) (hU : IsOpen U) : CB (fun x => L (f x)) U := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 N
  refine ⟨‖L‖ * C, fun x hx => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (n := N) ((hf.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)) le_rfl).trans
    (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))

theorem CB.fderiv (hf : CB f U) (hU : IsOpen U) : CB (fun x => fderiv ℝ f x) U := by
  refine ⟨hf.1.fderiv_of_isOpen hU (by exact_mod_cast le_top), fun N => (hf.2 (N + 1)).imp fun C hC x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hC x hx

/-- The derivatives of a family in a fixed value of the parameter. -/
theorem iteratedFDeriv_slice {Φ : ℝ × E → F} {J : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ (J ×ˢ U)) (N : ℕ) {a : ℝ} (ha : a ∈ J)
    {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ N (fun y => Φ (a, y)) x = (iteratedFDeriv ℝ N Φ (a, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
  let Φ' : ℝ × E → F := fun z => Φ (z + (a, 0))
  let s : Set (ℝ × E) := (fun z => z + (a, 0)) ⁻¹' (J ×ˢ U)
  have hs : IsOpen s := (hJ.prod hU).preimage (continuous_id.add continuous_const)
  have hΦ' : ContDiffOn ℝ (⊤ : ℕ∞) Φ' s := h.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => hz
  have hmem : ContinuousLinearMap.inr ℝ ℝ E x ∈ s := by
    change ((0 : ℝ), x) + (a, 0) ∈ J ×ˢ U
    simpa using ⟨ha, hx⟩
  have h1 : IsOpen (ContinuousLinearMap.inr ℝ ℝ E ⁻¹' s) := hs.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
  have key := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right hΦ' hs.uniqueDiffOn h1.uniqueDiffOn hmem (i := N) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen N h1 hmem, iteratedFDerivWithin_of_isOpen N hs hmem] at key
  have h2 : (Φ' ∘ ContinuousLinearMap.inr ℝ ℝ E) = fun y => Φ (a, y) := by
    funext y
    change Φ (((0 : ℝ), y) + (a, 0)) = _
    simp
  have h3 : iteratedFDeriv ℝ N Φ' (ContinuousLinearMap.inr ℝ ℝ E x) = iteratedFDeriv ℝ N Φ (a, x) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Φ) N (a, (0 : E)) (ContinuousLinearMap.inr ℝ ℝ E x)
    refine this.trans ?_
    congr 1
    change ((0 : ℝ), x) + (a, 0) = _
    simp
  rw [h2, h3] at key
  exact key

theorem norm_comp_inr_le (N : ℕ) (A : ContinuousMultilinearMap ℝ (fun _ : Fin N => ℝ × E) F) :
    ‖A.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E‖ ≤ ‖A‖ := by
  refine (A.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E

/-- A family is bounded uniformly in the parameter. -/
theorem CB.slice {Φ : ℝ × E → F} {J : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (h : CB Φ (J ×ˢ U)) (N : ℕ) :
    ∃ C : ℝ, ∀ a ∈ J, ∀ x ∈ U, ‖iteratedFDeriv ℝ N (fun y => Φ (a, y)) x‖ ≤ C := by
  refine (h.2 N).imp fun C hC a ha x hx => ?_
  rw [iteratedFDeriv_slice hJ hU h.1 N ha hx]
  exact (norm_comp_inr_le N _).trans (hC (a, x) ⟨ha, hx⟩)

/-- A family is Lipschitz in the parameter, with all derivatives. -/
theorem CB.lip {Φ : ℝ × E → F} {J : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (h : CB Φ (J ×ˢ U)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → Icc 0 a ⊆ J → ∀ x ∈ U, ‖iteratedFDeriv ℝ N (fun y => Φ (a, y) - Φ (0, y)) x‖ ≤ C * a := by
  obtain ⟨C, hC1, hC⟩ := h.bound (N + 1)
  refine ⟨C, by linarith, fun a ha0 haJ x hx => ?_⟩
  have hO : IsOpen (J ×ˢ U) := hJ.prod hU
  have hsl : ∀ b ∈ J, ContDiffAt ℝ N (fun y => Φ (b, y)) x := fun b hb => by
    have h1 : ContDiffAt ℝ N Φ (b, x) := (h.1.contDiffAt (hO.mem_nhds ⟨hb, hx⟩)).of_le (by exact_mod_cast le_top)
    exact h1.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have ha : a ∈ J := haJ ⟨ha0, le_rfl⟩
  have h0 : (0 : ℝ) ∈ J := haJ ⟨le_rfl, ha0⟩
  rw [fun_iteratedFDeriv_sub_apply (hsl a ha) (hsl 0 h0), iteratedFDeriv_slice hJ hU h.1 N ha hx, iteratedFDeriv_slice hJ hU h.1 N h0 hx]
  have h2 : ((iteratedFDeriv ℝ N Φ (a, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E) -
      ((iteratedFDeriv ℝ N Φ (0, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E) =
      (iteratedFDeriv ℝ N Φ (a, x) - iteratedFDeriv ℝ N Φ (0, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E := by
    ext m
    simp
  rw [h2]
  refine (norm_comp_inr_le N _).trans ?_
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := a) (f := fun b : ℝ => iteratedFDeriv ℝ N Φ (b, x))
    (f' := fun b => _root_.fderiv ℝ (iteratedFDeriv ℝ N Φ) (b, x) (1, 0)) (C := C) (fun b hb => ?_) (fun b hb => ?_) a ⟨ha0, le_rfl⟩
  · simpa using key
  · have h3 : DifferentiableAt ℝ (iteratedFDeriv ℝ N Φ) (b, x) :=
      (h.1.contDiffAt (hO.mem_nhds ⟨haJ hb, hx⟩)).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top N)
    have h4 : HasDerivAt (fun b : ℝ => (b, x)) ((1 : ℝ), (0 : E)) b := (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
    exact (h3.hasFDerivAt.comp_hasDerivAt b h4).hasDerivWithinAt
  · have h5 : ‖_root_.fderiv ℝ (iteratedFDeriv ℝ N Φ) (b, x) (1, 0)‖ ≤ ‖_root_.fderiv ℝ (iteratedFDeriv ℝ N Φ) (b, x)‖ * ‖((1 : ℝ), (0 : E))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [norm_fderiv_iteratedFDeriv] at h5
    have h6 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
    rw [h6, mul_one] at h5
    exact h5.trans (hC (N + 1) le_rfl _ ⟨haJ ⟨hb.1, hb.2.le⟩, hx⟩)

/-- One value of the parameter. -/
theorem CB.at {Φ : ℝ × E → F} {J : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (h : CB Φ (J ×ˢ U)) {a : ℝ} (ha : a ∈ J) : CB (fun y => Φ (a, y)) U :=
  ⟨h.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => ⟨ha, hx⟩, fun N => (h.slice hJ hU N).imp fun _ hC x hx => hC a ha x hx⟩

/-- The derivative in the parameter. -/
noncomputable def pder (Φ : ℝ × E → F) (z : ℝ × E) : F := _root_.fderiv ℝ Φ z (1, 0)

theorem CB.pder {Φ : ℝ × E → F} {W : Set (ℝ × E)} (hW : IsOpen W) (h : CB Φ W) : CB (pder Φ) W :=
  (h.fderiv hW).clm (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))) hW

theorem CB.hasDerivAt {Φ : ℝ × E → F} {W : Set (ℝ × E)} (hW : IsOpen W) (h : CB Φ W) {a : ℝ} {x : E} (ha : (a, x) ∈ W) :
    HasDerivAt (fun b => Φ (b, x)) (Vel.pder Φ (a, x)) a := by
  have h3 : DifferentiableAt ℝ Φ (a, x) := (h.1.contDiffAt (hW.mem_nhds ha)).differentiableAt (by simp)
  exact h3.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a x))

/-- The first Taylor polynomial in the parameter. -/
theorem CB.taylor {Φ : ℝ × E → F} {J : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (h : CB Φ (J ×ˢ U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → Icc 0 a ⊆ J → ∀ x ∈ U, ‖Φ (a, x) - Φ (0, x) - a • Vel.pder Φ (0, x)‖ ≤ C * a ^ 2 := by
  have hW : IsOpen (J ×ˢ U) := hJ.prod hU
  obtain ⟨C, hC0, hC⟩ := (h.pder hW).lip hJ hU 0
  refine ⟨C, hC0, fun a ha0 haJ x hx => ?_⟩
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := a) (f := fun b : ℝ => Φ (b, x) - b • Vel.pder Φ (0, x))
    (f' := fun b => Vel.pder Φ (b, x) - (1 : ℝ) • Vel.pder Φ (0, x)) (C := C * a) (fun b hb => ?_) (fun b hb => ?_) a ⟨ha0, le_rfl⟩
  · have e : Φ (a, x) - a • Vel.pder Φ (0, x) - (Φ (0, x) - (0 : ℝ) • Vel.pder Φ (0, x)) = Φ (a, x) - Φ (0, x) - a • Vel.pder Φ (0, x) := by
      rw [zero_smul]
      abel
    rw [e] at key
    exact key.trans (le_of_eq (by ring))
  · exact ((h.hasDerivAt hW ⟨haJ hb, hx⟩).fun_sub ((hasDerivAt_id b).smul_const _)).hasDerivWithinAt
  · have h1 := hC b hb.1 ((Icc_subset_Icc_right hb.2.le).trans haJ) x hx
    rw [norm_iteratedFDeriv_zero] at h1
    rw [one_smul]
    exact h1.trans (mul_le_mul_of_nonneg_left hb.2.le hC0)

/-- Derivatives after an affine map with a small linear part. -/
theorem norm_iteratedFDeriv_affine_le {g : F → G} {V : Set F} (hV : IsOpen V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (D : E →L[ℝ] F) (hD : ‖D‖ ≤ 1) {a : F} (ha : a ∈ V) (N : ℕ) :
    ‖iteratedFDeriv ℝ N (fun u => g (a + D u)) 0‖ ≤ ‖iteratedFDeriv ℝ N g a‖ := by
  let g' : F → G := fun z => g (a + z)
  let s : Set F := (fun z => a + z) ⁻¹' V
  have hs : IsOpen s := hV.preimage (continuous_const.add continuous_id)
  have hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' s := hg.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hmem : D 0 ∈ s := by
    change a + D 0 ∈ V
    simpa using ha
  have h1 : IsOpen (D ⁻¹' s) := hs.preimage D.continuous
  have key := D.iteratedFDerivWithin_comp_right hg' hs.uniqueDiffOn h1.uniqueDiffOn hmem (i := N) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen N h1 hmem, iteratedFDerivWithin_of_isOpen N hs hmem] at key
  have h3 : iteratedFDeriv ℝ N g' (D 0) = iteratedFDeriv ℝ N g a := by
    refine (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) N a (D 0)).trans ?_
    simp
  have h4 : iteratedFDeriv ℝ N (fun u => g (a + D u)) 0 = (iteratedFDeriv ℝ N g a).compContinuousLinearMap fun _ => D := by
    rw [← h3]
    exact key
  rw [h4]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hD

end

end IsingCompleteness.Vel
