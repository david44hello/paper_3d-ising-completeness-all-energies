-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoSplit

/-!
# Two cuttings: symbols at merged points

The variables of a group of clusters are a linear function of the variables of the clusters. The symbol at the merged points is the symbol at the points, where the cutoffs are one. The matrices of the finer cutting are formed with cutoffs of any reach `κ`.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Blk

/-! ### Symbols without the conditions for close points -/

/-- The bounds of a symbol. -/
structure SymB (P : CalcParam) (K : ℕ → ℝ) (L A : ℝ) {I J : Idx} (Ψ : Sym I J) : Prop where
  scale_pos : 0 < L
  amp : 0 ≤ A
  smooth : ∀ w z n o t, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ w z n o t) {l | Room P.m P.Y (1 / 6) l}
  row : ∀ N w n o l, Room P.m P.Y (1 / 6) l → ∀ s : Finset J.W, ∑ z ∈ s, ∑ t, symDeriv L N (Ψ w z n o t) l ≤ K N * A * L ^ (P.δ * N)
  col : ∀ N z n t l, Room P.m P.Y (1 / 6) l → ∀ s : Finset I.W, ∑ w ∈ s, ∑ o, symDeriv L N (Ψ w z n o t) l ≤ K N * A * L ^ (P.δ * N)

theorem symB_of {P P₁ : CalcParam} (hm : P₁.m = P.m) (hY : P₁.Y = P.Y) (hδ : P₁.δ = P.δ) {K : ℕ → ℝ} {L A : ℝ} {I J : Idx} {Ψ : Sym I J} (h : IsSym P K L A Ψ) : SymB P₁ K L A Ψ :=
  ⟨h.scale_pos, h.amp, by rw [hm, hY]; exact h.smooth, by rw [hm, hY, hδ]; exact h.row, by rw [hm, hY, hδ]; exact h.col⟩

theorem isBlk_congr {P P₁ : CalcParam} (hm : P₁.m = P.m) (hY : P₁.Y = P.Y) (hδ : P₁.δ = P.δ) {K : ℕ → ℝ} {L A : ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P₁ K L A z z' F) : IsBlk P K L A z z' F :=
  ⟨h.scale_pos, h.amp, h.base, h.smooth, by rw [← hm, ← hY]; exact h.supp, by rw [← hδ]; exact h.row, by rw [← hδ]; exact h.col⟩

/-- Cutoffs with any reach, for the same gap, energies and growth. -/
theorem exists_big (P : CalcParam) (κ : ℝ) (hκ : 0 < κ) : ∃ P₁ : CalcParam, P₁.m = P.m ∧ P₁.Y = P.Y ∧ P₁.δ = P.δ ∧ ∃ 𝒟₁ : OpData P₁, 𝒟₁.κ = κ := by
  have hm := P.m_pos
  have he : 0 < 100 * (1 + κ * (1 + 1 / P.m)) := by positivity
  let P₁ : CalcParam := ⟨P.m, P.Y, P.δ, 100 * (1 + κ * (1 + 1 / P.m)), 4 * (100 * (1 + κ * (1 + 1 / P.m))), P.m_pos, P.Y_large, P.δ_pos, P.δ_small, he, le_rfl⟩
  obtain ⟨𝒟₁, -, h2⟩ := exists_opData P₁ 1 κ one_pos hκ le_rfl
  exact ⟨P₁, rfl, rfl, rfl, 𝒟₁, h2⟩

section matrix
variable {𝒯 : Cutting}

/-- The matrix of a symbol has the bounds of the calculus for blocks; the conditions for close points are not needed. -/
theorem exists_isBlkB {P : CalcParam} (𝒟 : OpData P) (K : ℕ → ℝ) (n₁ : ℕ) : ∃ K' : ℕ → ℝ, ∀ (L A : ℝ) (𝒯 : Cutting) (I J : Idx) (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (Ψ : Sym I J) (n : ℕ),
    1 ≤ L → n ≤ n₁ → SymB P K L A Ψ → IsBlk P K' L A (fun x : NIx 𝒯 𝒩 n => nbase x) (fun y : NIx 𝒯 𝒩' n => nbase y) (blkF 𝒟 L Ψ) := by
  choose C hC0 hC using fun n N => blk_deriv_le 𝒟 n N
  set D : ℕ → ℝ := fun N => (∑ n ∈ Finset.range (n₁ + 1), C n N) * ∑ i ∈ Finset.range (N + 1), |K i| with hD
  have hS0 : ∀ N, 0 ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := fun N => Finset.sum_nonneg fun n _ => hC0 n N
  have hD0 : ∀ N, 0 ≤ D N := fun N => mul_nonneg (hS0 N) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hκ := 𝒟.κ_pos
  refine ⟨fun N => 𝒟.κ + D N, fun L A 𝒯 I J 𝒩 𝒩' Ψ n hL hn hΨ => ?_⟩
  have hL0 : 0 < L := hΨ.scale_pos
  have hA := hΨ.amp
  have hδ := P.δ_pos
  have hb0 : ∀ i : ℕ, 0 ≤ A * L ^ (P.δ * i) := fun i => by positivity
  have hb : ∀ N : ℕ, ∀ i ≤ N, A * L ^ (P.δ * i) ≤ A * L ^ (P.δ * N) := fun N i hi =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hδ.le)) hA
  have hsum : ∀ N : ℕ, C n N * ((∑ i ∈ Finset.range (N + 1), |K i|) * (A * L ^ (P.δ * N))) ≤ D N * A * L ^ (P.δ * N) := fun N => by
    have h2 : C n N ≤ ∑ n ∈ Finset.range (n₁ + 1), C n N := Finset.single_le_sum (f := fun n => C n N) (fun n _ => hC0 n N) (Finset.mem_range.2 (by omega))
    calc C n N * _ ≤ (∑ n ∈ Finset.range (n₁ + 1), C n N) * ((∑ i ∈ Finset.range (N + 1), |K i|) * (A * L ^ (P.δ * N))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [hD]; ring
  have hle : ∀ N, D N * A * L ^ (P.δ * N) ≤ (𝒟.κ + D N) * A * L ^ (P.δ * N) := fun N =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) (by positivity)
  have hterm : ∀ (N : ℕ) (x : NIx 𝒯 𝒩 n) (y : NIx 𝒯 𝒩' n) (l : Fin n → Pt), ‖iteratedFDeriv ℝ N (blkF 𝒟 L Ψ x y) l‖ =
      if ids x.2 = ids y.2 then ‖iteratedFDeriv ℝ N (𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac)) l‖ else 0 := fun N x y l => by
    split_ifs with h
    · rw [blkF_eq_blk 𝒟 h]
    · rw [blkF_eq_zero 𝒟 h]; simp
  refine ⟨hL0, hA, fun x y h => ?_, fun x y => ?_, fun x y l h => ?_, fun N x l s => ?_, fun N y l s => ?_⟩
  · by_contra hc
    exact h (blkF_eq_zero 𝒟 fun hi => hc (base_of_ids hi))
  · by_cases h : ids x.2 = ids y.2
    · rw [blkF_eq_blk 𝒟 h]; exact blk_contDiff 𝒟 n L _ (hΨ.smooth _ _ _ _ _)
    · rw [blkF_eq_zero 𝒟 h]; exact contDiff_const
  · have h1 : 𝒟.blk L (nbase x) (Ψ x.1 y.1 n x.2.fac y.2.fac) l ≠ 0 := by
      by_cases hi : ids x.2 = ids y.2
      · rwa [blkF_eq_blk 𝒟 hi] at h
      · rw [blkF_eq_zero 𝒟 hi] at h; exact absurd rfl h
    have h2 := (blk_ne 𝒟 n h1).1
    refine ⟨room_of_cutf 𝒟 n h2, fun i => ?_⟩
    exact (𝒟.ρ_zero _ ((cutf_ne 𝒟 n h2).2 i)).2.2.2.trans (by linarith [hD0 0])
  · refine le_trans ?_ (hle N)
    simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun y => if ids y.2 = ids x.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase x) l) else 0) fun y _ => ?_).trans
      ((sum_deriv_le s (ids x.2) (fun z t i => symDeriv L i (Ψ x.1 z n x.2.fac t) (cfg L (nbase x) l)) (fun _ _ _ => norm_nonneg _) N (C n N) _ K _ (hC0 n N) hb0 (hb N)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · rw [ite_eq_left h, ite_eq_left h.symm]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
    · rw [← mul_assoc]; exact hΨ.row i x.1 n x.2.fac _ ((room_cfg n).2 hr) s'
  · refine le_trans ?_ (hle N)
    simp only [hterm]
    by_cases hr : Room P.m P.Y (1 / 6) l
    swap
    · rw [Finset.sum_eq_zero fun y _ => ?_]
      · have := hD0 N; positivity
      · split_ifs with h
        · exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).1 hr
        · rfl
    refine (Finset.sum_le_sum (g := fun x => if ids x.2 = ids y.2 then C n N * ∑ i ∈ Finset.range (N + 1), symDeriv L i (Ψ x.1 y.1 n x.2.fac y.2.fac) (cfg L (nbase y) l) else 0) fun x _ => ?_).trans
      ((sum_deriv_le s (ids y.2) (fun w o i => symDeriv L i (Ψ w y.1 n o y.2.fac) (cfg L (nbase y) l)) (fun _ _ _ => norm_nonneg _) N (C n N) _ K _ (hC0 n N) hb0 (hb N)
        fun i _ s' => ?_).trans (hsum N))
    · by_cases h : ids x.2 = ids y.2
      · have hb : nbase x = nbase y := base_of_ids h
        rw [ite_eq_left h, ite_eq_left h, ← hb]; exact (hC n N L _ _ (hΨ.smooth _ _ _ _ _) l).2
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [← mul_assoc]; exact hΨ.col i y.1 n y.2.fac _ ((room_cfg n).2 hr) s'

/-- A block along injective maps of the indices. -/
theorem isBlk_comp {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {W W' X X' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} (h : IsBlk P K L A z z' F) {f : X → W} {f' : X' → W'} (hf : Function.Injective f) (hf' : Function.Injective f') :
    IsBlk P K L A (fun x => z (f x)) (fun x' => z' (f' x')) (fun x x' => F (f x) (f' x')) := by
  classical
  refine ⟨h.scale_pos, h.amp, fun x x' => h.base _ _, fun x x' => h.smooth _ _, fun x x' => h.supp _ _, fun N x l s => ?_, fun N x' l s => ?_⟩
  · have := h.row N (f x) l (s.image f')
    rwa [Finset.sum_image fun i _ j _ hij => hf' hij] at this
  · have := h.col N (f' x') l (s.image f)
    rwa [Finset.sum_image fun i _ j _ hij => hf hij] at this

end matrix

/-! ### The variables of the groups -/

section group
variable {n n' : ℕ} (σ : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) (L L' : ℝ)

/-- The vector from the base point of the group to the base point of the cluster. -/
noncomputable def gap (i : Fin n') (j : Fin n) : Graf.V2 := !₂[(y i).1 - (z j).1, (y i).2 - (z j).2]

theorem gap_norm (i : Fin n') (j : Fin n) : ‖gap z y i j‖ ≤ 2 * dist (y i) (z j) := by
  unfold gap
  have h1 : |(y i).1 - (z j).1| ≤ dist (y i) (z j) := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |(y i).2 - (z j).2| ≤ dist (y i) (z j) := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3 h4
  change ((y i).1 - (z j).1) ^ 2 + ((y i).2 - (z j).2) ^ 2 ≤ _
  nlinarith [sq_nonneg (dist (y i) (z j))]

/-- The variables of the groups as a linear map. -/
noncomputable def gvLin : (Fin n' → Pt) →ₗ[ℝ] Fin n → Pt where
  toFun := groupVars σ z y L L'
  map_add' l l' := by
    funext j
    unfold groupVars
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_add, add_div, add_smul]; abel
  map_smul' c l := by
    funext j
    unfold groupVars
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Finset.smul_sum, RingHom.id_apply]
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Finset.smul_sum, RingHom.id_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      refine congrArg₂ _ (congrArg (· • _) ?_) (congrArg (· • _) ?_) <;> ring

variable {σ z y L L'}

theorem gv_bound {e : ℝ} (he : 0 ≤ e) (hL : 0 < L) (hLL : L ≤ L') (hd : ∀ i, ‖gap z y i (σ i)‖ ≤ e * L') (l : Fin n' → Pt) : ‖gvLin σ z y L L' l‖ ≤ n' * (1 + e) * ‖l‖ := by
  have hL' : 0 < L' := by linarith
  have hsum : ∀ {X : Type} [NormedAddCommGroup X] (j : Fin n) (g : Fin n' → X), (∀ i, σ i = j → ‖g i‖ ≤ (1 + e) * ‖l‖) → ‖∑ i with σ i = j, g i‖ ≤ n' * (1 + e) * ‖l‖ := fun {X} _ j g hg => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => hg i (Finset.mem_filter.1 hi).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := (Finset.card_filter_le (Finset.univ : Finset (Fin n')) fun i => σ i = j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hl1 : ∀ i, ‖(l i).1‖ ≤ ‖l‖ := fun i => (norm_fst_le (l i)).trans (norm_le_pi_norm l i)
  have hl2 : ∀ i, ‖(l i).2.1‖ ≤ ‖l‖ := fun i => (norm_fst_le (l i).2).trans ((norm_snd_le (l i)).trans (norm_le_pi_norm l i))
  have hl3 : ∀ i, ‖(l i).2.2‖ ≤ ‖l‖ := fun i => (norm_snd_le (l i).2).trans ((norm_snd_le (l i)).trans (norm_le_pi_norm l i))
  have h0 := norm_nonneg l
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  refine max_le ?_ (max_le ?_ ?_)
  · exact hsum j (fun i => (l i).1) fun i _ => (hl1 i).trans (by nlinarith)
  · exact hsum j (fun i => (l i).2.1) fun i _ => (hl2 i).trans (by nlinarith)
  · refine hsum j (fun i => (L / L') • (l i).2.2 + ((l i).1 / L') • gap z y i j) fun i hi => ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ L / L' by positivity), norm_div, Real.norm_of_nonneg hL'.le]
    have h1 : L / L' ≤ 1 := (div_le_one hL').2 hLL
    have h2 : L / L' * ‖(l i).2.2‖ ≤ ‖l‖ := (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hl3 i)
    have h3 : ‖(l i).1‖ / L' * ‖gap z y i j‖ ≤ ‖l‖ * e := by
      rw [← hi]
      calc _ ≤ ‖l‖ / L' * (e * L') := mul_le_mul (by gcongr; exact hl1 i) (hd i) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    linarith

/-- The variables of the groups as a continuous linear map. -/
noncomputable def gvL (σ : Fin n' → Fin n) (z : Fin n → Plane) (y : Fin n' → Plane) (L L' : ℝ) : (Fin n' → Pt) →L[ℝ] Fin n → Pt := (gvLin σ z y L L').toContinuousLinearMap

theorem gvL_norm {e : ℝ} (he : 0 ≤ e) (hL : 0 < L) (hLL : L ≤ L') (hd : ∀ i, ‖gap z y i (σ i)‖ ≤ e * L') : ‖gvL σ z y L L'‖ ≤ n' * (1 + e) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (gv_bound he hL hLL hd)

/-- Derivatives of a function of a linear image. -/
theorem deriv_comp_le {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (G : E →L[ℝ] E') {c : ℝ} (hG : ‖G‖ ≤ c) (N : ℕ) (l : E) :
    ‖iteratedFDeriv ℝ N (fun l => f (G l)) l‖ ≤ ‖iteratedFDeriv ℝ N f (G l)‖ * c ^ N := by
  have h := G.iteratedFDeriv_comp_right hf l (i := N) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ N (f ∘ G) l‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) hG N

/-! ### The merged points -/

/-- The energies and momenta of the groups are in the domain, and the cutoffs are one. -/
theorem group_room {P : CalcParam} (𝒟 : OpData P) {e s₁ : ℝ} (he : 0 ≤ e) (hs₁ : 0 ≤ s₁) (hL : 0 < L) (hLL : L ≤ L') (hσ : Function.Surjective σ) (hd : ∀ i, ‖gap z y i (σ i)‖ ≤ e * L') (hκ : n' * s₁ + 2 * P.Y * e ≤ 𝒟.κ / 2)
    {l : Fin n' → Pt} (hl : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ s₁) : Room P.m P.Y (1 / 8) (groupVars σ z y L L' l) ∧ cutf 𝒟 n (groupVars σ z y L L' l) = 1 := by
  have hm := P.m_pos
  have hY := Blk.Y_pos P
  have hmY := P.Y_large
  have hL' : 0 < L' := by linarith
  have hE : ∀ i, 7 / 8 * P.m < (l i).1 := fun i => by have := (hl.1 i).1; linarith
  have hE0 : ∀ i, 0 < (l i).1 := fun i => lt_trans (by positivity) (hE i)
  have hne : ∀ j, (Finset.univ.filter fun i => σ i = j).Nonempty := fun j => by
    obtain ⟨i, hi⟩ := hσ j; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hEj : ∀ j, 7 / 8 * P.m < ∑ i with σ i = j, (l i).1 := fun j => by
    obtain ⟨i, hi⟩ := hne j
    exact (hE i).trans_le (Finset.single_le_sum (f := fun i => (l i).1) (fun i _ => (hE0 i).le) hi)
  have hpj : ∀ j, ‖∑ i with σ i = j, (l i).2.1‖ < 9 / 8 * ∑ i with σ i = j, (l i).1 := fun j => by
    refine (norm_sum_le _ _).trans_lt ?_
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty (hne j) fun i _ => by have := (hl.1 i).2; linarith
  have htot : ∑ j, ∑ i with σ i = j, (l i).1 = ∑ i, (l i).1 := Finset.sum_fiberwise _ _ _
  have hle : ∀ j, ∑ i with σ i = j, (l i).1 ≤ 9 / 8 * P.Y := fun j => by
    have h1 : ∑ i with σ i = j, (l i).1 ≤ ∑ i, (l i).1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (hE0 i).le
    linarith [hl.2]
  have hR : Room P.m P.Y (1 / 8) (groupVars σ z y L L' l) := by
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · change _ < ∑ i with σ i = j, (l i).1
      linarith [hEj j]
    · change ‖∑ i with σ i = j, (l i).2.1‖ < _ * ∑ i with σ i = j, (l i).1
      linarith [hpj j]
    · change ∑ j, ∑ i with σ i = j, (l i).1 < _
      rw [htot]; exact hl.2
  refine ⟨hR, ?_⟩
  unfold cutf
  rw [𝒟.χ_one n _ hR, one_mul]
  refine Finset.prod_eq_one fun j _ => 𝒟.ρ_one _ ?_ ?_ ?_ ?_
  · change _ ≤ ∑ i with σ i = j, (l i).1
    linarith [hEj j]
  · change ∑ i with σ i = j, (l i).1 ≤ _
    linarith [hle j]
  · change ‖∑ i with σ i = j, (l i).2.1‖ ≤ _
    linarith [hpj j, hle j]
  · change ‖∑ i with σ i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • gap z y i j)‖ ≤ _
    refine le_trans ?_ hκ
    have h1 : ∀ i ∈ Finset.univ.filter fun i => σ i = j, ‖(L / L') • (l i).2.2 + ((l i).1 / L') • gap z y i j‖ ≤ s₁ + (l i).1 * e := fun i hi => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hL').2 hLL)).trans (hk i)
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hE0 i).le hL'.le), ← (Finset.mem_filter.1 hi).2]
        calc _ ≤ (l i).1 / L' * (e * L') := mul_le_mul_of_nonneg_left (hd i) (div_nonneg (hE0 i).le hL'.le)
          _ = _ := by field_simp
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hs₁) (mul_le_mul_of_nonneg_right (by linarith [hle j]) he)
    have := (Finset.card_filter_le (Finset.univ : Finset (Fin n')) fun i => σ i = j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this

/-- The configuration of the groups consists of the merged points. -/
theorem group_merged (hL' : 0 < L') (hσ : Function.Surjective σ) {l : Fin n' → Pt} (hE0 : ∀ i, 0 < (l i).1) : MergedPts σ (cfg L y l) (cfg L' z (groupVars σ z y L L' l)) := by
  intro j
  have hEj : 0 < ∑ i with σ i = j, (l i).1 := by
    obtain ⟨i, hi⟩ := hσ j
    exact Finset.sum_pos (fun i _ => hE0 i) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨rfl, rfl, ?_⟩
  change (∑ i with σ i = j, (l i).1) • (!₂[(z j).1, (z j).2] + (L' / ∑ i with σ i = j, (l i).1) • ∑ i with σ i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • gap z y i j)) =
    ∑ i with σ i = j, (l i).1 • (!₂[(y i).1, (y i).2] + (L / (l i).1) • (l i).2.2)
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hEj.ne', Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (!₂[(y i).1, (y i).2] : Graf.V2) = !₂[(z j).1, (z j).2] + gap z y i j := by
    unfold gap; ext k; fin_cases k <;> simp
  rw [e1, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ hL'.ne', mul_div_cancel₀ _ hL'.ne', mul_div_cancel₀ _ (hE0 i).ne']
  abel

/-- The points of one group are close. -/
theorem group_close {m e s₁ ε₀ : ℝ} (hm : 0 < m) (hL : 0 < L) (hLL' : L' ≤ 2 * L) (he : 0 ≤ e) (hd : ∀ i, ‖gap z y i (σ i)‖ ≤ e * L') (hε : 4 * e + 4 * (s₁ / m) ≤ ε₀) {l : Fin n' → Pt} (hE : ∀ i, 7 / 8 * m < (l i).1) (hk : ∀ i, ‖(l i).2.2‖ ≤ s₁)
    (c c' : Fin n') (hc : σ c = σ c') : ‖(cfg L y l c).2.2 - (cfg L y l c').2.2‖ ≤ ε₀ * L := by
  have h1 : ∀ i, ‖(cfg L y l i).2.2 - !₂[(z (σ i)).1, (z (σ i)).2]‖ ≤ 2 * e * L + 2 * (s₁ / m) * L := fun i => by
    have hEi : 0 < (l i).1 := lt_trans (by positivity) (hE i)
    have e1 : (cfg L y l i).2.2 - !₂[(z (σ i)).1, (z (σ i)).2] = gap z y i (σ i) + (L / (l i).1) • (l i).2.2 := by
      unfold cfg ptAt gap; ext k; fin_cases k <;> simp <;> ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ((hd i).trans (by nlinarith)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : L / (l i).1 ≤ L / (m / 2) := div_le_div_of_nonneg_left hL.le (by positivity) (by linarith [hE i])
    calc _ ≤ L / (m / 2) * s₁ := mul_le_mul h2 (hk i) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h2 := h1 c
  have h3 := h1 c'
  rw [← hc] at h3
  rw [← sub_sub_sub_cancel_right _ _ !₂[(z (σ c)).1, (z (σ c)).2]]
  refine (norm_sub_le _ _).trans ?_
  nlinarith

end group

end Steps
end IsingCompleteness
