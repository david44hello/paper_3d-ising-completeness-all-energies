-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostOp

/-!
# The commutator of a block with a motion of bounded parameter

`blk_comm`: the two estimates of `fin_comm` for square summable families of any size, every member with base points of its own. The members with base points far from the origin do not matter, because the functions vanish there. All functions are written in the
variables with the base point zero, and a family is the limit of its finite parts.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Quant Blk
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

/-! ### The variables with the base point zero -/

section shift
variable {n : ℕ}

theorem norm_e2_le (a b : ℝ) : ‖(!₂[a, b] : Graf.V2)‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  change |a| ^ 2 + |b| ^ 2 ≤ _
  nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- The change of the variables from the base points `ζ` to the base point zero. -/
noncomputable def shP (L : ℝ) (ζ : Fin n → Plane) : (Fin n → Pt) →L[ℝ] (Fin n → Pt) := LinearMap.toContinuousLinearMap
  { toFun := fun l i => ((l i).1, (l i).2.1, (l i).2.2 - ((l i).1 / L) • !₂[(ζ i).1, (ζ i).2])
    map_add' := fun l l' => by
      funext i
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_div, add_smul]
      abel
    map_smul' := fun c l => by
      funext i
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc] }

theorem shP_apply (L : ℝ) (ζ : Fin n → Plane) (l : Fin n → Pt) (i : Fin n) : shP L ζ l i = ((l i).1, (l i).2.1, (l i).2.2 - ((l i).1 / L) • !₂[(ζ i).1, (ζ i).2]) := rfl

theorem shP_le {L R₀ : ℝ} (hL : 0 < L) (hR : 0 ≤ R₀) {ζ : Fin n → Plane} (hζ : ∀ i, ‖ζ i‖ ≤ R₀ * L) (l : Fin n → Pt) : ‖shP L ζ l‖ ≤ (1 + 2 * R₀) * ‖l‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi := norm_le_pi_norm l i
  have h1 : ‖(l i).1‖ ≤ ‖l‖ := (norm_fst_le (l i)).trans hi
  have h2 : ‖(l i).2.1‖ ≤ ‖l‖ := ((norm_fst_le (l i).2).trans (norm_snd_le (l i))).trans hi
  have h3 : ‖(l i).2.2‖ ≤ ‖l‖ := ((norm_snd_le (l i).2).trans (norm_snd_le (l i))).trans hi
  have h0 := norm_nonneg l
  have h4 : ‖l‖ ≤ (1 + 2 * R₀) * ‖l‖ := le_mul_of_one_le_left h0 (by linarith)
  rw [shP_apply, Prod.norm_def, Prod.norm_def]
  refine max_le (h1.trans h4) (max_le (h2.trans h4) ?_)
  change ‖(l i).2.2 - ((l i).1 / L) • (!₂[(ζ i).1, (ζ i).2] : Graf.V2)‖ ≤ _
  have h5 : ‖((l i).1 / L) • (!₂[(ζ i).1, (ζ i).2] : Graf.V2)‖ ≤ 2 * R₀ * ‖l‖ := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg hL.le]
    have h6 : ‖(!₂[(ζ i).1, (ζ i).2] : Graf.V2)‖ ≤ 2 * (R₀ * L) := (norm_e2_le _ _).trans (by
      have h7 : |(ζ i).1| ≤ ‖ζ i‖ := norm_fst_le (ζ i)
      have h8 : |(ζ i).2| ≤ ‖ζ i‖ := norm_snd_le (ζ i)
      linarith [hζ i])
    calc ‖(l i).1‖ / L * ‖(!₂[(ζ i).1, (ζ i).2] : Graf.V2)‖ ≤ ‖l‖ / L * (2 * (R₀ * L)) := by gcongr
      _ = _ := by field_simp
  refine (norm_sub_le _ _).trans ((add_le_add h3 h5).trans (le_of_eq (by ring)))

theorem shP_neg (L : ℝ) (ζ : Fin n → Plane) (l : Fin n → Pt) : shP L (-ζ) (shP L ζ l) = l := by
  funext i
  rw [shP_apply, shP_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext k
  fin_cases k <;> simp

theorem quant_shP {S : ScalingSequence} (T : ScalingLimit S) {L : ℝ} (hL : 0 < L) (ζ : Fin n → Plane) {F : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : T.quant 0 L (F ∘ shP L ζ) = T.quant ζ L F := by
  rw [quant_change (0 : Fin n → Plane) ζ L L hL hL F hF hs]
  congr 1
  funext l
  change F (shP L ζ l) = _
  congr 1
  funext i
  rw [shP_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext k
  fin_cases k <;> simp [div_self hL.ne'] <;> ring

theorem quant_nul {S : ScalingSequence} (T : ScalingLimit S) (z : Fin n → Plane) (L : ℝ) : T.quant z L (fun _ => 0) = 0 := Steps.quant_zero T z L

/-- The coordinates in the other direction. -/
noncomputable def ePs (n : ℕ) : (Fin n → Pt) →L[ℝ] Quant.Par n := LinearMap.toContinuousLinearMap (eP (Fin n)).symm.toLinearMap

/-- The parameters in the coordinates. -/
noncomputable def eAs (n : ℕ) : (Fin n → (Vec3 × (ℝ × ℝ))) →L[ℝ] Quant.Par n := LinearMap.toContinuousLinearMap (eA (Fin n)).symm.toLinearMap

theorem deriv_comp_le {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (A : E' →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) (N : ℕ) (l : E') :
    ‖iteratedFDeriv ℝ N (f ∘ A) l‖ ≤ M ^ N * ‖iteratedFDeriv ℝ N f (A l)‖ := by
  rw [A.iteratedFDeriv_comp_right hf l (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr

end shift

/-! ### The motions of the families -/

section fam
variable {S : ScalingSequence} (T : ScalingLimit S)

/-- Plain square summable families of vectors of `n` clusters. -/
abbrev PlB (W : Type) (n : ℕ) : Type := lp (fun _ : W => T.HH (Fin n)) 2

/-- The motion about the origin with the parameter `a` in every cluster. -/
noncomputable def V₁c (n : ℕ) (L : ℝ) (a : (Vec3 × (ℝ × ℝ))) : T.HH (Fin n) →L[ℂ] T.HH (Fin n) := T.expoN (0 : Fin n → Plane) L fun _ => a

theorem V₁c_norm (n : ℕ) (L : ℝ) (a : (Vec3 × (ℝ × ℝ))) (x : T.HH (Fin n)) : ‖V₁c T n L a x‖ = ‖x‖ := Blk.expoN_norm T 0 L _ x

/-- The same motion on families. -/
noncomputable def VL (W : Type) (n : ℕ) (L : ℝ) (a : (Vec3 × (ℝ × ℝ))) : PlB T W n →L[ℂ] PlB T W n := famL (fun _ => V₁c T n L a) fun _ x => V₁c_norm T n L a x

theorem VL_apply (W : Type) (n : ℕ) (L : ℝ) (a : (Vec3 × (ℝ × ℝ))) (v : PlB T W n) (w : W) : VL T W n L a v w = V₁c T n L a (v w) := rfl

theorem VL_norm (W : Type) (n : ℕ) (L : ℝ) (a : (Vec3 × (ℝ × ℝ))) (v : PlB T W n) : ‖VL T W n L a v‖ = ‖v‖ := norm_famL _ _ v

/-- The operator of a block on plain families. -/
noncomputable def bO {W W' : Type} {n : ℕ} (z : W → Fin n → Plane) (L : ℝ) (F : W → W' → (Fin n → Pt) → ℂ) : PlB T W n →L[ℂ] PlB T W' n := blkOp T z L F

variable {T}

theorem bO_hasSum {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} {L : ℝ} (h : IsMat R K lam A z z' F) (v : PlB T W n) (w' : W') :
    HasSum (fun w => T.quant (z w) L (F w w') (v w)) (bO T z L F v w') := by
  obtain ⟨h1, h2⟩ := (blk_apply_aux T (L := L) h).2 v w'
  have h3 : bO T z L F v w' = ∑' w, T.quant (z w) L (F w w') (v w) := h2
  rw [h3]; exact h1.of_norm.hasSum

/-- The part of a family with the members in a finite set. -/
noncomputable def cutX {W : Type} {n : ℕ} (X : Finset W) (v : PlB T W n) : PlB T W n := by
  classical exact ∑ x ∈ X, lp.single 2 x (v x)

theorem cutX_mem {W : Type} {n : ℕ} {X : Finset W} (v : PlB T W n) {x : W} (h : x ∈ X) : cutX X v x = v x := by
  classical
  unfold cutX
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single x (fun y _ hy => lp.single_apply_ne _ _ _ (Ne.symm hy)) fun h' => absurd h h', lp.single_apply_self]

theorem cutX_not_mem {W : Type} {n : ℕ} {X : Finset W} (v : PlB T W n) {x : W} (h : x ∉ X) : cutX X v x = 0 := by
  classical
  unfold cutX
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun y hy => lp.single_apply_ne _ _ _ fun e => h (e ▸ hy)

theorem cutX_tendsto {W : Type} {n : ℕ} (v : PlB T W n) : Tendsto (fun X => cutX X v) atTop (𝓝 v) := by
  classical
  have h := lp.hasSum_single (p := 2) (by norm_num) v
  exact h

theorem bO_cutX {R lam A : ℝ} {K : ℕ → ℝ} {W W' : Type} {n : ℕ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {F : W → W' → (Fin n → Pt) → ℂ} {L : ℝ} (h : IsMat R K lam A z z' F) (X : Finset W) (v : PlB T W n) (hv : ∀ x ∉ X, v x = 0) (w' : W') :
    bO T z L F v w' = ∑ x ∈ X, T.quant (z x) L (F x w') (v x) :=
  (bO_hasSum h v w').unique (hasSum_sum_of_ne_finset_zero fun x hx => by rw [hv x hx, map_zero])

/-- A bound for all finite parts is a bound for the family. -/
theorem bd_of_fin {W W' : Type} {n : ℕ} (D : PlB T W n →L[ℂ] PlB T W' n) (v : PlB T W n) {b : ℝ} (hb : 0 ≤ b) (h : ∀ (X : Finset W) (X' : Finset W'), ∑ y ∈ X', ‖D (cutX X v) y‖ ^ 2 ≤ b ^ 2) : ‖D v‖ ≤ b := by
  refine Steps.fam_norm_le hb fun X' => ?_
  have h1 : Tendsto (fun X => D (cutX X v)) atTop (𝓝 (D v)) := (D.continuous.tendsto v).comp (cutX_tendsto v)
  have h2 : Tendsto (fun X => ∑ y ∈ X', ‖D (cutX X v) y‖ ^ 2) atTop (𝓝 (∑ y ∈ X', ‖D v y‖ ^ 2)) :=
    tendsto_finsetSum _ fun y _ => (((lp.evalCLM ℂ (fun _ : W' => T.HH (Fin n)) 2 y).continuous.tendsto (D v)).comp h1).norm.pow 2
  exact le_of_tendsto h2 (Eventually.of_forall fun X => h X X')

end fam

/-! ### The estimates -/

section est
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

open Classical in
/-- The base points of a finite part; those far from the origin are replaced by zero. -/
noncomputable def zfi {W W' : Type} {n : ℕ} (r : ℝ) (z : W → Fin n → Plane) (X : Finset W) (X' : Finset W') : X ⊕ X' → Fin n → Plane :=
  Sum.elim (fun x => if ∀ i, ‖z x.1 i‖ ≤ r then z x.1 else 0) fun _ => 0

open Classical in
/-- The matrix of a finite part, as a square matrix. -/
noncomputable def Ffi {W W' : Type} {n : ℕ} (L r : ℝ) (z : W → Fin n → Plane) (X : Finset W) (X' : Finset W') (F : W → W' → (Fin n → Pt) → ℂ) : X ⊕ X' → X ⊕ X' → (Fin n → Pt) → ℂ
  | Sum.inl x, Sum.inr y => F x.1 y.1 ∘ shP L (zfi r z X X' (Sum.inl x))
  | _, _ => fun _ => 0

open Classical in
/-- The diagonal matrix of a finite part. -/
noncomputable def Hfi {W W' : Type} {n : ℕ} (L r : ℝ) (z : W → Fin n → Plane) (X : Finset W) (X' : Finset W') (H : W → W → (Fin n → Pt) → ℂ) : X ⊕ X' → X ⊕ X' → (Fin n → Pt) → ℂ
  | Sum.inl x, Sum.inl y => if x = y then H x.1 x.1 ∘ shP L (zfi r z X X' (Sum.inl x)) else fun _ => 0
  | _, _ => fun _ => 0

open Classical in
/-- The vectors of a finite part. -/
noncomputable def vfi {W W' : Type} {n : ℕ} (r : ℝ) (z : W → Fin n → Plane) (X : Finset W) (X' : Finset W') (v : PlB T W n) : Fml (X ⊕ X') (T.HH (Fin n)) :=
  WithLp.toLp 2 (Sum.elim (fun x => if ∀ i, ‖z x.1 i‖ ≤ r then v x.1 else 0) fun _ => 0)

/-- The constants for the finite parts. -/
noncomputable def cnM (R₀ : ℝ) (n₁ : ℕ) : ℝ := (1 + 2 * R₀) * ∑ n ∈ Finset.range (n₁ + 1), (‖ePc n‖ + ‖ePs n‖)

noncomputable def cnK (R₀ R : ℝ) (K : ℕ → ℝ) (n₁ N : ℕ) : ℝ := cnM R₀ n₁ ^ N * |K N| + cnM R₀ n₁ * |R|

theorem cnM_nonneg {R₀ : ℝ} (hR : 0 ≤ R₀) (n₁ : ℕ) : 0 ≤ cnM R₀ n₁ := mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)

theorem cnK_nonneg {R₀ : ℝ} (hR : 0 ≤ R₀) (R : ℝ) (K : ℕ → ℝ) (n₁ N : ℕ) : 0 ≤ cnK R₀ R K n₁ N := by
  have := cnM_nonneg hR n₁
  unfold cnK; positivity

section mats
variable {W W' : Type} {n n₁ : ℕ} {L R₀ R : ℝ} {K : ℕ → ℝ} {z : W → Fin n → Plane} {z' : W' → Fin n → Plane} {X : Finset W} {X' : Finset W'}

theorem zfi_le (hL : 0 < L) (hR : 0 ≤ R₀) (a : X ⊕ X') (i : Fin n) : ‖zfi (R₀ * L) z X X' a i‖ ≤ R₀ * L := by
  have h0 : 0 ≤ R₀ * L := by positivity
  rcases a with x | y
  · change ‖(if ∀ i, ‖z x.1 i‖ ≤ R₀ * L then z x.1 else 0) i‖ ≤ _
    split_ifs with h
    · exact h i
    · simpa using h0
  · change ‖(0 : Fin n → Plane) i‖ ≤ _
    simpa using h0

theorem map_le (hL : 0 < L) (hR : 0 ≤ R₀) (hn : n ≤ n₁) {ζ : Fin n → Plane} (hζ : ∀ i, ‖ζ i‖ ≤ R₀ * L) : ‖(shP L ζ).comp (ePc n)‖ ≤ cnM R₀ n₁ ∧ ∀ l : Quant.Par n, ‖l‖ ≤ cnM R₀ n₁ * ‖shP L ζ (ePc n l)‖ := by
  have hs : ‖ePc n‖ + ‖ePs n‖ ≤ ∑ n ∈ Finset.range (n₁ + 1), (‖ePc n‖ + ‖ePs n‖) := Finset.single_le_sum (f := fun n => ‖ePc n‖ + ‖ePs n‖) (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have h1 : 0 ≤ 1 + 2 * R₀ := by linarith
  constructor
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖shP L ζ‖ ≤ 1 + 2 * R₀ := ContinuousLinearMap.opNorm_le_bound _ h1 (shP_le hL hR hζ)
    unfold cnM
    gcongr
    linarith [norm_nonneg (ePs n)]
  · intro l
    have e1 : ePs n (shP L (-ζ) (shP L ζ (ePc n l))) = l := by
      rw [shP_neg]; exact (eP (Fin n)).symm_apply_apply l
    conv_lhs => rw [← e1]
    refine ((ePs n).le_opNorm _).trans ?_
    have h3 := shP_le hL hR (ζ := -ζ) (fun i => by simpa using hζ i) (shP L ζ (ePc n l))
    calc ‖ePs n‖ * ‖shP L (-ζ) (shP L ζ (ePc n l))‖ ≤ (∑ n ∈ Finset.range (n₁ + 1), (‖ePc n‖ + ‖ePs n‖)) * ((1 + 2 * R₀) * ‖shP L ζ (ePc n l)‖) := by
          gcongr
          linarith [norm_nonneg (ePc n)]
      _ = _ := by unfold cnM; ring

theorem fin_supp (hL : 0 < L) (hR : 0 ≤ R₀) (hn : n ≤ n₁) {ζ : Fin n → Plane} (hζ : ∀ i, ‖ζ i‖ ≤ R₀ * L) {f : (Fin n → Pt) → ℂ} (hf : ∀ l, f l ≠ 0 → ‖l‖ ≤ R) (l : Quant.Par n) (hl : cnK R₀ R K n₁ 0 < ‖l‖) : f (shP L ζ (ePc n l)) = 0 := by
  by_contra h
  have h1 := (map_le hL hR hn hζ).2 l
  have h2 := hf _ h
  have h3 := cnM_nonneg hR n₁
  have h4 : cnM R₀ n₁ * ‖shP L ζ (ePc n l)‖ ≤ cnM R₀ n₁ * |R| := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self R)) h3
  unfold cnK at hl
  have h5 : 0 ≤ cnM R₀ n₁ ^ 0 * |K 0| := by positivity
  linarith

theorem fin_K (hR : 0 ≤ R₀) (N : ℕ) {s : ℝ} (h : s ≤ cnM R₀ n₁ ^ N * K N) : s ≤ cnK R₀ R K n₁ N * 1 * L ^ ((0 : ℝ) * N) := by
  rw [zero_mul, Real.rpow_zero, mul_one, mul_one]
  have h3 := cnM_nonneg hR n₁
  unfold cnK
  have h4 : cnM R₀ n₁ ^ N * K N ≤ cnM R₀ n₁ ^ N * |K N| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have h5 : 0 ≤ cnM R₀ n₁ * |R| := by positivity
  linarith

theorem fin_smooth {f : (Fin n → Pt) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ζ : Fin n → Plane) : ContDiff ℝ (⊤ : ℕ∞) (f ∘ shP L ζ) := hf.comp (shP L ζ).contDiff

theorem deriv_nul (N : ℕ) (l : Quant.Par n) : ‖iteratedFDeriv ℝ N (fun _ : Quant.Par n => (0 : ℂ)) l‖ = 0 := by
  rw [iteratedFDeriv_fun_zero]; simp

theorem Ffi_symM (hL : 0 < L) (hR : 0 ≤ R₀) (hn : n ≤ n₁) {F : W → W' → (Fin n → Pt) → ℂ} (hF : IsMat R K 1 1 z z' F) (hnr : ∀ w w', F w w' ≠ 0 → ∀ i, ‖z w i‖ ≤ R₀ * L) :
    SymM (cnK R₀ R K n₁) L 0 1 (crdF (Ffi L (R₀ * L) z X X' F)) := by
  have hle := fun a => (map_le (n₁ := n₁) hL hR hn (zfi_le (z := z) (X := X) (X' := X') hL hR a)).1
  have hM := cnM_nonneg hR n₁
  have hnul : ∀ N : ℕ, (0 : ℝ) ≤ cnK R₀ R K n₁ N * 1 * L ^ ((0 : ℝ) * N) := fun N => by have := cnK_nonneg hR R K n₁ N; positivity
  -- the entries
  have e0 : ∀ (x : X) (y : X'), crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inr y) = F x.1 y.1 ∘ ((shP L (zfi (R₀ * L) z X X' (Sum.inl x))).comp (ePc n)) := fun x y => rfl
  have hd : ∀ (N : ℕ) (x : X) (y : X') l, ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inr y)) l‖ ≤ cnM R₀ n₁ ^ N * ‖iteratedFDeriv ℝ N (F x.1 y.1) (shP L (zfi (R₀ * L) z X X' (Sum.inl x)) (ePc n l))‖ := fun N x y l => by
    rw [e0]; exact deriv_comp_le (hF.smooth _ _) _ (hle _) N l
  refine ⟨fun a b => ?_, fun a b l hl => ?_, fun N a l => ?_, fun N b l => ?_⟩
  · rcases a with x | x <;> rcases b with y | y
    · exact contDiff_const
    · rw [e0]; exact (hF.smooth _ _).comp (ContinuousLinearMap.contDiff _)
    · exact contDiff_const
    · exact contDiff_const
  · rcases a with x | x <;> rcases b with y | y
    · rfl
    · exact fin_supp hL hR hn (zfi_le hL hR _) (hF.supp x.1 y.1) l hl
    · rfl
    · rfl
  · rw [Fintype.sum_sum_type]
    rcases a with x | x
    · have h1 : ∑ y : X, ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      rw [h1, zero_add]
      refine fin_K hR N ((Finset.sum_le_sum fun y _ => hd N x y l).trans ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := hF.row N x.1 (shP L (zfi (R₀ * L) z X X' (Sum.inl x)) (ePc n l)) X'
      rw [mul_one, one_pow, mul_one] at h2
      rwa [← Finset.sum_coe_sort] at h2
    · have h1 : ∑ y : X, ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inr x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      have h2 : ∑ y : X', ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inr x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      rw [h1, h2, add_zero]; exact hnul N
  · rw [Fintype.sum_sum_type]
    rcases b with y | y
    · have h1 : ∑ x : X, ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      have h2 : ∑ x : X', ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inr x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      rw [h1, h2, add_zero]; exact hnul N
    · have h1 : ∑ x : X', ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inr x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      rw [h1, add_zero]
      -- all members with a nonzero entry have the same base points
      have hd' : ∀ x : X, ‖iteratedFDeriv ℝ N (crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inr y)) l‖ ≤ cnM R₀ n₁ ^ N * ‖iteratedFDeriv ℝ N (F x.1 y.1) (shP L (z' y.1) (ePc n l))‖ := fun x => by
        by_cases h0 : F x.1 y.1 = 0
        · have h3 : crdF (Ffi L (R₀ * L) z X X' F) (Sum.inl x) (Sum.inr y) = fun _ => 0 := by rw [e0, h0]; rfl
          rw [h3, deriv_nul]; positivity
        · have h3 : zfi (R₀ * L) z X X' (Sum.inl x) = z' y.1 := by
            rw [← hF.base _ _ h0]
            exact if_pos (hnr _ _ h0)
          have h4 := hd N x y l
          rwa [h3] at h4
      refine fin_K hR N ((Finset.sum_le_sum fun x _ => hd' x).trans ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := hF.col N y.1 (shP L (z' y.1) (ePc n l)) X
      rw [mul_one, one_pow, mul_one] at h2
      rwa [← Finset.sum_coe_sort] at h2

theorem Hfi_symM (hL : 0 < L) (hR : 0 ≤ R₀) (hn : n ≤ n₁) {H : W → W → (Fin n → Pt) → ℂ} (hH : IsMat R K 1 1 z z H) : SymM (cnK R₀ R K n₁) L 0 1 (crdF (Hfi L (R₀ * L) z X X' H)) := by
  classical
  have hle := fun a => (map_le (n₁ := n₁) hL hR hn (zfi_le (z := z) (X := X) (X' := X') hL hR a)).1
  have hM := cnM_nonneg hR n₁
  have hnul : ∀ N : ℕ, (0 : ℝ) ≤ cnK R₀ R K n₁ N * 1 * L ^ ((0 : ℝ) * N) := fun N => by have := cnK_nonneg hR R K n₁ N; positivity
  have e0 : ∀ x : X, crdF (Hfi L (R₀ * L) z X X' H) (Sum.inl x) (Sum.inl x) = H x.1 x.1 ∘ ((shP L (zfi (R₀ * L) z X X' (Sum.inl x))).comp (ePc n)) := fun x => by
    funext l; change (if x = x then _ else _ : (Fin n → Pt) → ℂ) _ = _; rw [if_pos rfl]; rfl
  have e1 : ∀ x y : X, x ≠ y → crdF (Hfi L (R₀ * L) z X X' H) (Sum.inl x) (Sum.inl y) = fun _ => 0 := fun x y h => by
    funext l; change (if x = y then _ else _ : (Fin n → Pt) → ℂ) _ = _; rw [if_neg h]
  have hd : ∀ (N : ℕ) (x : X) l, ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inl x) (Sum.inl x)) l‖ ≤ cnM R₀ n₁ ^ N * K N := fun N x l => by
    rw [e0]
    refine (deriv_comp_le (hH.smooth _ _) _ (hle _) N l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 := hH.row N x.1 (((shP L (zfi (R₀ * L) z X X' (Sum.inl x))).comp (ePc n)) l) {x.1}
    simpa using h2
  refine ⟨fun a b => ?_, fun a b l hl => ?_, fun N a l => ?_, fun N b l => ?_⟩
  · rcases a with x | x <;> rcases b with y | y
    · by_cases h : x = y
      · subst h; rw [e0]; exact (hH.smooth _ _).comp (ContinuousLinearMap.contDiff _)
      · rw [e1 x y h]; exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  · rcases a with x | x <;> rcases b with y | y
    · by_cases h : x = y
      · subst h; rw [e0]; exact fin_supp hL hR hn (zfi_le hL hR _) (hH.supp x.1 x.1) l hl
      · rw [e1 x y h]
    · rfl
    · rfl
    · rfl
  · rw [Fintype.sum_sum_type]
    rcases a with x | x
    · have h1 : ∑ y : X', ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inl x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      rw [h1, add_zero, Finset.sum_eq_single x (fun y _ hy => by rw [e1 x y (Ne.symm hy)]; exact deriv_nul N l) fun h => absurd (Finset.mem_univ x) h]
      exact fin_K hR N (hd N x l)
    · have h1 : ∑ y : X, ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inr x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      have h2 : ∑ y : X', ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inr x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun y _ => deriv_nul N l
      rw [h1, h2, add_zero]; exact hnul N
  · rw [Fintype.sum_sum_type]
    rcases b with y | y
    · have h1 : ∑ x : X', ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inr x) (Sum.inl y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      rw [h1, add_zero, Finset.sum_eq_single y (fun x _ hx => by rw [e1 x y hx]; exact deriv_nul N l) fun h => absurd (Finset.mem_univ y) h]
      exact fin_K hR N (hd N y l)
    · have h1 : ∑ x : X, ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inl x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      have h2 : ∑ x : X', ‖iteratedFDeriv ℝ N (crdF (Hfi L (R₀ * L) z X X' H) (Sum.inr x) (Sum.inr y)) l‖ = 0 := Finset.sum_eq_zero fun x _ => deriv_nul N l
      rw [h1, h2, add_zero]; exact hnul N

/-- The entries of the finite matrix are the entries of the block, with the base point zero. -/
theorem Ffi_quant (T : ScalingLimit S) (hL : 0 < L) {F : W → W' → (Fin n → Pt) → ℂ} (hF : IsMat R K 1 1 z z' F) (hnr : ∀ w w', F w w' ≠ 0 → ∀ i, ‖z w i‖ ≤ R₀ * L) (x : X) (y : X') :
    T.quant 0 L (Ffi L (R₀ * L) z X X' F (Sum.inl x) (Sum.inr y)) = T.quant (z x.1) L (F x.1 y.1) := by
  by_cases h0 : F x.1 y.1 = 0
  · have h3 : Ffi L (R₀ * L) z X X' F (Sum.inl x) (Sum.inr y) = fun _ => 0 := by change F x.1 y.1 ∘ _ = _; rw [h0]; rfl
    have h4 : F x.1 y.1 = fun _ => 0 := h0
    rw [h3, h4, quant_nul, quant_nul]
  · have h3 : zfi (R₀ * L) z X X' (Sum.inl x) = z x.1 := if_pos (hnr _ _ h0)
    change T.quant 0 L (F x.1 y.1 ∘ shP L (zfi (R₀ * L) z X X' (Sum.inl x))) = _
    rw [h3, quant_shP T hL _ (hF.smooth _ _) (hF.compact _ _)]

/-- The commutator for a finite part. -/
theorem Ffi_comm (T : ScalingLimit S) (hL : 0 < L) (hL0 : L ≠ 0) {F : W → W' → (Fin n → Pt) → ℂ} (hF : IsMat R K 1 1 z z' F) (hnr : ∀ w w', F w w' ≠ 0 → ∀ i, ‖z w i‖ ≤ R₀ * L) (a : (Vec3 × (ℝ × ℝ))) (u : Fml (X ⊕ X') (T.HH (Fin n))) (y : X') :
    (Op T (Equiv.refl (Fin n)) 0 L hL0 (crdF (Ffi L (R₀ * L) z X X' F)) ((qRep T (Equiv.refl (Fin n)) 0 L hL0 (X ⊕ X')).G (eAs n fun _ => a) u) -
      (qRep T (Equiv.refl (Fin n)) 0 L hL0 (X ⊕ X')).G (eAs n fun _ => a) (Op T (Equiv.refl (Fin n)) 0 L hL0 (crdF (Ffi L (R₀ * L) z X X' F)) u)) (Sum.inr y) =
      ∑ x : X, (T.quant (z x.1) L (F x.1 y.1) (V₁c T n L a (u (Sum.inl x))) - V₁c T n L a (T.quant (z x.1) L (F x.1 y.1) (u (Sum.inl x)))) := by
  have hs : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (Ffi L (R₀ * L) z X X' F a b) := fun a b => by
    rcases a with x | x <;> rcases b with y | y
    · exact contDiff_const
    · exact fin_smooth (hF.smooth _ _) _
    · exact contDiff_const
    · exact contDiff_const
  have hc : ∀ a b, HasCompactSupport (Ffi L (R₀ * L) z X X' F a b) := fun a b => by
    rcases a with x | x <;> rcases b with y | y
    · exact HasCompactSupport.zero
    · refine (hF.compact x.1 y.1).comp_homeomorph (ContinuousLinearEquiv.equivOfInverse (shP L (zfi (R₀ * L) z X X' (Sum.inl x))) (shP L (-zfi (R₀ * L) z X X' (Sum.inl x))) (shP_neg L _) fun l => ?_).toHomeomorph
      simpa using shP_neg L (-zfi (R₀ * L) z X X' (Sum.inl x)) l
    · exact HasCompactSupport.zero
    · exact HasCompactSupport.zero
  have hop : ∀ u : Fml (X ⊕ X') (T.HH (Fin n)), (Op T (Equiv.refl (Fin n)) 0 L hL0 (crdF (Ffi L (R₀ * L) z X X' F)) u) (Sum.inr y) = ∑ x : X, T.quant (z x.1) L (F x.1 y.1) (u (Sum.inl x)) := fun u => by
    rw [op_quant L hL0 hs hc, Fintype.sum_sum_type]
    have h1 : ∑ x : X', T.quant 0 L (Ffi L (R₀ * L) z X X' F (Sum.inr x) (Sum.inr y)) (u (Sum.inr x)) = 0 := Finset.sum_eq_zero fun x _ => by
      change T.quant 0 L (fun _ => 0) _ = 0
      rw [quant_nul]; rfl
    rw [h1, add_zero]
    exact Finset.sum_congr rfl fun x _ => by rw [Ffi_quant T hL hF hnr]
  have hG : ∀ (u : Fml (X ⊕ X') (T.HH (Fin n))) b, ((qRep T (Equiv.refl (Fin n)) 0 L hL0 (X ⊕ X')).G (eAs n fun _ => a) u) b = V₁c T n L a (u b) := fun u b => by
    rw [G_eq_expoN]
    have : eA (Fin n) (eAs n fun _ => a) = fun _ => a := (eA (Fin n)).apply_symm_apply _
    rw [this]; rfl
  change (Op T (Equiv.refl (Fin n)) 0 L hL0 (crdF (Ffi L (R₀ * L) z X X' F)) _) (Sum.inr y) - ((qRep T (Equiv.refl (Fin n)) 0 L hL0 (X ⊕ X')).G _ _) (Sum.inr y) = _
  rw [hop, hG, hop, map_sum, Finset.sum_sub_distrib]
  simp only [hG]

/-- The diagonal operator for a finite part. -/
theorem Hfi_op (T : ScalingLimit S) (hL : 0 < L) (hL0 : L ≠ 0) {H : W → W → (Fin n → Pt) → ℂ} (hH : IsMat R K 1 1 z z H) (v : PlB T W n) (x : X) (hx : ∀ i, ‖z x.1 i‖ ≤ R₀ * L) :
    (Op T (Equiv.refl (Fin n)) 0 L hL0 (crdF (Hfi L (R₀ * L) z X X' H)) (vfi (R₀ * L) z X X' v)) (Sum.inl x) = T.quant (z x.1) L (H x.1 x.1) (v x.1) := by
  classical
  have e0 : ∀ x : X, Hfi L (R₀ * L) z X X' H (Sum.inl x) (Sum.inl x) = H x.1 x.1 ∘ shP L (zfi (R₀ * L) z X X' (Sum.inl x)) := fun x => if_pos rfl
  have e1 : ∀ x y : X, x ≠ y → Hfi L (R₀ * L) z X X' H (Sum.inl x) (Sum.inl y) = fun _ => 0 := fun x y h => if_neg h
  have hs : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (Hfi L (R₀ * L) z X X' H a b) := fun a b => by
    rcases a with x | x <;> rcases b with y | y
    · by_cases h : x = y
      · subst h; rw [e0]; exact fin_smooth (hH.smooth _ _) _
      · rw [e1 x y h]; exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hc : ∀ a b, HasCompactSupport (Hfi L (R₀ * L) z X X' H a b) := fun a b => by
    rcases a with x | x <;> rcases b with y | y
    · by_cases h : x = y
      · subst h; rw [e0]
        refine (hH.compact x.1 x.1).comp_homeomorph (ContinuousLinearEquiv.equivOfInverse (shP L (zfi (R₀ * L) z X X' (Sum.inl x))) (shP L (-zfi (R₀ * L) z X X' (Sum.inl x))) (shP_neg L _) fun l => ?_).toHomeomorph
        simpa using shP_neg L (-zfi (R₀ * L) z X X' (Sum.inl x)) l
      · rw [e1 x y h]; exact HasCompactSupport.zero
    · exact HasCompactSupport.zero
    · exact HasCompactSupport.zero
    · exact HasCompactSupport.zero
  rw [op_quant L hL0 hs hc, Fintype.sum_sum_type]
  have h1 : ∑ y : X', T.quant 0 L (Hfi L (R₀ * L) z X X' H (Sum.inr y) (Sum.inl x)) ((vfi (R₀ * L) z X X' v) (Sum.inr y)) = 0 := Finset.sum_eq_zero fun y _ => by
    change T.quant 0 L (fun _ => 0) _ = 0
    rw [quant_nul]; rfl
  rw [h1, add_zero, Finset.sum_eq_single x (fun y _ hy => by rw [e1 y x hy, quant_nul]; rfl) fun h => absurd (Finset.mem_univ x) h, e0]
  have h2 : zfi (R₀ * L) z X X' (Sum.inl x) = z x.1 := if_pos hx
  have h3 : (vfi (R₀ * L) z X X' v) (Sum.inl x) = v x.1 := if_pos hx
  rw [h2, h3, quant_shP T hL _ (hH.smooth _ _) (hH.compact _ _)]

end mats

theorem stTail {I : Idx} {c L Y q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (s : Finset I.W) : ∑ w ∈ s, tlB Em (B w) (v w) ^ 2 ≤ (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) ^ 2 :=
  (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans h.tail

/-- The finite parts of a state are states in small cells. -/
theorem vfi_state {W W' : Type} {n : ℕ} {L c m Y q r : ℝ} (hL : 0 ≤ L) (he : 4 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ sm 1 L) {z : W → Fin n → Plane} {v : PlB T W n} (hv : IsState Em c L Y q (I := Idx.pts W n) (ptReg z (m * cel L)) v) (X : Finset W) (X' : Finset W') :
    St Em L m (max Y 0) 1 (zfi r z X X') (vfi r z X X' v) q := by
  classical
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  obtain ⟨u, hu, hvu⟩ := hv.energy
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hedef
  have he0 : 0 < e := Real.exp_pos _
  have hsq : ∀ (y : PlB T W n), ∑ x : X, ‖y x.1‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by
    have := Steps.fam_sum_sq_le (E := fun _ : W => T.HH (Fin n)) y X
    rwa [← Finset.sum_coe_sort] at this
  have hvn : ‖(v : PlB T W n)‖ ≤ q := hv.norm
  have hvu' : ‖(v - (show PlB T W n from u) : PlB T W n)‖ ≤ q * e := hvu
  have hocc : ∀ x : W, T.occ (v x) = v x := fun x => hv.occupied x
  -- the approximants
  let uf : Fml (X ⊕ X') (T.HH (Fin n)) := WithLp.toLp 2 (Sum.elim (fun x => if ∀ i, ‖z x.1 i‖ ≤ r then T.occ ((show PlB T W n from u) x.1) else 0) fun _ => 0)
  have hdist : ∀ x : W, ‖v x - T.occ ((show PlB T W n from u) x)‖ ≤ ‖(v - (show PlB T W n from u) : PlB T W n) x‖ := fun x => by
    have h1 : v x - T.occ ((show PlB T W n from u) x) = T.occ ((v - (show PlB T W n from u) : PlB T W n) x) := by
      rw [lp.coeFn_sub, Pi.sub_apply, map_sub, hocc]
    rw [h1]; exact Steps.occ_norm_le T _ _
  have h0occ : T.Occupied (0 : T.HH (Fin n)) := map_zero _
  refine ⟨?_, uf, fun a => ?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ hq
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    have h1 : ∑ y : X', ‖(vfi r z X X' v) (Sum.inr y)‖ ^ 2 = 0 := Finset.sum_eq_zero fun y _ => by change ‖(0 : T.HH (Fin n))‖ ^ 2 = 0; simp
    rw [h1, add_zero]
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((hsq v).trans (pow_le_pow_left₀ (norm_nonneg _) hvn 2))
    change ‖(if ∀ i, ‖z x.1 i‖ ≤ r then v x.1 else 0 : T.HH (Fin n))‖ ^ 2 ≤ _
    split_ifs
    · exact le_rfl
    · simp
  · rcases a with x | y
    · change T.Occupied (if _ then _ else _ : T.HH (Fin n)) ∧ EnergiesIn _ _ (if _ then _ else _ : T.HH (Fin n))
      split_ifs
      · exact ⟨Steps.occupied_occ T _ _, Steps.energiesIn_mono (Set.Iic_subset_Iic.2 (le_max_left _ _)) (Steps.occ_energies (hu x.1))⟩
      · exact ⟨h0occ, fun f _ _ => map_zero _⟩
    · exact ⟨h0occ, fun f _ _ => map_zero _⟩
  · refine le_of_sq_le_sq ?_ (mul_nonneg (sm_pos _ _).le hq)
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    have h1 : ∑ y : X', ‖(vfi r z X X' v - uf) (Sum.inr y)‖ ^ 2 = 0 := Finset.sum_eq_zero fun y _ => by change ‖(0 : T.HH (Fin n)) - 0‖ ^ 2 = 0; simp
    rw [h1, add_zero]
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((hsq (v - (show PlB T W n from u) : PlB T W n)).trans (pow_le_pow_left₀ (norm_nonneg _) (hvu'.trans ?_) 2))
    · change ‖(if ∀ i, ‖z x.1 i‖ ≤ r then v x.1 else 0 : T.HH (Fin n)) - (if ∀ i, ‖z x.1 i‖ ≤ r then T.occ ((show PlB T W n from u) x.1) else 0)‖ ^ 2 ≤ _
      split_ifs
      · exact pow_le_pow_left₀ (norm_nonneg _) (hdist _) 2
      · simp
    · rw [mul_comm]
      gcongr
      linarith
  · rw [Fintype.sum_sum_type]
    have hz0 : ∀ B : Set (Fin n × Plane), tlB Em B (0 : T.HH (Fin n)) = 0 := fun B => by unfold tlB; simp
    have h1 : ∑ y : X', tlB Em (balls (zfi r z X X' (Sum.inr y)) fun _ => m * cel L) (uf (Sum.inr y)) ^ 2 = 0 := Finset.sum_eq_zero fun y _ => by
      have : uf (Sum.inr y) = 0 := rfl
      rw [this, hz0]; simp
    rw [h1, add_zero]
    have h2 : ∑ x : X, tlB Em (balls (z x.1) fun _ => m * cel L) (v x.1) ^ 2 ≤ (q * e) ^ 2 := by
      have h3 : ∑ x ∈ X, tlB Em (balls (z x) fun _ => m * cel L) (v x) ^ 2 ≤ (q * e) ^ 2 := stTail Em hv X
      rw [← Finset.sum_coe_sort] at h3
      exact h3
    have h3 : ∑ x : X, ‖(v - (show PlB T W n from u) : PlB T W n) x.1‖ ^ 2 ≤ (q * e) ^ 2 := (hsq _).trans (pow_le_pow_left₀ (norm_nonneg _) hvu' 2)
    refine (sum_sq_le (fun x => tlB_nonneg Em _ _) (fun x => ?_) (by positivity) (by positivity) h2 h3).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    · by_cases h : ∀ i, ‖z x.1 i‖ ≤ r
      · have e1 : uf (Sum.inl x) = T.occ ((show PlB T W n from u) x.1) := if_pos h
        have e2 : zfi r z X X' (Sum.inl x) = z x.1 := if_pos h
        rw [e1, e2]
        have h4 := tlB_sub Em (balls (z x.1) fun _ => m * cel L) (v x.1) (v x.1 - T.occ ((show PlB T W n from u) x.1))
        rw [sub_sub_cancel] at h4
        refine h4.trans (add_le_add le_rfl (le_trans ?_ (hdist x.1)))
        exact (LimB.norm_sub_KE_le S _ _).trans (le_of_eq ((Em.emb _).norm_map _))
      · have e1 : uf (Sum.inl x) = 0 := if_neg h
        rw [e1, hz0]
        exact add_nonneg (tlB_nonneg Em _ _) (norm_nonneg _)
    · calc 2 * (q * e + q * e) = 4 * e * q := by ring
        _ ≤ _ := by gcongr

/-- **The commutator of a block with a motion of bounded parameter.** -/
theorem blk_comm (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (R₀ : ℝ) (hR : 0 ≤ R₀) (n₁ : ℕ) (m Y c : ℝ) (hm : 1 ≤ m) (hc : 0 < c) (R : ℝ) (K : ℕ → ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (W W' : Type) (n : ℕ)
    (z : W → Fin n → Plane) (z' : W' → Fin n → Plane) (F : W → W' → (Fin n → Pt) → ℂ), 0 < n → n ≤ n₁ → IsMat R K 1 1 z z' F → (∀ w w', F w w' ≠ 0 → ∀ i, ‖z w i‖ ≤ R₀ * L) →
      ∀ (v : PlB T W n) (q : ℝ), IsState Em c L Y q (I := Idx.pts W n) (ptReg z (m * cel L)) v → ∀ a : (Vec3 × (ℝ × ℝ)), ‖a‖ ≤ 1 →
        ‖bO T z L F (VL T W n L a v) - VL T W' n L a (bO T z L F v)‖ ≤ C * L⁻¹ * q ∧
        ∀ H : W → W → (Fin n → Pt) → ℂ, IsMat R K 1 1 z z H → (∀ w w', w ≠ w' → H w w' = 0) → (∀ w l, (∀ w', ∀ᶠ l' in 𝓝 l, F w w' l' = F w w' l) ∨ ∀ᶠ l' in 𝓝 l, H w w l' = 0) →
          ‖bO T z L F (VL T W n L a (bO T z L H v)) - VL T W' n L a (bO T z L F (bO T z L H v))‖ ≤ C * L ^ (-(N : ℝ)) * q := by
  classical
  set κ : ℝ := ∑ n ∈ Finset.range (n₁ + 1), ‖eAs n‖ with hκ
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨C, hC, L₁, hL₁, h1⟩ := fin_comm Em hIn hω R₀ hR n₁ ⟨m, max Y 0, 1, hm, le_max_right _ _, one_pos⟩ (cnK R₀ R K n₁) (cnK_nonneg hR R K n₁) κ hκ0 N
  obtain ⟨L₂, h2⟩ := eventually_atTop.1 ((rpow_small 1 (by positivity : 0 < c / 2) (by norm_num : (1 / 50 : ℝ) < 1 / 20)).and (rpow_small 3 (by positivity : 0 < c / 2) (by norm_num : (0 : ℝ) < 1 / 20)))
  refine ⟨C, hC, max L₁ L₂, hL₁.trans (le_max_left _ _), fun L hL W W' n z z' F hn hn₁ hF hnr v q hv a ha => ?_⟩
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := hL₁.trans hLL₁
  have hLp : 0 < L := by linarith
  have hL0 : L ≠ 0 := hLp.ne'
  have hq : 0 ≤ q := (norm_nonneg _).trans hv.norm
  have he : 4 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ sm 1 L := by
    obtain ⟨k1, k2⟩ := h2 L ((le_max_right _ _).trans hL)
    rw [Real.rpow_zero, mul_one] at k2
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    calc 4 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp 3 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by gcongr
      _ = Real.exp (3 + -(c * L ^ (1 / 20 : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have ha' : ‖eAs n fun _ => a‖ ≤ κ := by
    refine ((eAs n).le_opNorm _).trans ?_
    have h5 : ‖(fun _ : Fin n => a)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ha
    calc ‖eAs n‖ * ‖(fun _ : Fin n => a)‖ ≤ ‖eAs n‖ * 1 := by gcongr
      _ = ‖eAs n‖ := mul_one _
      _ ≤ κ := Finset.single_le_sum (f := fun n => ‖eAs n‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn₁))
  have key := fun (X : Finset W) (X' : Finset W') => h1 L hLL₁ hL0 n (X ⊕ X') (zfi (R₀ * L) z X X') hn hn₁ (zfi_le hLp hR) (vfi (R₀ * L) z X X' v) q (vfi_state Em hLp.le he hv X X') (crdF (Ffi L (R₀ * L) z X X' F)) (Ffi_symM hLp hR hn₁ hF hnr) (eAs n fun _ => a) ha'
  -- the square sum over the targets of a finite part
  have hsub : ∀ (X : Finset W) (X' : Finset W') (D : Fml (X ⊕ X') (T.HH (Fin n))) (b : ℝ), ‖D‖ ≤ b → ∑ y : X', ‖D (Sum.inr y)‖ ^ 2 ≤ b ^ 2 := fun X X' D b hD => by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hD 2)
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- the commutator of a vector with finitely many members
  have hcom : ∀ (X : Finset W) (u : PlB T W n), (∀ x ∉ X, u x = 0) → ∀ y, (bO T z L F (VL T W n L a u) - VL T W' n L a (bO T z L F u)) y = ∑ x : X, (T.quant (z x.1) L (F x.1 y) (V₁c T n L a (u x.1)) - V₁c T n L a (T.quant (z x.1) L (F x.1 y) (u x.1))) := fun X u hu y => by
    rw [lp.coeFn_sub, Pi.sub_apply, VL_apply, bO_cutX hF X _ (fun x hx => by rw [VL_apply, hu x hx, map_zero]), bO_cutX hF X u hu, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort]
    rfl
  have hfar : ∀ (x : W) (y : W'), (¬ ∀ i, ‖z x i‖ ≤ R₀ * L) → T.quant (z x) L (F x y) = 0 := fun x y h => by
    have h0 : F x y = fun _ => 0 := by
      by_contra h3; exact h (hnr x y h3)
    rw [h0, quant_nul]
  constructor
  · refine bd_of_fin ((bO T z L F).comp (VL T W n L a) - (VL T W' n L a).comp (bO T z L F)) v (by positivity) fun X X' => ?_
    rw [← Finset.sum_coe_sort]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hsub X X' _ _ (key X X').1)
    congr 2
    refine (hcom X (cutX X v) (fun x hx => cutX_not_mem v hx) y.1).trans ?_
    rw [Ffi_comm T hLp hL0 hF hnr]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ i, ‖z x.1 i‖ ≤ R₀ * L
    · have e1 : (vfi (R₀ * L) z X X' v) (Sum.inl x) = v x.1 := if_pos h
      rw [e1, cutX_mem v x.2]
    · rw [hfar x.1 y.1 h]; simp
  · intro H hH hHd hdis
    refine bd_of_fin (((bO T z L F).comp (VL T W n L a) - (VL T W' n L a).comp (bO T z L F)).comp (bO T z L H)) v (by positivity) fun X X' => ?_
    rw [← Finset.sum_coe_sort]
    have h3 := (key X X').2 (crdF (Hfi L (R₀ * L) z X X' H)) (Hfi_symM hLp hR hn₁ hH) (fun a b hab l => ?_) (fun b l => ?_)
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hsub X X' _ _ h3)
      congr 2
      have hu : ∀ x ∉ X, bO T z L H (cutX X v) x = 0 := fun x hx => by
        rw [bO_cutX hH X _ (fun x hx => cutX_not_mem v hx)]
        refine Finset.sum_eq_zero fun x' hx' => ?_
        have h4 : H x' x = fun _ => 0 := hHd x' x fun e => hx (e ▸ hx')
        rw [h4, quant_nul]; rfl
      refine (hcom X (bO T z L H (cutX X v)) hu y.1).trans ?_
      rw [Ffi_comm T hLp hL0 hF hnr]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : ∀ i, ‖z x.1 i‖ ≤ R₀ * L
      · have e1 : bO T z L H (cutX X v) x.1 = T.quant (z x.1) L (H x.1 x.1) (v x.1) := by
          rw [bO_cutX hH X _ (fun x hx => cutX_not_mem v hx), Finset.sum_eq_single x.1 (fun x' _ hx' => ?_) fun h => absurd x.2 h, cutX_mem v x.2]
          have h4 : H x' x.1 = fun _ => 0 := hHd x' x.1 hx'
          rw [h4, quant_nul]; rfl
        rw [Hfi_op T hLp hL0 hH v x h, e1]
      · rw [hfar x.1 y.1 h]; simp
    · rcases a with x | x <;> rcases b with y | y
      · exact congrFun (if_neg fun e => hab (by rw [e]) : Hfi L (R₀ * L) z X X' H (Sum.inl x) (Sum.inl y) = fun _ => 0) _
      · rfl
      · rfl
      · rfl
    · have hcA : ∀ ζ : Fin n → Plane, Tendsto (fun l' : Quant.Par n => shP L ζ (ePc n l')) (𝓝 l) (𝓝 (shP L ζ (ePc n l))) := fun ζ => ((shP L ζ).continuous.comp (ePc n).continuous).tendsto l
      rcases b with x | x
      · rcases hdis x.1 (shP L (zfi (R₀ * L) z X X' (Sum.inl x)) (ePc n l)) with h4 | h4
        · refine Or.inl fun y => ?_
          rcases y with y | y
          · exact Eventually.of_forall fun _ => rfl
          · exact (hcA _).eventually (h4 y.1)
        · refine Or.inr ?_
          filter_upwards [(hcA _).eventually h4] with l' hl'
          exact (congrFun (if_pos rfl : Hfi L (R₀ * L) z X X' H (Sum.inl x) (Sum.inl x) = _) _).trans hl'
      · refine Or.inl fun y => Eventually.of_forall fun _ => ?_
        rcases y with y | y <;> rfl

end est

end IsingCompleteness.Bst
