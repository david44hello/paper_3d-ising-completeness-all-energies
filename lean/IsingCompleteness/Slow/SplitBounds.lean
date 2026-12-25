-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniform bounds of all derivatives at a point

`DB M f x`: the function `f` is smooth at `x` and its derivative of order `N` has the norm at most `M N`. Sums, products and compositions of such functions have bounds that depend on the bounds of the
parts only. All bounds of the symbols of the splitting maps are derived with these rules.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is smooth at `x` and its derivative of order `N` has the norm at most `M N`. -/
def DB (M : ℕ → ℝ) (f : E → F) (x : E) : Prop := ContDiffAt ℝ (⊤ : ℕ∞) f x ∧ ∀ N, ‖iteratedFDeriv ℝ N f x‖ ≤ M N

theorem DB.nonneg {M : ℕ → ℝ} {f : E → F} {x : E} (h : DB M f x) (N : ℕ) : 0 ≤ M N := (norm_nonneg _).trans (h.2 N)

theorem DB.mono {M M' : ℕ → ℝ} {f : E → F} {x : E} (h : DB M f x) (hM : ∀ N, M N ≤ M' N) : DB M' f x := ⟨h.1, fun N => (h.2 N).trans (hM N)⟩

theorem DB.abs {M : ℕ → ℝ} {f : E → F} {x : E} (h : DB M f x) : DB (fun N => |M N|) f x := h.mono fun _ => le_abs_self _

theorem DB.congr {M : ℕ → ℝ} {f g : E → F} {x : E} (h : DB M f x) (hg : g =ᶠ[nhds x] f) : DB M g x :=
  ⟨h.1.congr_of_eventuallyEq hg, fun N => by rw [(hg.iteratedFDeriv ℝ N).eq_of_nhds]; exact h.2 N⟩

theorem DB.val {M : ℕ → ℝ} {f : E → F} {x : E} (h : DB M f x) : ‖f x‖ ≤ M 0 := by simpa using h.2 0

/-- Smooth functions are smooth of every finite order in an open neighborhood. -/
theorem exists_open_contDiffOn {f : E → F} {x : E} (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (N : ℕ) : ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ N f u := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := (N : WithTop ℕ∞)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ⟨v, hv, hxv, hf.mono hvu⟩

theorem DB.const (c : F) (x : E) : DB (fun N => if N = 0 then ‖c‖ else 0) (fun _ : E => c) x := by
  refine ⟨contDiffAt_const, fun N => ?_⟩
  rcases N with _ | N
  · simp
  · simp [iteratedFDeriv_succ_const]

theorem DB.add {M M' : ℕ → ℝ} {f g : E → F} {x : E} (hf : DB M f x) (hg : DB M' g x) : DB (fun N => M N + M' N) (fun y => f y + g y) x := by
  refine ⟨hf.1.add hg.1, fun N => ?_⟩
  have h : iteratedFDeriv ℝ N (fun y => f y + g y) x = iteratedFDeriv ℝ N f x + iteratedFDeriv ℝ N g x :=
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast le_top)) (hg.1.of_le (by exact_mod_cast le_top))
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 N) (hg.2 N))

theorem DB.sum {ι : Type*} {M : ℕ → ℝ} {f : ι → E → F} {x : E} (s : Finset ι) (h : ∀ i ∈ s, DB M (f i) x) : DB (fun N => s.card * |M N|) (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (DB.const (0 : F) x).mono (M' := fun _ => 0) fun N => by simp
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self _ _)).abs.add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1.mono fun N => le_of_eq (by rw [Finset.card_insert_of_notMem hi]; push_cast; ring)

theorem DB.sum_le {ι : Type*} {M : ℕ → ℝ} {f : ι → E → F} {x : E} (s : Finset ι) (h : ∀ i ∈ s, DB M (f i) x) {k : ℕ} (hk : s.card ≤ k) :
    DB (fun N => k * |M N|) (fun y => ∑ i ∈ s, f i y) x :=
  (DB.sum s h).mono fun N => by gcongr

/-- The bound for products. -/
noncomputable def mulB (M M' : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M i * M' (N - i)

theorem DB.smul {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F] {M M' : ℕ → ℝ} {f : E → 𝕂} {g : E → F} {x : E} (hf : DB M f x) (hg : DB M' g x) :
    DB (mulB M M') (fun y => f y • g y) x := by
  refine ⟨hf.1.smul hg.1, fun N => ?_⟩
  obtain ⟨u, hu, hxu, hfu⟩ := exists_open_contDiffOn hf.1 N
  obtain ⟨v, hv, hxv, hgv⟩ := exists_open_contDiffOn hg.1 N
  have ho : IsOpen (u ∩ v) := hu.inter hv
  have hx : x ∈ u ∩ v := ⟨hxu, hxv⟩
  have h := norm_iteratedFDerivWithin_smul_le (hfu.mono Set.inter_subset_left) (hgv.mono Set.inter_subset_right) ho.uniqueDiffOn hx (le_refl (N : WithTop ℕ∞))
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hf.2 i
  have h2 := hg.2 (N - i)
  have h3 := hf.nonneg i
  gcongr

theorem DB.mul {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] {M M' : ℕ → ℝ} {f g : E → 𝕂} {x : E} (hf : DB M f x) (hg : DB M' g x) : DB (mulB M M') (fun y => f y * g y) x :=
  hf.smul hg

/-- The bound for the product of `k` functions with the same bounds. -/
noncomputable def powB (M : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun N => if N = 0 then 1 else 0
  | k + 1 => mulB M (powB M k)

theorem DB.prod {ι : Type*} {M : ℕ → ℝ} {f : ι → E → ℝ} {x : E} (s : Finset ι) (h : ∀ i ∈ s, DB M (f i) x) : DB (powB M s.card) (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa [powB] using DB.const (1 : ℝ) x
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem DB.prod_le {ι : Type*} {M : ℕ → ℝ} {f : ι → E → ℝ} {x : E} (s : Finset ι) (h : ∀ i ∈ s, DB M (f i) x) {k : ℕ} (hk : s.card ≤ k) :
    DB (fun N => ∑ j ∈ Finset.range (k + 1), |powB M j N|) (fun y => ∏ i ∈ s, f i y) x :=
  (DB.prod s h).mono fun N => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |powB M j N|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))

/-- The bound for compositions. -/
noncomputable def compB (M M' : ℕ → ℝ) (N : ℕ) : ℝ := N.factorial * (∑ i ∈ Finset.range (N + 1), |M i|) * (1 + ∑ i ∈ Finset.range (N + 1), |M' i|) ^ N

theorem DB.comp {M M' : ℕ → ℝ} {g : F → G} {f : E → F} {x : E} (hg : DB M g (f x)) (hf : DB M' f x) : DB (compB M M') (fun y => g (f y)) x := by
  refine ⟨hg.1.comp x hf.1, fun N => ?_⟩
  obtain ⟨t, ht, hxt, hgt⟩ := exists_open_contDiffOn hg.1 N
  obtain ⟨s, hs, hxs, hfs⟩ := exists_open_contDiffOn hf.1 N
  have ho : IsOpen (s ∩ f ⁻¹' t) := hfs.continuousOn.isOpen_inter_preimage hs ht
  have hx : x ∈ s ∩ f ⁻¹' t := ⟨hxs, hxt⟩
  have h := norm_iteratedFDerivWithin_comp_le (C := ∑ i ∈ Finset.range (N + 1), |M i|) (D := 1 + ∑ i ∈ Finset.range (N + 1), |M' i|) hgt (hfs.mono Set.inter_subset_left)
    (le_refl (N : WithTop ℕ∞)) ht.uniqueDiffOn ho.uniqueDiffOn (fun y hy => hy.2) hx ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h
    exact h
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ht hxt]
    exact ((hg.2 i).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  · intro i hi1 hi
    rw [iteratedFDerivWithin_of_isOpen _ ho hx]
    have h1 : |M' i| ≤ ∑ j ∈ Finset.range (N + 1), |M' j| :=
      Finset.single_le_sum (f := fun j => |M' j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : (0 : ℝ) ≤ ∑ j ∈ Finset.range (N + 1), |M' j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖iteratedFDeriv ℝ i f x‖ ≤ 1 + ∑ j ∈ Finset.range (N + 1), |M' j| := by linarith [hf.2 i, le_abs_self (M' i)]
      _ ≤ _ := le_self_pow₀ (by linarith) (by omega)

/-- A smooth function has uniform bounds on compact sets. -/
theorem exists_DB_of_compact {f : E → F} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ M : ℕ → ℝ, ∀ x ∈ K, DB M f x := by
  have hat : ∀ x ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) f x := fun x hx => hf.contDiffAt (hU.mem_nhds (hKU hx))
  have h : ∀ N : ℕ, ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ N f x‖ ≤ C := fun N =>
    hK.exists_bound_of_continuousOn fun x hx => ((hat x hx).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose M hM using h
  exact ⟨M, fun x hx => ⟨hat x hx, fun N => hM N x hx⟩⟩

theorem DB.shift {M : ℕ → ℝ} {f : E → F} {a x : E} (h : DB M f (a + x)) : DB M (fun y => f (a + y)) x :=
  ⟨h.1.comp x (contDiffAt_const.add contDiffAt_id), fun N => by rw [iteratedFDeriv_comp_add_left]; exact h.2 N⟩

/-- Affine maps. -/
theorem DB.affine (a : F) (Λ : E →L[ℝ] F) (x : E) {A : ℝ} (hA : ‖a + Λ x‖ ≤ A) (hΛ : ‖Λ‖ ≤ 1) : DB (fun N => if N = 0 then A else 1) (fun y => a + Λ y) x := by
  refine ⟨contDiffAt_const.add Λ.contDiff.contDiffAt, fun N => ?_⟩
  rcases N with _ | N
  · simpa using hA
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (fun y => a + Λ y) = fun _ => Λ := by
      ext1 y
      rw [fderiv_const_add]
      exact Λ.fderiv
    rw [h]
    rcases N with _ | N
    · simpa using hΛ
    · simp [iteratedFDeriv_succ_const]

theorem iteratedFDeriv_comp_clm {f : F → G} (Λ : E →L[ℝ] F) {x : E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (Λ x)) (N : ℕ) :
    iteratedFDeriv ℝ N (fun y => f (Λ y)) x = (iteratedFDeriv ℝ N f (Λ x)).compContinuousLinearMap fun _ => Λ := by
  obtain ⟨t, ht, hxt, hft⟩ := exists_open_contDiffOn hf N
  have ho : IsOpen (Λ ⁻¹' t) := ht.preimage Λ.continuous
  have h := Λ.iteratedFDerivWithin_comp_right hft ht.uniqueDiffOn ho.uniqueDiffOn hxt (le_refl (N : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen _ ho hxt, iteratedFDerivWithin_of_isOpen _ ht hxt] at h
  exact h

/-- The difference of the values of a function at two values of a parameter has small derivatives. -/
theorem DB.param_sub {M : ℕ → ℝ} {H : E × ℝ → F} {t : ℝ} (h : ∀ s ∈ Set.uIcc 0 t, DB M H (0, s)) : DB (fun N => M (N + 1) * |t|) (fun u => H (u, t) - H (u, 0)) 0 := by
  have hs : ∀ s, (fun u : E => H (u, s)) = fun u => (fun z => H ((0, s) + z)) (ContinuousLinearMap.inl ℝ E ℝ u) := fun s => by
    ext1 u; simp
  have hc : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => H ((0, s) + z)) (ContinuousLinearMap.inl ℝ E ℝ (0 : E)) := fun s hs => by
    refine ContDiffAt.comp _ ?_ (contDiffAt_const.add contDiffAt_id)
    simpa using (h s hs).1
  have hd : ∀ s ∈ Set.uIcc 0 t, ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E => H (u, s)) 0 := fun s hs' => by
    rw [hs s]
    exact (hc s hs').comp (0 : E) (ContinuousLinearMap.inl ℝ E ℝ).contDiff.contDiffAt
  have hi : ∀ s ∈ Set.uIcc 0 t, ∀ N, iteratedFDeriv ℝ N (fun u : E => H (u, s)) 0 = (iteratedFDeriv ℝ N H (0, s)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ E ℝ := fun s hs' N => by
    rw [hs s, iteratedFDeriv_comp_clm _ (hc s hs') N, iteratedFDeriv_comp_add_left]
    simp
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
  have h1 : t ∈ Set.uIcc 0 t := Set.right_mem_uIcc
  refine ⟨(hd t h1).sub (hd 0 h0), fun N => ?_⟩
  have e1 : iteratedFDeriv ℝ N (fun u : E => H (u, t) - H (u, 0)) 0 = iteratedFDeriv ℝ N (fun u : E => H (u, t)) 0 - iteratedFDeriv ℝ N (fun u : E => H (u, 0)) 0 :=
    iteratedFDeriv_sub_apply ((hd t h1).of_le (by exact_mod_cast le_top)) ((hd 0 h0).of_le (by exact_mod_cast le_top))
  have e2 : iteratedFDeriv ℝ N (fun u : E => H (u, t) - H (u, 0)) 0 =
      (iteratedFDeriv ℝ N H (0, t) - iteratedFDeriv ℝ N H (0, 0)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ E ℝ := by
    rw [e1, hi t h1, hi 0 h0]; ext; simp
  rw [e2]
  have h2 : ‖iteratedFDeriv ℝ N H (0, t) - iteratedFDeriv ℝ N H (0, 0)‖ ≤ M (N + 1) * ‖((0 : E), t) - (0, 0)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := ({0} : Set E) ×ˢ Set.uIcc 0 t) ?_ ?_ ((convex_singleton 0).prod (convex_uIcc 0 t)) ⟨rfl, h0⟩ ⟨rfl, h1⟩
    · rintro ⟨y, s⟩ ⟨hy, hs'⟩
      obtain rfl : y = 0 := hy
      exact (h s hs').1.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top N)
    · rintro ⟨y, s⟩ ⟨hy, hs'⟩
      obtain rfl : y = 0 := hy
      rw [norm_fderiv_iteratedFDeriv]
      exact (h s hs').2 (N + 1)
  have h3 : ‖((0 : E), t) - (0, 0)‖ = |t| := by simp [Prod.norm_def]
  rw [h3] at h2
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h2)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E ℝ

end

end IsingCompleteness
