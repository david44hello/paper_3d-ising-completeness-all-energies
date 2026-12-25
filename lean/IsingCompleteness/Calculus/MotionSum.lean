-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionDecomp

/-!
# A state on the cells is the sum of its parts

`parts_sum` of `Calculus/Frame.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-! ### Another order of the factors -/

theorem reindex_reindex {n : ℕ} (τ ρ : Equiv.Perm (Fin n)) (z : T.HH (Fin n)) :
    HT.reindex (E := fun _ => T.H) ρ (HT.reindex (E := fun _ => T.H) τ z) = HT.reindex (E := fun _ => T.H) (τ * ρ) z := by
  have e : (HT.reindex (E := fun _ : Fin n => T.H) ρ).toLinearIsometry.toContinuousLinearMap.comp (HT.reindex (E := fun _ : Fin n => T.H) τ).toLinearIsometry.toContinuousLinearMap =
      (HT.reindex (E := fun _ : Fin n => T.H) (τ * ρ)).toLinearIsometry.toContinuousLinearMap := by
    refine HT.ext_clm fun x => ?_
    change HT.reindex (E := fun _ : Fin n => T.H) ρ (HT.reindex (E := fun _ : Fin n => T.H) τ (HT.tp x)) = HT.reindex (E := fun _ : Fin n => T.H) (τ * ρ) (HT.tp x)
    have h1 : HT.reindex (E := fun _ : Fin n => T.H) τ (HT.tp x) = HT.tp fun j => x (τ j) := HT.reindex_tp τ x
    have h2 : HT.reindex (E := fun _ : Fin n => T.H) ρ (HT.tp fun j => x (τ j)) = HT.tp fun j => x (τ (ρ j)) := HT.reindex_tp ρ _
    have h3 : HT.reindex (E := fun _ : Fin n => T.H) (τ * ρ) (HT.tp x) = HT.tp fun j => x ((τ * ρ) j) := HT.reindex_tp (τ * ρ) x
    rw [h1, h2, h3]
    rfl
  exact congrArg (fun L : T.HH (Fin n) →L[ℂ] T.HH (Fin n) => L z) e

theorem reindex_one {n : ℕ} (z : T.HH (Fin n)) : HT.reindex (E := fun _ => T.H) (1 : Equiv.Perm (Fin n)) z = z := by
  have e : (HT.reindex (E := fun _ : Fin n => T.H) (1 : Equiv.Perm (Fin n))).toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ (T.HH (Fin n)) := by
    refine HT.ext_clm fun x => ?_
    exact HT.reindex_tp (1 : Equiv.Perm (Fin n)) x
  exact congrArg (fun L : T.HH (Fin n) →L[ℂ] T.HH (Fin n) => L z) e

theorem occ_reindex {n : ℕ} (π : Equiv.Perm (Fin n)) {z : T.HH (Fin n)} (hz : T.Occupied z) : T.Occupied (HT.reindex (E := fun _ => T.H) π z : T.HH (Fin n)) := by
  have e : (T.occ (ι := Fin n)).comp (HT.reindex (E := fun _ : Fin n => T.H) π).toLinearIsometry.toContinuousLinearMap = (HT.reindex (E := fun _ : Fin n => T.H) π).toLinearIsometry.toContinuousLinearMap.comp T.occ := by
    refine HT.ext_clm fun x => ?_
    change T.occ (HT.reindex (E := fun _ : Fin n => T.H) π (HT.tp x)) = HT.reindex (E := fun _ : Fin n => T.H) π (T.occ (HT.tp x))
    have h1 : HT.reindex (E := fun _ : Fin n => T.H) π (HT.tp x) = HT.tp fun j => x (π j) := HT.reindex_tp π x
    have h2 : ∀ x : Fin n → T.H, T.occ (HT.tp x) = HT.tp fun j => occ1 T (x j) := fun x => HT.map_tp _ x
    have h3 : HT.reindex (E := fun _ : Fin n => T.H) π (HT.tp fun j => occ1 T (x j)) = HT.tp fun j => occ1 T (x (π j)) := HT.reindex_tp π _
    rw [h1, h2, h2, h3]
  have h := congrArg (fun L : T.HH (Fin n) →L[ℂ] T.HH (Fin n) => L z) e
  change T.occ (HT.reindex (E := fun _ : Fin n => T.H) π z) = HT.reindex (E := fun _ : Fin n => T.H) π (T.occ z) at h
  rw [show T.occ z = z from hz] at h
  exact h

variable {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} {C d₀ P d : ℝ}

theorem perm_perm (t : Nm 𝒯 ι 𝒩 n₀) (ρ π : Equiv.Perm (Fin t.1)) : Names.perm (Names.perm t.2 ρ) π = Names.perm t.2 (ρ * π) := rfl

/-- The name in another order. -/
def tw (t : Nm 𝒯 ι 𝒩 n₀) (π : Equiv.Perm (Fin t.1)) : Nm 𝒯 ι 𝒩 n₀ := ⟨t.1, Names.perm t.2 π⟩

/-- The mean of a family over all orders of the cells. -/
noncomputable def symm (y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) (t : Nm 𝒯 ι 𝒩 n₀) : T.HH (Fin t.1) :=
  ((wgt t : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin t.1), (HT.reindex (E := fun _ => T.H) π⁻¹ (y (tw t π)) : T.HH (Fin t.1))

theorem symm_occ {y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)} (hy : ∀ s, T.Occupied (y s)) (t : Nm 𝒯 ι 𝒩 n₀) : T.Occupied (symm y t) := by
  unfold symm ScalingLimit.Occupied
  rw [map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun π _ => occ_reindex π⁻¹ (hy (tw t π))

theorem symm_sym (y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) (t : Nm 𝒯 ι 𝒩 n₀) (ρ : Equiv.Perm (Fin t.1)) :
    symm y ⟨t.1, Names.perm t.2 ρ⟩ = HT.reindex (E := fun _ => T.H) ρ (symm y t) := by
  unfold symm
  refine Eq.trans ?_ (map_smul (HT.reindex (E := fun _ : Fin t.1 => T.H) ρ) _ _).symm
  refine congrArg (fun z : T.HH (Fin t.1) => ((wgt t : ℝ) : ℂ) • z) ?_
  refine Eq.trans ?_ (map_sum (HT.reindex (E := fun _ : Fin t.1 => T.H) ρ) _ _).symm
  refine (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_)
  refine Eq.trans ?_ (reindex_reindex (T := T) _ _ _).symm
  have e : (Equiv.mulLeft ρ π)⁻¹ * ρ = π⁻¹ := by simp
  rw [e]
  rfl

/-- The weights of the orders of a name sum up to one. -/
theorem wgt_perm (t : Nm 𝒯 ι 𝒩 n₀) : ∑ _π : Equiv.Perm (Fin t.1), wgt t = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  unfold wgt
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)

theorem norm_mean_le (t : Nm 𝒯 ι 𝒩 n₀) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (g : Equiv.Perm (Fin t.1) → X) {N : ℝ} (hg : ∀ π, ‖g π‖ ≤ N) : ‖((wgt t : ℝ) : ℂ) • ∑ π, g π‖ ≤ N := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg t)]
  calc wgt t * ‖∑ π, g π‖ ≤ wgt t * ∑ _π : Equiv.Perm (Fin t.1), N := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => hg π)) (wgt_nonneg t)
    _ = (∑ _π : Equiv.Perm (Fin t.1), wgt t) * N := by rw [Finset.sum_mul, Finset.mul_sum]
    _ = N := by rw [wgt_perm, one_mul]

theorem symm_norm {y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)} {N : ℝ} (hy : ∀ s, ‖y s‖ ≤ N) (t : Nm 𝒯 ι 𝒩 n₀) : ‖symm y t‖ ≤ N :=
  norm_mean_le t _ fun π => (LinearIsometryEquiv.norm_map (HT.reindex (E := fun _ : Fin t.1 => T.H) π⁻¹) (y (tw t π))).trans_le (hy (tw t π))

/-- The localization does not depend on the order. -/
theorem tail_tw (hω : (ω : Filter ℕ) ≤ atTop) (t : Nm 𝒯 ι 𝒩 n₀) (π : Equiv.Perm (Fin t.1)) (z : T.HH (Fin t.1)) :
    ‖Em.emb _ (HT.reindex (E := fun _ => T.H) π⁻¹ z : T.HH (Fin t.1)) - S.KE ω (ownCells t.2.cell) (Em.emb _ (HT.reindex (E := fun _ => T.H) π⁻¹ z : T.HH (Fin t.1)))‖ ≤ ‖Em.emb (Fin t.1) z - S.KE ω (ownCells (Names.perm t.2 π).cell) (Em.emb (Fin t.1) z)‖ := by
  have h1 : Em.emb _ (HT.reindex (E := fun _ : Fin t.1 => T.H) π⁻¹ z : T.HH (Fin t.1)) = Kperm S ω π (Em.emb _ z) := by
    have h := emb_perm hω Em π (HT.reindex (E := fun _ : Fin t.1 => T.H) π⁻¹ z : T.HH (Fin t.1))
    rw [reindex_reindex, inv_mul_cancel, reindex_one] at h
    exact h.symm
  have h2 : Clus.imgReg π (ownCells (Names.perm t.2 π).cell) = ownCells t.2.cell := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      change x.2 ∈ t.2.cell x.1
      rw [← hi]
      exact hx
    · intro hx
      refine ⟨π.symm x.1, π.apply_symm_apply _, ?_⟩
      change x.2 ∈ t.2.cell (π (π.symm x.1))
      rw [π.apply_symm_apply]
      exact hx
  have h3 := Kread_perm (S := S) (ω := ω) π (ownCells (Names.perm t.2 π).cell) (Em.emb _ z)
  rw [h1, ← h2, ← h3.2, h3.1, ← map_sub]
  exact (norm_map_apply_le (opBdd_perm π) 1 (Eventually.of_forall fun k => norm_compL2_le S k _) _).trans_eq (one_mul _)

theorem symm_tail (hω : (ω : Filter ℕ) ≤ atTop) {y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)} {τ : ℝ} (hy : ∀ s, ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ≤ τ) (t : Nm 𝒯 ι 𝒩 n₀) :
    ‖Em.emb _ (symm y t) - S.KE ω (ownCells t.2.cell) (Em.emb _ (symm y t))‖ ≤ τ := by
  have e : Em.emb _ (symm y t) - S.KE ω (ownCells t.2.cell) (Em.emb _ (symm y t)) = ((wgt t : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin t.1),
      (Em.emb _ (HT.reindex (E := fun _ => T.H) π⁻¹ (y (tw t π)) : T.HH (Fin t.1)) - S.KE ω (ownCells t.2.cell) (Em.emb _ (HT.reindex (E := fun _ => T.H) π⁻¹ (y (tw t π)) : T.HH (Fin t.1)))) := by
    unfold symm
    rw [map_smul, map_smul, ← smul_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [e]
  exact norm_mean_le t _ fun π => (tail_tw Em hω t π (y (tw t π))).trans (hy (tw t π))

/-- The mean over the orders does not change the synthesis. -/
theorem symm_synth (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) :
    ∑ t : Nm 𝒯 ι 𝒩 n₀, (wgt t : ℂ) • Kn S ω t (Em.emb _ (symm y t)) = ∑ t : Nm 𝒯 ι 𝒩 n₀, (wgt t : ℂ) • Kn S ω t (Em.emb _ (y t)) := by
  have h1 : ∀ t : Nm 𝒯 ι 𝒩 n₀, Kn S ω t (Em.emb _ (symm y t)) = ((wgt t : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin t.1), Kn S ω (tw t π) (Em.emb _ (y (tw t π))) := by
    intro t
    unfold symm
    rw [map_smul, map_smul, map_sum, map_sum]
    refine congrArg (fun z => ((wgt t : ℝ) : ℂ) • z) (Finset.sum_congr rfl fun π _ => ?_)
    have h2 := h.sym Em hω (tw t π) π⁻¹ (y (tw t π))
    have h3 : Names.perm (tw t π).2 π⁻¹ = t.2 := by
      change Names.perm (Names.perm t.2 π) π⁻¹ = t.2
      rw [perm_perm, mul_inv_cancel]
      rfl
    rw [h3] at h2
    exact h2
  rw [Finset.sum_congr rfl fun t _ => congrArg (fun z => (wgt t : ℂ) • z) (h1 t)]
  let g : Nm 𝒯 ι 𝒩 n₀ → S.KK ω ι := fun t => Kn S ω t (Em.emb _ (y t))
  change ∑ t : Nm 𝒯 ι 𝒩 n₀, (wgt t : ℂ) • ((wgt t : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin t.1), g (tw t π) = ∑ t : Nm 𝒯 ι 𝒩 n₀, (wgt t : ℂ) • g t
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ((((n : ℕ).factorial : ℝ)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have e1 : ∀ p : Names 𝒯 (ι := ι) 𝒩 n, ((wgt (⟨n, p⟩ : Nm 𝒯 ι 𝒩 n₀) : ℝ) : ℂ) = w := fun p => hw.symm
  let q : Equiv.Perm (Fin n) → Names 𝒯 (ι := ι) 𝒩 n ≃ Names 𝒯 (ι := ι) 𝒩 n := fun π =>
    ⟨fun p => Names.perm p π, fun p => Names.perm p π⁻¹, fun p => Subtype.ext (funext fun i => congrArg p.1 (π.apply_symm_apply i)),
      fun p => Subtype.ext (funext fun i => congrArg p.1 (π.symm_apply_apply i))⟩
  calc ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ((wgt (⟨n, p⟩ : Nm 𝒯 ι 𝒩 n₀) : ℝ) : ℂ) • ((wgt (⟨n, p⟩ : Nm 𝒯 ι 𝒩 n₀) : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin n), g ⟨n, Names.perm p π⟩
      = ∑ p : Names 𝒯 (ι := ι) 𝒩 n, w • w • ∑ π : Equiv.Perm (Fin n), g ⟨n, Names.perm p π⟩ := Finset.sum_congr rfl fun p _ => by rw [e1 p]
    _ = w • w • ∑ π : Equiv.Perm (Fin n), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, g ⟨n, Names.perm p π⟩ := by rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_comm]
    _ = w • w • ∑ _π : Equiv.Perm (Fin n), ∑ p : Names 𝒯 (ι := ι) 𝒩 n, g ⟨n, p⟩ := by
        refine congrArg (fun z => w • w • z) (Finset.sum_congr rfl fun π _ => ?_)
        exact Equiv.sum_comp (q π) fun p => g ⟨n, p⟩
    _ = w • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, g ⟨n, p⟩ := by
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hw]
        push_cast
        rw [inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _), one_smul]
    _ = ∑ p : Names 𝒯 (ι := ι) 𝒩 n, ((wgt (⟨n, p⟩ : Nm 𝒯 ι 𝒩 n₀) : ℝ) : ℂ) • g ⟨n, p⟩ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [e1 p]

/-- **The parts of a synthesis.** -/
theorem parts_core (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : PartsOK T ω C d₀ 𝒯 ι 𝒩 n₀ P d) (v : T.HH ι) (y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1)) {N τ η M : ℝ} (hM : ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s ≤ M)
    (hyo : ∀ s, T.Occupied (y s)) (hyN : ∀ s, ‖y s‖ ≤ N) (hyτ : ∀ s, ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ≤ τ)
    (hyη : ‖Em.emb ι v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))‖ ≤ η) (hN : 0 ≤ N) :
    ‖v - ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell v)‖ ≤ η + M * (2 * (2 * η + (τ + rd T C P d * N + 4 * rd T C P d * (M * N)))) := by
  have hρ := h.rd_nonneg
  have hM0 : 0 ≤ ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s := Finset.sum_nonneg fun s _ => wgt_nonneg s
  set Z := symm y with hZ
  have hZo := symm_occ hyo
  have hZN := symm_norm hyN
  have hZτ := symm_tail Em hω hyτ
  rw [← symm_synth Em hω h y] at hyη
  set W := ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (Z s)) with hW
  have hone : ∀ t, ‖T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) W)) - Z t‖ ≤ τ + rd T C P d * N + 4 * rd T C P d * (M * N) := by
    intro t
    refine (h.one_part Em hIn hω Z hZo (symm_sym y) t).trans (add_le_add (add_le_add (hZτ t) (mul_le_mul_of_nonneg_left (hZN t) hρ)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    calc ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * ‖Z s‖ ≤ ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s * N := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hZN s) (wgt_nonneg s)
      _ = (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * N := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hN
  have hadj : ∀ (t : Nm 𝒯 ι 𝒩 n₀) (f : S.KK ω ι), ‖ContinuousLinearMap.adjoint (Kn S ω t) f‖ ≤ 2 * ‖f‖ := fun t f => by
    refine ContinuousLinearMap.le_of_opNorm_le _ ?_ f
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (h.kread t).norm
  have hpart : ∀ t : Nm 𝒯 ι 𝒩 n₀, ‖Em.part t.2.fac t.2.cell v - Z t‖ ≤ 2 * η + (τ + rd T C P d * N + 4 * rd T C P d * (M * N)) := by
    intro t
    have e : Em.part t.2.fac t.2.cell v - Z t = T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) (Em.emb ι v - W))) + (T.occ (Em.back _ (ContinuousLinearMap.adjoint (Kn S ω t) W)) - Z t) := by
      rw [part_apply, map_sub, map_sub, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hone t))
    exact (norm_occ_le _).trans ((norm_back_le Em _).trans ((hadj t _).trans (mul_le_mul_of_nonneg_left hyη (by norm_num))))
  have hη : 0 ≤ η := (norm_nonneg _).trans hyη
  have hs : ∑ n : Fin (n₀ + 1), (((n : ℕ).factorial : ℂ)⁻¹) • ∑ p : Names 𝒯 (ι := ι) 𝒩 n, Em.readH p.fac p.cell (Em.part p.fac p.cell v) =
      ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Em.part s.2.fac s.2.cell v))) :=
    sum_names (n₀ := n₀) fun n p => Em.readH p.fac p.cell (Em.part p.fac p.cell v)
  rw [hs]
  have e : v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Em.part s.2.fac s.2.cell v))) =
      Em.back ι (Em.emb ι v - W) - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Em.part s.2.fac s.2.cell v - Z s))) := by
    have e1 : ∀ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Em.part s.2.fac s.2.cell v - Z s))) =
        (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Em.part s.2.fac s.2.cell v))) - (wgt s : ℂ) • Em.back ι (Kn S ω s (Em.emb _ (Z s))) := fun s => by
      rw [map_sub, map_sub, map_sub, smul_sub]
    rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_sub_distrib, map_sub, back_emb, hW, map_sum]
    simp only [map_smul]
    abel
  rw [e]
  have hR0 : 0 ≤ 2 * (2 * η + (τ + rd T C P d * N + 4 * rd T C P d * (M * N))) := by
    have hM0' := hM0.trans hM
    have hτ : 0 ≤ τ ∨ IsEmpty (Nm 𝒯 ι 𝒩 n₀) := by
      rcases isEmpty_or_nonempty (Nm 𝒯 ι 𝒩 n₀) with h1 | ⟨⟨s⟩⟩
      · exact Or.inr h1
      · exact Or.inl ((norm_nonneg _).trans (hyτ s))
    rcases hτ with h1 | h1
    · positivity
    · exact absurd (exists_name (𝒩 := 𝒩) (n₀ := n₀) ∅ (by simp)) fun ⟨s, _⟩ => h1.elim s
  refine (norm_sub_le _ _).trans (add_le_add ((norm_back_le Em _).trans hyη) ((norm_wgt_sum _ (C := 2 * (2 * η + (τ + rd T C P d * N + 4 * rd T C P d * (M * N)))) fun s => ?_).trans (mul_le_mul_of_nonneg_right hM hR0)))
  refine (norm_back_le Em _).trans (((h.kread s).norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [LinearIsometry.norm_map]
  exact hpart s

end

end IsingCompleteness.Mot
