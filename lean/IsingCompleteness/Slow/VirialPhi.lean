-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialBase

/-!
# The function `φ` of the virial estimate

`phi Z r` is the derivative of `R - E |x̄|²` at the resolution `r` in the direction of the velocities. It is `r * gt + qq`, where `gt` has uniform bounds and `qq` does not depend on the resolution.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

/-- `∑_{C ∈ a} 2 ⟨k_C, p_C⟩ / E_C`. -/
noncomputable def pairing {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → Pt) (a : Graf.Part ι) : ℝ :=
  ∑ C ∈ a.parts, 2 * ⟪∑ c ∈ C, (l c).1 • (l c).2.2, ∑ c ∈ C, (l c).2.1⟫_ℝ / ∑ c ∈ C, (l c).1

/-- `2 ⟨k, p⟩ / E` for the sums over all points. -/
noncomputable def tot {ι : Type} [Fintype ι] (l : ι → Pt) : ℝ := 2 * ⟪∑ c, (l c).1 • (l c).2.2, ∑ c, (l c).2.1⟫_ℝ / ∑ c, (l c).1

/-- The derivative of `R - E |x̄|²` in the direction of the velocities. -/
noncomputable def phi (Z : Cut) (r : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → Pt) : ℝ := ∑ a, Z.wt r l a * pairing l a - tot l

/-- The part of `φ` that depends on the resolution, in units of `r`. -/
noncomputable def gt (Z : Cut) (r : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → Pt) : ℝ := r⁻¹ * (∑ a, Z.wt r l a * pairing l a - ∑ c, 2 * ⟪(l c).2.2, (l c).2.1⟫_ℝ)

/-- The part of `φ` that does not depend on the resolution. -/
noncomputable def qq {ι : Type} [Fintype ι] (l : ι → Pt) : ℝ := ∑ c, 2 * ⟪(l c).2.2, (l c).2.1⟫_ℝ - tot l

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m Y c C : ℝ} {Z : Cut}

theorem phi_eq {r : ℝ} (hr : r ≠ 0) (l : ι → Pt) : phi Z r l = r * gt Z r l + qq l := by
  unfold phi gt qq
  rw [mul_inv_cancel_left₀ hr]
  ring

omit [DecidableEq ι] in
theorem tot_merge {ρ : ι → κ} {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') : tot l = tot l' := by
  classical
  have h : ∀ {X : Type} [AddCommMonoid X] (g : ι → X) (g' : κ → X), (∀ j, g' j = ∑ c with ρ c = j, g c) → ∑ c, g c = ∑ j, g' j := fun g g' hg => by
    rw [← Finset.sum_fiberwise Finset.univ ρ]; exact Finset.sum_congr rfl fun j _ => (hg j).symm
  unfold tot
  rw [h _ _ fun j => (hM j).1, h _ _ fun j => (hM j).2.1, h _ _ fun j => (hM j).2.2]

theorem pairing_merge {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (b : Graf.Part κ) : pairing l (Graf.pullback ρ b) = pairing l' b := by
  unfold pairing
  rw [Graf.sum_parts_pullback hρ]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Graf.sum_pre, Graf.sum_pre, Graf.sum_pre, Finset.sum_congr rfl fun d _ => ((hM d).1).symm, Finset.sum_congr rfl fun d _ => ((hM d).2.1).symm, Finset.sum_congr rfl fun d _ => ((hM d).2.2).symm]

theorem phi_merge {r : ℝ} (hr : 0 < r) {ρ : ι → κ} (hρ : Function.Surjective ρ) {l : ι → Pt} {l' : κ → Pt} (hM : MergedL ρ l l') (H : NoCut Z r ρ l) : phi Z r l = phi Z r l' := by
  unfold phi
  rw [tot_merge hM, Graf.sum_pullback hρ _ fun a ha => Graf.exists_pullback hρ a (H a (left_ne_zero_of_mul ha))]
  simp only [wt_pullback hr hρ hM H, pairing_merge hρ hM]

omit [DecidableEq ι] [Fintype κ] in
theorem mergedL_perm (π : ι ≃ κ) (l : κ → Pt) : MergedL π (l ∘ π) l := fun j => by
  have h : (Finset.univ.filter fun c => π c = j) = {π.symm j} := by ext c; simp [Equiv.eq_symm_apply]
  simp only [h, Finset.sum_singleton, Function.comp, Equiv.apply_symm_apply, and_self]

theorem phi_perm {r : ℝ} (hr : 0 < r) (π : ι ≃ κ) (l : κ → Pt) : phi Z r (l ∘ π) = phi Z r l :=
  phi_merge hr π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _)

theorem one_perm {r : ℝ} (hr : 0 < r) (π : ι ≃ κ) (l : κ → Pt) : Z.one r (l ∘ π) = Z.one r l :=
  one_merge hr π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _)

theorem kin_perm {r : ℝ} (hr : 0 < r) (π : ι ≃ κ) (l : κ → Pt) : Z.kin r (l ∘ π) = Z.kin r l :=
  kin_merge hr π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _)

/-! ### Values -/

theorem one_le_one {r : ℝ} (hr : 0 < r) (l : ι → Pt) : Z.one r l ≤ 1 := by
  rw [← wt_sum Z hr l]
  exact Finset.single_le_sum (f := fun a => Z.wt r l a) (fun a _ => wt_nonneg Z r l a) (Finset.mem_univ _)

/-- Points of one cluster are close. -/
theorem dist_of_one (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) (h1 : Z.one r l ≠ 0) (i j : ι) : ‖(l i).2.2 - (l j).2.2‖ ≤ C * r :=
  (h.far ι r l _ hr (fun i => (hl.1 i).1.le) hl.2.le h1 i j).1 ((Graf.same_kerPart _ _ _).2 rfl)

/-- If all points are close, only the partition with one cluster has a positive weight. -/
theorem eq_one_of_wt (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) (hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ c * r) {a : Graf.Part ι} (ha : Z.wt r l a ≠ 0) : a = kerPart fun _ => () :=
  Graf.part_ext fun x y => ⟨fun _ => (Graf.same_kerPart _ _ _).2 rfl, fun _ => by_contra fun hs => ha (h.wt_eq_zero hr hl (hd x y) hs)⟩

theorem one_eq_one (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) (hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ c * r) : Z.one r l = 1 := by
  rw [← wt_sum Z hr l]
  exact (Finset.sum_eq_single _ (fun a _ ha => by_contra fun h0 => ha (eq_one_of_wt h hr hl hd h0)) fun h => absurd (Finset.mem_univ _) h).symm

theorem pairing_one (l : ι → Pt) : pairing l (kerPart fun _ => ()) = tot l := by
  unfold pairing tot
  rcases isEmpty_or_nonempty ι with he | ⟨⟨x⟩⟩
  · have h1 : (kerPart fun _ : ι => ()).parts = ∅ := by
      by_contra hne
      obtain ⟨D, hD⟩ := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨y, _⟩ := (kerPart fun _ : ι => ()).nonempty_of_mem_parts hD
      exact he.elim y
    rw [h1]
    simp
  · have h1 : (kerPart fun _ : ι => ()).parts = {Finset.univ} := by
      have h2 : ∀ y, (kerPart fun _ : ι => ()).part y = Finset.univ := fun y => by
        ext z
        rw [← Graf.same_iff, Graf.same_kerPart]
        simp
      ext D
      rw [Graf.mem_parts_iff, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy⟩ => by rw [← hy, h2], fun hD => ⟨x, by rw [h2, hD]⟩⟩
    rw [h1, Finset.sum_singleton]

/-- `φ` vanishes if all points are close. -/
theorem phi_eq_zero (h : FarH Z m Y c C) {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : Adm m Y l) (hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ c * r) : phi Z r l = 0 := by
  have h1 : ∀ a, Z.wt r l a * pairing l a = Z.wt r l a * tot l := fun a => by
    by_cases ha : Z.wt r l a = 0
    · rw [ha, zero_mul, zero_mul]
    · rw [eq_one_of_wt h hr hl hd ha, pairing_one]
  unfold phi
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_mul, wt_sum Z hr, one_mul, sub_self]

theorem sum_parts {X : Type*} [AddCommMonoid X] (a : Graf.Part ι) (g : ι → X) : ∑ D ∈ a.parts, ∑ c ∈ D, g c = ∑ c, g c := by
  have h1 := Finset.sum_biUnion (s := a.parts) (t := id) (f := g) a.disjoint
  have h2 : a.parts.biUnion id = Finset.univ := by rw [← Finset.sup_eq_biUnion]; exact a.sup_parts
  rw [h2] at h1
  exact h1.symm

/-- The kinetic energy of the clusters is the difference of two energies. -/
theorem kin_eq {r : ℝ} (hr : 0 < r) {l : ι → Pt} (hl : ∀ i, 0 < (l i).1) :
    Z.kin r l = ∑ a, Z.wt r l a * ∑ D ∈ a.parts, ‖∑ c ∈ D, (l c).2.1‖ ^ 2 / (∑ c ∈ D, (l c).1) - ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1 := by
  have key : ∀ a : Graf.Part ι, ∑ D ∈ a.parts, (∑ c ∈ D, (l c).1) * ‖velC l D - velC l Finset.univ‖ ^ 2 =
      ∑ D ∈ a.parts, ‖∑ c ∈ D, (l c).2.1‖ ^ 2 / (∑ c ∈ D, (l c).1) - ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1 := fun a => by
    rcases isEmpty_or_nonempty ι with he | hne
    · have h1 : a.parts = ∅ := by
        by_contra hne
        obtain ⟨D, hD⟩ := Finset.nonempty_iff_ne_empty.2 hne
        obtain ⟨y, _⟩ := a.nonempty_of_mem_parts hD
        exact he.elim y
      rw [h1]; simp
    · set W : ℝ := ∑ c, (l c).1 with hW
      set p : Graf.V2 := ∑ c, (l c).2.1 with hp
      have hW0 : 0 < W := Finset.sum_pos (fun c _ => hl c) Finset.univ_nonempty
      have h2 : ∀ D ∈ a.parts, (∑ c ∈ D, (l c).1) * ‖velC l D - velC l Finset.univ‖ ^ 2 =
          ‖∑ c ∈ D, (l c).2.1‖ ^ 2 / (∑ c ∈ D, (l c).1) - 2 * W⁻¹ * ⟪∑ c ∈ D, (l c).2.1, p⟫_ℝ + (∑ c ∈ D, (l c).1) * (W⁻¹ ^ 2 * ‖p‖ ^ 2) := fun D hD => by
        have hD0 : 0 < ∑ c ∈ D, (l c).1 := Finset.sum_pos (fun c _ => hl c) (a.nonempty_of_mem_parts hD)
        unfold velC
        rw [← hW, ← hp, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg (inv_nonneg.2 hD0.le), Real.norm_of_nonneg (inv_nonneg.2 hW0.le)]
        field_simp
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, ← Finset.sum_mul, sum_parts, sum_parts, ← hW, ← hp, real_inner_self_eq_norm_sq]
      field_simp
      ring
  unfold Cut.kin
  simp only [key, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, wt_sum Z hr, one_mul]

end

/-! ### The motion -/

section
variable {Z : Cut} {n : ℕ}

theorem fl_e (s : ℝ) (l : Fin n → Pt) (c : Fin n) : (fl s l c).1 = (l c).1 := rfl

theorem fl_p (s : ℝ) (l : Fin n → Pt) (c : Fin n) : (fl s l c).2.1 = (l c).2.1 := rfl

theorem mom_fl {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (s : ℝ) : (fun c => (fl s l c).1 • (fl s l c).2.2) = (fun c => (l c).1 • (l c).2.2) + s • fun c => (l c).2.1 := by
  funext c
  simp only [fl, smul_add, smul_smul, mul_div_cancel₀ _ (hl c).ne', Pi.add_apply, Pi.smul_apply]

/-- `R` along the motion. -/
noncomputable def rho (Z : Cut) (r : ℝ) (l : Fin n → Pt) (s : ℝ) : ℝ := Graf.R Z.θ r Z.σ (fun c => (l c).1) ((fun c => (l c).1 • (l c).2.2) + s • fun c => (l c).2.1)

theorem rho_contDiff {r : ℝ} (hr : 0 < r) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) : ContDiff ℝ (⊤ : ℕ∞) (rho Z r l) := contDiff_iff_contDiffAt.2 fun s => by
  have h1 := (Graf.R_smooth Z.θ (ι := Fin n) r Z.σ hr Z.σ_pos).contDiffAt (x := (fun c => (l c).1, (fun c => (l c).1 • (l c).2.2) + s • fun c => (l c).2.1)) (isOpen_posE.mem_nhds hl)
  exact h1.comp (f := fun s : ℝ => ((fun c => (l c).1 : Fin n → ℝ), (fun c => (l c).1 • (l c).2.2 : Fin n → Graf.V2) + s • fun c => (l c).2.1)) s (by fun_prop)

theorem rho_shift (r : ℝ) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (s t : ℝ) : rho Z r (fl s l) t = rho Z r l (s + t) := by
  unfold rho
  rw [mom_fl hl, add_assoc]
  simp only [fl_e, fl_p]
  rw [← add_smul]

theorem rho_deriv {r : ℝ} (hr : 0 < r) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) : HasDerivAt (rho Z r l) (∑ a, Z.wt r l a * pairing l a) 0 :=
  Graf.R_deriv Z.θ r Z.σ hr Z.σ_pos (fun c => (l c).1) hl (fun c => (l c).1 • (l c).2.2) fun c => (l c).2.1

theorem rho_deriv_at {r : ℝ} (hr : 0 < r) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (s : ℝ) : deriv (rho Z r l) s = ∑ a, Z.wt r (fl s l) a * pairing (fl s l) a := by
  have h1 := rho_deriv (Z := Z) hr (l := fl s l) hl
  have h2 : rho Z r (fl s l) = fun t => rho Z r l (s + t) := funext fun t => rho_shift r hl s t
  rw [h2] at h1
  have h3 := h1.deriv
  rw [deriv_comp_const_add, add_zero] at h3
  exact h3

theorem tot_fl {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) (s : ℝ) : tot (fl s l) = tot l + s * (2 * ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1) := by
  have h1 : ∑ c, (fl s l c).1 • (fl s l c).2.2 = ∑ c, (l c).1 • (l c).2.2 + s • ∑ c, (l c).2.1 := by
    have := congrArg (fun g => ∑ c, g c) (mom_fl hl s)
    simpa [Finset.sum_add_distrib, Finset.smul_sum] using this
  unfold tot
  rw [h1, inner_add_left, real_inner_smul_left]
  simp only [fl_e, fl_p]
  rw [real_inner_self_eq_norm_sq]
  ring

/-- **The sign.** In one unit of time `φ` grows at least by twice the smallest kinetic energy. -/
theorem phi_fl_ge {r : ℝ} (hr : 0 < r) {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) {κ : ℝ} (hκ : ∀ s, 0 ≤ s → s ≤ 1 → κ ≤ 2 * Z.kin r (fl s l)) : κ ≤ phi Z r (fl 1 l) - phi Z r l := by
  let g : ℝ → ℝ := fun s => deriv (rho Z r l) s - (tot l + s * (2 * ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1))
  have hg : ∀ s, g s = phi Z r (fl s l) := fun s => by simp only [g, phi, rho_deriv_at hr hl, tot_fl hl]
  have hd : Differentiable ℝ (deriv (rho Z r l)) := ((contDiff_infty_iff_deriv.1 (rho_contDiff hr hl)).2).differentiable (by simp)
  have hgd : ∀ s, HasDerivAt g (deriv (deriv (rho Z r l)) s - 1 * (2 * ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1)) s := fun s =>
    (hd s).hasDerivAt.sub (((hasDerivAt_id s).mul_const _).const_add _)
  have h2 : ∀ s, 2 * Z.kin r (fl s l) ≤ deriv g s := fun s => by
    have h3 := Graf.R_deriv2 Z.θ r Z.σ hr Z.σ_pos (fun c => (fl s l c).1) hl (fun c => (fl s l c).1 • (fl s l c).2.2) fun c => (fl s l c).2.1
    have h4 : (fun t : ℝ => Graf.R Z.θ r Z.σ (fun c => (fl s l c).1) ((fun c => (fl s l c).1 • (fl s l c).2.2) + t • fun c => (fl s l c).2.1)) = fun t => rho Z r l (s + t) := funext fun t => rho_shift r hl s t
    have h5 : iteratedDeriv 2 (fun t => rho Z r l (s + t)) 0 = deriv (deriv (rho Z r l)) s := by
      have h6 : deriv (fun t => rho Z r l (s + t)) = fun t => deriv (rho Z r l) (s + t) := funext fun t => deriv_comp_const_add _ _ _
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h6, deriv_comp_const_add, add_zero]
    rw [h4, h5] at h3
    rw [(hgd s).deriv, kin_eq hr (l := fl s l) hl, mul_sub, Finset.mul_sum]
    have h7 : ∑ a, 2 * (Z.wt r (fl s l) a * ∑ D ∈ a.parts, ‖∑ c ∈ D, (fl s l c).2.1‖ ^ 2 / ∑ c ∈ D, (fl s l c).1) ≤ deriv (deriv (rho Z r l)) s := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h3
      rw [mul_left_comm, Finset.mul_sum]
      simp only [mul_div_assoc]
      rfl
    have h8 : 2 * (‖∑ c, (fl s l c).2.1‖ ^ 2 / ∑ c, (fl s l c).1) = 1 * (2 * ‖∑ c, (l c).2.1‖ ^ 2 / ∑ c, (l c).1) := by
      rw [one_mul, mul_div_assoc]; rfl
    linarith
  have h9 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := g) (C := κ) (fun s _ => (hgd s).continuousAt.continuousWithinAt) (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Icc] at hs; exact (hκ s hs.1.le hs.2.le).trans (h2 s)) 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hg, hg, fl_zero] at h9
  linarith

end

end Virial

end IsingCompleteness
