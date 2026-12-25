-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialPhi

/-!
# Uniform bounds for the functions of the virial estimate
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

section
variable {m Y : ℝ}

/-- The scalar product of two functions with values in the plane. -/
theorem exists_inner_DB (M M' : ℕ → ℝ) : ∃ B : ℕ → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → Graf.V2) (x : E), DB M f x → DB M' g x → DB B (fun y => ⟪f y, g y⟫_ℝ) x := by
  refine ⟨fun N => (2 : ℕ) * |mulB M M' N|, fun E _ _ f g x hf hg => ?_⟩
  have hp : ∀ i : Fin 2, ‖(EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ)‖ ≤ 1 := fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact PiLp.norm_apply_le v i
  have h1 := DB.sum_le (f := fun (i : Fin 2) (y : E) => (EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ) (f y) * (EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ) (g y)) (x := x) Finset.univ
    (fun i _ => (db_clm_left _ (hp i) hf).mul (db_clm_left _ (hp i) hg)) (k := 2) (by simp)
  refine h1.congr (Eventually.of_forall fun y => ?_)
  change ⟪f y, g y⟫_ℝ = ∑ i : Fin 2, (EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ) (f y) * (EuclideanSpace.proj i : Graf.V2 →L[ℝ] ℝ) (g y)
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- `gt` has uniform bounds at its own resolution. -/
theorem exists_gt_DB (Z : Cut) (hm : 0 < m) (hY : m ≤ Y) : ∃ G : ℕ → ℝ, ∀ (n : ℕ) (r : ℝ) (l : Fin n → Pt), 0 < r → Adm m Y l → DB G (fun u => gt Z r (movePts r l u)) 0 := by
  choose C hC using fun N => Graf.R_symbol Z.θ (m / 2) (2 * Y) Z.σ (by linarith) (by linarith) Z.σ_pos N
  obtain ⟨V, hV⟩ := exists_velU_DB (m := m) (Y := Y) hm hY
  let E₀ : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  refine ⟨mulB (compB (fun N => C (N + 1)) E₀) V, fun n r l hr hl => ?_⟩
  let τ : (Fin n → ℝ) × (Fin n → Graf.V2) → ℝ := fun z => (r ^ 2)⁻¹ * (Graf.R Z.θ r Z.σ z.1 (fun c => z.1 c • ((l c).2.2 + r • z.2 c)) - ∑ c, z.1 c * ‖(l c).2.2 + r • z.2 c‖ ^ 2)
  let e : (Fin n → ℝ) × (Fin n → Graf.V2) := (fun c => (l c).1, 0)
  let Λ := ptsMap (n := n) id 1
  have hΛ1 : ‖Λ‖ ≤ 1 := norm_ptsMap_le id zero_le_one le_rfl
  have hτs : ∀ z : (Fin n → ℝ) × (Fin n → Graf.V2), (∀ c, 0 < z.1 c) → ContDiffAt ℝ (⊤ : ℕ∞) τ z := fun z hz => by
    have h1 := (Graf.R_smooth Z.θ (ι := Fin n) r Z.σ hr Z.σ_pos).contDiffAt (x := (z.1, fun c => z.1 c • ((l c).2.2 + r • z.2 c))) (isOpen_posE.mem_nhds hz)
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (Fin n → ℝ) × (Fin n → Graf.V2) => Graf.R Z.θ r Z.σ z.1 (fun c => z.1 c • ((l c).2.2 + r • z.2 c))) z :=
      h1.comp (f := fun z : (Fin n → ℝ) × (Fin n → Graf.V2) => (z.1, fun c => z.1 c • ((l c).2.2 + r • z.2 c))) z (by fun_prop)
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (Fin n → ℝ) × (Fin n → Graf.V2) => ∑ c, z.1 c * ‖(l c).2.2 + r • z.2 c‖ ^ 2) z := by
      refine ContDiffAt.sum fun c _ => ContDiffAt.mul (by fun_prop) (ContDiffAt.norm_sq ℝ (by fun_prop))
    exact contDiffAt_const.mul (h2.sub h3)
  have hτ : DB C τ e := ⟨hτs e fun c => hl.pos hm c, fun N => hC N (Fin n) r (fun c => (l c).1) (fun c => (l c).2.2) hr ⟨fun c => (hl.1 c).1.le, hl.2.le⟩⟩
  have hy : DB E₀ (fun u => e + Λ u) 0 := by
    refine DB.affine e _ 0 ?_ hΛ1
    rw [map_zero, add_zero]
    refine max_le ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun c => ?_) (by simp only [e, norm_zero]; linarith)
    rw [Real.norm_of_nonneg (hl.pos hm c).le]
    exact hl.le hm c
  have h1 := db_clm_apply (DB.comp (g := fderiv ℝ τ) (f := fun u => e + Λ u) (x := 0) (by simpa using db_fderiv hτ) hy) (db_clm_left Λ hΛ1 (hV n l hl))
  refine h1.congr ?_
  filter_upwards [eventually_adm (L := r) hl] with u hu
  set l₁ := movePts r l u with hl₁
  have hE : ∀ c, 0 < (l₁ c).1 := fun c => hu.pos hm c
  have a1 : e + Λ u = (fun c => (l₁ c).1, fun c => (u c).2.2) := by
    refine Prod.ext rfl (funext fun c => ?_)
    change (0 : Graf.V2) + (1 : ℝ) • (u c).2.2 = (u c).2.2
    rw [zero_add, one_smul]
  have a2 : Λ (velU l u) = (0, fun c => ((l₁ c).1)⁻¹ • (l₁ c).2.1) := by
    refine Prod.ext rfl (funext fun c => ?_)
    change (1 : ℝ) • (velU l u c).2.2 = _
    rw [one_smul]
    rfl
  rw [a1, a2]
  set y : (Fin n → ℝ) × (Fin n → Graf.V2) := (fun c => (l₁ c).1, fun c => (u c).2.2) with hy'
  set w : (Fin n → ℝ) × (Fin n → Graf.V2) := (0, fun c => ((l₁ c).1)⁻¹ • (l₁ c).2.1) with hw
  have hx : ∀ c, (l c).2.2 + r • (u c).2.2 = (l₁ c).2.2 := fun c => rfl
  have b1 : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have b2 : HasDerivAt (fun s : ℝ => τ (y + s • w)) (fderiv ℝ τ y w) 0 := by
    have h3 : HasFDerivAt τ (fderiv ℝ τ y) (y + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact ((hτs y hE).differentiableAt (by simp)).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) b1
  have b3 : (fun s : ℝ => τ (y + s • w)) = fun s => (r ^ 2)⁻¹ * (rho Z r l₁ (s * r) - ∑ c, (l₁ c).1 * ‖(l₁ c).2.2 + (s * r) • ((l₁ c).1)⁻¹ • (l₁ c).2.1‖ ^ 2) := by
    funext s
    have h4 : ∀ c, (l c).2.2 + r • ((u c).2.2 + s • ((l₁ c).1)⁻¹ • (l₁ c).2.1) = (l₁ c).2.2 + (s * r) • ((l₁ c).1)⁻¹ • (l₁ c).2.1 := fun c => by
      rw [← hx c, smul_add, smul_smul r s, mul_comm r s, add_assoc]
    have h5 : y + s • w = (fun c => (l₁ c).1, fun c => (u c).2.2 + s • ((l₁ c).1)⁻¹ • (l₁ c).2.1) := by
      refine Prod.ext (funext fun c => ?_) rfl
      simp [y, w]
    rw [h5]
    simp only [τ, h4]
    unfold rho
    congr 4
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
    rw [mul_left_comm, mul_inv_cancel₀ (hE c).ne', mul_one]
  have b4 : HasDerivAt (fun s : ℝ => rho Z r l₁ (s * r)) ((∑ a, Z.wt r l₁ a * pairing l₁ a) * r) 0 := by
    have h6 : HasDerivAt (rho Z r l₁) (∑ a, Z.wt r l₁ a * pairing l₁ a) ((0 : ℝ) * r) := by rw [zero_mul]; exact rho_deriv hr hE
    exact h6.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const r)
  have b5 : ∀ c, HasDerivAt (fun s : ℝ => (l₁ c).1 * ‖(l₁ c).2.2 + (s * r) • ((l₁ c).1)⁻¹ • (l₁ c).2.1‖ ^ 2) (2 * ⟪(l₁ c).2.2, (l₁ c).2.1⟫_ℝ * r) 0 := fun c => by
    have h7 : HasDerivAt (fun s : ℝ => (l₁ c).2.2 + (s * r) • ((l₁ c).1)⁻¹ • (l₁ c).2.1) (r • ((l₁ c).1)⁻¹ • (l₁ c).2.1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const r).smul_const (((l₁ c).1)⁻¹ • (l₁ c).2.1)).const_add (l₁ c).2.2
      simpa using this
    have h8 := (h7.norm_sq).const_mul (l₁ c).1
    refine h8.congr_deriv ?_
    rw [zero_mul, zero_smul, add_zero, real_inner_smul_right, real_inner_smul_right]
    have := (hE c).ne'
    field_simp
  have b6 : HasDerivAt (fun s : ℝ => τ (y + s • w)) ((r ^ 2)⁻¹ * ((∑ a, Z.wt r l₁ a * pairing l₁ a) * r - ∑ c, 2 * ⟪(l₁ c).2.2, (l₁ c).2.1⟫_ℝ * r)) 0 := by
    rw [b3]
    refine (b4.sub ?_).const_mul _
    have := HasDerivAt.fun_sum (u := Finset.univ) fun (c : Fin n) _ => b5 c
    exact this
  rw [b2.unique b6, ← Finset.sum_mul, ← sub_mul]
  unfold gt
  field_simp

/-- `qq` in relative coordinates. -/
theorem qq_eq {n : ℕ} {l : Fin n → Pt} (hl : ∀ c, 0 < (l c).1) : qq l = 2 * ((∑ c, (l c).1)⁻¹ * ∑ c, ∑ d, (l d).1 * ⟪(l c).2.2 - (l d).2.2, (l c).2.1⟫_ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [qq, tot]
  · have hW : 0 < ∑ c, (l c).1 := Finset.sum_pos (fun c _ => hl c) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have h1 : ∑ c, ∑ d, (l d).1 * ⟪(l c).2.2 - (l d).2.2, (l c).2.1⟫_ℝ = (∑ c, (l c).1) * ∑ c, ⟪(l c).2.2, (l c).2.1⟫_ℝ - ⟪∑ c, (l c).1 • (l c).2.2, ∑ c, (l c).2.1⟫_ℝ := by
      simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
      · rw [inner_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sum_inner]
        exact Finset.sum_congr rfl fun d _ => by rw [real_inner_smul_left]
    unfold qq tot
    rw [h1, ← Finset.mul_sum]
    field_simp

/-- `qq` in units of `r`, times the weight of one cluster. -/
noncomputable def qone (Z : Cut) (r : ℝ) {n : ℕ} (l : Fin n → Pt) : ℝ := r⁻¹ * qq l * Z.one r l

theorem exists_qone_DB {Z : Cut} {c C : ℝ} (h : FarH Z m Y c C) : ∃ G : ℕ → ℝ, ∀ (n : ℕ) (r : ℝ) (l : Fin n → Pt), 0 < r → Adm m Y l → DB G (fun u => qone Z r (movePts r l u)) 0 := by
  have hm := h.m_pos
  have hY := h.Y_ge
  obtain ⟨I, hI⟩ := exists_invE_DB (m := m) (Y := Y) hm hY
  obtain ⟨W, hW⟩ := exists_wt_DB Z hm hY
  let X : ℕ → ℝ := fun N => (if N = 0 then C else 1) + (if N = 0 then 0 else 1)
  let P₀ : ℕ → ℝ := fun N => if N = 0 then 4 * Y else 1
  let E₀ : ℕ → ℝ := fun N => if N = 0 then 2 * Y else 1
  obtain ⟨B, hB⟩ := exists_inner_DB X P₀
  let k : ℕ := ⌊4 * Y / m⌋₊
  let S₁ : ℕ → ℝ := fun N => k * |mulB E₀ B N|
  let S₂ : ℕ → ℝ := fun N => k * |S₁ N|
  let G : ℕ → ℝ := mulB (fun N => |(2 : ℝ)| * mulB I S₂ N) W
  refine ⟨fun N => |G N|, fun n r l hr hl => ?_⟩
  by_cases hf : ∃ᶠ l' in nhds l, Z.one r l' ≠ 0
  · have hd : ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ C * r := fun i j => (h.closed hr hl hf i j).1 ((Graf.same_kerPart _ _ _).2 rfl)
    rcases n.eq_zero_or_pos with rfl | hn
    · refine (db_subsingleton (C := 0) ?_ le_rfl).mono fun N => abs_nonneg _
      simp [qone, qq, tot]
    have hc : (Finset.univ : Finset (Fin n)).card ≤ k := by simpa using adm_n_le hl hm
    let pX : Fin n → (Fin n → Pt) →L[ℝ] Graf.V2 := fun c =>
      (ContinuousLinearMap.snd ℝ Graf.V2 Graf.V2).comp ((ContinuousLinearMap.snd ℝ ℝ (Graf.V2 × Graf.V2)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt) c))
    have hpX : ∀ c, ‖pX c‖ ≤ 1 := fun c => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]; exact (norm_pt_le _).2.2.trans (norm_le_pi_norm u c)
    have hX : ∀ c d, DB X (fun u : Fin n → Pt => (r⁻¹ • ((l c).2.2 - (l d).2.2) + pX c u) + (0 + (-pX d) u)) 0 := fun c d => by
      refine DB.add (DB.affine _ (pX c) 0 ?_ (hpX c)) (DB.affine 0 (-pX d) 0 (by simp) (by rw [norm_neg]; exact hpX d))
      rw [map_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]
      exact hd c d
    have h1 : DB (mulB I S₂) (fun u => (∑ c, (movePts r l u c).1)⁻¹ *
        ∑ c, ∑ d, (movePts r l u d).1 * ⟪(r⁻¹ • ((l c).2.2 - (l d).2.2) + pX c u) + (0 + (-pX d) u), (movePts r l u c).2.1⟫_ℝ) 0 :=
      (hI (Fin n) n id Function.injective_id Finset.univ r l ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hl).1.mul
        (DB.sum_le _ (fun c _ => DB.sum_le _ (fun d _ => (DB_energy hm hl r d).mul (hB _ _ _ _ (hX c d) (DB_momentum hm hl r c))) hc) hc)
    have h2 : DB G (fun u => 2 * ((∑ c, (movePts r l u c).1)⁻¹ *
        ∑ c, ∑ d, (movePts r l u d).1 * ⟪(r⁻¹ • ((l c).2.2 - (l d).2.2) + pX c u) + (0 + (-pX d) u), (movePts r l u c).2.1⟫_ℝ) * Z.one r (movePts r l u)) 0 :=
      (db_const_mul 2 h1).mul (hW (Fin n) n id Function.injective_id _ r r l hr le_rfl hl)
    refine h2.abs.congr ?_
    filter_upwards [eventually_adm (L := r) hl] with u hu
    unfold qone
    rw [qq_eq fun c => hu.pos hm c]
    congr 1
    have h3 : ∀ c d, (r⁻¹ • ((l c).2.2 - (l d).2.2) + pX c u) + (0 + (-pX d) u) = r⁻¹ • ((movePts r l u c).2.2 - (movePts r l u d).2.2) := fun c d => by
      have h4 : (movePts r l u c).2.2 - (movePts r l u d).2.2 = ((l c).2.2 - (l d).2.2) + r • ((u c).2.2 - (u d).2.2) := by simp only [movePts]; module
      have h5 : pX c u = (u c).2.2 := rfl
      have h6 : (-pX d) u = -(u d).2.2 := rfl
      rw [h4, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, h5, h6]
      abel
    simp only [h3, real_inner_smul_left]
    have h7 : ∑ c, ∑ d, (movePts r l u d).1 * (r⁻¹ * ⟪(movePts r l u c).2.2 - (movePts r l u d).2.2, (movePts r l u c).2.1⟫_ℝ) =
        r⁻¹ * ∑ c, ∑ d, (movePts r l u d).1 * ⟪(movePts r l u c).2.2 - (movePts r l u d).2.2, (movePts r l u c).2.1⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [h7]
    ring
  · have h1 : ∀ᶠ l' in nhds l, Z.one r l' = 0 := by simpa [Filter.not_frequently] using hf
    refine ((DB.const (0 : ℝ) (0 : Fin n → Pt)).mono (M' := fun N => |G N|) fun N => by simp).congr ?_
    have hc : Continuous fun u : Fin n → Pt => movePts r l u := by unfold movePts; fun_prop
    have h2 := hc.tendsto 0
    rw [movePts_zero] at h2
    filter_upwards [h2.eventually h1] with u hu
    unfold qone
    rw [hu, mul_zero]

end

end Virial

end IsingCompleteness
