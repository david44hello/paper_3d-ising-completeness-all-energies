-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockMergeMom

/-!
# Sums of the moments over rows and columns

`gL` is the map from the variables of the clusters to those of their groups, for the displacements `D` of the base points, and `sL` is the dual map of the parameters. The displacements may be different for different members of a family, and they are not bounded. If a displacement is large, the function has a
small support in one of the energies, so it is bounded by its derivatives with a small factor. This makes the sums over the family finite, with constants that do not depend on the displacements.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-! ### The maps -/

section maps
variable {n n' : ℕ}

/-- The variables of the groups, as in `groupVars`. -/
noncomputable def gL (π : Fin n' → Fin n) (D : Fin n' → ℝ × ℝ) (L L' : ℝ) : (Fin n' → Pt) →L[ℝ] (Fin n → Pt) := LinearMap.toContinuousLinearMap
  { toFun := fun l j => (∑ i with π i = j, (l i).1, ∑ i with π i = j, (l i).2.1, ∑ i with π i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • (!₂[(D i).1, (D i).2] : Graf.V2)))
    map_add' := fun l l' => by
      funext j
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Finset.sum_add_distrib]
      · simp [Finset.sum_add_distrib]
      · simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, smul_add, add_div, add_smul]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by abel
    map_smul' := fun c l => by
      funext j
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Finset.mul_sum]
      · simp [Finset.smul_sum]
      · simp only [Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, Finset.smul_sum, smul_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm c (L / L'), smul_eq_mul, mul_div_assoc, mul_smul c ((l i).1 / L')] }

theorem gL_apply (π : Fin n' → Fin n) (D : Fin n' → ℝ × ℝ) (L L' : ℝ) (l : Fin n' → Pt) (j : Fin n) :
    gL π D L L' l j = (∑ i with π i = j, (l i).1, ∑ i with π i = j, (l i).2.1, ∑ i with π i = j, ((L / L') • (l i).2.2 + ((l i).1 / L') • (!₂[(D i).1, (D i).2] : Graf.V2))) := rfl

/-- The parameters of the clusters that belong to the parameters of the groups. -/
noncomputable def sL (π : Fin n' → Fin n) (D : Fin n' → ℝ × ℝ) (L L' : ℝ) : (Fin n → BPar) →L[ℝ] (Fin n' → BPar) := LinearMap.toContinuousLinearMap
  { toFun := fun a i => (((a (π i)).1.1, (a (π i)).1.2.1, (a (π i)).1.2.2 + ((D i).1 * (a (π i)).2.1 + (D i).2 * (a (π i)).2.2) / L'), (L / L') • (a (π i)).2)
    map_add' := fun a b => by
      funext i
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
      · simp; ring
      · simp
    map_smul' := fun c a => by
      funext i
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
      · simp; ring
      · simp [smul_comm c (L / L')] }

theorem sL_apply (π : Fin n' → Fin n) (D : Fin n' → ℝ × ℝ) (L L' : ℝ) (a : Fin n → BPar) (i : Fin n') :
    sL π D L L' a i = (((a (π i)).1.1, (a (π i)).1.2.1, (a (π i)).1.2.2 + ((D i).1 * (a (π i)).2.1 + (D i).2 * (a (π i)).2.2) / L'), (L / L') • (a (π i)).2) := rfl

/-- The variables of the groups as variables of one cluster of every group. -/
noncomputable def iL (π : Fin n' → Fin n) (σ : Fin n → Fin n') : (Fin n → Pt) →L[ℝ] (Fin n' → Pt) := LinearMap.toContinuousLinearMap
  { toFun := fun x i => if σ (π i) = i then x (π i) else 0
    map_add' := fun x x' => by
      funext i
      simp only [Pi.add_apply]
      split_ifs <;> simp
    map_smul' := fun c x => by
      funext i
      simp only [Pi.smul_apply, RingHom.id_apply]
      split_ifs <;> simp }

theorem iL_apply (π : Fin n' → Fin n) (σ : Fin n → Fin n') (x : Fin n → Pt) (i : Fin n') : iL π σ x i = if σ (π i) = i then x (π i) else 0 := rfl

/-- The parameters of one cluster of every group. -/
noncomputable def rL (σ : Fin n → Fin n') : (Fin n' → BPar) →L[ℝ] (Fin n → BPar) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (σ j)

theorem rL_apply (σ : Fin n → Fin n') (b : Fin n' → BPar) (j : Fin n) : rL σ b j = b (σ j) := rfl

variable {π : Fin n' → Fin n} {σ : Fin n → Fin n'} {D : Fin n' → ℝ × ℝ} {L L' : ℝ}

theorem sum_iL (hσ : ∀ j, π (σ j) = j) {A : Type} [AddCommMonoid A] (f : Fin n' → Pt → A) (hf : ∀ i, f i 0 = 0) (x : Fin n → Pt) (j : Fin n) : ∑ i with π i = j, f i (iL π σ x i) = f (σ j) (x j) := by
  rw [Finset.sum_eq_single (σ j)]
  · rw [iL_apply, hσ]; simp
  · intro i hi hne
    rw [Finset.mem_filter] at hi
    rw [iL_apply, hi.2, if_neg (Ne.symm hne), hf]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (σ j), hσ j⟩ : σ j ∈ Finset.univ.filter fun i => π i = j) h

theorem gL_iL (hσ : ∀ j, π (σ j) = j) (x : Fin n → Pt) (j : Fin n) :
    gL π D L L' (iL π σ x) j = ((x j).1, (x j).2.1, (L / L') • (x j).2.2 + ((x j).1 / L') • (!₂[(D (σ j)).1, (D (σ j)).2] : Graf.V2)) := by
  rw [gL_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact sum_iL hσ (fun _ p => p.1) (fun _ => rfl) x j
  · exact sum_iL hσ (fun _ p => p.2.1) (fun _ => rfl) x j
  · exact sum_iL hσ (fun i p => (L / L') • p.2.2 + (p.1 / L') • (!₂[(D i).1, (D i).2] : Graf.V2)) (fun i => by simp) x j

theorem gL_dual (l : Fin n' → Pt) (a : Fin n → BPar) : phase (gL π D L L' l) a = phase l (sL π D L L' a) := by
  unfold phase
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ i ∈ Finset.univ.filter fun i => π i = j, (l i).1 * (sL π D L L' a i).1.2.2 - (l i).2.1 0 * (sL π D L L' a i).1.1 - (l i).2.1 1 * (sL π D L L' a i).1.2.1 + (l i).2.2 0 * (sL π D L L' a i).2.1 +
      (l i).2.2 1 * (sL π D L L' a i).2.2 = (l i).1 * (a j).1.2.2 - (l i).2.1 0 * (a j).1.1 - (l i).2.1 1 * (a j).1.2.1 + ((L / L') * (l i).2.2 0 + (l i).1 / L' * (D i).1) * (a j).2.1 +
        ((L / L') * (l i).2.2 1 + (l i).1 / L' * (D i).2) * (a j).2.2 := fun i hi => by
    rw [sL_apply, (Finset.mem_filter.1 hi).2]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1, gL_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp

theorem iL_dual (hσ : ∀ j, π (σ j) = j) (x : Fin n → Pt) (b : Fin n' → BPar) : phase (iL π σ x) b = phase x (rL σ b) := by
  have hinj : Function.Injective σ := fun i j h => by rw [← hσ i, ← hσ j, h]
  unfold phase
  refine (Fintype.sum_of_injective σ hinj _ _ (fun i hi => ?_) fun j => ?_).symm
  · have : σ (π i) ≠ i := fun h => hi ⟨_, h⟩
    rw [iL_apply, if_neg this]; simp
  · have h1 : iL π σ x (σ j) = x j := by rw [iL_apply, hσ, if_pos rfl]
    rw [h1, rL_apply]

theorem dualMaps (hσ : ∀ j, π (σ j) = j) (hL : 0 < L) (hL' : 0 < L') : DualMaps (gL π D L L') (sL π D L L') (iL π σ) (rL σ) where
  dual := gL_dual
  dual' := iL_dual hσ
  norm_ρ b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm b (σ j)
  norm_ι x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [iL_apply]
    split_ifs
    · exact norm_le_pi_norm x _
    · rw [norm_zero]; exact norm_nonneg _
  inj x x' h := by
    funext j
    have h1 := congrFun h j
    simp only [gL_iL hσ] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg (fun p : Pt => p.2.1) h1
    have h4 := congrArg (fun p : Pt => p.2.2) h1
    simp only at h2 h3 h4
    rw [h2] at h4
    have h5 := smul_right_injective Graf.V2 (div_pos hL hL').ne' (add_right_cancel h4)
    exact Prod.ext h2 (Prod.ext h3 h5)

end maps

/-! ### A Poincaré inequality -/

theorem poin_one {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : V → W} (hg : ContDiff ℝ 1 g) {e : V} {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ x, g x ≠ 0 → g (x + τ • e) = 0) {φ : V → ℝ} (hφc : Continuous φ) (hφi : Integrable φ) (hφ : ∀ x, ‖fderiv ℝ g x e‖ ≤ φ x) (hgi : Integrable g) :
    ∫ x, ‖g x‖ ≤ τ * ∫ x, φ x := by
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => (norm_nonneg _).trans (hφ x)
  have hpt : ∀ x, ‖g x‖ ≤ ∫ t in (0 : ℝ)..τ, φ (x + t • e) := fun x => by
    by_cases h0 : g x = 0
    · rw [h0, norm_zero]; exact intervalIntegral.integral_nonneg hτ fun t _ => hφ0 _
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (x + t • e)) (fderiv ℝ g (x + t • e) e) t := fun t => by
      have h1 := ((hg.differentiable (by norm_num)) (x + t • e)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => x + t • e) e t := by simpa using ((hasDerivAt_id t).smul_const e).const_add x
      exact h1.comp_hasDerivAt t h2
    have hc : Continuous fun t : ℝ => fderiv ℝ g (x + t • e) e := ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ) (fun t _ => hd t) (hc.intervalIntegrable _ _)
    rw [h x h0, zero_smul, add_zero, zero_sub] at h3
    rw [← norm_neg, ← h3]
    exact intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall fun t _ => hφ _) ((hφc.comp (by fun_prop)).intervalIntegrable _ _)
  set ν := (volume : Measure ℝ).restrict (Set.Ioc 0 τ) with hν
  have hF : Integrable (Function.uncurry fun (x : V) (t : ℝ) => φ (x + t • e)) (volume.prod ν) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun (x : V) (t : ℝ) => φ (x + t • e)) (volume.prod ν) := (hφc.comp (by fun_prop)).aestronglyMeasurable
    refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun t => hφi.comp_add_right (t • e), ?_⟩
    have h1 : (fun t : ℝ => ∫ x, ‖Function.uncurry (fun (x : V) (t : ℝ) => φ (x + t • e)) (x, t)‖) = fun _ => ∫ x, ‖φ x‖ := funext fun t =>
      integral_add_right_eq_self (fun x => ‖φ x‖) (t • e)
    rw [h1]
    exact integrable_const _
  have h2 : ∀ x, ∫ t in (0 : ℝ)..τ, φ (x + t • e) = ∫ t, φ (x + t • e) ∂ν := fun x => intervalIntegral.integral_of_le hτ
  calc ∫ x, ‖g x‖ ≤ ∫ x, ∫ t, φ (x + t • e) ∂ν := integral_mono hgi.norm hF.integral_prod_left fun x => (hpt x).trans (le_of_eq (h2 x))
    _ = ∫ t, (∫ x, φ (x + t • e)) ∂ν := integral_integral_swap hF
    _ = ∫ _t, (∫ x, φ x) ∂ν := integral_congr_ae (Eventually.of_forall fun t => integral_add_right_eq_self φ (t • e))
    _ = τ * ∫ x, φ x := by
      rw [integral_const, smul_eq_mul, hν]
      simp [Measure.real, hτ]

theorem complete_mult {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : ℕ) : CompleteSpace (ContinuousMultilinearMap ℝ (fun _ : Fin K => V) ℂ) := inferInstance

section sums
variable {n n' : ℕ} {π : Fin n' → Fin n} {σ : Fin n → Fin n'} {D : Fin n' → ℝ × ℝ} {L L' : ℝ} {F : (Fin n → Pt) → ℂ}

theorem psi_nonneg (Λ : (Fin n' → Pt) →L[ℝ] (Fin n → Pt)) (ι : (Fin n → Pt) →L[ℝ] (Fin n' → Pt)) (F : (Fin n → Pt) → ℂ) (K : ℕ) (x : Fin n → Pt) : 0 ≤ psi Λ ι F K x := norm_nonneg _

theorem psi_poin {Λ : (Fin n' → Pt) →L[ℝ] (Fin n → Pt)} {S : (Fin n → BPar) →L[ℝ] (Fin n' → BPar)} {ι : (Fin n → Pt) →L[ℝ] (Fin n' → Pt)} {ρ : (Fin n' → BPar) →L[ℝ] (Fin n → BPar)} (h : DualMaps Λ S ι ρ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) {e : Fin n → Pt} (he : ‖e‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) (hz : ∀ K x, psi Λ ι F K x ≠ 0 → psi Λ ι F K (x + τ • e) = 0) (K q : ℕ) :
    ∫ x, psi Λ ι F K x ≤ τ ^ q * ∫ x, psi Λ ι F (K + q) x := by
  have step : ∀ K, ∫ x, psi Λ ι F K x ≤ τ * ∫ x, psi Λ ι F (K + 1) x := fun K => by
    have hG : ContDiff ℝ (⊤ : ℕ∞) fun l => F (Λ l) := hF.comp Λ.contDiff
    have hG1 : ContDiff ℝ 1 (iteratedFDeriv ℝ K fun l => F (Λ l)) := hG.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)
    have := complete_mult (V := Fin n' → Pt) K
    refine poin_one (g := fun x => iteratedFDeriv ℝ K (fun l => F (Λ l)) (ι x)) (e := e) (hG1.comp ι.contDiff) hτ (fun x hx => ?_) (psi_continuous hF (K + 1)) (psi_integrable h hF hs (K + 1)) (fun x => ?_) ?_
    · exact norm_eq_zero.1 (hz K x (norm_ne_zero_iff.2 hx))
    · have h1 : fderiv ℝ (fun x => iteratedFDeriv ℝ K (fun l => F (Λ l)) (ι x)) x = (fderiv ℝ (iteratedFDeriv ℝ K fun l => F (Λ l)) (ι x)).comp ι :=
        (((hG1.differentiable (by norm_num)) (ι x)).hasFDerivAt.comp x ι.hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.comp_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_fderiv_iteratedFDeriv]
      exact mul_le_of_le_one_right (norm_nonneg _) ((h.norm_ι e).trans he)
    · have h2 := psi_integrable h hF hs K
      refine h2.mono' (((hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp ι.continuous).aestronglyMeasurable) (Eventually.of_forall fun x => le_rfl)
  induction q with
  | zero => simp
  | succ q ih =>
    refine ih.trans ?_
    calc τ ^ q * ∫ x, psi Λ ι F (K + q) x ≤ τ ^ q * (τ * ∫ x, psi Λ ι F (K + q + 1) x) := mul_le_mul_of_nonneg_left (step (K + q)) (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]; rfl

theorem pt_norm_le {p : Pt} {r : ℝ} (h1 : ‖p.1‖ ≤ r) (h2 : ‖p.2.1‖ ≤ r) (h3 : ‖p.2.2‖ ≤ r) : ‖p‖ ≤ r := by
  rw [Prod.norm_def, Prod.norm_def]; exact max_le h1 (max_le h2 h3)

/-- The constant in the comparison of the weights. -/
noncomputable def wC (R : ℝ) (q : ℕ) : ℝ := ((4 * R + 2) * (1 + 3 * R)) ^ q

/-- The weight. -/
noncomputable def wt (n q : ℕ) (x : Fin n → Pt) : ℝ := (1 + ‖x‖) ^ (-(q : ℝ))

theorem wt_cont (n q : ℕ) : Continuous (wt n q) := (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖))
theorem wt_nonneg (n q : ℕ) (x : Fin n → Pt) : 0 ≤ wt n q x := Real.rpow_nonneg (by positivity) _
theorem wt_le (n q : ℕ) (x : Fin n → Pt) : wt n q x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by simp)

theorem wt_psi_int {Λ : (Fin n' → Pt) →L[ℝ] (Fin n → Pt)} {S : (Fin n → BPar) →L[ℝ] (Fin n' → BPar)} {ι : (Fin n → Pt) →L[ℝ] (Fin n' → Pt)} {ρ : (Fin n' → BPar) →L[ℝ] (Fin n → BPar)} (h : DualMaps Λ S ι ρ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (q K : ℕ) : Integrable fun x => wt n q x * psi Λ ι F K x := by
  refine (psi_integrable h hF hs K).mono' ((wt_cont n q).mul (psi_continuous hF K)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg _ _ _) (psi_nonneg _ _ _ _ _))]
  exact mul_le_of_le_one_left (psi_nonneg _ _ _ _ _) (wt_le _ _ _)

/-- **The weights are for free**, whatever the displacements are. -/
theorem psi_weight (hσ : ∀ j, π (σ j) = j) (hL : 0 < L) (hLL : L ≤ L') (hL2 : L' ≤ 2 * L) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, F x ≠ 0 → ∀ j, ‖x j‖ ≤ R) (K q : ℕ) :
    ∫ x, psi (gL π D L L') (iL π σ) F K x ≤ wC R q * ((∫ x, wt n q x * psi (gL π D L L') (iL π σ) F K x) + ∫ x, wt n q x * psi (gL π D L L') (iL π σ) F (K + q) x) := by
  have hL' : 0 < L' := hL.trans_le hLL
  have hd := dualMaps (π := π) (σ := σ) (D := D) hσ hL hL'
  set ψ := psi (gL π D L L') (iL π σ) F with hψ
  have hψ0 : ∀ K x, 0 ≤ ψ K x := fun K x => norm_nonneg _
  have hwC : 0 ≤ wC R q := by unfold wC; positivity
  have hw : ∀ x : Fin n → Pt, wt n q x * (1 + ‖x‖) ^ q = 1 := fun x => by
    unfold wt
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  set v : Fin n → Graf.V2 := fun j => !₂[(D (σ j)).1, (D (σ j)).2] with hv
  set δ : Fin n → ℝ := fun j => ‖v j‖ / L with hδ
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by positivity
  -- the support
  have hclosed : ∀ x ∈ tsupport F, ∀ j, ‖x j‖ ≤ R := by
    have hc : IsClosed {x : Fin n → Pt | ∀ j, ‖x j‖ ≤ R} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const
    exact fun x hx => closure_minimal (fun x hx => hsupp x hx) hc hx
  have hsp : ∀ K x, ψ K x ≠ 0 → ∀ j, ‖(x j).1‖ ≤ R ∧ ‖(x j).2.1‖ ≤ R ∧ ‖(L / L') • (x j).2.2 + ((x j).1 / L') • v j‖ ≤ R := fun K x hx j => by
    have h1 := hclosed _ (psi_support hd hF K hx) j
    rw [gL_iL hσ] at h1
    have h2 := norm_fst_le ((x j).1, (x j).2.1, (L / L') • (x j).2.2 + ((x j).1 / L') • v j)
    have h3 := norm_snd_le ((x j).1, (x j).2.1, (L / L') • (x j).2.2 + ((x j).1 / L') • v j)
    have h4 := norm_fst_le ((x j).2.1, (L / L') • (x j).2.2 + ((x j).1 / L') • v j)
    have h5 := norm_snd_le ((x j).2.1, (L / L') • (x j).2.2 + ((x j).1 / L') • v j)
    exact ⟨h2.trans h1, (h4.trans h3).trans h1, (h5.trans h3).trans h1⟩
  have hk : ∀ K x, ψ K x ≠ 0 → ∀ j, ‖(x j).2.2‖ ≤ 2 * R + R * δ j := fun K x hx j => by
    obtain ⟨h1, -, h3⟩ := hsp K x hx j
    have e1 : (x j).2.2 = (L' / L) • (((L / L') • (x j).2.2 + ((x j).1 / L') • v j) - ((x j).1 / L') • v j) := by
      rw [add_sub_cancel_right, smul_smul, div_mul_div_cancel₀ hL.ne', div_self hL'.ne', one_smul]
    rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h4 : ‖((x j).1 / L') • v j‖ ≤ R / L' * ‖v j‖ := by
      rw [norm_smul, norm_div, Real.norm_of_nonneg hL'.le]; gcongr
    have h5 : L' / L ≤ 2 := by rw [div_le_iff₀ hL]; exact hL2
    calc L' / L * ‖_‖ ≤ L' / L * (R + R / L' * ‖v j‖) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add h3 h4)
      _ = L' / L * R + R * δ j := by rw [hδ]; field_simp
      _ ≤ 2 * R + R * δ j := by gcongr
  by_cases hcase : ∀ j, δ j ≤ 1
  · -- bounded displacements
    have h1 : ∀ x, ψ K x ≤ wC R q * (wt n q x * ψ K x) := fun x => by
      by_cases hx : ψ K x = 0
      · rw [hx, mul_zero, mul_zero]
      have h2 : ‖x‖ ≤ 3 * R := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        obtain ⟨a1, a2, -⟩ := hsp K x hx j
        have a3 := hk K x hx j
        have a4 := mul_le_mul_of_nonneg_left (hcase j) hR
        exact pt_norm_le (by linarith) (by linarith) (by linarith)
      have h3 : (1 + ‖x‖) ^ q ≤ wC R q := by
        unfold wC
        refine pow_le_pow_left₀ (by positivity) ?_ q
        nlinarith
      calc ψ K x = (wt n q x * (1 + ‖x‖) ^ q) * ψ K x := by rw [hw, one_mul]
        _ ≤ (wt n q x * wC R q) * ψ K x := by have := wt_nonneg n q x; have := hψ0 K x; gcongr
        _ = _ := by ring
    have h4 : 0 ≤ ∫ x, wt n q x * ψ (K + q) x := integral_nonneg fun x => mul_nonneg (wt_nonneg _ _ _) (hψ0 _ _)
    calc ∫ x, ψ K x ≤ ∫ x, wC R q * (wt n q x * ψ K x) := integral_mono (psi_integrable hd hF hs K) ((wt_psi_int hd hF hs q K).const_mul _) h1
      _ = wC R q * ∫ x, wt n q x * ψ K x := integral_const_mul _ _
      _ ≤ _ := by gcongr; linarith
  · -- a large displacement
    push Not at hcase
    obtain ⟨j₀, hj₀⟩ := hcase
    have : Nonempty (Fin n) := ⟨j₀⟩
    obtain ⟨j, hj⟩ := Finite.exists_max δ
    have hj1 : 1 < δ j := hj₀.trans_le (hj j₀)
    set τ := (4 * R + 2) / δ j with hτ
    have hτ0 : 0 ≤ τ := by positivity
    set e : Fin n → Pt := Pi.single j ((1 : ℝ), (0 : Graf.V2), (0 : Graf.V2)) with he
    have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases hi : i = j
      · subst hi
        rw [he, Pi.single_eq_same]
        exact pt_norm_le (by simp) (by simp) (by simp)
      · rw [he, Pi.single_eq_of_ne hi, norm_zero]; exact zero_le_one
    have hz : ∀ K x, ψ K x ≠ 0 → ψ K (x + τ • e) = 0 := fun K x hx => by
      by_contra hx'
      have h1 := (hsp K x hx j).2.2
      have h2 := (hsp K _ hx' j).2.2
      have e1 : (x + τ • e) j = ((x j).1 + τ, (x j).2.1, (x j).2.2) := by
        rw [Pi.add_apply, Pi.smul_apply, he, Pi.single_eq_same]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      rw [e1] at h2
      simp only at h2
      have e2 : (τ / L') • v j = ((L / L') • (x j).2.2 + (((x j).1 + τ) / L') • v j) - ((L / L') • (x j).2.2 + ((x j).1 / L') • v j) := by rw [add_div, add_smul]; abel
      have h3 : ‖(τ / L') • v j‖ ≤ 2 * R := by rw [e2]; exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
      have h4 : ‖v j‖ = δ j * L := by rw [hδ]; field_simp
      rw [h4] at h3
      have h5 : τ / L' * (δ j * L) = (4 * R + 2) * (L / L') := by rw [hτ]; field_simp
      have h6 : 1 / 2 ≤ L / L' := by rw [div_le_div_iff₀ (by norm_num) hL']; linarith
      rw [h5] at h3
      nlinarith
    have h1 := psi_poin hd hF hs he1 hτ0 hz K q
    have h2 : ∀ x, τ ^ q * ψ (K + q) x ≤ wC R q * (wt n q x * ψ (K + q) x) := fun x => by
      by_cases hx : ψ (K + q) x = 0
      · rw [hx, mul_zero, mul_zero, mul_zero]
      have h3 : ‖x‖ ≤ 3 * R * δ j := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        obtain ⟨a1, a2, -⟩ := hsp (K + q) x hx i
        have a3 := hk (K + q) x hx i
        have a4 := mul_le_mul_of_nonneg_left (hj i) hR
        have a5 : R ≤ R * δ j := le_mul_of_one_le_right hR hj1.le
        have a6 : 0 ≤ R * δ j := by positivity
        exact pt_norm_le (by linarith) (by linarith) (by linarith)
      have h4 : (τ * (1 + ‖x‖)) ^ q ≤ wC R q := by
        unfold wC
        refine pow_le_pow_left₀ (by positivity) ?_ q
        calc τ * (1 + ‖x‖) ≤ τ * (δ j * (1 + 3 * R)) := by gcongr; nlinarith
          _ = (4 * R + 2) * (1 + 3 * R) := by rw [hτ]; field_simp
      calc τ ^ q * ψ (K + q) x = (wt n q x * (1 + ‖x‖) ^ q) * (τ ^ q * ψ (K + q) x) := by rw [hw, one_mul]
        _ = wt n q x * (τ * (1 + ‖x‖)) ^ q * ψ (K + q) x := by rw [mul_pow]; ring
        _ ≤ wt n q x * wC R q * ψ (K + q) x := by have := wt_nonneg n q x; have := hψ0 (K + q) x; gcongr
        _ = _ := by ring
    have h5 : 0 ≤ ∫ x, wt n q x * ψ K x := integral_nonneg fun x => mul_nonneg (wt_nonneg _ _ _) (hψ0 _ _)
    calc ∫ x, ψ K x ≤ τ ^ q * ∫ x, ψ (K + q) x := h1
      _ = ∫ x, τ ^ q * ψ (K + q) x := (integral_const_mul _ _).symm
      _ ≤ ∫ x, wC R q * (wt n q x * ψ (K + q) x) := integral_mono ((psi_integrable hd hF hs (K + q)).const_mul _) ((wt_psi_int hd hF hs q (K + q)).const_mul _) h2
      _ = wC R q * ∫ x, wt n q x * ψ (K + q) x := integral_const_mul _ _
      _ ≤ _ := by gcongr; linarith

/-- **The sums of the moments** over a family of functions with different displacements. -/
theorem mom_sum (n n' M : ℕ) (R : ℝ) (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : Fin n' → Fin n), Function.Surjective π → ∀ (J : Type) (s : Finset J) (F : J → (Fin n → Pt) → ℂ) (D : J → Fin n' → ℝ × ℝ) (L L' : ℝ) (B : ℕ → ℝ), 0 < L → L ≤ L' → L' ≤ 2 * L →
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) → (∀ j x, F j x ≠ 0 → ∀ i, ‖x i‖ ≤ R) → (∀ N l, ∑ j ∈ s, ‖iteratedFDeriv ℝ N (fun l => F j (gL π (D j) L L' l)) l‖ ≤ B N) →
      ∑ j ∈ s, momF (F j) (sL π (D j) L L') M ≤ C * (B 0 + B (5 * n + 1) + B (M + (5 * n + 1)) + B (M + (5 * n + 1) + (5 * n + 1))) := by
  set q := 5 * n + 1 with hq
  set I := ∫ x, wt n q x with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => wt_nonneg _ _ _
  have hwi : Integrable (wt n q) := integrable_one_add_norm (by rw [Blk.finrank_pt, Fintype.card_fin, hq]; push_cast; linarith)
  have hmC := momC_nonneg n n' M
  have hwC : 0 ≤ wC R q := by unfold wC; positivity
  refine ⟨momC n n' M * (wC R q * I), by positivity, fun π hπ J s F D L L' B hL hLL hL2 hF hs hsupp hB => ?_⟩
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  have hσ' : ∀ j, π (σ j) = j := hσ
  have hL' : 0 < L' := hL.trans_le hLL
  have hd := fun j => dualMaps (π := π) (σ := σ) (D := D j) hσ' hL hL'
  set ψ := fun j => psi (gL π (D j) L L') (iL π σ) (F j) with hψ
  have hsum : ∀ N, ∑ j ∈ s, ∫ x, wt n q x * ψ j N x ≤ I * B N := fun N => by
    rw [← integral_finsetSum _ fun j _ => wt_psi_int (hd j) (hF j) (hs j) q N, hI, ← integral_mul_const]
    refine integral_mono (integrable_finsetSum _ fun j _ => wt_psi_int (hd j) (hF j) (hs j) q N) (hwi.mul_const _) fun x => ?_
    simp only
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB N (iL π σ x)) (wt_nonneg _ _ _)
  have h1 : ∀ j ∈ s, momF (F j) (sL π (D j) L L') M ≤ momC n n' M * (wC R q * (((∫ x, wt n q x * ψ j 0 x) + ∫ x, wt n q x * ψ j q x) + ((∫ x, wt n q x * ψ j (M + q) x) + ∫ x, wt n q x * ψ j (M + q + q) x))) := fun j _ => by
    refine (momF_le (hd j) (hF j) (hs j) M).trans (mul_le_mul_of_nonneg_left ?_ hmC)
    have a1 := psi_weight (D := D j) hσ' hL hLL hL2 (hF j) (hs j) hR (hsupp j) 0 q
    have a2 := psi_weight (D := D j) hσ' hL hLL hL2 (hF j) (hs j) hR (hsupp j) (M + q) q
    rw [zero_add] at a1
    rw [mul_add]
    exact add_le_add a1 a2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc _ ≤ momC n n' M * (wC R q * ((I * B 0 + I * B q) + (I * B (M + q) + I * B (M + q + q)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hwC) hmC
        exact add_le_add (add_le_add (hsum 0) (hsum q)) (add_le_add (hsum _) (hsum _))
    _ = _ := by ring

end sums

end IsingCompleteness.Merge
