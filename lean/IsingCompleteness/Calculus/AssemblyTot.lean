-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblySym

/-!
# Symbols that are functions on every component

The symbol of the identity, and the functions of the total energies and momenta of the factors.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators Topology SchwartzMap FourierTransform
open Filter MeasureTheory

/-! ### Diagonal symbols -/

section diag
variable {P : CalcParam} {I : Idx} {f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ}

theorem diag_pos {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : o = t ∧ Function.Surjective o) : Sym.diag f w w n o t = f w n o := by
  obtain ⟨h1, h2⟩ := h
  subst h1
  funext l
  unfold Sym.diag
  simp [h2]

theorem diag_neg {w : I.W} {n : ℕ} {o t : Fin n → I.ι w} (h : ¬(o = t ∧ Function.Surjective o)) : Sym.diag f w w n o t = fun _ => 0 := by
  funext l
  unfold Sym.diag
  simp only [dite_true]
  exact ite_eq_right h

theorem diag_ne {w z : I.W} (h : w ≠ z) {n : ℕ} (o : Fin n → I.ι w) (t : Fin n → I.ι z) : Sym.diag f w z n o t = fun _ => 0 := by
  funext l
  unfold Sym.diag
  simp [h]

theorem symDeriv_zero_fun (L : ℝ) (N : ℕ) {n : ℕ} (l : Fin n → Pt) : symDeriv L N (fun _ : Fin n → Pt => (0 : ℂ)) l = 0 := by
  unfold symDeriv
  have h : iteratedFDeriv ℝ N (fun _ : Fin n → Pt => (0 : ℂ)) = 0 := iteratedFDeriv_fun_zero
  rw [h]; simp

/-- **Functions on every component are symbols**, if they are smooth, symmetric, and additive in close points. -/
theorem isSym_diag {K : ℕ → ℝ} {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (h0 : ∀ N : ℕ, 0 ≤ K N * A * L ^ (P.δ * N)) (hperm : ∀ w n (π : Equiv.Perm (Fin n)) o l, f w n (o ∘ π) (l ∘ π) = f w n o l)
    (hsm : ∀ w n o, ContDiffOn ℝ (⊤ : ℕ∞) (f w n o) {l | Room P.m P.Y (1 / 6) l}) (hb : ∀ (N : ℕ) w n o l, Room P.m P.Y (1 / 6) l → symDeriv L N (f w n o) l ≤ K N * A * L ^ (P.δ * N))
    (hmerge : ∀ w n n' (π : Fin n → Fin n') (o : Fin n' → I.ι w) l l', Function.Surjective π → MergedPts π l l' → f w n (o ∘ π) l = f w n' o l') : IsSym P K L A (Sym.diag f) where
  scale_pos := hL
  amp := hA
  perm w z n π o t l := by
    by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · rw [diag_pos h, diag_pos ⟨congrArg (fun g => g ∘ π) h.1, h.2.comp π.surjective⟩, hperm]
      · rw [diag_neg h, diag_neg fun h' => h ⟨π.surjective.injective_comp_right h'.1, h'.2.of_comp⟩]
    · rw [diag_ne hw, diag_ne hw]
  smooth w z n o t := by
    by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · rw [diag_pos h]; exact hsm w n o
      · rw [diag_neg h]; exact contDiffOn_const
    · rw [diag_ne hw]; exact contDiffOn_const
  row N w n o l hl s := by
    classical
    have h1 : ∀ z ∈ s, z ≠ w → ∑ t, symDeriv L N (Sym.diag f w z n o t) l = 0 := fun z _ hz => Finset.sum_eq_zero fun t _ => by rw [diag_ne (Ne.symm hz), symDeriv_zero_fun]
    by_cases hw : w ∈ s
    · rw [Finset.sum_eq_single w h1 fun h => absurd hw h]
      by_cases ho : Function.Surjective o
      · rw [Finset.sum_eq_single o (fun t _ ht => by rw [diag_neg fun h => ht h.1.symm, symDeriv_zero_fun]) fun h => absurd (Finset.mem_univ _) h, diag_pos ⟨rfl, ho⟩]
        exact hb N w n o l hl
      · exact (Finset.sum_eq_zero fun t _ => by rw [diag_neg fun h => ho h.2, symDeriv_zero_fun]).trans_le (h0 N)
    · exact (Finset.sum_eq_zero fun z hz => h1 z hz fun h => hw (h ▸ hz)).trans_le (h0 N)
  col N z n t l hl s := by
    classical
    have h1 : ∀ w ∈ s, w ≠ z → ∑ o, symDeriv L N (Sym.diag f w z n o t) l = 0 := fun w _ hw => Finset.sum_eq_zero fun o _ => by rw [diag_ne hw, symDeriv_zero_fun]
    by_cases hz : z ∈ s
    · rw [Finset.sum_eq_single z h1 fun h => absurd hz h]
      by_cases ho : Function.Surjective t
      · rw [Finset.sum_eq_single t (fun o _ ht => by rw [diag_neg fun h => ht h.1, symDeriv_zero_fun]) fun h => absurd (Finset.mem_univ _) h, diag_pos ⟨rfl, ho⟩]
        exact hb N z n t l hl
      · exact (Finset.sum_eq_zero fun o _ => by rw [diag_neg fun h => ho (by rw [← h.1]; exact h.2), symDeriv_zero_fun]).trans_le (h0 N)
    · exact (Finset.sum_eq_zero fun w hw => h1 w hw fun h => hz (h ▸ hw)).trans_le (h0 N)
  merge w z n n' π o t l l' hπ hm hl _ := by
    by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · rw [diag_pos h, diag_pos ⟨congrArg (fun g => g ∘ π) h.1, h.2.comp hπ⟩, hmerge w n n' π o l l' hπ hm]
      · rw [diag_neg h, diag_neg fun h' => h ⟨hπ.injective_comp_right h'.1, h'.2.of_comp⟩]
    · rw [diag_ne hw, diag_ne hw]
  occupied w z n o t l hne := by
    by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · exact ⟨h.2, h.1 ▸ h.2⟩
      · rw [diag_neg h] at hne; exact absurd rfl hne
    · rw [diag_ne hw] at hne; exact absurd rfl hne
  sep w z n o t l hl hne c c' hcc := by
    by_cases hw : w = z
    · subst hw
      by_cases h : o = t ∧ Function.Surjective o
      · rw [h.1] at hcc; exact absurd Iff.rfl hcc
      · rw [diag_neg h] at hne; exact absurd rfl hne
    · rw [diag_ne hw] at hne; exact absurd rfl hne

/-- The symbol of the identity. -/
theorem isSym_one {L : ℝ} (hL : 1 ≤ L) (I : Idx) : IsSym P (fun _ => 1) L 1 (Sym.diag (I := I) fun _ _ _ _ => 1) := by
  have h1 : ∀ N : ℕ, 1 ≤ (1 : ℝ) * 1 * L ^ (P.δ * N) := fun N => by
    rw [one_mul, one_mul]
    exact Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
  refine isSym_diag (by linarith) zero_le_one (fun N => zero_le_one.trans (h1 N)) (fun _ _ _ _ _ => rfl) (fun _ _ _ => contDiffOn_const) (fun N w n o l _ => ?_) fun _ _ _ _ _ _ _ _ _ => rfl
  refine le_trans ?_ (h1 N)
  rcases N with - | N
  · rw [symDeriv_zero']; simp
  · unfold symDeriv
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero N)]; simp

end diag

/-! ### Functions of the total energies and momenta -/

/-- The phase of the translation `b` at the energy and momentum `x`. -/
def ph (E : ℝ) (p : Graf.V2) (b : Vec3) : ℝ := E * b.2.2 - p 0 * b.1 - p 1 * b.2.1

theorem ph_sum {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (σ : Fin n → X) (l : Fin n → Pt) (b : X → Vec3) :
    ∑ j, ph (∑ c with σ c = j, (l c).1) (∑ c with σ c = j, (l c).2.1) (b j) = ∑ c, ph (l c).1 (l c).2.1 (b (σ c)) := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := σ) (f := fun c => ph (l c).1 (l c).2.1 (b (σ c)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e0 : ∀ i : Fin 2, (∑ c with σ c = j, (l c).2.1) i = ∑ c with σ c = j, (l c).2.1 i := fun i => map_sum (EuclideanSpace.proj (𝕜 := ℝ) i : Graf.V2 →L[ℝ] ℝ) _ _
  have e1 : ∑ c with σ c = j, ph (l c).1 (l c).2.1 (b (σ c)) = ∑ c with σ c = j, ph (l c).1 (l c).2.1 (b j) := Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [e1]
  unfold ph
  rw [e0, e0, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- The phase as a bilinear map. -/
noncomputable def phL {k n : ℕ} (κ : Fin n → Fin k) : (Fin k → Vec3) →L[ℝ] (Fin n → Pt) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : ((Fin n → Pt) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Fin n → Pt) →L[ℝ] ℝ)).toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun (a : Fin k → Vec3) (l : Fin n → Pt) => ∑ c, ph (l c).1 (l c).2.1 (a (κ c)))
      (fun a a' l => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by unfold ph; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring)
      (fun r a l => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => by unfold ph; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun a l l' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by unfold ph; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
      (fun r a l => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => by unfold ph; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring)))

theorem phL_apply {k n : ℕ} (κ : Fin n → Fin k) (a : Fin k → Vec3) (l : Fin n → Pt) : phL κ a l = ∑ c, ph (l c).1 (l c).2.1 (a (κ c)) := rfl

/-- The function of the energies and momenta, for the names `κ` of the factors. -/
noncomputable def totG {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) {n : ℕ} (κ : Fin n → Fin k) (l : Fin n → Pt) : ℂ := ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ c, ph (l c).1 (l c).2.1 (a (κ c)) : ℝ) : ℂ))

theorem totG_eq {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) {n : ℕ} (κ : Fin n → Fin k) : totG h κ = VectorFourier.fourierIntegral 𝐞 volume (-(2 * Real.pi)⁻¹ • phL κ).toLinearMap₁₂ h := by
  funext l
  unfold totG VectorFourier.fourierIntegral
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have e : -((-(2 * Real.pi)⁻¹ • phL κ).toLinearMap₁₂ a l) = (2 * Real.pi)⁻¹ * ∑ c, ph (l c).1 (l c).2.1 (a (κ c)) := by
    change -(-(2 * Real.pi)⁻¹ * phL κ a l) = _
    rw [phL_apply]; ring
  simp only [e, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have hp : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∑ c, ph (l c).1 (l c).2.1 (a (κ c))) = ∑ c, ph (l c).1 (l c).2.1 (a (κ c)) := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hp, mul_comm]

/-- The function is smooth with bounded derivatives. -/
theorem totG_smooth {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) {n : ℕ} (κ : Fin n → Fin k) : ContDiff ℝ (⊤ : ℕ∞) (totG h κ) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ l, ‖iteratedFDeriv ℝ N (totG h κ) l‖ ≤ C := by
  have hHaar : (volume : Measure (Fin k → Vec3)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : Fin k => (volume : Measure Vec3)
  have hi : ∀ j : ℕ, (j : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (fun v : Fin k → Vec3 => ‖v‖ ^ j * ‖h v‖) volume := fun j _ => h.integrable_pow_mul volume j
  have hm : AEStronglyMeasurable (h : (Fin k → Vec3) → ℂ) volume := h.continuous.aestronglyMeasurable
  rw [totG_eq]
  refine ⟨VectorFourier.contDiff_fourierIntegral _ hi, fun N => ⟨∫ v, ‖VectorFourier.fourierPowSMulRight (-(2 * Real.pi)⁻¹ • phL κ) h v N‖, fun l => ?_⟩⟩
  rw [VectorFourier.iteratedFDeriv_fourierIntegral (N := ⊤) _ hi hm le_top]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- **Functions of the total energies and momenta are symbols.** -/
theorem tot_sym (P : CalcParam) {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) : ∃ K : ℕ → ℝ, ∀ L : ℝ, 1 ≤ L → ∀ (I : Idx) (e : ∀ w, I.ι w ≃ Fin k), IsSym P K L 1 (Sym.diag (I := I) fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 -
    (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) := by
  choose C hC using fun (N n : ℕ) (κ : Fin n → Fin k) => (totG_smooth h κ).2 N
  set K : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (P.n₀ + 1), ∑ κ : Fin n → Fin k, |C N n κ| with hK
  have hK0 : ∀ N, 0 ≤ K N := fun N => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, fun L hL I e => ?_⟩
  have hL0 : 0 < L := by linarith
  have hf : (fun (w : I.W) (n : ℕ) (o : Fin n → I.ι w) (l : Fin n → Pt) => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 -
      (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) = fun w n o => totG h (e w ∘ o) := by
    funext w n o l
    unfold totG
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have h1 : ∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) = ∑ c, ph (l c).1 (l c).2.1 (a ((e w ∘ o) c)) := ph_sum o l fun i => a (e w i)
    simp only [h1]
  rw [hf]
  have h1 : ∀ N : ℕ, 1 ≤ L ^ (P.δ * N) := fun N => Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
  refine isSym_diag hL0 zero_le_one (fun N => by have := h1 N; have := hK0 N; positivity) (fun w n π o l => ?_) (fun w n o => (totG_smooth h _).1.contDiffOn) (fun N w n o l hl => ?_) fun w n n' π o l l' hπ hm => ?_
  · unfold totG
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have h2 : ∑ c, ph ((l ∘ π) c).1 ((l ∘ π) c).2.1 (a ((e w ∘ o ∘ π) c)) = ∑ c, ph (l c).1 (l c).2.1 (a ((e w ∘ o) c)) := Equiv.sum_comp π fun c => ph (l c).1 (l c).2.1 (a ((e w ∘ o) c))
    simp only [h2]
  · have hn : n ≤ P.n₀ := card_of_room hl
    rw [symDeriv_sc hL0]
    have h2 : (fun u : Fin n → Pt => totG h (e w ∘ o) (sc L u)) = totG h (e w ∘ o) := rfl
    rw [h2, mul_one]
    calc _ ≤ |C N n (e w ∘ o)| := (hC N n (e w ∘ o) _).trans (le_abs_self _)
      _ ≤ ∑ κ : Fin n → Fin k, |C N n κ| := Finset.single_le_sum (f := fun κ => |C N n κ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      _ ≤ K N := Finset.single_le_sum (f := fun n => ∑ κ : Fin n → Fin k, |C N n κ|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      _ ≤ K N * L ^ (P.δ * N) := le_mul_of_one_le_right (hK0 N) (h1 N)
  · unfold totG
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have h2 : ∑ c, ph (l c).1 (l c).2.1 (a ((e w ∘ o ∘ π) c)) = ∑ j, ph (l' j).1 (l' j).2.1 (a ((e w ∘ o) j)) := by
      have h3 := ph_sum π l fun j => a ((e w ∘ o) j)
      exact h3.symm.trans (Finset.sum_congr rfl fun j _ => by rw [(hm j).1, (hm j).2.1])
    simp only [h2]

/-- The operators that the symbols of the totals give are bounded. -/
theorem tot_bd {S : ScalingSequence} {T : ScalingLimit S} {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) {I : Idx} (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (hD : ∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) (x : T.Fam I) :
    ‖D x‖ ≤ (∫ a, ‖h a‖) * ‖x‖ := by
  have hHaar : (volume : Measure (Fin k → Vec3)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : Fin k => (volume : Measure Vec3)
  have hb : 0 ≤ ∫ a, ‖h a‖ := integral_nonneg fun _ => norm_nonneg _
  refine norm_le_of_sqLe (((sqLe_norm x).smul hb).mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)
  rw [hD]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [norm_smul]
  rw [HT.norm_map_of_isometry _ fun _ => T.U_norm _]

end IsingCompleteness.Asm
