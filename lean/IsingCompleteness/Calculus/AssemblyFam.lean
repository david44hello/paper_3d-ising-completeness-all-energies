-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyGrid

/-!
# Families

Square sums over the components, operators that act in every component, and the definition of a state in terms of square sums.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Square sums -/

/-- The square sum of the numbers `f w` is at most `a²`. -/
def SqLe {W : Type} (f : W → ℝ) (a : ℝ) : Prop := 0 ≤ a ∧ ∀ s : Finset W, ∑ w ∈ s, f w ^ 2 ≤ a ^ 2

section sq
variable {W : Type} {f g : W → ℝ} {a b : ℝ}

theorem SqLe.mono (h : SqLe f a) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ f w) (hab : a ≤ b) : SqLe g b :=
  ⟨h.1.trans hab, fun s => (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (hg w).1 (hg w).2 2).trans ((h.2 s).trans (pow_le_pow_left₀ h.1 hab 2))⟩

theorem SqLe.add (hf : SqLe f a) (hg : SqLe g b) : SqLe (fun w => f w + g w) (a + b) := by
  refine ⟨add_nonneg hf.1 hg.1, fun s => ?_⟩
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h2 : ∑ w ∈ s, f w * g w ≤ a * b := by
    refine le_of_sq_le_sq (h1.trans ?_) (mul_nonneg hf.1 hg.1)
    rw [mul_pow]
    exact mul_le_mul (hf.2 s) (hg.2 s) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have e : ∑ w ∈ s, (f w + g w) ^ 2 = ∑ w ∈ s, f w ^ 2 + 2 * ∑ w ∈ s, f w * g w + ∑ w ∈ s, g w ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e]
  nlinarith [hf.2 s, hg.2 s]

theorem SqLe.smul (hf : SqLe f a) {c : ℝ} (hc : 0 ≤ c) : SqLe (fun w => c * f w) (c * a) := by
  refine ⟨mul_nonneg hc hf.1, fun s => ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.2 s) (sq_nonneg c)

theorem SqLe.zero (ha : 0 ≤ a) : SqLe (fun _ : W => 0) a := ⟨ha, fun s => by simpa using sq_nonneg a⟩

variable {E : W → Type} [∀ w, NormedAddCommGroup (E w)]

theorem two_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num

theorem sqLe_norm (v : lp E 2) : SqLe (fun w => ‖v w‖) ‖v‖ := by
  refine ⟨norm_nonneg v, fun s => ?_⟩
  have h := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal) v s
  simpa only [two_toReal, Real.rpow_natCast] using h

theorem norm_le_of_sqLe {v : lp E 2} (h : SqLe (fun w => ‖v w‖) a) : ‖v‖ ≤ a := by
  refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal) h.1 fun s => ?_
  simpa only [two_toReal, Real.rpow_natCast] using h.2 s

theorem exists_fam (x : ∀ w, E w) (h : SqLe (fun w => ‖x w‖) a) : ∃ u : lp E 2, ∀ w, u w = x w := by
  have h1 : Memℓp x 2 := memℓp_gen' (C := a ^ 2) fun s => by simpa only [two_toReal, Real.rpow_natCast] using h.2 s
  exact ⟨⟨x, h1⟩, fun _ => rfl⟩

theorem sqLe_iff_tsum (hf : ∀ w, 0 ≤ f w) (ha : 0 ≤ a) : SqLe f a ↔ (Summable fun w => f w ^ 2) ∧ ∑' w, f w ^ 2 ≤ a ^ 2 := by
  constructor
  · intro h
    have h1 : Summable fun w => f w ^ 2 := summable_of_sum_le (fun w => sq_nonneg _) h.2
    exact ⟨h1, h1.tsum_le_of_sum_le h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ha, fun s => (h1.sum_le_tsum s fun w _ => sq_nonneg _).trans h2⟩

end sq

/-! ### Operators in every component -/

section fam
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {I : Idx}

theorem exists_famMap (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ w x, ‖A w x‖ ≤ C * ‖x‖) :
    ∃ B : T.Fam I →L[ℂ] T.Fam I, (∀ v w, B v w = A w (v w)) := by
  have hs : ∀ v : T.Fam I, SqLe (fun w => ‖A w (v w)‖) (C * ‖v‖) := fun v => ((sqLe_norm v).smul hC).mono (fun w => ⟨norm_nonneg _, h w _⟩) le_rfl
  choose u hu using fun v => exists_fam (fun w => A w (v w)) (hs v)
  let B₀ : T.Fam I →ₗ[ℂ] T.Fam I :=
    { toFun := u
      map_add' := fun v v' => lp.ext (funext fun w => by rw [hu, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, hu, hu, map_add])
      map_smul' := fun c v => lp.ext (funext fun w => by rw [hu, lp.coeFn_smul, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hu, map_smul]) }
  refine ⟨B₀.mkContinuous C fun v => norm_le_of_sqLe ((hs v).mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl), fun v w => hu v w⟩
  change ‖u v w‖ ≤ _
  rw [hu]

theorem famMap_ap (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ w x, ‖A w x‖ ≤ C * ‖x‖) (v : T.Fam I) (w : I.W) : famMap T A v w = A w (v w) := by
  classical
  have he := exists_famMap A hC h
  unfold famMap
  rw [dite_eq_left he]
  exact he.choose_spec v w

theorem famMap_norm_le (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ w x, ‖A w x‖ ≤ C * ‖x‖) (v : T.Fam I) : ‖famMap T A v‖ ≤ C * ‖v‖ :=
  norm_le_of_sqLe (((sqLe_norm v).smul hC).mono (fun w => ⟨norm_nonneg _, by rw [famMap_ap A hC h]; exact h w _⟩) le_rfl)

/-! ### States -/

variable (Em : T.Embedding ω)

/-- The definition of a state in terms of square sums. -/
theorem isState_iff {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} : IsState Em c L Y' q B v ↔ (∀ w, T.Occupied (v w)) ∧
    (∃ u : T.Fam I, (∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic Y') (u w)) ∧ SqLe (fun w => ‖v w - u w‖) (q * Real.exp (-(c * L ^ (1 / 20 : ℝ))))) ∧
      SqLe (fun w => ‖v w‖) q ∧ SqLe (fun w => out (B w) (Em.emb _ (v w))) (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
  constructor
  · intro h
    have hq : 0 ≤ q := (norm_nonneg v).trans h.norm
    obtain ⟨u, hu, hvu⟩ := h.energy
    refine ⟨h.occupied, ⟨u, hu, (sqLe_norm (v - u)).mono (fun w => ⟨norm_nonneg _, ?_⟩) hvu⟩, (sqLe_norm v).mono (fun w => ⟨norm_nonneg _, le_rfl⟩) h.norm,
      (sqLe_iff_tsum (fun w => out_nonneg _ _) (by positivity)).2 ⟨h.summable, h.tail⟩⟩
    rw [lp.coeFn_sub, Pi.sub_apply]
  · rintro ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩
    have h5 := (sqLe_iff_tsum (fun w => out_nonneg _ _) h4.1).1 h4
    refine ⟨h1, ⟨u, hu, norm_le_of_sqLe (hvu.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)⟩, norm_le_of_sqLe h3, h5.1, h5.2⟩
    rw [lp.coeFn_sub, Pi.sub_apply]

theorem EnergiesIn.mono' {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {s s' : Set ℝ} {f : X} (h : EnergiesIn A s f) (hs : s ⊆ s') :
    EnergiesIn A s' f := fun g hg h0 => h g hg fun E hE => h0 E (hs hE)

theorem _root_.IsingCompleteness.IsState.mono {Em : T.Embedding ω} {c c' L Y₁ Y₂ q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y₁ q B v) (hL : 0 ≤ L) (hc : c' ≤ c) (hY : Y₁ ≤ Y₂) (hq : q ≤ q') (hB : ∀ w, B w ⊆ B' w) :
    IsState Em c' L Y₂ q' B' v := by
  rw [isState_iff] at h ⊢
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := h
  have hq0 := h3.1
  have he : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
    refine mul_le_mul hq (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hq0.trans hq)
    have : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
    nlinarith
  exact ⟨h1, ⟨u, fun w => EnergiesIn.mono' (hu w) (Set.Iic_subset_Iic.2 hY), hvu.mono (fun w => ⟨norm_nonneg _, le_rfl⟩) he⟩, h3.mono (fun w => ⟨norm_nonneg _, le_rfl⟩) hq,
    h4.mono (fun w => ⟨out_nonneg _ _, out_mono (hB w) _⟩) he⟩

/-- The zero vector is a state of every size. -/
theorem isState_zero {c L Y' q : ℝ} (hq : 0 ≤ q) (B : Reg I) : IsState Em c L Y' q B 0 := by
  rw [isState_iff]
  have e1 : ∀ w, (0 : T.Fam I) w = 0 := fun w => rfl
  refine ⟨fun w => by rw [e1]; exact map_zero _, ⟨0, fun w g _ _ => by rw [e1]; exact map_zero _, ?_⟩, ?_, ?_⟩
  · exact (SqLe.zero (by positivity)).mono (fun w => ⟨norm_nonneg _, by rw [e1, sub_zero, norm_zero]⟩) le_rfl
  · exact (SqLe.zero hq).mono (fun w => ⟨norm_nonneg _, by rw [e1, norm_zero]⟩) le_rfl
  · exact (SqLe.zero (by positivity)).mono (fun w => ⟨out_nonneg _ _, by rw [e1, map_zero]; unfold out; rw [map_zero, sub_zero, norm_zero]⟩) le_rfl

/-- The sum of two states. -/
theorem _root_.IsingCompleteness.IsState.add {Em : T.Embedding ω} {c L Y' q q' : ℝ} {B : Reg I} {v v' : T.Fam I} (h : IsState Em c L Y' q B v) (h' : IsState Em c L Y' q' B v') : IsState Em c L Y' (q + q') B (v + v') := by
  rw [isState_iff] at h h' ⊢
  obtain ⟨h1, ⟨u, hu, hvu⟩, h3, h4⟩ := h
  obtain ⟨h1', ⟨u', hu', hvu'⟩, h3', h4'⟩ := h'
  have e1 : ∀ (x y : T.Fam I) w, (x + y) w = x w + y w := fun x y w => rfl
  rw [add_mul]
  refine ⟨fun w => ?_, ⟨u + u', fun w g hg h0 => ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; change T.occ _ = _; rw [map_add, show T.occ (v w) = v w from h1 w, show T.occ (v' w) = v' w from h1' w]
  · rw [e1, map_add, hu w g hg h0, hu' w g hg h0, add_zero]
  · exact (hvu.add hvu').mono (fun w => ⟨norm_nonneg _, by rw [e1, e1, add_sub_add_comm]; exact norm_add_le _ _⟩) le_rfl
  · exact (h3.add h3').mono (fun w => ⟨norm_nonneg _, by rw [e1]; exact norm_add_le _ _⟩) le_rfl
  · exact (h4.add h4').mono (fun w => ⟨out_nonneg _ _, by rw [e1, map_add]; exact out_add _ _ _⟩) le_rfl

/-- A finite sum of states. -/
theorem isState_sum {c L Y' q : ℝ} (hq : 0 ≤ q) {B : Reg I} (n : ℕ) (u : ℕ → T.Fam I) (h : ∀ j < n, IsState Em c L Y' q B (u j)) : IsState Em c L Y' (n * q) B (∑ j ∈ Finset.range n, u j) := by
  induction n with
  | zero => simpa using isState_zero Em (c := c) (L := L) (Y' := Y') (q := (0 : ℕ) * q) (by simp) B
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := (ih fun j hj => h j (by omega)).add (h n (by omega))
    convert this using 1
    push_cast; ring

end fam

end IsingCompleteness.Asm
