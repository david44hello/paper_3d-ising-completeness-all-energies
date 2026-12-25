-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialRF
public import IsingCompleteness.Slow.Split

/-!
# Quadratic forms of functions that do not see the factors

1. States: larger regions, smaller rates, and the evolution in time as an isometry.
2. The form `qf L B f x = Re ⟨x, Op_L(f) x⟩`: bounds, linearity, positivity, change of the scale, and one step in time.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

/-! ### Conditional expectations on the ultraproduct -/

section
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

theorem eb_bdd (B : Set (ι × Plane)) : Ultra.OpBdd fun k => S.EB k B := ⟨1, fun k => norm_EB_le S k B⟩

theorem ke_comp {A B : Set (ι × Plane)} (h : A ⊆ B) (x : S.KK ω ι) : S.KE ω B (S.KE ω A x) = S.KE ω A x := by
  have h2 : (S.KE ω B).comp (S.KE ω A) = S.KE ω A := by
    refine (Ultra.map_comp _ _ (eb_bdd B) (eb_bdd A)).trans ?_
    exact congrArg (Ultra.map ω) (funext fun k => (EB_comp_of_subset S k A B h).2)
  exact congrArg (fun T : S.KK ω ι →L[ℂ] S.KK ω ι => T x) h2

theorem ke_inner (B : Set (ι × Plane)) (x y : S.KK ω ι) : ⟪S.KE ω B x, y⟫_ℂ = ⟪x, S.KE ω B y⟫_ℂ := by
  have h1 : ContinuousLinearMap.adjoint (S.KE ω B) = S.KE ω B := by
    refine (Ultra.adjoint_map _ (eb_bdd B)).trans ?_
    exact congrArg (Ultra.map ω) (funext fun k => (EB_isSelfAdjoint S k B).adjoint_eq)
  rw [← ContinuousLinearMap.adjoint_inner_left, h1]

theorem ke_tail_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (x : S.KK ω ι) : ‖x - S.KE ω B x‖ ≤ ‖x - S.KE ω A x‖ := by
  set z := x - S.KE ω A x with hz
  have h1 : x - S.KE ω B x = z - S.KE ω B z := by rw [hz, map_sub, ke_comp h]; abel
  rw [h1]
  have h2 : ⟪S.KE ω B z, z - S.KE ω B z⟫_ℂ = 0 := by rw [inner_sub_right, ← ke_inner, ke_comp (subset_refl B) z, sub_self]
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2
  rw [add_sub_cancel] at h3
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 (by nlinarith [mul_self_nonneg ‖S.KE ω B z‖])

end

/-! ### The evolution in time -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {I : Idx}

theorem famMap_apply (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) (hA : ∀ w x, ‖A w x‖ ≤ ‖x‖) (v : T.Fam I) (w : I.W) : famMap T A v w = A w (v w) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hs : ∀ v : T.Fam I, Summable fun w => ‖A w (v w)‖ ^ (2 : ENNReal).toReal := fun v =>
    (((lp.memℓp v).summable hp).of_nonneg_of_le (fun w => by positivity) fun w => Real.rpow_le_rpow (norm_nonneg _) (hA w _) hp.le)
  let Λ : T.Fam I →ₗ[ℂ] T.Fam I :=
    { toFun := fun v => ⟨fun w => A w (v w), memℓp_gen (hs v)⟩
      map_add' := fun x y => lp.ext (funext fun w => (A w).map_add _ _)
      map_smul' := fun c x => lp.ext (funext fun w => (A w).map_smul _ _) }
  have hb : ∀ v, ‖Λ v‖ ≤ 1 * ‖v‖ := fun v => by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le hp (norm_nonneg _) ?_
    rw [lp.norm_rpow_eq_tsum hp v]
    exact (hs v).tsum_le_tsum (fun w => Real.rpow_le_rpow (norm_nonneg _) (hA w _) hp.le) ((lp.memℓp v).summable hp)
  have hex : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := ⟨Λ.mkContinuous 1 hb, fun v w => rfl⟩
  unfold famMap
  rw [dite_eq_left hex]
  exact hex.choose_spec v w

theorem evol_norm {ι : Type} [Fintype ι] (t : ℝ) (x : T.HH ι) : ‖T.evol t x‖ = ‖x‖ := HT.norm_map_of_isometry _ (fun _ => T.U_norm _) x

theorem evolF_apply (t : ℝ) (v : T.Fam I) (w : I.W) : T.evolF I t v w = T.evol t (v w) := famMap_apply _ (fun _ x => (evol_norm t x).le) v w

theorem evolF_norm (t : ℝ) (v : T.Fam I) : ‖T.evolF I t v‖ = ‖v‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  simp only [evolF_apply, evol_norm]

theorem evol_add {ι : Type} [Fintype ι] (s t : ℝ) (x : T.HH ι) : T.evol (s + t) x = T.evol s (T.evol t x) := by
  have h1 : (T.evol s : T.HH ι →L[ℂ] T.HH ι).comp (T.evol t) = T.evol (s + t) := by
    refine (HT.map_comp _ _).trans ?_
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => ?_)
    change T.U (0, 0, -s) (T.U (0, 0, -t) x) = _
    rw [← T.U_add]
    congr 2
    ext <;> simp [add_comm]
  rw [← h1]
  rfl

theorem evolF_add (s t : ℝ) (v : T.Fam I) : T.evolF I (s + t) v = T.evolF I s (T.evolF I t v) :=
  lp.ext (funext fun w => by rw [evolF_apply, evolF_apply, evolF_apply, evol_add])

theorem evolF_inner (t : ℝ) (u v : T.Fam I) : ⟪T.evolF I t u, T.evolF I t v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.evolF I t)).1 (evolF_norm t) u v

open Classical in
theorem evolF_continuous (u : T.Fam Idx.one) : Continuous fun s : ℝ => T.evolF Idx.one s u := by
  let w₀ : Idx.one.W := ()
  have h1 : ∀ s, T.evolF Idx.one s u = T.famSingle Idx.one w₀ (T.evol s (u w₀)) := fun s => by
    refine lp.ext (funext fun w => ?_)
    obtain rfl : w = w₀ := rfl
    rw [evolF_apply]
    exact (lp.single_apply_self (E := fun w : Idx.one.W => T.HH (Idx.one.ι w)) 2 w₀ _).symm
  simp only [h1]
  refine (T.famSingle Idx.one w₀).continuous.comp ?_
  exact HT.continuous_map_apply (fun _ s => T.U (0, 0, -s)) 1 (fun _ s => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul, T.U_norm]) (fun _ x => (T.U_cont x).comp (by fun_prop)) (u w₀)

end

/-! ### States -/

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {I : Idx} {c c' L L' Y' Y'' q q' : ℝ} {B B' : Reg I} {v : T.Fam I}

theorem state_mono (h : IsState Em c L Y' q B v) (hB : ∀ w, B w ⊆ B' w) : IsState Em c L Y' q B' v := by
  have h1 : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w =>
    pow_le_pow_left₀ (norm_nonneg _) (ke_tail_mono (hB w) _) 2
  have h2 : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 := h.summable.of_nonneg_of_le (fun w => by positivity) h1
  exact ⟨h.occupied, h.energy, h.norm, h2, (h2.tsum_le_tsum h1 h.summable).trans h.tail⟩

theorem state_weaken (h : IsState Em c L Y' q B v) (hc : c' * L' ^ (1 / 20 : ℝ) ≤ c * L ^ (1 / 20 : ℝ)) (hY : Y' ≤ Y'') (hq : q ≤ q') : IsState Em c' L' Y'' q' B v := by
  have h0 : 0 ≤ q := (norm_nonneg _).trans h.norm
  have h1 : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c' * L' ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg hc)
  have h2 : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L' ^ (1 / 20 : ℝ))) := mul_le_mul hq h1 (Real.exp_pos _).le (h0.trans hq)
  obtain ⟨u, hu, hu'⟩ := h.energy
  exact ⟨h.occupied, ⟨u, fun w g hg hg0 => hu w g hg fun E hE => hg0 E (le_trans hE hY), hu'.trans h2⟩, h.norm.trans hq, h.summable, h.tail.trans (pow_le_pow_left₀ (mul_nonneg h0 (Real.exp_pos _).le) h2 2)⟩

theorem subset_nbhd {ι : Type} {s : ℝ} (hs : 0 ≤ s) (B : Set (ι × Plane)) : B ⊆ nbhd s B := fun x hx => ⟨x.2, hx, by rw [dist_self]; exact hs⟩

end

/-! ### The operators of functions -/

/-- The symbol of a real function that does not see the factors. -/
noncomputable def dg (I : Idx) (f : ∀ n, (Fin n → Pt) → ℝ) : Sym I I := Sym.diag (I := I) fun _ n _ l => ((f n l : ℝ) : ℂ)

theorem dg_add (I : Idx) (f g : ∀ n, (Fin n → Pt) → ℝ) : dg I (fun n l => f n l + g n l) = fun w z n o t l => dg I f w z n o t l + dg I g w z n o t l := by
  funext w z n o t l
  simp only [dg, Sym.diag]
  split_ifs <;> simp

theorem dg_smul (I : Idx) (a : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ) : dg I (fun n l => a * f n l) = fun w z n o t l => (a : ℂ) * dg I f w z n o t l := by
  funext w z n o t l
  simp only [dg, Sym.diag]
  split_ifs <;> simp

theorem dg_flow (I : Idx) (f : ∀ n, (Fin n → Pt) → ℝ) (τ : ℝ) : (dg I f).flow τ = dg I fun n l => f n (fl τ l) := rfl

theorem dg_sum (I : Idx) (f : ∀ n, (Fin n → Pt) → ℝ) (z : I.W) (n : ℕ) (t : Fin n → I.ι z) (l : Fin n → Pt) (X : Finset I.W) (a : ∀ w : I.W, (Fin n → I.ι w) → ℂ) :
    ∑ w ∈ X, ∑ o, dg I f w z n o t l * a w o = by classical exact if z ∈ X ∧ Function.Surjective t then (f n l : ℂ) * a z t else 0 := by
  classical
  have h1 : ∀ w ∈ X, w ≠ z → ∑ o, dg I f w z n o t l * a w o = 0 := fun w _ hw => Finset.sum_eq_zero fun o _ => by
    simp only [dg, Sym.diag, dite_eq_right hw, zero_mul]
  have h2 : ∑ o, dg I f z z n o t l * a z o = if Function.Surjective t then (f n l : ℂ) * a z t else 0 := by
    rw [Finset.sum_eq_single t]
    · by_cases ht : Function.Surjective t
      · simp [dg, Sym.diag, ht]
      · simp [dg, Sym.diag, ht]
    · intro o _ ho
      simp [dg, Sym.diag, ho]
    · exact fun h => absurd (Finset.mem_univ _) h
  by_cases hz : z ∈ X
  · rw [Finset.sum_eq_single z h1 fun h => absurd hz h, h2]
    simp [hz]
  · rw [Finset.sum_eq_zero fun w hw => h1 w hw fun e => hz (e ▸ hw)]
    simp [hz]

section
variable {P : CalcParam} {K : ℕ → ℝ} {s L A : ℝ} {f g : ∀ n, (Fin n → Pt) → ℝ}

theorem dg_sup (I : Idx) (h : RF P.m P.Y K s L A f) : (dg I f).SupLE P (K 0 * A) := by
  classical
  refine ⟨mul_nonneg (h.nn 0) h.amp, fun n l hl X X' a => ?_⟩
  have hf := h.val (Room.adm P.m_pos P.Y_large hl)
  have h1 : ∀ z (t : Fin n → I.ι z), ‖∑ w ∈ X, ∑ o, dg I f w z n o t l * a w o‖ ^ 2 ≤ if z ∈ X then (K 0 * A) ^ 2 * ‖a z t‖ ^ 2 else 0 := fun z t => by
    rw [dg_sum]
    by_cases hz : z ∈ X
    · by_cases ht : Function.Surjective t
      · simp only [hz, ht, and_self, ite_true]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        gcongr
      · simp only [hz, ht, and_false, ite_false, ite_true]
        rw [norm_zero, zero_pow two_ne_zero]
        positivity
    · simp [hz]
  calc _ ≤ ∑ z ∈ X', ∑ t : Fin n → I.ι z, (if z ∈ X then (K 0 * A) ^ 2 * ‖a z t‖ ^ 2 else 0) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => h1 z t
    _ = ∑ z ∈ X' with z ∈ X, ∑ t : Fin n → I.ι z, (K 0 * A) ^ 2 * ‖a z t‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    _ ≤ ∑ z ∈ X, ∑ t : Fin n → I.ι z, (K 0 * A) ^ 2 * ‖a z t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.1 hz).2) fun z _ _ => Finset.sum_nonneg fun t _ => by positivity
    _ = _ := by simp only [Finset.mul_sum]

theorem dg_nonneg (I : Idx) (h : ∀ n l, Adm P.m P.Y l → 0 ≤ f n l) : (dg I f).Nonneg P := by
  classical
  intro n l hl X a
  have hf := h n l (Room.adm P.m_pos P.Y_large hl)
  have h1 : ∀ z (t : Fin n → I.ι z), ∑ w ∈ X, ∑ o, star (a z t) * dg I f w z n o t l * a w o = star (a z t) * ∑ w ∈ X, ∑ o, dg I f w z n o t l * a w o := fun z t => by
    simp only [Finset.mul_sum, mul_assoc]
  simp only [h1, dg_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · have h2 : star (a z t) * ((f n l : ℂ) * a z t) = ((f n l * ‖a z t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm]
      have : star (a z t) * a z t = ((‖a z t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [this]; push_cast; rfl
    rw [h2, Complex.ofReal_re]
    positivity
  · simp

theorem rf_isFun (h : RF P.m P.Y K s L A f) (hL : 1 ≤ L) : IsFun P K s L A (fun n l => ((f n l : ℝ) : ℂ)) :=
  ⟨h.amp, fun n π l => (h.isFun hL n).1 π l, fun n => (h.isFun hL n).2.1, fun N n l hl => (h.isFun hL n).2.2 N l hl,
    fun n n' π l l' hπ hM hl hd => by rw [h.merge n n' π l l' hπ hM (Room.adm P.m_pos P.Y_large hl) hd]⟩

theorem rf_isSym (h : RF P.m P.Y K s L A f) (hs : P.ε₀ ≤ s) (hL : 1 ≤ L) (I : Idx) : IsSym P K L A (dg I f) := (rf_isFun h hL).isSym hs (by linarith) I

end

/-! ### Quadratic forms -/

section
variable {P : CalcParam} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- `Re ⟨x, Op_L(f) x⟩`. -/
noncomputable def qf (L : ℝ) {I : Idx} (B : Reg I) (f : ∀ n, (Fin n → Pt) → ℝ) (x : T.Fam I) : ℝ := (⟪x, 𝒞.op L B (dg I f) x⟫_ℂ).re

/-- Cells with some room for the motion. -/
def SCell {I : Idx} (L : ℝ) (B : Reg I) : Prop := IsCell L B ∧ IsCell L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B)

theorem cell_mono {I : Idx} {L L' : ℝ} {B : Reg I} (h : IsCell L B) (hL : 0 ≤ L) (hL' : L ≤ L') : IsCell L' B := fun w => by
  obtain ⟨z, hz⟩ := h w
  refine ⟨z, fun x hx => ?_⟩
  have h1 : dist x.2 (z x.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := hz hx
  exact h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL hL' (by norm_num)) zero_le_two))

/-- Bounds of the operators and of the forms, for all vectors. -/
theorem exists_op_norm (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → IsCell L B → ‖𝒞.op L B (dg I f)‖ ≤ D * A := by
  obtain ⟨C, L₀, h⟩ := 𝒞.norm_le K
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨|K 0| + |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL I B A f hf hB => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) I I (dg I f) A _ B (rf_isSym hf hs hL1 I) hB (h1 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) I B _ hB) (dg_sup I hf)
  have h3 : L ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [P.δ_pos])
  have h4 : 0 ≤ L ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  have hA := hf.amp
  calc _ ≤ _ := h2
    _ ≤ |K 0| * A + |C| * A * 1 := by
      gcongr
      · exact le_abs_self _
      · exact le_abs_self _
    _ = _ := by ring

theorem qf_le (L : ℝ) {I : Idx} (B : Reg I) (f : ∀ n, (Fin n → Pt) → ℝ) (x : T.Fam I) : |qf 𝒞 L B f x| ≤ ‖𝒞.op L B (dg I f)‖ * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := (𝒞.op L B (dg I f)).le_opNorm x
  nlinarith [norm_nonneg x]

theorem inner_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (a b a' b' : X) : ‖⟪a, b⟫_ℂ - ⟪a', b'⟫_ℂ‖ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ := by
  have h : ⟪a, b⟫_ℂ - ⟪a', b'⟫_ℂ = ⟪a, b - b'⟫_ℂ + ⟪a - a', b'⟫_ℂ := by rw [inner_sub_right, inner_sub_left]; ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem qf_sub_le (L : ℝ) {I : Idx} (B : Reg I) (f : ∀ n, (Fin n → Pt) → ℝ) (x y : T.Fam I) : |qf 𝒞 L B f x - qf 𝒞 L B f y| ≤ ‖𝒞.op L B (dg I f)‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  unfold qf
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((inner_sub_le _ _ _ _).trans ?_)
  rw [← map_sub]
  have h1 := (𝒞.op L B (dg I f)).le_opNorm (x - y)
  have h2 := (𝒞.op L B (dg I f)).le_opNorm y
  calc _ ≤ ‖x‖ * (‖𝒞.op L B (dg I f)‖ * ‖x - y‖) + ‖x - y‖ * (‖𝒞.op L B (dg I f)‖ * ‖y‖) := by gcongr
    _ = _ := by ring

/-- The forms are linear in the function. -/
theorem exists_qf_linear (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → RF P.m P.Y K s L A' g → IsCell L B →
    qf 𝒞 L B (fun n l => f n l + g n l) x = qf 𝒞 L B f x + qf 𝒞 L B g x ∧ ∀ a : ℝ, qf 𝒞 L B (fun n l => a * f n l) x = a * qf 𝒞 L B f x := by
  obtain ⟨L₀, h⟩ := 𝒞.add K
  obtain ⟨L₂, h2⟩ := 𝒞.smul K
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨max 1 (max L₀ (max L₁ L₂)), fun L hL I B x A A' f g hf hg hB => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL1' : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  constructor
  · unfold qf
    rw [dg_add, h L hL0 B (dg I f) (dg I g) A A' (rf_isSym hf hs hL1 I) (rf_isSym hg hs hL1 I) hB (h1 L hL1' I B _ hB) (h1 L hL1' I B _ hB)]
    rw [_root_.add_apply, inner_add_right, Complex.add_re]
  · intro a
    unfold qf
    rw [dg_smul, h2 L hL2 B (a : ℂ) (dg I f) A (rf_isSym hf hs hL1 I) hB (h1 L hL1' I B _ hB)]
    rw [_root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

/-- Change of the scale. -/
theorem exists_qf_scale (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (L' : ℝ) (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) →
    RF P.m P.Y K s L' A f → IsCell L B → IsState Em ρ L (P.Y / 2) 4 B x → |qf 𝒞 L' B f x - qf 𝒞 L B f x| ≤ D * A / L := by
  obtain ⟨C, L₀, h⟩ := 𝒞.scale K ρ hρ 1
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨16 * |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL L' I B x A f hLL hLe hf hB hx => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hY := P.m_pos.trans_le P.Y_large
  have hf' := hf.scale (P.ε₀_pos.le.trans hs) (by linarith) hLL
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) L' I I (dg I f) A B x (P.Y / 2) 4 hLL hLe (rf_isSym hf' hs hL1 I) (rf_isSym hf hs (hL1.trans hLL) I) hB
    (fun M hM _ => h1 M (((le_max_right _ _).trans ((le_max_right _ _).trans hL)).trans hM) I B _ (cell_mono hB (by linarith) hM)) (by linarith) hx
  have h3 : L ^ (-((1 : ℕ) : ℝ)) = L⁻¹ := by rw [Nat.cast_one, Real.rpow_neg_one]
  rw [h3] at h2
  unfold qf
  rw [← Complex.sub_re, ← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hA := hf.amp
  calc ‖x‖ * _ ≤ 4 * (|C| * A * 4 * L⁻¹) := by
        refine mul_le_mul hx.norm (h2.trans ?_) (norm_nonneg _) (by norm_num)
        gcongr
        exact le_abs_self C
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Positivity. -/
theorem exists_qf_nonneg (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ),
    RF P.m P.Y K s L A f → (∀ n l, Adm P.m P.Y l → 0 ≤ f n l) → IsCell L B → IsState Em ρ L (P.Y / 2) 4 B x → -(D * A * L ^ (-(P.δ / 2))) ≤ qf 𝒞 L B f x := by
  obtain ⟨C, L₀, h⟩ := 𝒞.nonneg K ρ hρ
  obtain ⟨L₁, h1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨16 * |C|, max 1 (max L₀ L₁), by positivity, le_max_left _ _, fun L hL I B x A f hf hf0 hB hx => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hY := P.m_pos.trans_le P.Y_large
  have h2 := h L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) I (dg I f) A B x (P.Y / 2) 4 (rf_isSym hf hs hL1 I) hB
    (h1 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) I B _ hB) (by linarith) hx (dg_nonneg I hf0)
  refine le_trans (neg_le_neg ?_) h2
  have h4 : 0 ≤ L ^ (-(P.δ / 2)) := Real.rpow_nonneg (by linarith) _
  have hA := hf.amp
  calc C * A * 4 ^ 2 * L ^ (-(P.δ / 2)) ≤ |C| * A * 4 ^ 2 * L ^ (-(P.δ / 2)) := by gcongr; exact le_abs_self C
    _ = _ := by ring

/-- **One step in time.** -/
theorem exists_qf_step (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x x' : T.Fam I) (A e : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ),
    RF P.m P.Y K s L A f → RF P.m P.Y K s L A (fun n l => f n (fl 1 l)) → SCell L B → IsState Em ρ L (P.Y / 2) 4 B x → IsState Em ρ L (P.Y / 2) 4 B x' → ‖x' - T.evolF I 1 x‖ ≤ e →
      |qf 𝒞 L B f x' - qf 𝒞 L B (fun n l => f n (fl 1 l)) x| ≤ D * A * (L ^ (-(3 / 2) : ℝ) + e) := by
  obtain ⟨C₁, L₁, h1⟩ := 𝒞.region K ρ hρ 2
  obtain ⟨C₂, L₂, h2⟩ := 𝒞.flow K ρ hρ
  obtain ⟨C₃, L₃, hC₃, hL₃, h3⟩ := exists_op_norm 𝒞 K hs
  obtain ⟨L₄, h4⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  refine ⟨16 * (|C₁| + |C₂|) + 8 * C₃, max L₃ (max L₁ (max L₂ L₄)), by positivity, hL₃.trans (le_max_left _ _), fun L hL I B x x' A e f hf hf' hB hx hx' he => ?_⟩
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL4 : L₄ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL0 : 1 ≤ L := hL₃.trans hL3
  have hLp : 0 < L := by linarith
  have hY := P.m_pos.trans_le P.Y_large
  have hA := hf.amp
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  set B' := Reg.nbhd (L ^ (1 / 4 : ℝ)) B with hB'
  have hsub : ∀ w, B w ⊆ B' w := fun w => subset_nbhd (Real.rpow_nonneg hLp.le _) (B w)
  set p : ℝ := L ^ (-(3 / 2) : ℝ) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hLp.le _
  have b1 : ‖𝒞.op L B (dg I f) x' - 𝒞.op L B' (dg I f) x'‖ ≤ |C₁| * A * 4 * p := by
    refine (h1 L hL1 I I (dg I f) A B B' x' (P.Y / 2) 4 (rf_isSym hf hs hL0 I) hB.1 hB.2 (h4 L hL4 I B _ hB.1) (h4 L hL4 I B' _ hB.2) (by linarith) hx' (state_mono hx' hsub)).trans ?_
    have : L ^ (-((2 : ℕ) : ℝ)) ≤ p := Real.rpow_le_rpow_of_exponent_le hL0 (by norm_num)
    gcongr
    exact le_abs_self _
  have b2 : ‖𝒞.op L B' (dg I f) x' - 𝒞.op L B' (dg I f) (T.evolF I 1 x)‖ ≤ C₃ * A * e := by
    rw [← map_sub]
    refine ((𝒞.op L B' (dg I f)).le_opNorm _).trans ?_
    have := h3 L hL3 I B' A f hf hB.2
    gcongr
  have b3 : ‖𝒞.op L B' (dg I f) (T.evolF I 1 x) - T.evolF I 1 (𝒞.op L B (dg I fun n l => f n (fl 1 l)) x)‖ ≤ |C₂| * A * 4 * p := by
    have := h2 L hL2 I I (dg I f) A 1 B x (P.Y / 2) 4 (rf_isSym hf hs hL0 I) (by rw [dg_flow]; exact rf_isSym hf' hs hL0 I) (by simp) hB.1 (h4 L hL4 I _ _ hB.2)
      (by rw [dg_flow]; exact h4 L hL4 I B _ hB.1) (by linarith) hx
    rw [dg_flow] at this
    refine this.trans ?_
    gcongr
    exact le_abs_self _
  set y := 𝒞.op L B (dg I fun n l => f n (fl 1 l)) x with hy
  have b4 : ‖y‖ ≤ C₃ * A * 4 := by
    refine ((𝒞.op L B _).le_opNorm x).trans ?_
    have := h3 L hL3 I B A _ hf' hB.1
    have := hx.norm
    gcongr
  have b5 : ‖𝒞.op L B (dg I f) x' - T.evolF I 1 y‖ ≤ |C₁| * A * 4 * p + C₃ * A * e + |C₂| * A * 4 * p := by
    have : 𝒞.op L B (dg I f) x' - T.evolF I 1 y = (𝒞.op L B (dg I f) x' - 𝒞.op L B' (dg I f) x') + (𝒞.op L B' (dg I f) x' - 𝒞.op L B' (dg I f) (T.evolF I 1 x)) +
        (𝒞.op L B' (dg I f) (T.evolF I 1 x) - T.evolF I 1 y) := by abel
    rw [this]
    exact (norm_add₃_le).trans (add_le_add (add_le_add b1 b2) b3)
  unfold qf
  rw [← evolF_inner 1 x, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((inner_sub_le _ _ _ _).trans ?_)
  rw [evolF_norm]
  calc _ ≤ 4 * (|C₁| * A * 4 * p + C₃ * A * e + |C₂| * A * 4 * p) + e * (C₃ * A * 4) := by
        have := hx'.norm
        gcongr
    _ = (16 * (|C₁| + |C₂|)) * A * p + (8 * C₃) * A * e := by ring
    _ ≤ (16 * (|C₁| + |C₂|) + 8 * C₃) * A * p + (16 * (|C₁| + |C₂|) + 8 * C₃) * A * e := by
        have q1 : 0 ≤ |C₁| := abs_nonneg _
        have q2 : 0 ≤ |C₂| := abs_nonneg _
        gcongr <;> linarith
    _ = _ := by ring

/-! ### Vectors near states -/

/-- `x` has a distance of at most `d` from a state at the scale `L`. -/
def Near (Em : T.Embedding ω) (P : CalcParam) (ρ L d : ℝ) {I : Idx} (B : Reg I) (x : T.Fam I) : Prop := ∃ u : T.Fam I, IsState Em ρ L (P.Y / 2) 4 B u ∧ ‖x - u‖ ≤ d

theorem Near.norm_le {ρ L d : ℝ} {I : Idx} {B : Reg I} {x : T.Fam I} (h : Near Em P ρ L d B x) (hd : d ≤ 1) : ‖x‖ ≤ 5 := by
  obtain ⟨u, hu, hxu⟩ := h
  have h1 : x = u + (x - u) := by abel
  rw [h1]
  exact (norm_add_le _ _).trans (by linarith [hu.norm])

/-- The bounds of the forms for vectors near states, with one constant for each rate. -/
structure FormBounds (𝒞 : Calculus Em P) (K : ℕ → ℝ) (s ρ D L₀ : ℝ) : Prop where
  bound : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → IsCell L B → d ≤ 1 → Near Em P ρ L d B x → |qf 𝒞 L B f x| ≤ D * A
  close : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x y : T.Fam I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → IsCell L B → ‖x‖ ≤ 10 → ‖y‖ ≤ 10 → |qf 𝒞 L B f x - qf 𝒞 L B f y| ≤ D * A * ‖x - y‖
  scale : ∀ L ≥ L₀, ∀ (L' : ℝ) (I : Idx) (B : Reg I) (x : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) → RF P.m P.Y K s L' A f → IsCell L B → d ≤ 1 → Near Em P ρ L d B x →
    |qf 𝒞 L' B f x - qf 𝒞 L B f x| ≤ D * A * (1 / L + d)
  nonneg : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A d : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → (∀ n l, Adm P.m P.Y l → 0 ≤ f n l) → IsCell L B → d ≤ 1 → Near Em P ρ L d B x →
    -(D * A * (L ^ (-(P.δ / 2)) + d)) ≤ qf 𝒞 L B f x
  step : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x x' u u' : T.Fam I) (A d e : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → RF P.m P.Y K s L A (fun n l => f n (fl 1 l)) → SCell L B → d ≤ 1 →
    IsState Em ρ L (P.Y / 2) 4 B u → IsState Em ρ L (P.Y / 2) 4 B u' → ‖x - u‖ ≤ d → ‖x' - u'‖ ≤ d → ‖u' - T.evolF I 1 u‖ ≤ e → |qf 𝒞 L B f x' - qf 𝒞 L B (fun n l => f n (fl 1 l)) x| ≤ D * A * (L ^ (-(3 / 2) : ℝ) + e + d)

theorem exists_formBounds (K : ℕ → ℝ) {s : ℝ} (hs : P.ε₀ ≤ s) (ρ : ℝ) (hρ : 0 < ρ) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ FormBounds 𝒞 K s ρ D L₀ := by
  obtain ⟨D₁, L₁, hD₁, hL₁, h1⟩ := exists_op_norm 𝒞 K hs
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := exists_qf_scale 𝒞 K hs ρ hρ
  obtain ⟨D₃, L₃, hD₃, hL₃, h3⟩ := exists_qf_nonneg 𝒞 K hs ρ hρ
  obtain ⟨D₄, L₄, hD₄, hL₄, h4⟩ := exists_qf_step 𝒞 K hs ρ hρ
  have hclose : ∀ L ≥ L₁, ∀ (I : Idx) (B : Reg I) (x y : T.Fam I) (A : ℝ) (f : ∀ n, (Fin n → Pt) → ℝ), RF P.m P.Y K s L A f → IsCell L B → ‖x‖ ≤ 10 → ‖y‖ ≤ 10 → |qf 𝒞 L B f x - qf 𝒞 L B f y| ≤ 20 * D₁ * A * ‖x - y‖ := fun L hL I B x y A f hf hB hx hy => by
    refine (qf_sub_le 𝒞 L B f x y).trans ?_
    have h5 := h1 L hL I B A f hf hB
    have hA := hf.amp
    calc _ ≤ (D₁ * A) * 20 * ‖x - y‖ := by gcongr; linarith
      _ = _ := by ring
  have hn : ∀ {L d : ℝ} {I : Idx} {B : Reg I} {x u : T.Fam I}, IsState Em ρ L (P.Y / 2) 4 B u → ‖x - u‖ ≤ d → d ≤ 1 → ‖x‖ ≤ 10 ∧ ‖u‖ ≤ 10 := fun {L d I B x u} hu hxu hd =>
    ⟨(Near.norm_le ⟨u, hu, hxu⟩ hd).trans (by norm_num), hu.norm.trans (by norm_num)⟩
  refine ⟨40 * D₁ + D₂ + D₃ + D₄, max (max L₁ L₂) (max L₃ L₄), by positivity, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL I B x A d f hf hB hd hx
    have hL' : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
    refine (qf_le 𝒞 L B f x).trans ?_
    have h5 := h1 L hL' I B A f hf hB
    have h6 := hx.norm_le hd
    have hA := hf.amp
    have h7 : 0 ≤ D₁ * A := mul_nonneg hD₁ hA
    calc _ ≤ (D₁ * A) * 5 ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hD₂ hA, mul_nonneg hD₃ hA, mul_nonneg hD₄ hA]
  · intro L hL I B x y A f hf hB hx hy
    refine (hclose L (((le_max_left _ _).trans (le_max_left _ _)).trans hL) I B x y A f hf hB hx hy).trans ?_
    have hA := hf.amp
    gcongr
    linarith
  · intro L hL L' I B x A d f hLL hLe hf hB hd hx
    have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
    have hL2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
    have hL0 : 0 < L := by linarith
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨n1, n2⟩ := hn hu hxu hd
    have hA := hf.amp
    have hd0 : 0 ≤ d := (norm_nonneg _).trans hxu
    have a1 := abs_le.1 (hclose L' (hL1.trans hLL) I B x u A f hf (cell_mono hB hL0.le hLL) n1 n2)
    have a2 := abs_le.1 (h2 L hL2 L' I B u A f hLL hLe hf hB hu)
    have a3 := abs_le.1 (hclose L hL1 I B x u A f (hf.scale (P.ε₀_pos.le.trans hs) hL0 hLL) hB n1 n2)
    have a4 : 20 * D₁ * A * ‖x - u‖ ≤ 20 * D₁ * A * d := by gcongr
    have a5 : D₂ * A / L = D₂ * A * (1 / L) := by ring
    have a6 : 0 ≤ (D₃ + D₄) * A * (1 / L + d) := by positivity
    have a7 : 0 ≤ D₂ * A * d + 40 * D₁ * A * (1 / L) := by positivity
    have a8 : (40 * D₁ + D₂ + D₃ + D₄) * A * (1 / L + d) = (40 * D₁ * A * d + D₂ * A * (1 / L)) + (D₂ * A * d + 40 * D₁ * A * (1 / L)) + (D₃ + D₄) * A * (1 / L + d) := by ring
    rw [a8, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · intro L hL I B x A d f hf hf0 hB hd hx
    have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
    have hL3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have hL0 : 0 < L := by linarith
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨n1, n2⟩ := hn hu hxu hd
    have hA := hf.amp
    have hd0 : 0 ≤ d := (norm_nonneg _).trans hxu
    have a1 := abs_le.1 (hclose L hL1 I B x u A f hf hB n1 n2)
    have a2 := h3 L hL3 I B u A f hf hf0 hB hu
    have a4 : 20 * D₁ * A * ‖x - u‖ ≤ 20 * D₁ * A * d := by gcongr
    have hp : 0 ≤ L ^ (-(P.δ / 2)) := Real.rpow_nonneg hL0.le _
    have a6 : 0 ≤ (20 * D₁ + D₂ + D₃ + D₄) * A * d + (40 * D₁ + D₂ + D₄) * A * L ^ (-(P.δ / 2)) := by positivity
    have a8 : (40 * D₁ + D₂ + D₃ + D₄) * A * (L ^ (-(P.δ / 2)) + d) = 20 * D₁ * A * d + D₃ * A * L ^ (-(P.δ / 2)) + ((20 * D₁ + D₂ + D₃ + D₄) * A * d + (40 * D₁ + D₂ + D₄) * A * L ^ (-(P.δ / 2))) := by ring
    rw [a8]
    linarith [a1.1]
  · intro L hL I B x x' u u' A d e f hf hf' hB hd hu hu' hxu hxu' he
    have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
    have hL4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    have hL0 : 0 < L := by linarith
    obtain ⟨n1, n2⟩ := hn hu hxu hd
    obtain ⟨n1', n2'⟩ := hn hu' hxu' hd
    have hA := hf.amp
    have hd0 : 0 ≤ d := (norm_nonneg _).trans hxu
    have he0 : 0 ≤ e := (norm_nonneg _).trans he
    have a1 := abs_le.1 (hclose L hL1 I B x' u' A f hf hB.1 n1' n2')
    have a2 := abs_le.1 (h4 L hL4 I B u u' A e f hf hf' hB hu hu' he)
    have a3 := abs_le.1 (hclose L hL1 I B x u A _ hf' hB.1 n1 n2)
    have a4 : 20 * D₁ * A * ‖x - u‖ ≤ 20 * D₁ * A * d := by gcongr
    have a4' : 20 * D₁ * A * ‖x' - u'‖ ≤ 20 * D₁ * A * d := by gcongr
    have hp : 0 ≤ L ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hL0.le _
    have a6 : 0 ≤ (D₂ + D₃) * A * (L ^ (-(3 / 2) : ℝ) + e + d) + 40 * D₁ * A * (L ^ (-(3 / 2) : ℝ) + e) + D₄ * A * d := by positivity
    have a8 : (40 * D₁ + D₂ + D₃ + D₄) * A * (L ^ (-(3 / 2) : ℝ) + e + d) = 40 * D₁ * A * d + D₄ * A * (L ^ (-(3 / 2) : ℝ) + e) +
        ((D₂ + D₃) * A * (L ^ (-(3 / 2) : ℝ) + e + d) + 40 * D₁ * A * (L ^ (-(3 / 2) : ℝ) + e) + D₄ * A * d) := by ring
    rw [a8, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end

end Virial

end IsingCompleteness
