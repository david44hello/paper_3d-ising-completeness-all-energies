-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.Grids

/-!
# Families, states and scales

Elementary facts for the proofs of `Calculus/Special.lean`: operators that act in every component, monotonicity of states, numbers that are large at large scales, and the symbol of the identity.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### Large scales -/

lemma rpow_small (K : ℝ) {ε r s : ℝ} (hε : 0 < ε) (hrs : r < s) : ∀ᶠ L : ℝ in atTop, K * L ^ r ≤ ε * L ^ s := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hrs)).eventually_ge_atTop (K / ε), eventually_gt_atTop 0] with L h1 h2
  have h3 : L ^ s = L ^ r * L ^ (s - r) := by rw [← Real.rpow_add h2]; congr 1; ring
  rw [div_le_iff₀ hε] at h1
  rw [h3]
  nlinarith [Real.rpow_pos_of_pos h2 r]

lemma log_small (K : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : ∀ᶠ L : ℝ in atTop, K * Real.log L ≤ ε * L ^ s := by
  filter_upwards [((isLittleO_log_rpow_atTop hs).const_mul_left K).def hε, eventually_ge_atTop 0] with L h1 h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg h2 _)] at h1
  exact (le_abs_self _).trans h1

/-- Exponentially small numbers beat powers of the scale and the numbers of the cells. -/
lemma asy (a b M : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 1 / 40 < ρ) : ∀ᶠ L : ℝ in atTop, L ^ M * Real.exp (a * L ^ (1 / 40 : ℝ) + b * L ^ (1 / 100 : ℝ)) * Real.exp (-(c * L ^ ρ)) ≤ 1 := by
  have h0 : (0 : ℝ) < c / 3 := by positivity
  filter_upwards [log_small M h0 (by linarith : (0 : ℝ) < ρ), rpow_small a h0 hρ, rpow_small b h0 (by linarith : (1 / 100 : ℝ) < ρ), eventually_gt_atTop 0] with L h1 h2 h3 h4
  rw [Real.rpow_def_of_pos h4 M, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  linarith

/-- The same without cells. -/
lemma asy' (M : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : ∀ᶠ L : ℝ in atTop, L ^ M * Real.exp (-(c * L ^ ρ)) ≤ 1 := by
  filter_upwards [log_small M hc hρ, eventually_gt_atTop 0] with L h1 h4
  rw [Real.rpow_def_of_pos h4 M, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  linarith

/-- An exponentially small number is negligible. -/
lemma asy_neg (M N : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : ∀ᶠ L : ℝ in atTop, L ^ M * Real.exp (-(c * L ^ ρ)) ≤ L ^ (-N) := by
  filter_upwards [asy' (M + N) hc hρ, eventually_gt_atTop 0] with L h1 h4
  rw [Real.rpow_neg h4.le, le_inv_comm₀ (by positivity) (by positivity)]
  rw [Real.rpow_add h4] at h1
  rw [le_inv_comm₀ (by positivity) (by positivity)]
  rw [← one_div, le_div_iff₀ (by positivity)]
  calc _ = L ^ M * L ^ N * Real.exp (-(c * L ^ ρ)) := by ring
    _ ≤ 1 := h1

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### Operators in every component -/

/-- A bounded family of operators acts in every component. -/
lemma famMap_spec {I : Idx} (A : ∀ w, T.HH (I.ι w) →L[ℂ] T.HH (I.ι w)) {M : ℝ} (hM : 0 ≤ M) (h : ∀ w, ‖A w‖ ≤ M) :
    (∀ v w, famMap T A v w = A w (v w)) ∧ ‖famMap T A‖ ≤ M := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hb : ∀ (v : T.Fam I) w, ‖A w (v w)‖ ^ (2 : ENNReal).toReal ≤ M ^ (2 : ENNReal).toReal * ‖v w‖ ^ (2 : ENNReal).toReal := fun v w => by
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((A w).le_of_opNorm_le (h w) _) hp.le
  have hs : ∀ v : T.Fam I, Summable fun w => ‖v w‖ ^ (2 : ENNReal).toReal := fun v => (memℓp_gen_iff hp).1 (lp.memℓp v)
  have hm : ∀ v : T.Fam I, Memℓp (fun w => A w (v w)) 2 := fun v =>
    memℓp_gen (((hs v).mul_left _).of_nonneg_of_le (fun w => Real.rpow_nonneg (norm_nonneg _) _) (hb v))
  let B₀ : T.Fam I →ₗ[ℂ] T.Fam I :=
    { toFun := fun v => ⟨fun w => A w (v w), hm v⟩
      map_add' := fun u v => by
        ext w : 2
        change A w ((u + v) w) = A w (u w) + A w (v w)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        ext w : 2
        change A w ((c • v) w) = c • A w (v w)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
  have hn : ∀ v, ‖B₀ v‖ ≤ M * ‖v‖ := fun v => by
    refine lp.norm_le_of_tsum_le hp (by positivity) ?_
    refine ((((hs v).mul_left _).of_nonneg_of_le (fun w => Real.rpow_nonneg (norm_nonneg _) _) (hb v)).tsum_le_tsum (hb v) ((hs v).mul_left _)).trans ?_
    rw [tsum_mul_left, ← lp.norm_rpow_eq_tsum hp, Real.mul_rpow hM (norm_nonneg _)]
  let B : T.Fam I →L[ℂ] T.Fam I := B₀.mkContinuous M hn
  have hex : ∃ B : T.Fam I →L[ℂ] T.Fam I, ∀ v w, B v w = A w (v w) := ⟨B, fun v w => rfl⟩
  have e : famMap T A = hex.choose := by unfold famMap; exact dite_eq_left hex
  have h1 : ∀ v w, famMap T A v w = A w (v w) := fun v w => by rw [e]; exact hex.choose_spec v w
  refine ⟨h1, ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_⟩
  have h2 : famMap T A v = B₀ v := by ext w : 2; exact h1 v w
  rw [h2]; exact hn v

/-! ### States -/

lemma energiesIn_mono {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {s s' : Set ℝ} (hs : s ⊆ s') {f : X} (h : EnergiesIn A s f) : EnergiesIn A s' f :=
  fun g hg h0 => h g hg fun E hE => h0 E (hs hE)

variable (Em : T.Embedding ω)

lemma isState_mono {I : Idx} {c c' L Y Y' q q' : ℝ} {B B' : Reg I} {v : T.Fam I} (h : IsState Em c L Y q B v) (hc : c' ≤ c) (hL : 0 ≤ L) (hY : Y ≤ Y') (hq : q ≤ q')
    (hB : ∀ w, B w ⊆ B' w) : IsState Em c' L Y' q' B' v := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans h.norm
  have hE : Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
    have := Real.rpow_nonneg hL (1 / 20 : ℝ)
    gcongr
  have hqE : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := mul_le_mul hq hE (Real.exp_pos _).le (hq0.trans hq)
  have ht : ∀ w, ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 ≤ ‖Em.emb _ (v w) - S.KE ω (B w) (Em.emb _ (v w))‖ ^ 2 := fun w =>
    pow_le_pow_left₀ (norm_nonneg _) (LimB.norm_sub_KE_mono S (hB w) _) 2
  have hsum : Summable fun w => ‖Em.emb _ (v w) - S.KE ω (B' w) (Em.emb _ (v w))‖ ^ 2 := h.summable.of_nonneg_of_le (fun _ => sq_nonneg _) ht
  refine ⟨h.occupied, ?_, h.norm.trans hq, hsum, ?_⟩
  · obtain ⟨u, h1, h2⟩ := h.energy
    exact ⟨u, fun w => energiesIn_mono (Set.Iic_subset_Iic.2 hY) (h1 w), h2.trans hqE⟩
  · exact ((hsum.tsum_le_tsum ht h.summable).trans h.tail).trans (pow_le_pow_left₀ (by positivity) hqE 2)

end

/-! ### The symbol of the identity -/

section
variable {I : Idx}

/-- The symbol of the identity. -/
noncomputable def oneSym (I : Idx) : Sym I I := Sym.diag fun _ _ _ _ => 1

lemma diag_self (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) (w : I.W) (n : ℕ) (o t : Fin n → I.ι w) (l : Fin n → Pt) :
    Sym.diag f w w n o t l = (open Classical in if o = t ∧ Function.Surjective o then f w n o l else 0) := by
  unfold Sym.diag
  rw [dite_eq_left rfl]

lemma diag_ne (f : ∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) {w z : I.W} (h : w ≠ z) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt) :
    Sym.diag f w z n o t l = 0 := by
  unfold Sym.diag
  rw [dite_eq_right h]

lemma symDeriv_const (L : ℝ) (N n : ℕ) (a : ℂ) (l : Fin n → Pt) : symDeriv L N (fun _ : Fin n → Pt => a) l = if N = 0 then ‖a‖ else 0 := by
  unfold symDeriv
  by_cases h : N = 0
  · subst h; simp
  · rw [if_neg h, iteratedFDeriv_const_of_ne h]; simp

/-- The matrix element of the identity as a function of the points. -/
lemma oneSym_const (w z : I.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) : ∃ a : ℂ, oneSym I w z n o t = (fun _ => a) ∧ (a = 0 ∨ a = 1 ∧ Function.Surjective o ∧ ∃ h : w = z, h ▸ o = t) := by
  classical
  by_cases h : w = z
  · subst h
    by_cases h1 : o = t ∧ Function.Surjective o
    · exact ⟨1, funext fun l => by rw [oneSym, diag_self, if_pos h1], Or.inr ⟨rfl, h1.2, rfl, h1.1⟩⟩
    · exact ⟨0, funext fun l => by rw [oneSym, diag_self, if_neg h1], Or.inl rfl⟩
  · exact ⟨0, funext fun l => diag_ne _ h n o t l, Or.inl rfl⟩

/-- The identity is a symbol of amplitude one. -/
lemma oneSym_isSym (P : CalcParam) {L : ℝ} (hL : 1 ≤ L) : IsSym P (fun _ => 1) L 1 (oneSym I) := by
  classical
  have hL0 : 0 < L := by linarith
  have hbd : ∀ (N : ℕ), (1 : ℝ) ≤ 1 * 1 * L ^ (P.δ * N) := fun N => by
    rw [one_mul, one_mul]; exact Real.one_le_rpow hL (mul_nonneg P.δ_pos.le (Nat.cast_nonneg _))
  have hle : ∀ (N : ℕ) (w z : I.W) (n : ℕ) (o : Fin n → I.ι w) (t : Fin n → I.ι z) (l : Fin n → Pt), symDeriv L N (oneSym I w z n o t) l ≤ if ∃ h : w = z, h ▸ o = t then 1 else 0 := by
    intro N w z n o t l
    obtain ⟨a, h1, h2⟩ := oneSym_const w z n o t
    rw [h1, symDeriv_const]
    rcases h2 with h2 | ⟨h2, -, h3⟩
    · rw [h2]; split_ifs <;> simp
    · rw [if_pos h3, h2]; split_ifs <;> simp
  refine ⟨hL0, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w z n π o t l
    by_cases h : w = z
    · subst h
      rw [oneSym, diag_self, diag_self]
      have e : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) := by
        rw [π.surjective.injective_comp_right.eq_iff, π.surjective_comp]
      simp only [e]
    · rw [oneSym, diag_ne _ h, diag_ne _ h]
  · intro w z n o t
    obtain ⟨a, h1, -⟩ := oneSym_const w z n o t
    rw [h1]; exact contDiffOn_const
  · intro N w n o l _ s
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => hle N w z n o t l).trans (le_trans ?_ (hbd N))
    calc ∑ z ∈ s, ∑ t : Fin n → I.ι z, (if ∃ h : w = z, h ▸ o = t then (1 : ℝ) else 0) ≤ ∑ z ∈ s, if w = z then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases h : w = z
          · subst h
            rw [if_pos rfl]
            simp only [exists_prop, true_and]
            rw [Finset.sum_ite_eq]; simp
          · rw [if_neg h]
            exact (Finset.sum_eq_zero fun t _ => if_neg fun ⟨h', _⟩ => h h').le
      _ ≤ 1 := by rw [Finset.sum_ite_eq]; split_ifs <;> simp
  · intro N z n t l _ s
    refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun o _ => hle N w z n o t l).trans (le_trans ?_ (hbd N))
    calc ∑ w ∈ s, ∑ o : Fin n → I.ι w, (if ∃ h : w = z, h ▸ o = t then (1 : ℝ) else 0) ≤ ∑ w ∈ s, if w = z then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases h : w = z
          · subst h
            rw [if_pos rfl]
            simp only [exists_prop, true_and]
            rw [Finset.sum_ite_eq']; simp
          · rw [if_neg h]
            exact (Finset.sum_eq_zero fun t _ => if_neg fun ⟨h', _⟩ => h h').le
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> simp
  · intro w z n n' π o t l l' hπ _ _ _
    by_cases h : w = z
    · subst h
      rw [oneSym, diag_self, diag_self]
      have e : (o ∘ π = t ∘ π ∧ Function.Surjective (o ∘ π)) ↔ (o = t ∧ Function.Surjective o) := by
        rw [hπ.injective_comp_right.eq_iff]
        exact and_congr_right fun _ => ⟨fun h => h.of_comp, fun h => h.comp hπ⟩
      simp only [e]
    · rw [oneSym, diag_ne _ h, diag_ne _ h]
  · intro w z n o t l h
    obtain ⟨a, h1, h2⟩ := oneSym_const w z n o t
    rw [h1] at h
    rcases h2 with h2 | ⟨-, h3, h4, h5⟩
    · exact absurd h2 h
    · subst h4; exact ⟨h3, h5 ▸ h3⟩
  · intro w z n o t l _ h c c' hcc
    obtain ⟨a, h1, h2⟩ := oneSym_const w z n o t
    rw [h1] at h
    rcases h2 with h2 | ⟨-, h3, h4, h5⟩
    · exact absurd h2 h
    · subst h4
      have h6 : o = t := h5
      exact absurd (by rw [h6]) hcc

end

end IsingCompleteness.Spc
