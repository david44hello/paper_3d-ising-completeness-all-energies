-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Rn.Grid
public import IsingCompleteness.Rows.Rn.Limits

/-!
# The readings of boxes in several copies
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The probability of the value `x` given the spins of all copies, if the box `l` is read in the copy `c l`. -/
noncomputable def probN {κ : Type} {r q : ℕ} (c : Fin r → κ) (lo hi : Fin r → Vec3) (var : Fin r → NNReal) (bin : (Fin r → ℝ) → Fin q)
    (S : ScalingSequence) (k : ℕ) (x : Fin q) (σ : κ → Spins) : ℝ :=
  (Measure.pi fun l => gaussianReal (stepIntegral S k (lo l) (hi l) (σ (c l))) (var l)).real (bin ⁻¹' {x})

section
variable {κ : Type} {r q : ℕ} (c : Fin r → κ) (lo hi : Fin r → Vec3) (var : Fin r → NNReal) (bin : (Fin r → ℝ) → Fin q)

theorem probN_bdd (S : ScalingSequence) (k : ℕ) (x : Fin q) (σ : κ → Spins) :
    0 ≤ probN c lo hi var bin S k x σ ∧ probN c lo hi var bin S k x σ ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

theorem probN_local (S : ScalingSequence) (k a : ℕ) (hR : 1 ≤ S.R k)
    (hb : ∀ l, (-(a : ℝ) ≤ (lo l).1 ∧ (hi l).1 ≤ a) ∧ (-(a : ℝ) ≤ (lo l).2.1 ∧ (hi l).2.1 ≤ a) ∧
      -(a : ℝ) ≤ (lo l).2.2 ∧ (hi l).2.2 ≤ a) (x : Fin q) (σ τ : κ → Spins) (h : AgreeN (fun _ => cube (a * S.R k)) σ τ) :
    probN c lo hi var bin S k x σ = probN c lo hi var bin S k x τ := by
  have : ∀ l, stepIntegral S k (lo l) (hi l) (σ (c l)) = stepIntegral S k (lo l) (hi l) (τ (c l)) := by
    intro l
    rw [stepIntegral_eq S k a hR _ _ (hb l), stepIntegral_eq S k a hR _ _ (hb l)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h (c l) i hi]
  unfold probN
  simp only [this]

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a R r q : ℕ} (cc : Fin r → κ) {v w : Site → Fin r → ℝ} {A : ℝ} {Λ : Finset Site}

theorem binProb_congrN (hΛ : cube (a * R) ⊆ Λ) (hv : ∀ i c, 0 ≤ v i c) (hV : ∀ c, 0 < tot a R v c)
    (bin : (Fin r → ℝ) → Fin q) (x : Fin q) {σ τ : Row (κ × Λ)} (h : ∀ y : κ × Λ, (∃ c, cc c = y.1 ∧ v y.2.1 c ≠ 0) → σ y = τ y) :
    binProb (locN cc hΛ) (amp v w A) (proj a R v) bin x σ = binProb (locN cc hΛ) (amp v w A) (proj a R v) bin x τ := by
  have : (proj a R v).mulVec (sig (locN cc hΛ) (amp v w A) σ) = (proj a R v).mulVec (sig (locN cc hΛ) (amp v w A) τ) := by
    funext c
    rw [proj_sigN cc A hΛ hv hV, proj_sigN cc A hΛ hv hV]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h0 : v i c = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [ext_of_mem _ (hΛ hi), ext_of_mem _ (hΛ hi)]
      have h1 : part (cc c) σ ⟨i, hΛ hi⟩ = part (cc c) τ ⟨i, hΛ hi⟩ := h (cc c, ⟨i, hΛ hi⟩) ⟨c, rfl, h0⟩
      rw [h1]
  unfold binProb
  rw [this]

end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {F : ι → Set Vec3} {γ : ι → κ} {δ : κ → Vec3 → ℝ} {u : ℝ} {a m : ℕ}
  {s t : ℝ} {q : ℕ}

/-- The conditional probabilities of the readings are those of the projected data. -/
theorem prob_eqN (S : ScalingSequence) (k : ℕ) (g : GridN F γ δ u a m (S.R k) s) (ht : 0 < t)
    (bin : (Fin (shellN F u a m).card → ℝ) → Fin q) (hbin : Measurable bin) (x : Fin q) {Λ : Finset Site}
    (hΛ : cube (a * S.R k) ⊆ Λ) (σ : Row (κ × Λ)) :
    probN (boxCopy F γ u a m) (fun c => gridLo m s (boxSite F u a m c)) (fun c => gridHi m s (boxSite F u a m c)) (fun _ => noiseVar m s t)
        (fun y => bin fun c => (Real.sqrt (noiseVar m s t))⁻¹ * y c) S k x (extR Λ σ) =
      binProb (locN (boxCopy F γ u a m) hΛ) (amp (gv m s (boxSite F u a m) (S.R k)) (gw m s (boxSite F u a m) (S.R k))
        (Real.sqrt t * (S.R k : ℝ) ^ 3 / S.fieldScale k)) (proj a (S.R k) (gv m s (boxSite F u a m) (S.R k))) bin x σ := by
  obtain ⟨h1, h2⟩ := noiseVar_coe g.m_pos g.s_le ht
  have hv0 : 0 < Real.sqrt (noiseVar m s t) := Real.sqrt_pos.2 (by rw [h1]; exact h2)
  unfold probN binProb
  have hm1 : Measurable fun (n : Fin (shellN F u a m).card → ℝ) (c : Fin (shellN F u a m).card) =>
      stepIntegral S k (gridLo m s (boxSite F u a m c)) (gridHi m s (boxSite F u a m c))
        (extR Λ σ (boxCopy F γ u a m c)) + Real.sqrt (noiseVar m s t) * n c :=
    measurable_pi_iff.2 fun c => measurable_const.add (measurable_const.mul (measurable_pi_apply c))
  have hm2 : Measurable fun y : Fin (shellN F u a m).card → ℝ => bin fun c => (Real.sqrt (noiseVar m s t))⁻¹ * y c :=
    hbin.comp (measurable_pi_iff.2 fun c => measurable_const.mul (measurable_pi_apply c))
  rw [pi_gauss_affine, map_measureReal_apply hm1 (hm2 (MeasurableSet.singleton x))]
  congr 1
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have : (fun c => (Real.sqrt (noiseVar m s t))⁻¹ * (stepIntegral S k (gridLo m s (boxSite F u a m c))
      (gridHi m s (boxSite F u a m c)) (extR Λ σ (boxCopy F γ u a m c)) + Real.sqrt (noiseVar m s t) * n c)) = fun c =>
      (proj a (S.R k) (gv m s (boxSite F u a m) (S.R k))).mulVec (sig (locN (boxCopy F γ u a m) hΛ)
        (amp (gv m s (boxSite F u a m) (S.R k)) (gw m s (boxSite F u a m) (S.R k))
          (Real.sqrt t * (S.R k : ℝ) ^ 3 / S.fieldScale k)) σ) c + n c := by
    funext c
    rw [proj_sigN _ _ hΛ (fun i c => gv_nonneg _ _ _ _ i c) g.tot_pos, g.tot_eq, mul_add, ← mul_assoc _ _ (n c),
      inv_mul_cancel₀ hv0.ne', one_mul]
    congr 1
    rw [stepIntegral_eq S k a g.R_pos _ _ (g.box_bounds c), h1, Real.sqrt_div' _ ht.le]
    unfold gv extR
    have hV : 0 < ((1 - 2 * s) / (m : ℝ)) ^ 3 := by
      have := mul_pos h2 ht
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    have hV' := (Real.sqrt_pos.2 hV).ne'
    have ht' := (Real.sqrt_pos.2 ht).ne'
    have hS := (fieldScale_pos S g.R_pos).ne'
    field_simp
  rw [this]

end

end ReadingsAux
end IsingCompleteness
