-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.ReconstructFourier
public import IsingCompleteness.Limit.ReconstructMult

/-!
# The vectors of the Euclidean field with a cutoff

The field `field_laplace` of `ScalingLimit` speaks about the values of the energy-momentum transform where the energies are above `-1/2`.
Every ordered product has a Schwartz function with these values: the inverse transform of the multiplier with a smooth cutoff.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators SchwartzMap ContDiff
open MeasureTheory Filter Topology IsingCompleteness.Span

namespace Rec
variable {S : ScalingSequence} {n : ℕ}

/-- The assumption `field_laplace` in terms of the transforms. -/
lemma laplace (T : ScalingLimit S) {f : Fin n → Vec3 → ℝ} (hf : Ord f) (g : 𝓢(EE n, ℂ))
    (h : ∀ k : EE n, (∀ l, -(1 / 2) ≤ sm l k) → Tr g k = ∏ l, Lf (f l) (k l)) :
    T.locVec n f (fun x => ((∏ i, x i : ℝ) : ℂ)) = T.field n g := by
  refine T.field_laplace n f hf.pos hf.ord g fun k hk => (h k hk).trans ?_
  rw [prod_Lf]
  refine integral_congr_ae (Eventually.of_forall fun x => Finset.prod_congr rfl fun l _ => ?_)
  simp only [Lk]
  push_cast
  ring

/-- Test functions with given transforms. -/
lemma exists_test {θ : ℝ → ℝ} (hθ : Adm θ) {f : Fin n → Vec3 → ℝ} (hf : Ord f) :
    ∃ g : 𝓢(EE n, ℂ), (∀ x, g x = ∫ k, euclideanMultiplier n f θ k * ch k x) ∧
      ∀ k, Tr g k = (∏ l, (θ (sm l k) : ℂ)) * ∏ l, Lf (f l) (k l) := by
  obtain ⟨M, hM⟩ := exists_schwartz_prod hθ hf
  obtain ⟨g, h1, h2⟩ := exists_inverse (cn n • M)
  have h3 : ∀ k, (cn n • M) k = euclideanMultiplier n f θ k := fun k => by
    rw [euclideanMultiplier_eq, ← hM]
    rfl
  refine ⟨g, fun x => ?_, fun k => ?_⟩
  · rw [h1]
    simp only [h3]
  · rw [h2, h3, euclideanMultiplier_eq, ← mul_assoc, cn, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')), one_mul]

end Rec

/-- **A product of smeared fields at ordered Euclidean times is the Wightman field smeared with the function whose energy-momentum
transform is `euclideanMultiplier`.** -/
theorem ScalingLimit.field_euclidean {S : ScalingSequence} (T : ScalingLimit S) :
    ∀ (n : ℕ) (f : Fin n → Vec3 → ℝ) (θ : ℝ → ℝ), (∀ i, IsPosTest (f i)) →
    (∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x.2.2 < y.2.2) → ContDiff ℝ (⊤ : ℕ∞) θ →
    (∀ s, -(1 / 2) ≤ s → θ s = 1) → (∀ s ≤ -1, θ s = 0) → ∃ g : 𝓢(Fin n → Vec3, ℂ),
      (∀ x, g x = ∫ k : Fin n → Vec3, euclideanMultiplier n f θ k *
        Complex.exp (-(Complex.I * ((∑ i, mink (k i) (x i) : ℝ) : ℂ)))) ∧
      T.locVec n f (fun x => ((∏ i, x i : ℝ) : ℂ)) = T.field n g := by
  intro n f θ hpos hord hθ h1 h0
  have hf : Ord f := ⟨hpos, hord⟩
  obtain ⟨g, hg1, hg2⟩ := Rec.exists_test (Rec.adm_of hθ h1 h0) hf
  refine ⟨g, hg1, Rec.laplace T hf g fun k hk => ?_⟩
  rw [hg2, Finset.prod_eq_one fun l _ => by rw [h1 _ (hk l), Complex.ofReal_one], one_mul]

end IsingCompleteness
