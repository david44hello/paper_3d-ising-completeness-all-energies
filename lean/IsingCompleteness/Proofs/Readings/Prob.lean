-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Grid

/-!
# The finite readings: the integrals of the step field over the shrunk boxes with Gaussian noise
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory ProbabilityTheory

theorem gauss_affine (μ : ℝ) (v : NNReal) (n : ℝ → ℝ) (hn : n = fun t => μ + Real.sqrt v * t) :
    (gaussianReal 0 1).map n = gaussianReal μ v := by
  subst hn
  have h1 : (fun t : ℝ => μ + Real.sqrt v * t) = (fun t => μ + t) ∘ fun t => Real.sqrt v * t := rfl
  rw [h1, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul _), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt]

theorem pi_gauss_affine {κ : Type} [Fintype κ] (μ : κ → ℝ) (v : κ → NNReal) :
    Measure.pi (fun c => gaussianReal (μ c) (v c)) = (stdN κ).map fun n c => μ c + Real.sqrt (v c) * n c := by
  refine Measure.pi_eq fun S hS => ?_
  have hm : Measurable fun (n : κ → ℝ) (c : κ) => μ c + Real.sqrt (v c) * n c :=
    measurable_pi_iff.2 fun c => measurable_const.add (measurable_const.mul (measurable_pi_apply c))
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have e : (fun (n : κ → ℝ) (c : κ) => μ c + Real.sqrt (v c) * n c) ⁻¹' (Set.univ.pi S) =
      Set.univ.pi fun c => (fun t : ℝ => μ c + Real.sqrt (v c) * t) ⁻¹' S c := by
    ext n
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  unfold stdN
  rw [e, Measure.pi_pi]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hm1 : Measurable fun t : ℝ => μ c + Real.sqrt (v c) * t := by fun_prop
  rw [← gauss_affine (μ c) (v c) _ rfl, Measure.map_apply hm1 (hS c)]

/-- The step integral over a box in the range of the sum. -/
theorem stepIntegral_eq (S : ScalingSequence) (k a : ℕ) (hR : 1 ≤ S.R k) (lo hi : Vec3)
    (hb : (-(a : ℝ) ≤ lo.1 ∧ hi.1 ≤ a) ∧ (-(a : ℝ) ≤ lo.2.1 ∧ hi.2.1 ≤ a) ∧ -(a : ℝ) ≤ lo.2.2 ∧ hi.2.2 ≤ a) (σ : Spins) :
    stepIntegral S k lo hi σ = (S.fieldScale k)⁻¹ * (S.R k : ℝ) ^ 3 *
      ∑ i ∈ cube (a * S.R k), cellv (S.R k) i lo hi * spin (σ i) := by
  unfold stepIntegral
  simp only [cellv_eq_volume hR]
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := cube (a * S.R k))]
  · exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi'
    have h0 : cellv (S.R k) i lo hi ≠ 0 := fun h => hi' (by
      change (S.R k : ℝ) ^ 3 * cellv (S.R k) i lo hi * spin (σ i) = 0
      rw [h, mul_zero, zero_mul])
    have hR0 : (0 : ℝ) < S.R k := by positivity
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := cellv_ne h0
    have key : ∀ (n : ℤ) (l l' : ℝ), -(a : ℝ) ≤ l → l' ≤ a → l < ((n : ℝ) + 1 / 2) / S.R k → ((n : ℝ) - 1 / 2) / S.R k < l' →
        -((a * S.R k : ℕ) : ℤ) ≤ n ∧ n ≤ ((a * S.R k : ℕ) : ℤ) := by
      intro n l l' k1 k2 k3 k4
      have k5 := k1.trans_lt k3
      have k6 := k4.trans_le k2
      rw [lt_div_iff₀ hR0] at k5
      rw [div_lt_iff₀ hR0] at k6
      have k7 : (-((a * S.R k : ℕ) : ℤ) : ℝ) < (n : ℝ) + 1 := by push_cast; linarith
      have k8 : (n : ℝ) < (((a * S.R k : ℕ) : ℤ) : ℝ) + 1 := by push_cast; linarith
      have k7' : -((a * S.R k : ℕ) : ℤ) < n + 1 := by exact_mod_cast k7
      have k8' : n < ((a * S.R k : ℕ) : ℤ) + 1 := by exact_mod_cast k8
      omega
    rw [Finset.mem_coe, mem_cube]
    exact ⟨key _ _ _ hb.1.1 hb.1.2 h1 h2, key _ _ _ hb.2.1.1 hb.2.1.2 h3 h4, key _ _ _ hb.2.2.1 hb.2.2.2 h5 h6⟩

section
variable (a m : ℕ) (s t : ℝ)

/-- The variance of the noise. -/
noncomputable def noiseVar : NNReal := Real.toNNReal (((1 - 2 * s) / m) ^ 3 / t)

variable {lo hi u a m s t}

theorem noiseVar_coe (hm : 1 ≤ m) (hs : s ≤ 1 / 4) (ht : 0 < t) : ((noiseVar m s t : NNReal) : ℝ) = ((1 - 2 * s) / m) ^ 3 / t ∧
    0 < ((1 - 2 * s) / (m : ℝ)) ^ 3 / t := by
  have hm0 : (0 : ℝ) < m := by positivity
  have : 0 < 1 - 2 * s := by linarith
  have h : 0 < ((1 - 2 * s) / (m : ℝ)) ^ 3 / t := by positivity
  exact ⟨Real.coe_toNNReal _ h.le, h⟩

end

end ReadingsAux
end IsingCompleteness
