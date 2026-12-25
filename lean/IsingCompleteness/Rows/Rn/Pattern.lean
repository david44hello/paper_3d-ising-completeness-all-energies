-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Local

/-!
# The bound for patterns in a finite ferromagnet with a height function

For an arbitrary finite set of sites `V`: the place of a site is given by a function `δ` that changes little along the bonds.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

section
variable {V : Type} [Fintype V] [DecidableEq V] {N r q m : ℕ}

/-- **The bound for patterns** on two sets of sites that are separated by the observed region. -/
theorem pattern_bound_gen (J : V → V → ℝ) (hsymm : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (δ : V → ℝ) (u ρ : ℝ) (hu : 0 < u)
    (hρu : ρ ≤ u) (hadj : ∀ x y, J x y ≠ 0 → |δ x - δ y| ≤ ρ)
    (s : Fin N → V) (α : Fin N → ℝ) (U : Matrix (Fin r) (Fin N) ℝ) (hU : U * U.transpose = 1)
    (bin : (Fin r → ℝ) → Fin q) (hbin : Measurable bin) (Am η ε₁ : ℝ)
    (hgood : GoodBins r q (2 * Real.exp (2 * (2 ^ 2 * Am))) ε₁ bin)
    (hmom : ∀ j : ℕ, 1 ≤ j → mean2 (isingWeight J 0) (fun σ τ => dot2 (sig s α) σ τ ^ (2 * j)) ≤ (Am * ((2 * j : ℕ) : ℝ)) ^ j)
    (hres : mean2 (isingWeight J 0) (fun σ τ => (dot2 (sig s α) σ τ - dot2 (fun σ => U.mulVec (sig s α σ)) σ τ) ^ 2) ≤ η)
    (dQ : ∀ x, ∀ σ τ : Row V, (∀ y, |δ y| ≤ 5 * u → σ y = τ y) → binProb s α U bin x σ = binProb s α U bin x τ)
    (I Jn An Bn : Finset V) (hI₀ : ∀ x, x ∈ I ↔ 5 * u < δ x ∧ δ x ≤ 6 * u)
    (hJ₀ : ∀ x, x ∈ Jn ↔ -(6 * u) ≤ δ x ∧ δ x < -(5 * u)) (hA₀ : ∀ x ∈ An, 8 * u < δ x) (hB₀ : ∀ x ∈ Bn, δ x < -(8 * u))
    (K : ℝ) (hK : 0 ≤ K)
    (hlo : ∀ a σ, Real.exp (-K) ≤ lik I An (isingWeight J 0) a σ) (hhi : ∀ a σ, lik I An (isingWeight J 0) a σ ≤ Real.exp K)
    (hlo' : ∀ a σ, Real.exp (-K) ≤ lik Jn Bn (isingWeight J 0) a σ) (hhi' : ∀ a σ, lik Jn Bn (isingWeight J 0) a σ ≤ Real.exp K)
    (B D : Fin m → Finset V) (hBD : ∀ g, B g ⊆ D g) (hcov : ∀ x, |δ x| ≤ ρ → ∃ g, x ∈ B g) (κ : ℝ)
    (hosc : ∀ g, ∀ P : Finset V, Disjoint (D g) P → ∀ η : Row V, obsMean (prec s α) (pinW P η (isingWeight J 0))
      (fun y => oscW (B g) (tiltW y (pinW P η (isingWeight J 0))) (extr I An (isingWeight J 0))) ≤ κ)
    (a b : Row V) :
    |meanW (isingWeight J 0) (fun σ => pat An a σ * pat Bn b σ) -
      ∑ x, meanW (isingWeight J 0) (fun σ => pat An a σ * binProb s α U bin x σ) *
        meanW (isingWeight J 0) (fun σ => pat Bn b σ * binProb s α U bin x σ) / meanW (isingWeight J 0) (binProb s α U bin x)| ≤
      (Real.exp (2 * K) ^ 2 * (m * (Real.exp K * κ)) + 2 * Real.exp K ^ 2 * binError Am η ε₁) *
        (meanW (isingWeight J 0) (pat An a) * meanW (isingWeight J 0) (pat Bn b)) := by
  classical
  have hz : ∀ x y, ¬ |δ x - δ y| ≤ ρ → J x y = 0 ∧ J y x = 0 := fun x y h => by
    have h1 : J x y = 0 := by by_contra h2; exact h (hadj x y h2)
    exact ⟨h1, by rw [hsymm]; exact h1⟩
  have hW : ∀ σ, 0 < isingWeight J 0 σ := fun σ => ising_pos _ _ σ
  set W := isingWeight J 0 with hWd
  set Q : Fin q → Row V → ℝ := fun x => binProb s α U bin x with hQ
  -- the first replacement
  have sep1 : ∀ x y : V, x ∉ I → y ∉ I → 5 * u < δ x → ¬ 5 * u < δ y → J x y = 0 ∧ J y x = 0 := by
    intro x y hx _ h1 h2
    refine hz x y fun h => ?_
    rw [hI₀] at hx
    have h3 : 6 * u < δ x := by by_contra h4; exact hx ⟨h1, not_lt.1 h4⟩
    have := (le_abs_self _).trans h
    linarith [not_lt.1 h2]
  have sep2 : ∀ x y : V, x ∉ Jn → y ∉ Jn → δ x < -(5 * u) → ¬ δ y < -(5 * u) → J x y = 0 ∧ J y x = 0 := by
    intro x y hx _ h1 h2
    refine hz x y fun h => ?_
    rw [hJ₀] at hx
    have h3 : δ x < -(6 * u) := by by_contra h4; exact hx ⟨not_lt.1 h4, h1⟩
    have := (abs_le.1 h).1
    linarith [not_lt.1 h2]
  have dA : ∀ σ τ : Row V, (∀ x : V, 5 * u < δ x ∨ x ∈ I → σ x = τ x) → pat An a σ = pat An a τ := fun σ τ h =>
    pat_congr fun x hx => h x (Or.inl (by linarith [hA₀ _ hx]))
  have dB : ∀ σ τ : Row V, (∀ x : V, δ x < -(5 * u) ∨ x ∈ Jn → σ x = τ x) → pat Bn b σ = pat Bn b τ := fun σ τ h =>
    pat_congr fun x hx => h x (Or.inl (by linarith [hB₀ _ hx]))
  have dB1 : ∀ σ τ : Row V, (∀ x : V, ¬ 5 * u < δ x ∨ x ∈ I → σ x = τ x) → pat Bn b σ = pat Bn b τ := fun σ τ h =>
    pat_congr fun x hx => h x (Or.inl (by linarith [hB₀ _ hx]))
  have dQ1 : ∀ x, ∀ σ τ : Row V, (∀ y : V, ¬ 5 * u < δ y ∨ y ∈ I → σ y = τ y) → Q x σ = Q x τ := fun x σ τ h =>
    dQ x σ τ fun y hy => h y (Or.inl (not_lt.2 (abs_le.1 hy).2))
  have dQ2 : ∀ x, ∀ σ τ : Row V, (∀ y : V, ¬ δ y < -(5 * u) ∨ y ∈ Jn → σ y = τ y) → Q x σ = Q x τ := fun x σ τ h =>
    dQ x σ τ fun y hy => h y (Or.inl (not_lt.2 (abs_le.1 hy).1))
  have dC : ∀ σ τ : Row V, (∀ x : V, ¬ δ x < -(5 * u) ∨ x ∈ Jn → σ x = τ x) → cmean I W (pat An a) σ = cmean I W (pat An a) τ :=
    fun σ τ h => cmean_congr I W _ fun x hx => h x (Or.inl (by
      have := ((hI₀ x).1 hx).1; linarith))
  have m1 : ∀ H : Row V → ℝ, (∀ σ τ : Row V, (∀ x : V, ¬ 5 * u < δ x ∨ x ∈ I → σ x = τ x) → H σ = H τ) →
      meanW W (fun σ => pat An a σ * H σ) = meanW W fun σ => cmean I W (pat An a) σ * H σ := fun H hH =>
    markov J 0 I (fun x => 5 * u < δ x) sep1 (pat An a) H dA hH
  have m2 : ∀ H : Row V → ℝ, (∀ σ τ : Row V, (∀ x : V, ¬ δ x < -(5 * u) ∨ x ∈ Jn → σ x = τ x) → H σ = H τ) →
      meanW W (fun σ => pat Bn b σ * H σ) = meanW W fun σ => cmean Jn W (pat Bn b) σ * H σ := fun H hH =>
    markov J 0 Jn (fun x => δ x < -(5 * u)) sep2 (pat Bn b) H dB hH
  set pA := meanW W (pat An a) with hpA
  set pB := meanW W (pat Bn b) with hpB
  have hpA0 : 0 < pA := meanW_pat_pos hW An a
  have hpB0 : 0 < pB := meanW_pat_pos hW Bn b
  let F : Row V → ℝ := lik I An W a
  let G : Row V → ℝ := lik Jn Bn W b
  have hFc : ∀ σ, cmean I W (pat An a) σ = pA * F σ := fun σ => by
    simp only [F, lik]; rw [mul_div_cancel₀ _ hpA0.ne']
  have hGc : ∀ σ, cmean Jn W (pat Bn b) σ = pB * G σ := fun σ => by
    simp only [G, lik]; rw [mul_div_cancel₀ _ hpB0.ne']
  have t1 : meanW W (fun σ => pat An a σ * pat Bn b σ) = pA * pB * meanW W fun σ => F σ * G σ := by
    rw [m1 _ dB1]
    have : (fun σ => cmean I W (pat An a) σ * pat Bn b σ) = fun σ => pat Bn b σ * cmean I W (pat An a) σ := by
      funext σ; ring
    rw [this, m2 _ dC, ← meanW_const_mul]
    congr 1
    funext σ
    rw [hFc, hGc]; ring
  have t2 : ∀ x, meanW W (fun σ => pat An a σ * Q x σ) = pA * meanW W fun σ => F σ * Q x σ := fun x => by
    rw [m1 _ (dQ1 x), ← meanW_const_mul]
    congr 1
    funext σ
    rw [hFc]; ring
  have t3 : ∀ x, meanW W (fun σ => pat Bn b σ * Q x σ) = pB * meanW W fun σ => G σ * Q x σ := fun x => by
    rw [m2 _ (dQ2 x), ← meanW_const_mul]
    congr 1
    funext σ
    rw [hGc]; ring
  -- the screening
  have hsep : ∀ (y : V → ℝ) (η : Row V), covW (pinW (Finset.univ.biUnion B) η (tiltW y W)) (extr I An W) (extr Jn Bn W) = 0 := by
    intro y η
    rw [hWd, tiltW_ising, ← hWd]
    refine sub_eq_zero.2 (sep_mean J (0 + y) _ η (fun x => 0 ≤ δ x) (fun x x' h1 h2 h3 h4 => ?_) _ _
      (fun σ τ h => ?_) fun σ τ h => ?_)
    · refine hz x x' fun h => h1 ?_
      have h5 := abs_le.1 h
      obtain ⟨g, hg⟩ := hcov x (by rw [abs_of_nonneg h3]; linarith [not_le.1 h4])
      exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, hg⟩
    · exact extr_congr I An W fun x hx => h x (Or.inl (by
        have := ((hI₀ x).1 hx).1; linarith))
    · exact extr_congr Jn Bn W fun x hx => h x (Or.inl (by
        have := ((hJ₀ x).1 hx).2; linarith))
  have hκ := screen_lik J hsymm hJ (prec s α) I An Jn Bn K hlo hhi hlo' hhi' B D hBD κ hosc hsep a b
  have habs : ∀ (P A : Finset V), (∀ a σ, Real.exp (-K) ≤ lik P A W a σ) → (∀ a σ, lik P A W a σ ≤ Real.exp K) →
      ∀ a σ, |lik P A W a σ| ≤ Real.exp K := fun P A h1 h2 a σ => by
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (h1 a σ))]; exact h2 a σ
  have hcore := core hW s α U hU bin hbin Am η ε₁ hgood hmom hres
    F G (Real.exp K) (Real.one_le_exp hK) (habs _ _ hlo hhi a) (habs _ _ hlo' hhi' b) _ hκ
  change |meanW W (fun σ => pat An a σ * pat Bn b σ) - ∑ x, meanW W (fun σ => pat An a σ * Q x σ) *
    meanW W (fun σ => pat Bn b σ * Q x σ) / meanW W (Q x)| ≤ _
  simp only [t1, t2, t3]
  have e : pA * pB * meanW W (fun σ => F σ * G σ) - ∑ x, pA * meanW W (fun σ => F σ * Q x σ) *
      (pB * meanW W fun σ => G σ * Q x σ) / meanW W (Q x) = pA * pB * (meanW W (fun σ => F σ * G σ) -
        ∑ x, meanW W (fun σ => F σ * Q x σ) * meanW W (fun σ => G σ * Q x σ) / meanW W (Q x)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, abs_mul, abs_of_pos (mul_pos hpA0 hpB0), mul_comm]
  exact mul_le_mul_of_nonneg_right hcore (mul_pos hpA0 hpB0).le

end

end ReadingsAux
end IsingCompleteness
