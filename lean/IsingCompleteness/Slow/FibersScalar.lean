-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.Statements
public import IsingCompleteness.Defs.Challenge

/-!
# The derivative in the momentum by the generators of the boosts

`∂_j G = -K_j (G / ω) + p_j / (2 ω²) G + i n a_j / ω G`, and `i n m G = [K_1, K_2] (ω G) + K_2 (p_1 G) - K_1 (p_2 G)`. So the derivative in the momentum is a combination of at most two boosts with coefficients that do not depend on the spin `n`.
-/

@[expose] public section

namespace IsingCompleteness.Fib
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The positive masses. -/
def Up : Set ((ℝ × ℝ) × ℝ) := {q | 0 < q.2}

lemma isOpen_up : IsOpen Up := isOpen_lt continuous_const continuous_snd

/-- Coefficients: smooth functions on the positive masses. -/
def IsCoef (c : (ℝ × ℝ) × ℝ → ℂ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) c Up

lemma omega_pos {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : 0 < omega q.2 q.1 := by
  unfold omega; exact Real.sqrt_pos.2 (by positivity)

lemma omega_sq (q : (ℝ × ℝ) × ℝ) : omega q.2 q.1 ^ 2 = q.2 ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2 := by
  unfold omega; exact Real.sq_sqrt (by positivity)

lemma en_ne {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : en q ≠ 0 := by
  unfold en; exact_mod_cast (omega_pos hq).ne'

lemma en_add_ne {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : en q + (q.2 : ℂ) ≠ 0 := by
  unfold en; exact_mod_cast (add_pos (omega_pos hq) hq).ne'

lemma en_sq (q : (ℝ × ℝ) × ℝ) : en q ^ 2 = (q.2 : ℂ) ^ 2 + (q.1.1 : ℂ) ^ 2 + (q.1.2 : ℂ) ^ 2 := by
  unfold en; exact_mod_cast omega_sq q

lemma coef_ofReal {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Up) : IsCoef fun q => (f q : ℂ) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

lemma coef_omega : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => omega q.2 q.1) Up := by
  unfold omega
  refine ContDiffOn.sqrt (by fun_prop) fun q hq => ?_
  have : 0 < q.2 := hq
  positivity

lemma coef_en : IsCoef en := coef_ofReal coef_omega

lemma coef_mass : IsCoef fun q => (q.2 : ℂ) := coef_ofReal (by fun_prop)

lemma coef_fst : IsCoef fun q => (q.1.1 : ℂ) := coef_ofReal (by fun_prop)

lemma coef_snd : IsCoef fun q => (q.1.2 : ℂ) := coef_ofReal (by fun_prop)

lemma coef_mom (j : Fin 2) : IsCoef (momC j) := by
  fin_cases j
  · exact coef_fst
  · exact coef_snd

lemma IsCoef.mul {c d : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) (hd : IsCoef d) : IsCoef fun q => c q * d q := ContDiffOn.mul hc hd

lemma IsCoef.add {c d : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) (hd : IsCoef d) : IsCoef fun q => c q + d q := ContDiffOn.add hc hd

lemma IsCoef.neg {c : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) : IsCoef fun q => -c q := ContDiffOn.neg hc

lemma IsCoef.inv {c : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) (h : ∀ q ∈ Up, c q ≠ 0) : IsCoef fun q => (c q)⁻¹ := ContDiffOn.inv hc h

lemma coef_const (a : ℂ) : IsCoef fun _ => a := contDiffOn_const

lemma coef_spin (j : Fin 2) : IsCoef (spinC j) := by
  have h : IsCoef fun q => (en q + (q.2 : ℂ))⁻¹ := (coef_en.add coef_mass).inv fun q hq => en_add_ne hq
  fin_cases j
  · exact coef_snd.mul h
  · exact (coef_fst.mul h).neg

lemma IsCoef.momD {c : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) (j : Fin 2) : IsCoef (momD j c) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ c) Up := hc.fderiv_of_isOpen isOpen_up (by simp)
  exact h.clm_apply contDiffOn_const

lemma IsCoef.differentiableAt {c : (ℝ × ℝ) × ℝ → ℂ} (hc : IsCoef c) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ Up) : DifferentiableAt ℝ c q :=
  (hc.contDiffAt (isOpen_up.mem_nhds hq)).differentiableAt (by simp)

end IsingCompleteness.Fib

namespace IsingCompleteness
open Fib

/-! ### Test functions -/

lemma IsMomTest.coef {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) : IsCoef G := hG.smooth.contDiffOn

/-- A function that is smooth at positive masses and vanishes outside of the support of a test function is a test function. -/
lemma IsMomTest.of_coef {G F : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (hF : IsCoef F) (h : tsupport F ⊆ tsupport G) : IsMomTest F where
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ tsupport F
    · exact hF.contDiffAt (isOpen_up.mem_nhds (hG.pos (h hq)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hq)
  compact := hG.compact.of_isClosed_subset (isClosed_tsupport _) h
  pos := h.trans hG.pos

lemma IsMomTest.mul {G c : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (hc : IsCoef c) : IsMomTest fun q => c q * G q :=
  hG.of_coef (IsCoef.mul hc hG.coef) (tsupport_mul_subset_right (f := c) (g := G))

lemma tsupport_momD (j : Fin 2) (G : (ℝ × ℝ) × ℝ → ℂ) : tsupport (momD j G) ⊆ tsupport G := by
  refine closure_minimal (fun q hq => ?_) (isClosed_tsupport _)
  by_contra h
  have h1 : fderiv ℝ G q = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]; simp
  exact hq (by simp [momD, h1])

lemma IsMomTest.der {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (j : Fin 2) : IsMomTest (momD j G) :=
  hG.of_coef (IsCoef.momD hG.coef j) (tsupport_momD j G)

lemma IsMomTest.add {G F : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (hF : IsMomTest F) : IsMomTest fun q => G q + F q where
  smooth := hG.smooth.add hF.smooth
  compact := hG.compact.add hF.compact
  pos := (tsupport_add G F).trans (Set.union_subset hG.pos hF.pos)

lemma IsMomTest.gen {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsMomTest G) (j : Fin 2) (n : ℤ) : IsMomTest (boostGen j n G) := by
  have h1 : IsCoef (boostGen j n G) := by
    refine IsCoef.add (IsCoef.neg (IsCoef.add (coef_en.mul (IsCoef.momD hG.coef j)) (IsCoef.mul ((coef_mom j).mul (IsCoef.inv ((coef_const 2).mul coef_en) fun q hq => mul_ne_zero two_ne_zero (en_ne hq))) hG.coef)))
      (((coef_const (Complex.I * n)).mul (coef_spin j)).mul hG.coef)
  refine hG.of_coef h1 (closure_minimal (fun q hq => ?_) (isClosed_tsupport _))
  by_contra h
  have h2 : G q = 0 := image_eq_zero_of_notMem_tsupport h
  have h3 : IsingCompleteness.momD j G q = 0 := image_eq_zero_of_notMem_tsupport fun hh => h (tsupport_momD j G hh)
  exact hq (by simp [boostGen, h2, h3])

end IsingCompleteness

namespace IsingCompleteness.Fib

/-! ### Derivatives along lines -/

lemma momD_eq {c : (ℝ × ℝ) × ℝ → ℂ} {q : (ℝ × ℝ) × ℝ} {j : Fin 2} {v : ℂ} (hc : DifferentiableAt ℝ c q) (h : HasLineDerivAt ℝ c v q (momDir j)) : momD j c q = v :=
  hc.hasFDerivAt.hasLineDerivAt (momDir j) |>.unique h

lemma line_of {c : (ℝ × ℝ) × ℝ → ℂ} {q : (ℝ × ℝ) × ℝ} (j : Fin 2) (hc : DifferentiableAt ℝ c q) : HasLineDerivAt ℝ c (momD j c q) q (momDir j) :=
  hc.hasFDerivAt.hasLineDerivAt (momDir j)

lemma line_mul {c d : (ℝ × ℝ) × ℝ → ℂ} {q v : (ℝ × ℝ) × ℝ} {a b : ℂ} (hc : HasLineDerivAt ℝ c a q v) (hd : HasLineDerivAt ℝ d b q v) :
    HasLineDerivAt ℝ (fun q => c q * d q) (a * d q + c q * b) q v := by
  have h := HasDerivAt.mul (𝕜 := ℝ) hc hd
  simpa [HasLineDerivAt, Pi.mul_def] using h

lemma line_add {c d : (ℝ × ℝ) × ℝ → ℂ} {q v : (ℝ × ℝ) × ℝ} {a b : ℂ} (hc : HasLineDerivAt ℝ c a q v) (hd : HasLineDerivAt ℝ d b q v) :
    HasLineDerivAt ℝ (fun q => c q + d q) (a + b) q v := HasDerivAt.add (𝕜 := ℝ) hc hd

lemma line_neg {c : (ℝ × ℝ) × ℝ → ℂ} {q v : (ℝ × ℝ) × ℝ} {a : ℂ} (hc : HasLineDerivAt ℝ c a q v) :
    HasLineDerivAt ℝ (fun q => -c q) (-a) q v := HasDerivAt.neg (𝕜 := ℝ) hc

lemma line_inv {c : (ℝ × ℝ) × ℝ → ℂ} {q v : (ℝ × ℝ) × ℝ} {a : ℂ} (hc : HasLineDerivAt ℝ c a q v) (h0 : c q ≠ 0) :
    HasLineDerivAt ℝ (fun q => (c q)⁻¹) (-a / c q ^ 2) q v := by
  have h := HasDerivAt.inv (𝕜 := ℝ) hc (by simpa using h0)
  simpa [HasLineDerivAt, Pi.inv_def] using h

lemma line_const (a : ℂ) (q v : (ℝ × ℝ) × ℝ) : HasLineDerivAt ℝ (fun _ => a) 0 q v := hasDerivAt_const _ _

lemma line_mass (j : Fin 2) (q : (ℝ × ℝ) × ℝ) : HasLineDerivAt ℝ (fun q : (ℝ × ℝ) × ℝ => (q.2 : ℂ)) 0 q (momDir j) := by
  have h : (fun t : ℝ => (((q + t • momDir j).2 : ℝ) : ℂ)) = fun _ => (q.2 : ℂ) := by
    funext t; fin_cases j <;> simp [momDir]
  unfold HasLineDerivAt; rw [h]; exact hasDerivAt_const _ _

lemma line_mom (j k : Fin 2) (q : (ℝ × ℝ) × ℝ) : HasLineDerivAt ℝ (momC k) (if j = k then 1 else 0) q (momDir j) := by
  have hid : ∀ a : ℝ, HasDerivAt (fun t : ℝ => ((a + t : ℝ) : ℂ)) 1 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).ofReal_comp
  unfold HasLineDerivAt
  fin_cases j <;> fin_cases k
  · simpa [momC, momDir] using hid q.1.1
  · simpa [momC, momDir] using hasDerivAt_const (0 : ℝ) (q.1.2 : ℂ)
  · simpa [momC, momDir] using hasDerivAt_const (0 : ℝ) (q.1.1 : ℂ)
  · simpa [momC, momDir] using hid q.1.2

lemma line_en (j : Fin 2) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : HasLineDerivAt ℝ en (momC j q / en q) q (momDir j) := by
  have hd := line_of j (coef_en.differentiableAt (q := q) hq)
  have h1 := line_mul hd hd
  have h2 : HasLineDerivAt ℝ (fun q => en q * en q) (2 * momC j q) q (momDir j) := by
    have e : (fun q : (ℝ × ℝ) × ℝ => en q * en q) = fun q => ((q.2 : ℂ) * (q.2 : ℂ) + momC 0 q * momC 0 q) + momC 1 q * momC 1 q := by
      funext q; have := en_sq q; simp only [momC]; simp; linear_combination this
    rw [e]
    have h := line_add (line_add (line_mul (line_mass j q) (line_mass j q)) (line_mul (line_mom j 0 q) (line_mom j 0 q))) (line_mul (line_mom j 1 q) (line_mom j 1 q))
    convert h using 1
    fin_cases j <;> simp <;> ring
  have h3 := h1.unique h2
  have h4 : momD j en q = momC j q / en q := by
    rw [eq_div_iff (en_ne hq)]; linear_combination h3 / 2
  rwa [h4] at hd

/-- Mixed derivatives in the momenta commute. -/
lemma momD_comm {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsCoef G) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) : momD 0 (momD 1 G) q = momD 1 (momD 0 G) q := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) G q := hG.contDiffAt (isOpen_up.mem_nhds hq)
  have hs : IsSymmSndFDerivAt ℝ G q := hc.isSymmSndFDerivAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ G) q := (hc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have key : ∀ i j : Fin 2, momD i (momD j G) q = fderiv ℝ (fderiv ℝ G) q (momDir i) (momDir j) := by
    intro i j
    change fderiv ℝ (fun q => fderiv ℝ G q (momDir j)) q (momDir i) = _
    rw [fderiv_clm_apply hf (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

/-- The value of the generator from the values of the function and of its derivative. -/
lemma gen_eq {G : (ℝ × ℝ) × ℝ → ℂ} {q : (ℝ × ℝ) × ℝ} {j : Fin 2} {n : ℤ} {d : ℂ} (h : momD j G q = d) :
    boostGen j n G q = -(en q * d + momC j q / (2 * en q) * G q) + Complex.I * n * spinC j q * G q := by rw [boostGen, h]

/-- The first identity: the derivative in the momentum is a boost, up to a multiplication and the spin. -/
lemma momD_identity {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsCoef G) (j : Fin 2) (n : ℤ) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) :
    momD j G q = -boostGen j n (fun q => (en q)⁻¹ * G q) q + momC j q / (2 * en q ^ 2) * G q + Complex.I * n * (spinC j q * (en q)⁻¹ * G q) := by
  have h0 := en_ne hq
  have h1 := line_mul (line_inv (line_en j hq) h0) (line_of j (hG.differentiableAt (q := q) hq))
  have h2 : DifferentiableAt ℝ (fun q => (en q)⁻¹ * G q) q := (IsCoef.mul (coef_en.inv fun q hq => en_ne hq) hG).differentiableAt hq
  rw [gen_eq (momD_eq h2 h1)]
  field_simp
  ring

/-- The boost of `ω G`, with the derivatives written out. -/
lemma gen_en {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsCoef G) (j : Fin 2) (n : ℤ) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) :
    boostGen j n (fun q => en q * G q) q = (-(momC j q * G q) + -(en q * en q * momD j G q)) + (-(1 / 2) * (momC j q * G q) + Complex.I * n * (spinC j q * (en q * G q))) := by
  have h0 := en_ne hq
  have h1 := line_mul (line_en j hq) (line_of j (hG.differentiableAt (q := q) hq))
  have h2 : DifferentiableAt ℝ (fun q => en q * G q) q := (IsCoef.mul coef_en hG).differentiableAt hq
  rw [gen_eq (momD_eq h2 h1)]
  field_simp
  ring

/-- The second identity: the spin is a combination of two boosts. -/
lemma spin_identity {G : (ℝ × ℝ) × ℝ → ℂ} (hG : IsCoef G) (n : ℤ) {q : (ℝ × ℝ) × ℝ} (hq : 0 < q.2) :
    Complex.I * n * ((q.2 : ℂ) * G q) = boostGen 0 n (boostGen 1 n fun q => en q * G q) q - boostGen 1 n (boostGen 0 n fun q => en q * G q) q +
      boostGen 1 n (fun q => (q.1.1 : ℂ) * G q) q - boostGen 0 n (fun q => (q.1.2 : ℂ) * G q) q := by
  have h0 := en_ne hq
  have h0' := en_add_ne hq
  have hU := isOpen_up.mem_nhds (show q ∈ Up from hq)
  have hdG : DifferentiableAt ℝ G q := hG.differentiableAt hq
  have hds : ∀ j, HasLineDerivAt ℝ (fun q => (en q + (q.2 : ℂ))⁻¹) (-(momC j q / en q) / (en q + (q.2 : ℂ)) ^ 2) q (momDir j) := fun j => by
    simpa using line_inv (line_add (line_en j hq) (line_mass j q)) h0'
  have hgc : ∀ j, IsCoef (boostGen j n fun q => en q * G q) := fun j => by
    refine IsCoef.add (IsCoef.neg (IsCoef.add (coef_en.mul (IsCoef.momD (coef_en.mul hG) j)) (IsCoef.mul ((coef_mom j).mul (IsCoef.inv ((coef_const 2).mul coef_en) fun q hq => mul_ne_zero two_ne_zero (en_ne hq))) (coef_en.mul hG))))
      (((coef_const (Complex.I * n)).mul (coef_spin j)).mul (coef_en.mul hG))
  -- the derivative of the second boost in the first direction, and the other way round
  have hA : ∀ j k : Fin 2, ∀ s : ℂ, HasLineDerivAt ℝ (spinC k) s q (momDir j) →
      momD j (boostGen k n fun q => en q * G q) q =
        (-((if j = k then 1 else 0) * G q + momC k q * momD j G q) + -((momC j q / en q * en q + en q * (momC j q / en q)) * momD k G q + en q * en q * momD j (momD k G) q)) +
          (-(1 / 2) * ((if j = k then 1 else 0) * G q + momC k q * momD j G q) + Complex.I * n * (s * (en q * G q) + spinC k q * (momC j q / en q * G q + en q * momD j G q))) := by
    intro j k s hs
    refine momD_eq ((hgc k).differentiableAt hq) (HasLineDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem hU fun q' hq' => gen_en hG k n hq'))
    have e1 := line_mul (line_mom j k q) (line_of j hdG)
    have e2 := line_mul (line_mul (line_en j hq) (line_en j hq)) (line_of j ((IsCoef.momD hG k).differentiableAt hq))
    have e3 := line_mul hs (line_mul (line_en j hq) (line_of j hdG))
    have e4 := line_add (line_add (line_neg e1) (line_neg e2)) (line_add (line_mul (line_const (-(1 / 2)) q (momDir j)) e1) (line_mul (line_const (Complex.I * n) q (momDir j)) e3))
    simpa only [zero_mul, zero_add] using e4
  have s01 : HasLineDerivAt ℝ (spinC 1) (-(1 * (en q + (q.2 : ℂ))⁻¹ + (q.1.1 : ℂ) * (-((q.1.1 : ℂ) / en q) / (en q + (q.2 : ℂ)) ^ 2))) q (momDir 0) := by
    have e : spinC 1 = fun q => -(momC 0 q * (en q + (q.2 : ℂ))⁻¹) := by funext q; simp [spinC, momC, div_eq_mul_inv]
    have := line_neg (line_mul (line_mom 0 0 q) (hds 0))
    rw [e]; simpa [momC] using this
  have s10 : HasLineDerivAt ℝ (spinC 0) (1 * (en q + (q.2 : ℂ))⁻¹ + (q.1.2 : ℂ) * (-((q.1.2 : ℂ) / en q) / (en q + (q.2 : ℂ)) ^ 2)) q (momDir 1) := by
    have e : spinC 0 = fun q => momC 1 q * (en q + (q.2 : ℂ))⁻¹ := by funext q; simp [spinC, momC, div_eq_mul_inv]
    have := line_mul (line_mom 1 1 q) (hds 1)
    rw [e]; simpa [momC] using this
  have b1 := hA 0 1 _ s01
  have b0 := hA 1 0 _ s10
  have m0 : momC 0 = fun q => (q.1.1 : ℂ) := by funext q; simp [momC]
  have m1 : momC 1 = fun q => (q.1.2 : ℂ) := by funext q; simp [momC]
  have c1 : momD 1 (fun q => (q.1.1 : ℂ) * G q) q = 0 * G q + (q.1.1 : ℂ) * momD 1 G q :=
    momD_eq ((coef_fst.mul hG).differentiableAt hq) (line_mul (by simpa [m0] using line_mom 1 0 q) (line_of 1 hdG))
  have c0 : momD 0 (fun q => (q.1.2 : ℂ) * G q) q = 0 * G q + (q.1.2 : ℂ) * momD 0 G q :=
    momD_eq ((coef_snd.mul hG).differentiableAt hq) (line_mul (by simpa [m1] using line_mom 0 1 q) (line_of 0 hdG))
  rw [gen_eq b1, gen_eq b0, gen_eq c1, gen_eq c0, gen_en hG 0 n hq, gen_en hG 1 n hq, momD_comm hG hq]
  have hs := en_sq q
  have hm : (q.2 : ℂ) ^ 2 = en q ^ 2 - (q.1.1 : ℂ) ^ 2 - (q.1.2 : ℂ) ^ 2 := by linear_combination -hs
  simp only [momC, spinC, Fin.isValue, one_ne_zero, zero_ne_one, ite_true, ite_false]
  generalize en q = w at *
  generalize (q.2 : ℂ) = m at *
  generalize (q.1.1 : ℂ) = a at *
  generalize (q.1.2 : ℂ) = b at *
  generalize momD 0 G q = g0
  generalize momD 1 G q = g1
  generalize momD 1 (momD 0 G) q = g2
  generalize G q = g
  field_simp
  linear_combination (-4 * w * Complex.I * n * g * (2 * w + m)) * hs

end IsingCompleteness.Fib
