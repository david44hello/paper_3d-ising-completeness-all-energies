-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantPoincare

/-!
# The coordinates are smooth, and every Lorentz map near the identity has coordinates
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter
open scoped ContDiff Topology

/-- A plane rotation from its entries. -/
theorem rot_entries {m1 m2 n1 n2 : ℝ} (a1 : m1 ^ 2 + m2 ^ 2 = 1) (a2 : n1 ^ 2 + n2 ^ 2 = 1) (a3 : m1 * n1 + m2 * n2 = 0) (hm : 0 < m1) (hn : 0 < n2) :
    n2 = m1 ∧ n1 = -m2 ∧ (√(1 + (m2 / m1) ^ 2))⁻¹ = m1 := by
  have b1 : n2 ^ 2 = m1 ^ 2 := by
    have : (m1 * n1) ^ 2 = (m2 * n2) ^ 2 := by rw [show m1 * n1 = -(m2 * n2) by linarith]; ring
    have e1 : n1 ^ 2 = 1 - n2 ^ 2 := by linarith
    have e2 : m2 ^ 2 = 1 - m1 ^ 2 := by linarith
    rw [mul_pow, mul_pow, e1, e2] at this
    linarith
  have b2 : n2 = m1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 b1 with h' | h'
    · exact h'
    · linarith
  refine ⟨b2, ?_, ?_⟩
  · rw [b2] at a3
    have : m1 * (n1 + m2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hm.ne'
    · linarith
  · have e1 : 1 + (m2 / m1) ^ 2 = (1 / m1) ^ 2 := by field_simp; linarith
    rw [e1, Real.sqrt_sq (by positivity), one_div, inv_inv]

/-- A Lorentz map that keeps the direction of time and is near the identity is a rotation. -/
theorem eq_roA {M : Af} (hM : Lor M) (hT : M eT = eT) (hX : 0 < (M eX).1.1) (hY : 0 < (M eY).1.2.1) {z : Q4} (hz : z.2 = 0) : roA ((M eX).1.2.1 / (M eX).1.1) z = M z := by
  have hXT := hM.bil (1, 0, 0) (0, 0, 1)
  have hYT := hM.bil (0, 1, 0) (0, 0, 1)
  have hXX := hM.mink (1, 0, 0)
  have hYY := hM.mink (0, 1, 0)
  have hXY := hM.bil (1, 0, 0) (0, 1, 0)
  change mink (M eX).1 (M eT).1 = _ at hXT
  change mink (M eY).1 (M eT).1 = _ at hYT
  change mink (M eX).1 (M eX).1 = _ at hXX
  change mink (M eY).1 (M eY).1 = _ at hYY
  change mink (M eX).1 (M eY).1 = _ at hXY
  rw [hT] at hXT hYT
  have hXe : (M eX).2 = 0 := hM.aff eX
  have hYe : (M eY).2 = 0 := hM.aff eY
  have e0 : M z = z.1.1 • M eX + z.1.2.1 • M eY + z.1.2.2 • eT := by
    have e1 : z = z.1.1 • eX + z.1.2.1 • eY + z.1.2.2 • eT := by ext <;> simp [eX, eY, eT, hz]
    conv_lhs => rw [e1]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hT]
  rw [e0]
  generalize M eX = p at *
  generalize M eY = p' at *
  obtain ⟨⟨m1, m2, m3⟩, m4⟩ := p
  obtain ⟨⟨n1, n2, n3⟩, n4⟩ := p'
  simp only [mink, eT, mul_zero, sub_zero, mul_one, zero_mul, zero_sub] at hXT hYT hXX hYY hXY hXe hYe hX hY
  subst hXT hYT hXe hYe
  obtain ⟨c1, c2, c3⟩ := rot_entries (m1 := m1) (m2 := m2) (n1 := n1) (n2 := n2) (by linarith) (by linarith) (by linarith) hX hY
  simp only [eT]
  rw [roA_apply, c3, c1, c2]
  have hm1 : m1 ≠ 0 := hX.ne'
  ext
  · simp; field_simp; ring
  · simp; field_simp
  · simp
  · simp [hz]

/-- The boosts with the coordinates of the matrix bring the image of the direction of time back. -/
theorem mA_eT {g : Af} (h : Lor g) (hT0 : 0 < (g eT).1.2.2) : mA g eT = eT := by
  have ht2 : (g eT).2 = 0 := h.aff _
  have hq := h.mink (0, 0, 1)
  change mink (g eT).1 (g eT).1 = _ at hq
  change boA 1 (-yA g) (boA 0 (-xA g) (g eT)) = _
  have hcy : Real.cosh (yA g) = √(1 + (g eT).1.2.1 ^ 2) := Real.cosh_arsinh _
  have hsy : Real.sinh (yA g) = (g eT).1.2.1 := Real.sinh_arsinh _
  have hsx : Real.sinh (xA g) = (g eT).1.1 / √(1 + (g eT).1.2.1 ^ 2) := Real.sinh_arsinh _
  have hcx : Real.cosh (xA g) = √(1 + ((g eT).1.1 / √(1 + (g eT).1.2.1 ^ 2)) ^ 2) := Real.cosh_arsinh _
  simp only [boA_apply, bo0, bo1, Real.cosh_neg, Real.sinh_neg, hsy, hsx, hcx, hcy]
  clear hcy hsy hsx hcx
  generalize g eT = p at *
  obtain ⟨⟨v1, v2, v3⟩, v4⟩ := p
  simp only [mink] at ht2 hq hT0 ⊢
  subst ht2
  set Cy := √(1 + v2 ^ 2) with hCy
  have hCy0 : 0 < Cy := Real.sqrt_pos.2 (by positivity)
  have hCy2 : Cy ^ 2 = 1 + v2 ^ 2 := Real.sq_sqrt (by positivity)
  have hq' : v3 ^ 2 = 1 + v1 ^ 2 + v2 ^ 2 := by linarith
  have hcx' : √(1 + (v1 / Cy) ^ 2) = v3 * Cy⁻¹ := by
    have e1 : 1 + (v1 / Cy) ^ 2 = (v3 * Cy⁻¹) ^ 2 := by
      rw [← div_eq_mul_inv, div_pow, div_pow]; field_simp; linarith
    rw [e1, Real.sqrt_sq (by positivity)]
  rw [hcx', div_eq_mul_inv]
  have hcC : Cy⁻¹ * Cy = 1 := inv_mul_cancel₀ hCy0.ne'
  simp only [eT]
  ext
  · simp only; ring
  · simp only; linear_combination (-(v2 * Cy)) * hcC + v2 * Cy⁻¹ * hCy2 - v2 * Cy⁻¹ * hq'
  · simp only; linear_combination (v3 ^ 2 - v1 ^ 2) * hcC + hq'
  · rfl

/-- **Every Lorentz map near the identity is given by its coordinates.** -/
theorem cA_chA {g : Af} (h : Lor g) (hn : Near g) : cA (chA g) = g := by
  obtain ⟨hT0, hX0, hY0⟩ := hn
  have hML : Lor (mA g) := (Lor.bo 1 _).mul ((Lor.bo 0 _).mul h)
  have hMT := mA_eT h hT0
  have hro : boA 0 (xA g) * (boA 1 (yA g) * mA g) = g := by
    rw [mA, ← mul_assoc (boA 1 (yA g)), boA_neg', one_mul, ← mul_assoc, boA_neg', one_mul]
  have hfin : ∀ z : Q4, z.2 = 0 → cA (chA g) z = g z := fun z hz => by
    have e1 : cA (chA g) z = trA (g eO).1 (boA 0 (xA g) (boA 1 (yA g) (roA ((mA g eX).1.2.1 / (mA g eX).1.1) z))) := rfl
    have e2 : boA 0 (xA g) (boA 1 (yA g) (mA g z)) = g z := DFunLike.congr_fun hro z
    rw [e1, eq_roA hML hMT hX0 hY0 hz, e2, trA_apply]
    have : (g z).2 = 0 := (h.aff z).trans hz
    ext <;> simp [this]
  refine Af.ext_basis (hfin _ rfl) (hfin _ rfl) (hfin _ rfl) ?_
  have e1 : cA (chA g) eO = trA (g eO).1 (boA 0 (xA g) (boA 1 (yA g) (roA ((mA g eX).1.2.1 / (mA g eX).1.1) eO))) := rfl
  have e2 : (g eO).2 = 1 := h.aff _
  rw [e1]
  ext <;> simp [trA_apply, boA_apply, bo0, bo1, roA_apply, eO, h.aff]

/-! ### Smoothness -/

theorem contDiff_trA : ContDiff ℝ ∞ trA := by
  rw [contDiff_clm_apply_iff]; intro z; simp only [trA_apply]; fun_prop

theorem contDiff_boA (i : Fin 2) : ContDiff ℝ ∞ (boA i) := by
  rw [contDiff_clm_apply_iff]; intro z
  have h1 := Real.contDiff_cosh (n := ∞)
  have h2 := Real.contDiff_sinh (n := ∞)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [boA_apply, bo0]
    exact ContDiff.prodMk (((h1.mul contDiff_const).add (h2.mul contDiff_const)).prodMk (contDiff_const.prodMk ((h2.mul contDiff_const).add (h1.mul contDiff_const)))) contDiff_const
  · simp only [boA_apply, bo1]
    exact ContDiff.prodMk (contDiff_const.prodMk (((h1.mul contDiff_const).add (h2.mul contDiff_const)).prodMk ((h2.mul contDiff_const).add (h1.mul contDiff_const)))) contDiff_const

theorem contDiff_roA : ContDiff ℝ ∞ roA := by
  rw [contDiff_clm_apply_iff]; intro z; simp only [roA_apply]
  have h1 : ContDiff ℝ ∞ fun w : ℝ => (√(1 + w ^ 2))⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt (by fun_prop) fun w => by positivity) fun w => (Real.sqrt_pos.2 (by positivity)).ne'
  exact ((h1.mul (by fun_prop)).prodMk ((h1.mul (by fun_prop)).prodMk contDiff_const)).prodMk contDiff_const

theorem contDiff_cA : ContDiff ℝ ∞ cA := by
  have h1 : ContDiff ℝ ∞ fun ξ : E₁ => trA ξ.1 := contDiff_trA.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun ξ : E₁ => boA 0 ξ.2.1 := (contDiff_boA 0).comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun ξ : E₁ => boA 1 ξ.2.2.1 := (contDiff_boA 1).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h4 : ContDiff ℝ ∞ fun ξ : E₁ => roA ξ.2.2.2 := contDiff_roA.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact h1.mul (h2.mul (h3.mul h4))

theorem contDiff_eval (z : Q4) : ContDiff ℝ ∞ fun g : Af => g z := contDiff_id.clm_apply contDiff_const

theorem contDiff_yA : ContDiff ℝ ∞ yA := (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_eval eT)))).arsinh

theorem contDiff_xA : ContDiff ℝ ∞ xA := by
  have h1 : ContDiff ℝ ∞ fun g : Af => (g eT).1.2.1 := contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_eval eT)))
  have h2 : ContDiff ℝ ∞ fun g : Af => (g eT).1.1 := contDiff_fst.comp (contDiff_fst.comp (contDiff_eval eT))
  have h3 : ContDiff ℝ ∞ fun g : Af => √(1 + (g eT).1.2.1 ^ 2) := (contDiff_const.add (h1.pow 2)).sqrt fun g => by positivity
  exact (h2.div h3 fun g => (Real.sqrt_pos.2 (by positivity)).ne').arsinh

theorem contDiff_mA : ContDiff ℝ ∞ mA :=
  ((contDiff_boA 1).comp contDiff_yA.neg).mul (((contDiff_boA 0).comp contDiff_xA.neg).mul contDiff_id)

theorem contDiff_mA_apply (z : Q4) : ContDiff ℝ ∞ fun g => mA g z := contDiff_mA.clm_apply contDiff_const

/-- The matrices for which the coordinates are smooth. -/
theorem contDiffOn_chA : ContDiffOn ℝ ∞ chA {g | Near g} := by
  have h1 : ContDiff ℝ ∞ fun g => (mA g eX).1.1 := contDiff_fst.comp (contDiff_fst.comp (contDiff_mA_apply eX))
  have h2 : ContDiff ℝ ∞ fun g => (mA g eX).1.2.1 := contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_mA_apply eX)))
  have h3 : ContDiff ℝ ∞ fun g : Af => (g eO).1 := contDiff_fst.comp (contDiff_eval eO)
  exact h3.contDiffOn.prodMk (contDiff_xA.contDiffOn.prodMk (contDiff_yA.contDiffOn.prodMk (h2.contDiffOn.div h1.contDiffOn fun g hg => (ne_of_gt hg.2.1))))

theorem isOpen_near : IsOpen {g : Af | Near g} := by
  have h1 : Continuous fun g : Af => (g eT).1.2.2 := (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_eval eT)))).continuous (n := ∞)
  have h2 : Continuous fun g : Af => (mA g eX).1.1 := (contDiff_fst.comp (contDiff_fst.comp (contDiff_mA_apply eX))).continuous
  have h3 : Continuous fun g : Af => (mA g eY).1.2.1 := (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_mA_apply eY)))).continuous
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter (isOpen_lt continuous_const h3))

theorem near_one : Near 1 := by
  have h0 : yA 1 = 0 := by simp [yA, eT]
  have h1 : xA 1 = 0 := by simp [xA, eT]
  have h2 : mA 1 = 1 := by rw [mA, h0, h1]; simp [boA_zero]
  refine ⟨by simp [eT], ?_, ?_⟩ <;> rw [h2] <;> simp [eX, eY]

theorem chA_one : chA 1 = 0 := by rw [← cA_zero, chA_cA]

theorem Lor.ro (w : ℝ) : Lor (roA w) := ⟨fun _ => rfl, fun x => by
  have h1 : ((√(1 + w ^ 2))⁻¹) ^ 2 * (1 + w ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  simp only [roA_apply, IsingCompleteness.mink]
  linear_combination (-(x.1 ^ 2) - x.2.1 ^ 2) * h1⟩

theorem lor_cA (ξ : E₁) : Lor (cA ξ) := (Lor.tr _).mul ((Lor.bo 0 _).mul ((Lor.bo 1 _).mul (Lor.ro _)))

end IsingCompleteness.Quant
