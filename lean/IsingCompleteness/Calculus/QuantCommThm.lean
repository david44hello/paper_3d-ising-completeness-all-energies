-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantComm

/-!
# The commutator of a quantized function with a motion of bounded parameter
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

theorem LocRep.G_zero {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔾 : LocGroup E V} {h : ℝ} (Γ : LocRep 𝔾 h X) : Γ.G 0 = 1 := by
  rw [Γ.G_eq 0 (by rw [smul_zero]; exact mem_ball_self 𝔾.r_pos), smul_zero, 𝔾.ex_zero, Γ.R_zero]

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The commutator is at most `C / L`** on a state in a ball whose radius is a multiple of `L`, that is, for a chain with the exponent `0` in the bound for small motions. -/
theorem Chain.comm_flat (𝔾 : LocGroup E V) (K : ℕ → ℝ) (hK : ∀ j, 1 ≤ K j) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (κ : ℝ) (hκ : 0 ≤ κ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 L⁻¹ X) (W : ℕ → ℝ → Set X),
      Chain L δ 0 Γ K W → ∀ (q : ℝ) (v : X), v ∈ W j q → ∀ σ : Dat V (Bd X), σ.Comm Γ → ∀ c : V, ‖c‖ ≤ κ →
        ‖σ.op Γ (Γ.G c v) - Γ.G c (σ.op Γ v)‖ ≤ C * L⁻¹ * σ.momN 4 * q := by
  have hprop : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨υ, hυ⟩ := exists_bump E
  obtain ⟨C₁, hC₁, h1⟩ := Chain.exists_avg 𝔾 K hK hδ hδ1 hυ 1 j
  obtain ⟨r, hr, hG⟩ := 𝔾.Gpr_eq_dev 2
  obtain ⟨C₂, hC₂, L₀, hL₀, h2⟩ := smooth_dev (𝔾 := 𝔾) (𝔾.germ_dev 2) hr hυ hδ hδ1
  refine ⟨2 * C₂ * (1 + κ) ^ 4 * C₁ + 2 * C₁, by positivity, L₀, hL₀, fun L hL X _ _ _ Γ W hW q v hv σ hσ c hc => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans (hW.norm_le j q v hv)
  obtain ⟨v', hv1, hv2, hv3⟩ := h1 L 0 hL1 hδ.le X Γ W hW q v hv
  set y := Γ.avg υ (L⁻¹ * L ^ (-(6 * δ))) v' with hy
  have hpair : ∀ a b : V, ‖Γ.G a (Γ.G b y) - Γ.G (a + b) y‖ ≤ C₂ * L⁻¹ * (1 + ‖![a, b]‖) ^ 4 * (C₁ * q) := fun a b => by
    have e4 : LocGroup.sumL V 2 ![a, b] = a + b := by simp [LocGroup.sumL_apply, Fin.sum_univ_two]
    have e3 : Γ.Gpr ![a, b] y = Γ.G a (Γ.G b y) := rfl
    have e2 : Γ.G (a + b) (Γ.G (-(a + b)) (Γ.G a (Γ.G b y))) = Γ.G a (Γ.G b y) := by
      have := Γ.G_neg (-(a + b))
      rw [neg_neg] at this
      exact DFunLike.congr_fun this _
    rw [show Γ.G a (Γ.G b y) - Γ.G (a + b) y = Γ.G (a + b) (Γ.G (-(a + b)) (Γ.G a (Γ.G b y)) - y) by rw [map_sub, e2], Γ.norm_G]
    refine h2 L hL X Γ v' (C₁ * q) hv1 (fun ξ hξ => (hv3 ξ hξ).trans (le_of_eq (by ring))) ![a, b] _ (by rw [Γ.norm_G, Γ.norm_G, Γ.norm_G]) fun ha => ?_
    rw [← e3, hG L⁻¹ X Γ _ ha, e4]
    exact DFunLike.congr_fun (Γ.G_neg (a + b)) _
  have hsz : ∀ a : V, 1 + ‖![a, c]‖ ≤ (1 + κ) * (1 + ‖a‖) ∧ 1 + ‖![c, a]‖ ≤ (1 + κ) * (1 + ‖a‖) := fun a => by
    have hm : ∀ b d : V, ‖b‖ ≤ ‖a‖ + κ → ‖d‖ ≤ ‖a‖ + κ → 1 + ‖![b, d]‖ ≤ (1 + κ) * (1 + ‖a‖) := fun b d hb hd => by
      have : ‖![b, d]‖ ≤ ‖a‖ + κ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        fin_cases i
        · exact hb
        · exact hd
      nlinarith [norm_nonneg a]
    exact ⟨hm a c (by linarith) (by linarith [norm_nonneg a]), hm c a (by linarith [norm_nonneg a]) (by linarith)⟩
  have hψ : ∀ a : V, ‖Γ.G a (Γ.G c y) - Γ.G c (Γ.G a y)‖ ≤ (2 * C₂ * (1 + κ) ^ 4 * C₁ * L⁻¹ * q) * (1 + ‖a‖) ^ 4 := fun a => by
    have e1 : Γ.G a (Γ.G c y) - Γ.G c (Γ.G a y) = (Γ.G a (Γ.G c y) - Γ.G (a + c) y) - (Γ.G c (Γ.G a y) - Γ.G (c + a) y) := by rw [add_comm c a]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add (hpair a c) (hpair c a)).trans ?_)
    calc C₂ * L⁻¹ * (1 + ‖![a, c]‖) ^ 4 * (C₁ * q) + C₂ * L⁻¹ * (1 + ‖![c, a]‖) ^ 4 * (C₁ * q)
        ≤ C₂ * L⁻¹ * ((1 + κ) * (1 + ‖a‖)) ^ 4 * (C₁ * q) + C₂ * L⁻¹ * ((1 + κ) * (1 + ‖a‖)) ^ 4 * (C₁ * q) := by
          gcongr
          · exact (hsz a).1
          · exact (hsz a).2
      _ = _ := by ring
  have hb : ∀ (x : X) a, ‖Γ.G a x‖ ≤ ‖x‖ := fun x a => (Γ.norm_G a x).le
  have hmain : ‖σ.op Γ (Γ.G c y) - Γ.G c (σ.op Γ y)‖ ≤ (2 * C₂ * (1 + κ) ^ 4 * C₁ * L⁻¹ * q) * σ.momN 4 := by
    have e1 : Γ.G c (σ.op Γ y) = σ.app fun a => Γ.G c (Γ.G a y) := (σ.app_clm (Γ.G c) (fun p x => hσ p c x) (Γ.cont_G y) (hb y)).symm
    have e2 := σ.app_sub (Γ.cont_G (Γ.G c y)) ((Γ.G c).continuous.comp (Γ.cont_G y)) (C := ‖y‖) (D := ‖y‖) (n := 0) (m := 0) (fun a => by simp [Γ.norm_G]) fun a => by simp [Γ.norm_G]
    rw [e1, Dat.op_apply]
    have e3 : (σ.app fun a => Γ.G a (Γ.G c y)) - (σ.app fun a => Γ.G c (Γ.G a y)) = σ.app fun a => Γ.G a (Γ.G c y) - Γ.G c (Γ.G a y) := e2.symm
    rw [e3]
    exact σ.norm_app_le hψ
  have hrest : ‖σ.op Γ (Γ.G c (v - y)) - Γ.G c (σ.op Γ (v - y))‖ ≤ 2 * σ.momN 4 * (C₁ * L⁻¹ * q) := by
    have h3 : ‖v - y‖ ≤ C₁ * L⁻¹ * q := by rw [← Real.rpow_neg_one]; exact hv2
    have h4 : ∀ x, ‖σ.op Γ x‖ ≤ σ.momN 4 * ‖x‖ := fun x => ((σ.op Γ).le_opNorm x).trans (by gcongr; exact (σ.norm_op_le Γ).trans (σ.momN_mono (by norm_num)))
    refine (norm_sub_le _ _).trans ?_
    have h5 := h4 (Γ.G c (v - y))
    have h6 := h4 (v - y)
    rw [Γ.norm_G] at h5
    rw [Γ.norm_G]
    have hm := σ.momN_nonneg 4
    calc ‖σ.op Γ (Γ.G c (v - y))‖ + ‖σ.op Γ (v - y)‖ ≤ σ.momN 4 * ‖v - y‖ + σ.momN 4 * ‖v - y‖ := add_le_add h5 h6
      _ ≤ σ.momN 4 * (C₁ * L⁻¹ * q) + σ.momN 4 * (C₁ * L⁻¹ * q) := by gcongr
      _ = _ := by ring
  have e : σ.op Γ (Γ.G c v) - Γ.G c (σ.op Γ v) = (σ.op Γ (Γ.G c y) - Γ.G c (σ.op Γ y)) + (σ.op Γ (Γ.G c (v - y)) - Γ.G c (σ.op Γ (v - y))) := by
    simp only [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hmain hrest).trans (le_of_eq (by ring)))

end

end IsingCompleteness.Quant
