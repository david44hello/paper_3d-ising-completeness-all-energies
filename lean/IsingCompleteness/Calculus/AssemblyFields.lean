-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyStar
public import IsingCompleteness.Calculus.AssemblyTot

/-!
# The properties of the calculus for the operators of the grids

The remaining steps from the estimates to the fields of `Calculus`.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- There are cutoffs for every finite set of conditions on the ratio of `ε₁` and `κ`. -/
theorem exists_data (P : CalcParam) (C : ℝ) (hC : 1 ≤ C) : ∃ 𝒟 : OpData P, ∀ C' ≤ C, C' * 𝒟.ε₁ ≤ 𝒟.κ := by
  have hm := P.m_pos
  have hε := P.ε₀_pos
  have hC0 : 0 < C := by linarith
  set κ := P.ε₀ / (200 * (1 + 1 / P.m)) with hκ
  have h1 : 0 < 1 + 1 / P.m := by positivity
  have hκ0 : 0 < κ := by positivity
  have hmin : 0 < min (P.ε₀ / 200) (κ / C) := lt_min (by positivity) (by positivity)
  obtain ⟨𝒟, h2, h3⟩ := exists_opData P (min (P.ε₀ / 200) (κ / C)) κ hmin hκ0 (by
    have h4 : κ * (1 + 1 / P.m) = P.ε₀ / 200 := by rw [hκ]; field_simp
    rw [h4]
    have h5 := min_le_left (P.ε₀ / 200) (κ / C)
    linarith)
  refine ⟨𝒟, fun C' hC' => ?_⟩
  rw [h2, h3]
  calc C' * min (P.ε₀ / 200) (κ / C) ≤ C * min (P.ε₀ / 200) (κ / C) := mul_le_mul_of_nonneg_right hC' hmin.le
    _ ≤ C * (κ / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
    _ = κ := by field_simp

theorem reach_le : 𝒟.reach ≤ P.ε₀ := by
  have h := 𝒟.small
  have := P.ε₀_pos
  unfold OpData.reach
  linarith

/-- The regions and the lists of new cells for tame symbols. -/
theorem prep : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J) (K : ℕ → ℝ) (A r : ℝ), 𝒟.reach ≤ r → IsSym P K L A Ψ → IsCell L B → Tame P r L B Ψ → (∀ w, InBalls (Rb L) (B w)) ∧ TgtOK 𝒟 L L B Ψ := by
  filter_upwards [eventually_ge_atTop 1, tgt_ok 𝒟] with L hL1 h
  exact ⟨hL1, fun I J B Ψ K A r hr hΨ hB hT => ⟨hB.balls (by linarith), h L le_rfl I J B Ψ hΨ.occupied (hT.two hr hL1)⟩⟩

/-- A weaker power of the scale. -/
theorem le_weak {L C a s t x : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hst : s ≤ t) (h : x ≤ C * a * L ^ (-t)) : x ≤ |C| * a * L ^ (-s) := by
  have h1 : L ^ (-t) ≤ L ^ (-s) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2 : 0 ≤ L ^ (-t) := Real.rpow_nonneg (by linarith) _
  calc x ≤ C * a * L ^ (-t) := h
    _ ≤ |C| * a * L ^ (-t) := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr

variable (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hmT : P.m = T.m)
include hIn hω hmT

/-- **Two sets of data and two choices of the regions** give the same operator. -/
theorem grid_two {P' : CalcParam} (𝒟' : OpData P') (hmT' : P'.m = T.m) (hEq : CutEq Em 𝒟 𝒟) (hEq' : CutEq Em 𝒟 𝒟') (hEq'' : CutEq Em 𝒟' 𝒟') (K : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I J : Idx) (Ψ : Sym I J) (A : ℝ)
    (B B' : Reg I) (v : T.Fam I) (Y' q r r' : ℝ), 𝒟.reach ≤ r → 𝒟'.reach ≤ r' → IsSym P K L A Ψ → IsSym P' K L A Ψ → IsCell L B → IsCell L B' → Tame P r L B Ψ → Tame P' r' L B' Ψ → Y' ≤ P.Y → Y' ≤ P'.Y → IsState Em c L Y' q B v → IsState Em c L Y' q B' v →
      ‖opGrid Em 𝒟 L B Ψ v - opGrid Em 𝒟' L B' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  have hY := P_Y_pos P
  have hY' := P_Y_pos P'
  obtain ⟨C₁, -, h₁⟩ := sum_sum Em 𝒟 hIn hω hmT 𝒟' hmT' hEq hEq' hEq'' K hc N
  obtain ⟨C₂, -, h₂⟩ := grid_sum Em 𝒟 hIn hω hmT K hc N
  obtain ⟨C₃, -, h₃⟩ := grid_sum Em 𝒟' hIn hω hmT' K hc N
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (((h₁.and h₂).and h₃).and ((prep 𝒟).and (prep 𝒟')))
  refine ⟨C₂ + C₁ + C₃, L₀, fun L hL I J Ψ A B B' v Y' q r r' hr hr' hΨ hΨ' hB hB' hT hT' hYP hYP' hv hv' => ?_⟩
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨-, h₄⟩, -, h₅⟩ := h L hL
  obtain ⟨b1, t1⟩ := h₄ I J B Ψ K A r hr hΨ hB hT
  obtain ⟨b2, t2⟩ := h₅ I J B' Ψ K A r' hr' hΨ' hB' hT'
  have k1 := h₂ I J B Ψ A q Y' v hΨ b1 t1 (by linarith) hv
  have k2 := h₁ I J B B' Ψ A q Y' v hΨ hΨ' b1 b2 t1 t2 hYP hYP' hv hv'
  have k3 := h₃ I J B' Ψ A q Y' v hΨ' b2 t2 (by linarith) hv'
  rw [norm_sub_rev] at k3
  have e : opGrid Em 𝒟 L B Ψ v - opGrid Em 𝒟' L B' Ψ v = (opGrid Em 𝒟 L B Ψ v - opSum Em 𝒟 L B Ψ v) + (opSum Em 𝒟 L B Ψ v - opSum Em 𝒟' L B' Ψ v) + (opSum Em 𝒟' L B' Ψ v - opGrid Em 𝒟' L B' Ψ v) := by abel
  rw [e]
  refine (norm_add₃_le.trans (add_le_add (add_le_add k1 k2) k3)).trans_eq ?_
  ring

/-- **The identity.** -/
theorem grid_unit (hEq : CutEq Em 𝒟 𝒟) (hone : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
      ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun _ _ _ _ => 1) v - v‖ ≤ C * q * L ^ (-(N : ℝ))) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
    ‖opGrid Em 𝒟 L B (Sym.diag fun _ _ _ _ => 1) v - v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  let R : ∀ I : Idx, (∀ (w : I.W) (n : ℕ), (Fin n → I.ι w) → (Fin n → Pt) → ℂ) → (T.Fam I →L[ℂ] T.Fam I) → Prop := fun I f D => (f = fun _ _ _ _ => (1 : ℂ)) ∧ ∀ x, D x = x
  have r1 : ∀ᶠ L : ℝ in atTop, ∀ I f D, R I f D → IsSym P (fun _ => 1) L 1 (Sym.diag f) := by
    filter_upwards [eventually_ge_atTop 1] with L hL I f D hf
    obtain ⟨rfl, -⟩ := hf
    exact isSym_one hL I
  have r2 : ∀ I f D, R I f D → ∀ x, ‖D x‖ ≤ 1 * ‖x‖ := fun I f D hf x => by rw [hf.2 x, one_mul]
  obtain ⟨C, L₀, h⟩ := grid_diag Em 𝒟 hIn hω hmT hEq R (fun _ => 1) 1 zero_le_one r1 r2 (fun c hc N => by
    obtain ⟨C, L₀, h⟩ := hone c hc N
    refine ⟨C, L₀, fun L hL 𝒯 I 𝒩 f D q v hf h1 h2 h3 => ?_⟩
    obtain ⟨rfl, hD⟩ := hf
    rw [hD v]
    exact h L hL 𝒯 I 𝒩 q v h1 h2 h3) hc N
  refine ⟨C, L₀, fun L hL I B v Y' q hB hY hv => ?_⟩
  have h1 := h L hL I (fun _ _ _ _ => (1 : ℂ)) (ContinuousLinearMap.id ℂ (T.Fam I)) B v Y' q ⟨rfl, fun x => ContinuousLinearMap.id_apply x⟩ hB hY hv
  rw [ContinuousLinearMap.id_apply] at h1
  exact h1

/-- **Functions of the total energies and momenta.** -/
theorem grid_totals (hEq : CutEq Em 𝒟 𝒟) {k : ℕ} (h : 𝓢(Fin k → Vec3, ℂ)) (htot : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 : Lists 𝒯 I) (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (q : ℝ) (v : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L → Short L 𝒩 →
      (∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) → IsState Em c L (41 / 40 * P.Y) q (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ) / 8)) v →
        ‖opCut Em 𝒟 𝒯 L 𝒩 𝒩 (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 - (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) v - D v‖ ≤
          C * q * L ^ (-(N : ℝ))) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (e : ∀ w, I.ι w ≃ Fin k) (D : T.Fam I →L[ℂ] T.Fam I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    (∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) → IsCell L B → Y' ≤ P.Y → IsState Em c L Y' q B v →
      ‖opGrid Em 𝒟 L B (Sym.diag fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 -
          (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) v - D v‖ ≤ C * q * L ^ (-(N : ℝ)) := by
  obtain ⟨K, hK⟩ := tot_sym P h
  obtain ⟨C, L₀, h'⟩ := grid_diag Em 𝒟 hIn hω hmT hEq (fun I f D => ∃ e : ∀ w, I.ι w ≃ Fin k, f = (fun w _ o l => ∫ a : Fin k → Vec3, h a * Complex.exp (Complex.I * ((∑ i, ((totals o l i).1 * (a (e w i)).2.2 - (totals o l i).2.1 0 * (a (e w i)).1 -
          (totals o l i).2.1 1 * (a (e w i)).2.1) : ℝ) : ℂ))) ∧ ∀ u w, D u w = ∫ a : Fin k → Vec3, h a • (HT.map fun i => T.U (a (e w i))) (u w)) K (∫ a, ‖h a‖) (integral_nonneg fun _ => norm_nonneg _)
    (by
      filter_upwards [eventually_ge_atTop 1] with L hL I f D hf
      obtain ⟨e, hf, -⟩ := hf
      rw [hf]; exact hK L hL I e)
    (fun I f D hf x => by
      obtain ⟨e, -, hD⟩ := hf
      exact tot_bd h e D hD x)
    (fun c hc N => by
      obtain ⟨C, L₀, h'⟩ := htot c hc N
      refine ⟨C, L₀, fun L hL 𝒯 I 𝒩 f D q v hf h1 h2 h3 => ?_⟩
      obtain ⟨e, hf, hD⟩ := hf
      rw [hf]
      exact h' L hL 𝒯 I 𝒩 e D q v h1 h2 hD h3) hc N
  exact ⟨C, L₀, fun L hL I e D B v Y' q hD hB hY hv => h' L hL I _ D B v Y' q ⟨e, rfl, hD⟩ hB hY hv⟩

end IsingCompleteness.Asm
