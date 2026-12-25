-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoMotion

/-!
# Two cuttings: one piece of a moved part
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

open Classical in
/-- The sum over the pieces of the name `p`. -/
noncomputable def fineSum (N₀ : ℕ) (L' : ℝ) {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {ι κ' : Type} [Fintype ι] [Fintype κ'] {𝒩 : Finset (ι × 𝒯.Z)} (𝒩₁ : Finset (ι × 𝒯₁.Z)) {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (t : Fin n → κ')
    (a : Fin n → Vec3 × (ℝ × ℝ)) (v : T.HH ι) : T.HH κ' :=
  ∑ n' : Fin (N₀ + 1), (((n' : ℕ).factorial : ℂ)⁻¹) • ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) n',
    if Function.Surjective s.fac then Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v)) else 0

/-- Without clusters there is only one piece. -/
theorem fineSum_zero (N₀ : ℕ) (L' : ℝ) {𝒯 𝒯₁ : Cutting} (θ : 𝒯₁.Z → 𝒯.Z) {ι κ' : Type} [Fintype ι] [Fintype κ'] {𝒩 : Finset (ι × 𝒯.Z)} (𝒩₁ : Finset (ι × 𝒯₁.Z)) (p : Names 𝒯 (ι := ι) 𝒩 0) (t : Fin 0 → κ')
    (a : Fin 0 → Vec3 × (ℝ × ℝ)) (v : T.HH ι) : fineSum Em N₀ L' θ 𝒩₁ p t a v = Em.readH t p.cell (T.expoN p.base L' a (Em.part p.fac p.cell v)) := by
  classical
  unfold fineSum
  rw [Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (N₀ + 1))]
  · let s₀ : Names 𝒯₁ (subL θ 𝒩₁ p) 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hsub : ∀ s : Names 𝒯₁ (subL θ 𝒩₁ p) 0, s = s₀ := fun s => Subtype.ext (funext fun i => i.elim0)
    change ((Nat.factorial 0 : ℂ)⁻¹) • ∑ s : Names 𝒯₁ (subL θ 𝒩₁ p) 0, _ = _
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Fintype.sum_eq_single s₀ fun s hs => absurd (hsub s) hs, ite_eq_left (show Function.Surjective s₀.fac from fun i => i.elim0)]
    have e1 : t ∘ s₀.fac = t := funext fun i => i.elim0
    have e2 : p.base ∘ s₀.fac = p.base := funext fun i => i.elim0
    have e3 : a ∘ s₀.fac = a := funext fun i => i.elim0
    have e4 : p.fac ∘ s₀.fac = p.fac := funext fun i => i.elim0
    have e5 : s₀.cell = p.cell := funext fun i => i.elim0
    rw [e1, e2, e3, e4, e5]
  · intro n' _ hn'
    have hpos : 0 < (n' : ℕ) := Nat.pos_of_ne_zero fun h => hn' (Fin.ext h)
    rw [Finset.sum_eq_zero fun s _ => ?_, smul_zero]
    exact (s.fac ⟨0, hpos⟩).elim0
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The statement of `tile_motion` at one scale. -/
def MotE (N₀ : ℕ) (ε b δ c₀ L : ℝ) : Prop := ∀ (L' : ℝ) (𝒯₁ : Cutting) (κ' : Type) [Fintype κ'] (n n' : ℕ) (𝒦 : Finset (Fin n × 𝒯₁.Z)) (s : Names 𝒯₁ 𝒦 n') (D : Fin n → Set Plane) (z₀ : Fin n → Plane) (t : Fin n → κ') (a : Fin n → Vec3 × (ℝ × ℝ))
  (x : T.HH (Fin n')) (τ : ℝ), L ≤ L' → L' ≤ 2 * L → 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → 0 < n → n ≤ N₀ → n' ≤ N₀ → Cov L (ownCells D) → SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells D) → ownCells s.cell ⊆ liftReg s.fac (ownCells D) → (∀ j, D j ⊆ {x | dist x (z₀ j) ≤ ε * L}) →
    (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → Function.Surjective s.fac → T.Occupied x → EnergiesIn (T.stepH (Fin n')) (Set.Iic b) x → tw_tl Em (innN s (L ^ (1 / 4 : ℝ))) x ≤ τ →
      ‖Em.readH t D (T.expoN z₀ L' a (Em.readH s.fac s.cell x)) - Em.readH (t ∘ s.fac) s.cell (T.expoN (z₀ ∘ s.fac) L' (a ∘ s.fac) x)‖ ≤ 42 * Real.exp (L ^ (1 / 25 : ℝ)) * τ + Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * ‖x‖

/-- Readings in fewer factors of the pieces are separated. -/
theorem sep_comp {L ε : ℝ} {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) (hfit₁ : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ))) {ι κ' : Type} {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} {n n' : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) {t : Fin n → κ'}
    (hst : SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells p.cell)) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n') : SeparatedBy (t ∘ s.fac) (L ^ (1 / 3 : ℝ)) (ownCells s.cell) := fun u hu w hw hne' hβ => by
  by_cases h : s.fac u.1 = s.fac w.1
  · exact separated_cells s hfit₁ u hu w hw hne' h
  · exact hst (s.fac u.1, u.2) (cells_lift hθ p s hu) (s.fac w.1, w.2) (cells_lift hθ p s hw) h hβ

/-- **One piece of a moved part.** `y = occ ζ` is the approximation of the part in the cells of `p`. -/
theorem tile_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {N₀ : ℕ} {ε A₀ b δ c₂ L : ℝ} (hb : T.m ≤ b) {F₂ : ℝ → ℝ} (hF₂ : Cl T.m A₀ L (3 * b) F₂) (hF₂1 : ∀ E, T.m / 2 ≤ E → E ≤ 2 * b → F₂ E = 1)
    (hT : TileE Em N₀ ε A₀ (3 * b) L) (hmot : MotE Em N₀ ε b δ c₂ L) (g₅ : 6 * stp L ≤ L ^ (1 / 3 : ℝ) / 16) (g₇ : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 3 : ℝ) / 16 - 3 * stp L)
    {L' : ℝ} {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} {ι κ' : Type} [Fintype ι] [Fintype κ'] {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) {t : Fin n → κ'} {a : Fin n → Vec3 × (ℝ × ℝ)} {F : ℝ → ℝ} {b' : ℝ} {u v : T.HH ι}
    (hLL : L ≤ L') (hLL' : L' ≤ 2 * L) (hfit : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (hfit₁ : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (hθ : Refines 𝒯₁ 𝒯 θ) (hcard : (𝒩₁.card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ)))
    (hn : n ≤ N₀) (hn0 : 0 < n) (hst : SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells p.cell)) (ha : ∀ i, ‖a i‖ ≤ L ^ (2 * δ)) (hF' : Cl T.m A₀ L b' F) (hb' : b' ≤ b) (hv1 : Em.emb ι v = funOf F (KH1 S ω ι) (Em.emb ι u))
    {ζ : T.HH (Fin n)} {f₁ : S.KK ω (Fin n)} (h2 : Em.emb _ ζ = funOf F (KH1 S ω (Fin n)) f₁) (h3 : S.KE ω (inn 𝒯₁ (subL θ 𝒩₁ p) (L ^ (1 / 3 : ℝ) / 16 - 2 * stp L)) f₁ = f₁) (h4 : ‖f₁‖ ≤ 2 * ‖Em.emb ι u‖) (h5 : ‖ζ‖ ≤ 2 * ‖Em.emb ι u‖)
    (h6 : ‖ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v) - Em.emb _ ζ‖ ≤ 2 * tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u + 6 * err L * ‖Em.emb ι u‖)
    (hP : IsPiece Em (N₀ := N₀) L b' (tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u) ‖Em.emb ι u‖ p.fac p.cell (inn 𝒯₁ (subL θ 𝒩₁ p) (L ^ (1 / 3 : ℝ) / 16 - 3 * stp L)) v (T.occ ζ))
    {n' : ℕ} (hn' : n' ≤ N₀) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n') :
    (Function.Surjective s.fac → ‖Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell (Em.part s.fac s.cell (T.occ ζ)))) - Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (Em.part (p.fac ∘ s.fac) s.cell v))‖ ≤
      28 * tw_tl Em (inn 𝒯₁ 𝒩₁ (L ^ (1 / 3 : ℝ) / 16)) u + (84 * err L + 4 * Real.sqrt (2 ^ N₀ * 2 * (8 + 2 * (2 ^ N₀ * 24 + 24)) * err L) + 42 * Real.exp (L ^ (1 / 25 : ℝ)) * (2 ^ N₀ * (4 * err L)) + 2 * Real.exp (-(c₂ * L ^ (1 / 20 : ℝ)))) * ‖u‖) ∧
    (¬ Function.Surjective s.fac → ‖Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell (Em.part s.fac s.cell (T.occ ζ))))‖ ≤ 8 * err L * ‖u‖) := by
  have hm := T.m_pos
  have hb0 : 0 < b := hm.trans_le hb
  have hL0 := hT.pos
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  set r := L ^ (1 / 3 : ℝ) / 16 with hr
  set τ := tw_tl Em (inn 𝒯₁ 𝒩₁ r) u with hτ
  have hu0 := norm_nonneg u
  have hb3 : b' ≤ 3 * b := by linarith
  have hu1 : ‖Em.emb ι u‖ = ‖u‖ := (Em.emb ι).norm_map u
  have hc' : (𝒩₁.card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := hcard.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  have Nt := hT.row _ _ t _ (cov_cells hT.cov p hfit hn) hst
  have Ns := hT.names s hfit₁ hn'
  have hW : ∀ x, ‖Em.readH t p.cell (T.expoN p.base L' a x)‖ ≤ 2 * ‖x‖ := fun x => by
    have := readH_norm Nt (T.expoN p.base L' a x)
    rwa [Blk.expoN_norm] at this
  have hWs : ∀ x, ‖Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell x))‖ ≤ 4 * ‖x‖ := fun x => (hW _).trans (by linarith [readH_norm Ns x])
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  swap
  · obtain ⟨j, hj⟩ : ∃ j, ∀ i, s.fac i ≠ j := by
      by_contra hc; push Not at hc; exact hs hc
    have g1 := tw_adj_nonsurj Em hIn hω hL0 Ns hj hP.occ
    have g2 : ‖Em.part s.fac s.cell (T.occ ζ)‖ ≤ err L * ‖T.occ ζ‖ := by rw [part_apply]; exact (occ_norm_le T _ _).trans ((back_norm Em _).trans g1)
    have g3 := hP.norm
    rw [hu1] at g3
    refine (hWs _).trans ?_
    have g4 := mul_le_mul_of_nonneg_left g3 he.le
    linarith
  -- the part in the cells of the piece
  obtain ⟨ζ', -, -, -, -, -, -, P'⟩ := tile_piece hIn hω hT (θ := id) (𝒯 := 𝒯₁) (𝒯₁ := 𝒯₁) (fun d => subset_rfl) hfit₁ hfit₁ hc' hn' (pcomp p s) hF' hb3 (r := r) (by linarith) hv1 (δ := τ) le_rfl
  rw [hu1] at P'
  set x' := T.occ ζ' with hx'
  set x := Em.part (p.fac ∘ s.fac) s.cell v with hx
  have hxx : ‖x - x'‖ ≤ 2 * τ + 6 * err L * ‖u‖ := P'.near
  have hx't : tw_tl Em (innN s (L ^ (1 / 4 : ℝ))) x' ≤ 2 ^ N₀ * (4 * err L) * ‖u‖ := by
    refine (tw_tl_mono Em ?_ x').trans P'.tail
    exact (inn_mono g₇).trans (inn_id (pcomp p s) 𝒩₁ (L ^ (1 / 4 : ℝ)))
  have m1 := hmot L' 𝒯₁ κ' n n' (subL θ 𝒩₁ p) s p.cell p.base t a x' _ hLL hLL' hfit₁ hn0 hn hn' (cov_cells hT.cov p hfit hn) hst (cells_lift hθ p s) (fun j => hfit.small _) ha hs P'.occ (energiesIn_mono (Set.Iic_subset_Iic.2 hb') P'.low) hx't
  have m2 := tile_part hIn hω hT hθ hfit hfit₁ hcard hn hn0 hn' p s hs hF' hb3 hF₂ le_rfl (fun E a1 a2 => hF₂1 E a1 (by linarith)) (r := r) g₅ (v := v) (δ := τ) le_rfl h2 h3 h4 h5 h6 hP
  rw [hu1] at m2
  have Nts : RowF Em A₀ L (3 * b) (t ∘ s.fac) (ownCells s.cell) := hT.row _ _ _ _ (cov_cells hT.cov s hfit₁ hn') (sep_comp hθ hfit₁ p hst s)
  set y := Em.part s.fac s.cell (T.occ ζ) with hy
  have e1 : Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell y)) - Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) x) =
      Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell (y - x))) + Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell (x - x'))) +
        (Em.readH t p.cell (T.expoN p.base L' a (Em.readH s.fac s.cell x')) - Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) x')) -
        Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (x - x')) := by simp only [map_sub]; abel
  rw [e1]
  have n1 := (hWs (y - x)).trans (mul_le_mul_of_nonneg_left m2 (by norm_num))
  have n2 := (hWs (x - x')).trans (mul_le_mul_of_nonneg_left hxx (by norm_num))
  have n3 : ‖Em.readH (t ∘ s.fac) s.cell (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (x - x'))‖ ≤ 2 * (2 * τ + 6 * err L * ‖u‖) := by
    have := readH_norm Nts (T.expoN (p.base ∘ s.fac) L' (a ∘ s.fac) (x - x'))
    rw [Blk.expoN_norm] at this
    linarith
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) m1)) n3).trans ?_)
  have o4 := mul_le_mul_of_nonneg_left P'.norm (Real.exp_pos (-(c₂ * L ^ (1 / 20 : ℝ)))).le
  refine le_trans (add_le_add_left (add_le_add_right (add_le_add_right o4 _) _) _) (le_of_eq ?_)
  ring

end

end Steps
end IsingCompleteness
