-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoPiece

/-!
# Two cuttings: a motion of a cell acts on its pieces

`tile_motion`: first the reading `s` of a localized vector `x`, then a small motion of the cells, then the reading `t`, is the reading `t ∘ s` of the vector `x`, on which every piece is moved with its cell.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The motions at the scale `L'` with smaller parameters are motions at the scale `L`. -/
theorem expoN_scale {ν : Type} [Fintype ν] (z : ν → Plane) {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') (a : ν → Vec3 × (ℝ × ℝ)) :
    T.expoN z L' a = HT.map fun i => T.expo (z i) L ((a i).1, (L / L') • (a i).2) :=
  congrArg HT.map (funext fun i => T.expo_scale (z i) L L' hL hL' (a i))

/-- Readings in smaller cells. -/
theorem readH_sub {ν κ : Type} [Fintype ν] [Fintype κ] {A₀ L b : ℝ} {β : ν → κ} {D D' : ν → Set Plane} (N : RowF Em A₀ L b β (ownCells D)) (h : ownCells D' ⊆ ownCells D) (x : T.HH ν) :
    ‖Em.readH β D x - Em.readH β D' x‖ ≤ 2 * tw_tl Em (ownCells D') x := by
  rw [readH_apply, readH_apply, ← N.read.sub _ h, ← map_sub, ← map_sub]
  exact (back_norm Em _).trans (N.read.norm _)

/-- **A small motion of the cells acts on the pieces.** -/
theorem tile_motion (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε A₀ b δ : ℝ) (hb : T.m ≤ b) (hA₀ : ∃ F₂, Cl T.m A₀ 1 (3 * b) F₂ ∧ ∀ E, T.m / 2 ≤ E → E ≤ 2 * b → F₂ E = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) :
    ∃ c₀ > 0, ∀ᶠ L : ℝ in atTop, TileE Em N₀ ε A₀ (3 * b) L → ∀ (L' : ℝ) (𝒯₁ : Cutting) (κ' : Type) [Fintype κ'] (n n' : ℕ) (𝒦 : Finset (Fin n × 𝒯₁.Z)) (s : Names 𝒯₁ 𝒦 n') (D : Fin n → Set Plane) (z₀ : Fin n → Plane) (t : Fin n → κ') (a : Fin n → Vec3 × (ℝ × ℝ))
      (x : T.HH (Fin n')) (τ : ℝ), L ≤ L' → L' ≤ 2 * L → 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → 0 < n → n ≤ N₀ → n' ≤ N₀ → Cov L (ownCells D) → SeparatedBy t (L ^ (1 / 3 : ℝ)) (ownCells D) → ownCells s.cell ⊆ liftReg s.fac (ownCells D) → (∀ j, D j ⊆ {x | dist x (z₀ j) ≤ ε * L}) →
        (∀ i, ‖a i‖ ≤ L ^ (2 * δ)) → Function.Surjective s.fac → T.Occupied x → EnergiesIn (T.stepH (Fin n')) (Set.Iic b) x → tw_tl Em (innN s (L ^ (1 / 4 : ℝ))) x ≤ τ →
          ‖Em.readH t D (T.expoN z₀ L' a (Em.readH s.fac s.cell x)) - Em.readH (t ∘ s.fac) s.cell (T.expoN (z₀ ∘ s.fac) L' (a ∘ s.fac) x)‖ ≤ 42 * Real.exp (L ^ (1 / 25 : ℝ)) * τ + Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * ‖x‖ := by
  classical
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  have hb0 : 0 < b := hm.trans_le hb
  obtain ⟨F₂, hF₂, hF₂1⟩ := hA₀
  obtain ⟨c₁, L₁, hc₁, h₁⟩ := part_expo Em hIn hω b N₀ N₀ δ hδ hδ1
  obtain ⟨c₂, L₂, hc₂, h₂⟩ := expo_state Em hIn hω b N₀ δ hδ hδ1
  set c₀ := min (min c₁ c₂) 1 / 2 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  refine ⟨c₀, hc₀0, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max L₁ L₂) 1), tw_ev_exp 46 0 c₀ (1 / 20) 0 (by positivity) le_rfl (by norm_num), (tendsto_rpow_atTop (show (0 : ℝ) < 2 * δ by positivity)).eventually_ge_atTop ε,
    ev_dom (2 * c₀) (1 / 11) (1 / 20) (by norm_num) (by norm_num)] with L hL hexp hεL herr
  intro hT L' 𝒯₁ κ' _ n n' 𝒦 s D z₀ t a x τ hLL hLL' hfit hn0 hn hn' hcD hsD hsub hDz ha hs hxo hxE hxτ
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hL'0 : 0 < L' := by linarith
  have he := err_pos L
  have hτ0 : 0 ≤ τ := (tw_tl_nonneg Em _ _).trans hxτ
  set ρ := L ^ (1 / 4 : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hne : Nonempty (Fin n') := by
    obtain ⟨i, -⟩ := hs ⟨0, hn0⟩
    exact ⟨i⟩
  set σ := s.fac with hσ
  set a' : Fin n → Vec3 × (ℝ × ℝ) := fun i => ((a i).1, (L / L') • (a i).2) with ha'
  have hratio : ‖L / L'‖ ≤ 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact (div_le_one hL'0).2 hLL
  have ha'n : ∀ i, ‖a' i‖ ≤ L ^ (2 * δ) := fun i => by
    refine le_trans ?_ (ha i)
    rw [ha', Prod.norm_def, Prod.norm_def]
    refine max_le_max le_rfl ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hratio
  set A := innN s ρ with hA
  have hAo : ownCells (shrN ρ s).cell = A := shrN_own ρ s
  have hAs : A ⊆ ownCells s.cell := innN_sub s hρ0
  -- the cells of the pieces are near the base points of the cells
  have hεL' : ε * L ≤ L ^ (1 + 2 * δ) := by
    rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hεL hL0.le
  have hball : ∀ j, (shr 𝒯₁ ρ).D ((shrN ρ s).1 j).2 ⊆ {x | dist x (z₀ (σ j)) ≤ L ^ (1 + 2 * δ)} := fun j y hy => by
    have h3 : ((j, y) : Fin n' × Plane) ∈ ownCells s.cell := shr_sub (𝒯 := 𝒯₁) hρ0 _ hy
    exact (hDz _ (hsub h3)).trans hεL'
  have Ns := hT.names s hfit hn'
  have Nt := hT.row _ _ t _ hcD hsD
  have Nts : RowF Em A₀ L (3 * b) (t ∘ σ) (ownCells s.cell) := hT.row _ _ _ _ (cov_cells hT.cov s hfit hn') fun u hu w hw hne' hβ => by
    by_cases h : σ u.1 = σ w.1
    · exact separated_cells s hfit u hu w hw hne' h
    · exact hsD (σ u.1, u.2) (hsub hu) (σ w.1, w.2) (hsub hw) h hβ
  -- the moved pieces
  have e1 : T.expoN z₀ L' a = HT.map fun i => T.expo (z₀ i) L (a' i) := expoN_scale z₀ hL0 hL'0 a
  have e2 : T.expoN (z₀ ∘ σ) L' (a ∘ σ) = HT.map fun j => T.expo (z₀ (σ j)) L (a' (σ j)) := expoN_scale (z₀ ∘ σ) hL0 hL'0 (a ∘ σ)
  set y := T.expoN (z₀ ∘ σ) L' (a ∘ σ) x with hy
  have hyn : ‖y‖ = ‖x‖ := Blk.expoN_norm T _ _ _ _
  set C := fun j => {x | ∃ y ∈ (shrN ρ s).cell j, dist x y ≤ L ^ (1 / 4 : ℝ)} with hC
  have hCA : ownCells C = nbhd (L ^ (1 / 4 : ℝ)) A := by
    ext u; constructor
    · rintro ⟨w, hw, hd⟩; exact ⟨w, hw, hd⟩
    · rintro ⟨w, hw, hd⟩; exact ⟨w, hw, hd⟩
  have hCs : ownCells C ⊆ ownCells s.cell := by
    rintro u ⟨w, hw, hd⟩
    exact hw u.2 (by rw [dist_comm]; exact hd)
  -- the motion of one state
  have hexpo := h₂ L hLb (Fin n') A (z₀ ∘ σ) (a' ∘ σ) x τ b (by rw [Fintype.card_fin]; exact hn') (fun i => ha'n _) (fun u hu => hball u.1 (show u.2 ∈ (shr 𝒯₁ ρ).D ((shrN ρ s).1 u.1).2 from hu)) hxo le_rfl hxE hxτ
  have e3 : (HT.map fun i => T.expo ((z₀ ∘ σ) i) L ((a' ∘ σ) i)) x = y := by rw [hy, e2]; rfl
  rw [e3] at hexpo
  obtain ⟨hyo, hyE, hyt⟩ := hexpo
  have hhalf : L ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hyE2 : EnergiesIn (T.stepH (Fin n')) (Set.Iic (2 * b)) y := by
    refine energiesIn_mono (Set.Iic_subset_Iic.2 ?_) hyE
    exact mul_le_mul_of_nonneg_right (by linarith) hb0.le
  have hF₂L : Cl T.m A₀ L (3 * b) F₂ := by
    obtain ⟨⟨Λ, g1, g2, g3⟩, g4⟩ := hF₂
    refine ⟨⟨Λ, g1, g2.trans ?_, g3⟩, g4⟩
    rw [Real.one_rpow, mul_one] at g2 ⊢
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hL1 (by norm_num))
  have hF₂y : funOf F₂ (T.stepH (Fin n')) y = y := by
    obtain ⟨⟨Λ, -, -, g3⟩, -⟩ := hF₂
    exact funOf_id hm4 g3 hF₂1 hyo hyE2
  set E₁ := Real.exp (L ^ (1 / 25 : ℝ)) with hE₁
  have hE₁1 : 1 ≤ E₁ := Real.one_le_exp (by positivity)
  set q₁ := Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) with hq₁
  set q₂ := Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) with hq₂
  have hyC : tw_tl Em (ownCells C) y ≤ E₁ * τ + q₂ * ‖x‖ := by rw [hCA]; exact hyt
  have hyB : tw_tl Em (ownCells s.cell) y ≤ E₁ * τ + q₂ * ‖x‖ := (tw_tl_mono Em hCs y).trans hyC
  -- the steps
  have s1 : ‖Em.readH t D (T.expoN z₀ L' a (Em.readH σ s.cell x)) - Em.readH t D (T.expoN z₀ L' a (Em.readH σ (shrN ρ s).cell x))‖ ≤ 4 * τ := by
    rw [← map_sub, ← map_sub]
    refine (readH_norm Nt _).trans ?_
    rw [Blk.expoN_norm]
    have h3 : tw_tl Em (ownCells (shrN ρ s).cell) x ≤ τ := hxτ
    have := (readH_sub Em Ns (D' := (shrN ρ s).cell) (by rw [hAo]; exact hAs) x).trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
    linarith
  have s2 : ‖Em.readH t D (T.expoN z₀ L' a (Em.readH σ (shrN ρ s).cell x)) - Em.readH t D (Em.readH σ C y)‖ ≤ 2 * (E₁ * τ + q₁ * ‖x‖) := by
    rw [← map_sub]
    refine (readH_norm Nt _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h3 := h₁ L hLa (shr 𝒯₁ ρ) (ε * L) (Fin n) n' 𝒦 (shrN ρ s) z₀ a' x τ (shr_fits hρ0 hfit) hn' (by rw [Fintype.card_fin]; exact hn) ha'n hball hxo hxE hxτ hs
    rw [e1, hy, e2]
    exact h3
  have s3 : ‖Em.readH t D (Em.readH σ C y) - Em.readH t D (Em.readH σ s.cell y)‖ ≤ 4 * (E₁ * τ + q₂ * ‖x‖) := by
    rw [← map_sub]
    refine (readH_norm Nt _).trans ?_
    rw [norm_sub_rev]
    have := (readH_sub Em Ns hCs y).trans (mul_le_mul_of_nonneg_left hyC (by norm_num))
    linarith
  have s4 : ‖Em.readH t D (Em.readH σ s.cell y) - Em.readH (t ∘ σ) s.cell y‖ ≤ 4 * (8 * (E₁ * τ + q₂ * ‖x‖) + 2 * err L * ‖x‖) := by
    obtain ⟨y₁, -, hy₁⟩ := tw_read Em hIn hω hL0 Ns hF₂L le_rfl hF₂y
    have h3 := emb_back_near Em (S.Kread ω σ (ownCells s.cell) (Em.emb _ y)) y₁
    rw [readH_apply, readH_apply, readH_apply, ← hT.comp _ _ _ σ t _ _ (cov_cells hT.cov s hfit hn') (separated_cells s hfit) hcD hsD hsub, ← map_sub, ← map_sub]
    refine (back_norm Em _).trans ((Nt.read.norm _).trans ?_)
    rw [hyn] at hy₁
    linarith
  have hq₁0 : q₁ ≤ Real.exp (-(2 * c₀ * L ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by
    rw [hc₀]; linarith [min_le_left (min c₁ c₂) 1, min_le_left c₁ c₂]) (by positivity)))
  have hq₂0 : q₂ ≤ Real.exp (-(2 * c₀ * L ^ (1 / 20 : ℝ))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by
    rw [hc₀]; linarith [min_le_left (min c₁ c₂) 1, min_le_right c₁ c₂]) (by positivity)))
  have hq₃ : err L ≤ Real.exp (-(2 * c₀ * L ^ (1 / 20 : ℝ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ herr.2))
    have := Real.log_nonneg hL1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set Q := Real.exp (-(2 * c₀ * L ^ (1 / 20 : ℝ))) with hQ
  have hQ2 : 46 * Q ≤ Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) := by
    have h3 := hexp.2
    rw [zero_mul, Real.exp_zero, mul_one] at h3
    have h4 : Q = Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) := by rw [hQ, ← Real.exp_add]; congr 1; ring
    rw [h4]
    nlinarith [Real.exp_pos (-(c₀ * L ^ (1 / 20 : ℝ)))]
  have hx0 := norm_nonneg x
  have e5 : Em.readH t D (T.expoN z₀ L' a (Em.readH σ s.cell x)) - Em.readH (t ∘ σ) s.cell y =
      (Em.readH t D (T.expoN z₀ L' a (Em.readH σ s.cell x)) - Em.readH t D (T.expoN z₀ L' a (Em.readH σ (shrN ρ s).cell x))) + (Em.readH t D (T.expoN z₀ L' a (Em.readH σ (shrN ρ s).cell x)) - Em.readH t D (Em.readH σ C y)) +
        (Em.readH t D (Em.readH σ C y) - Em.readH t D (Em.readH σ s.cell y)) + (Em.readH t D (Em.readH σ s.cell y) - Em.readH (t ∘ σ) s.cell y) := by abel
  rw [e5]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s3)) s4).trans ?_)
  have g1 := mul_le_mul_of_nonneg_right hq₁0 hx0
  have g2 := mul_le_mul_of_nonneg_right hq₂0 hx0
  have g3 := mul_le_mul_of_nonneg_right hq₃ hx0
  have g4 := mul_le_mul_of_nonneg_right hQ2 hx0
  have g5 : τ ≤ E₁ * τ := le_mul_of_one_le_left hτ0 hE₁1
  have g6 : 0 ≤ E₁ * τ := by positivity
  linarith

end

end Steps
end IsingCompleteness
