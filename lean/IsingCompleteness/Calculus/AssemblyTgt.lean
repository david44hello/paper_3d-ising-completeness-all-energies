-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.AssemblyMain

/-!
# The new cells of tame symbols

For the cells of a grid near a region: the points of a cluster are near its cell, and a tame symbol reaches only few new cells.
-/

@[expose] public section

namespace IsingCompleteness.Asm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section geo
variable {P : CalcParam} {𝒟 : OpData P}

/-- A cluster is near the base point of its cell. -/
theorem dist_ptAt {L : ℝ} (hL : 0 ≤ L) (z : Plane) (l : Pt) (hE : (1 - 1 / 7) * P.m < l.1) (hρ : 𝒟.ρ l ≠ 0) : dist (toPlane (ptAt z L l).2.2) z ≤ 7 / 6 * (𝒟.κ / P.m) * L := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hE0 : 0 < l.1 := lt_trans (by nlinarith) hE
  have hk := (𝒟.ρ_zero l hρ).2.2.2
  have hc : L / l.1 ≤ 7 / 6 * L / P.m := by
    rw [div_le_div_iff₀ hE0 hm]
    nlinarith
  have hc0 : 0 ≤ L / l.1 := by positivity
  have key : ∀ i, |(L / l.1) * l.2.2 i| ≤ 7 / 6 * (𝒟.κ / P.m) * L := fun i => by
    rw [abs_mul, abs_of_nonneg hc0]
    have h1 : |l.2.2 i| ≤ 𝒟.κ := (PiLp.norm_apply_le l.2.2 i).trans hk
    calc L / l.1 * |l.2.2 i| ≤ (7 / 6 * L / P.m) * 𝒟.κ := mul_le_mul hc h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · have : (toPlane (ptAt z L l).2.2).1 - z.1 = (L / l.1) * l.2.2 0 := by simp [toPlane, ptAt]
    rw [this]; exact key 0
  · have : (toPlane (ptAt z L l).2.2).2 - z.2 = (L / l.1) * l.2.2 1 := by simp [toPlane, ptAt]
    rw [this]; exact key 1

/-- What it means that a function `blk` does not vanish at the cells near a region. -/
theorem blk_near {L : ℝ} (hL : 0 < L) {j : ℕ} {I J : Idx} {B : Reg I} {Ψ : Sym I J} {w : I.W} {z : J.W} {n : ℕ} {o : Fin n → I.ι w} {c : Fin n → (𝒟.grid L j).Z} {t : Fin n → J.ι z} {l : Fin n → Pt}
    (ho : ∀ i, (o i, c i) ∈ 𝒟.near L j (B w)) (hl : 𝒟.blk L (fun i => (𝒟.grid L j).z (c i)) (Ψ w z n o t) l ≠ 0) :
    ∃ l' : Fin n → Pt, Room P.m P.Y (1 / 6) l' ∧ Ψ w z n o t l' ≠ 0 ∧ InReg (nbhd (𝒟.reach * L) (B w)) o l' ∧ ∀ i, dist (toPlane (l' i).2.2) ((𝒟.grid L j).z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * L := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  obtain ⟨h1, h2, h3⟩ := blk_ne hl
  have hd : ∀ i, dist (toPlane (ptAt ((𝒟.grid L j).z (c i)) L (l i)).2.2) ((𝒟.grid L j).z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * L := fun i => dist_ptAt hL.le _ _ (h1.1 i).1 (h2 i)
  refine ⟨fun i => ptAt ((𝒟.grid L j).z (c i)) L (l i), ptAt_room (Room.mono' hm.le (P_Y_pos P).le (by norm_num) (by norm_num) h1) _ _, h3, fun i => ?_, hd⟩
  obtain ⟨-, x, hx, y, hy, hxy⟩ := mem_near 𝒟 (ho i)
  refine ⟨y, hy, ?_⟩
  have h4 : dist x ((𝒟.grid L j).z (c i)) ≤ 𝒟.ε₁ * L / 2 := by
    have h5 : dist x ((𝒟.grid L j).z (c i)) ≤ 𝒟.ε₁ * L / 2 - 1 * L ^ (7 / 20 : ℝ) := hx
    have : 0 ≤ L ^ (7 / 20 : ℝ) := by positivity
    linarith
  have h5 := dist_triangle4 (toPlane (ptAt ((𝒟.grid L j).z (c i)) L (l i)).2.2) ((𝒟.grid L j).z (c i)) x y
  rw [dist_comm ((𝒟.grid L j).z (c i)) x] at h5
  have h6 := hd i
  simp only at hxy
  have e : 𝒟.reach * L = 10 * (𝒟.ε₁ * L) + 10 * (𝒟.κ * L) + 10 * (𝒟.κ / P.m * L) := by unfold OpData.reach; ring
  have h7 : 0 ≤ 𝒟.κ / P.m * L := by positivity
  have h8 : 0 ≤ 𝒟.κ * L := by positivity
  have h9 : 0 ≤ 𝒟.ε₁ * L := by positivity
  change dist _ _ ≤ _
  rw [e]
  linarith

/-- The members of the list of the new cells. -/
theorem mem_reachL {𝒯 : Cutting} {L : ℝ} {I J : Idx} {𝒩 : Lists 𝒯 I} {Ψ : Sym I J} {z : J.W} {p : J.ι z × 𝒯.Z} (h : p ∈ reachL 𝒟 𝒯 L 𝒩 Ψ z) : p ∈ reached 𝒟 𝒯 L 𝒩 Ψ z := by
  classical
  unfold reachL at h
  split_ifs at h with hc
  · exact (Set.Finite.mem_toFinset hc).1 h
  · exact absurd h (Finset.notMem_empty _)

/-- The bound for the number of points. -/
theorem card_of_room {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 6) l) : n ≤ P.n₀ := by
  have hm := P.m_pos
  have hY := P_Y_pos P
  have h1 : (n : ℝ) * ((1 - 1 / 6) * P.m) ≤ ∑ c, (l c).1 := by
    have : ∑ _c : Fin n, (1 - 1 / 6) * P.m ≤ ∑ c, (l c).1 := Finset.sum_le_sum fun c _ => (h.1 c).1.le
    simpa using this
  have h2 := h.2
  have h3 : (n : ℝ) ≤ P.n₀ := by
    refine le_trans ?_ (n₀_ge P)
    rw [le_div_iff₀ hm]; nlinarith
  exact_mod_cast h3

end geo

/-- The lists of the new cells are finite and short, for the symbol `Ψ`, the grids of the scale `L'` and the error scale `L`. -/
def TgtOK {P : CalcParam} (𝒟 : OpData P) (L L' : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : Prop :=
  ∀ j < P.grids, Reach 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) (reachL 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) Ψ) Ψ ∧
    ∀ z, ((reachL 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) Ψ z).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))

/-- The images lie in balls of radius `L' e^{3 L^{1/100}}`, if the sources lie within `r L'` of the regions. -/
def Tame₂ (P : CalcParam) (r L L' : ℝ) {I J : Idx} (B : Reg I) (Ψ : Sym I J) : Prop :=
  ∃ ζ : ∀ z : J.W, J.ι z → Plane, ∀ w z n o t l, Room P.m P.Y (1 / 6) l → Ψ w z n o t l ≠ 0 → InReg (nbhd (r * L') (B w)) o l → ∀ i, dist (toPlane (l i).2.2) (ζ z (t i)) ≤ L' * Real.exp (3 * L ^ (1 / 100 : ℝ))

theorem _root_.IsingCompleteness.Tame.two {P : CalcParam} {r r' L : ℝ} {I J : Idx} {B : Reg I} {Ψ : Sym I J} (h : Tame P r L B Ψ) (hr : r' ≤ r) (hL : 1 ≤ L) : Tame₂ P r' L L B Ψ := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ, fun w z n o t l h1 h2 h3 i => (hζ w z n o t l h1 h2 (fun c => nbhd_mono (by nlinarith) subset_rfl (h3 c)) i).trans ?_⟩
  exact le_mul_of_one_le_left (Real.exp_pos _).le hL

/-- **Tame symbols have short lists of new cells.** -/
theorem tgt_ok {P : CalcParam} (𝒟 : OpData P) : ∀ᶠ L : ℝ in atTop, ∀ L', L ≤ L' → ∀ (I J : Idx) (B : Reg I) (Ψ : Sym I J), (∀ w z n o t l, Ψ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t) →
    Tame₂ P 𝒟.reach L L' B Ψ → TgtOK 𝒟 L L' B Ψ := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  filter_upwards [num_at (2 * P.n₀ + 2) 𝒟.ε₁_pos P.n₀, ev_const (Real.log ((1 + 7 / 6 * (𝒟.κ / P.m)) / 𝒟.ε₁)) one_pos (show (0 : ℝ) < 1 / 100 by norm_num)] with L hnum hbig L' hLL I J B Ψ hocc hT
  obtain ⟨hL1, -, -, -, -, -, n6, n7⟩ := hnum
  have hL'0 : 0 < L' := by linarith
  obtain ⟨ζ, hζ⟩ := hT
  rw [one_mul] at hbig
  have hR0 : 0 ≤ L' * Real.exp (3 * L ^ (1 / 100 : ℝ)) + 7 / 6 * (𝒟.κ / P.m) * L' := by positivity
  have hR : L' * Real.exp (3 * L ^ (1 / 100 : ℝ)) + 7 / 6 * (𝒟.κ / P.m) * L' ≤ (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) * (𝒟.ε₁ * L') := by
    have h1 : (1 + 7 / 6 * (𝒟.κ / P.m)) / 𝒟.ε₁ ≤ Real.exp (L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp (by positivity)).1 hbig
    rw [div_le_iff₀ hε] at h1
    have h2 : Real.exp (4 * L ^ (1 / 100 : ℝ)) = Real.exp (3 * L ^ (1 / 100 : ℝ)) * Real.exp (L ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := Real.one_le_exp (by positivity)
    have h4 : 0 ≤ 7 / 6 * (𝒟.κ / P.m) := by positivity
    calc L' * Real.exp (3 * L ^ (1 / 100 : ℝ)) + 7 / 6 * (𝒟.κ / P.m) * L' ≤ L' * (Real.exp (3 * L ^ (1 / 100 : ℝ)) * (1 + 7 / 6 * (𝒟.κ / P.m))) := by nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
      _ ≤ L' * (Real.exp (3 * L ^ (1 / 100 : ℝ)) * (Real.exp (L ^ (1 / 100 : ℝ)) * 𝒟.ε₁)) := by gcongr
      _ = Real.exp (4 * L ^ (1 / 100 : ℝ)) * (𝒟.ε₁ * L') := by rw [h2]; ring
      _ ≤ _ := by nlinarith [mul_pos hε hL'0]
  intro j _
  -- the reached cells are near the points `ζ`
  have key : ∀ z, ∃ F : Finset (J.ι z × (𝒟.grid L' j).Z), reached 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) Ψ z ⊆ F ∧ (F.card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := by
    intro z
    by_cases hz : Fintype.card (J.ι z) ≤ P.n₀
    · obtain ⟨F, hF, hFc⟩ := short_near 𝒟 hL'0 (n6 L' hLL) hR0 hR n7 j (A := {x : J.ι z × Plane | dist x.2 (ζ z x.1) ≤ L' * Real.exp (3 * L ^ (1 / 100 : ℝ)) + 7 / 6 * (𝒟.κ / P.m) * L'}) ⟨ζ z, subset_rfl⟩ hz
      refine ⟨F, fun p hp => hF ?_, hFc⟩
      obtain ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩ := hp
      obtain ⟨-, x, hx, -⟩ := mem_near 𝒟 (ho i)
      obtain ⟨l', h1, h2, h3, h4⟩ := blk_near hL'0 ho hl
      refine ⟨(𝒟.grid L' j).z (c i), ?_, ?_⟩
      · have h5 : dist x ((𝒟.grid L' j).z (c i)) ≤ 𝒟.ε₁ * L' / 2 - 1 * L' ^ (7 / 20 : ℝ) := hx
        change dist ((𝒟.grid L' j).z (c i)) ((𝒟.grid L' j).z (c i)) ≤ 𝒟.ε₁ * L' / 2 - 1 * L' ^ (7 / 20 : ℝ)
        rw [dist_self]; exact dist_nonneg.trans h5
      · have h5 := hζ w z n o t l' h1 h2 h3 i
        have h6 := dist_triangle ((𝒟.grid L' j).z (c i)) (toPlane (l' i).2.2) (ζ z (t i))
        have h7 := h4 i
        rw [dist_comm] at h7
        change dist ((𝒟.grid L' j).z (c i)) (ζ z (t i)) ≤ _
        linarith
    · refine ⟨∅, ?_, by simp; positivity⟩
      rintro p ⟨w, n, o, c, t, l, ho, hl, -⟩
      obtain ⟨l', h1, h2, -, -⟩ := blk_near hL'0 ho hl
      refine absurd ?_ hz
      have h3 := Fintype.card_le_of_surjective t (hocc w z n o t l' h2).2
      rw [Fintype.card_fin] at h3
      exact h3.trans (card_of_room h1)
  choose F hF hFc using key
  have hr : Reach 𝒟 (𝒟.grid L' j) L' (fun w => 𝒟.near L' j (B w)) F Ψ := reach_iff.2 hF
  refine ⟨reach_tgt hr, fun z => ?_⟩
  refine le_trans ?_ (hFc z)
  exact_mod_cast Finset.card_le_card (tgt_subset hr z)

end IsingCompleteness.Asm
