-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.NormsSum

/-!
# The cells of an arbitrary cutting near a region

A cutting has at most polynomially many cells that meet a ball. So the lists of the cells near a region are short, and a tame symbol reaches a short list of new cells.
-/

@[expose] public section

namespace IsingCompleteness.Nrm
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- **Packing.** The cells of a cutting have a distance of at least one, so not too many of them meet a ball. -/
theorem pack {𝒯 : Cutting} {s d R : ℝ} (h𝒯 : 𝒯.Fits s d) (hd : 1 ≤ d) (hR : 0 ≤ R) {ι : Type} [Fintype ι] {A : Set (ι × Plane)} (hA : InBalls R A) :
    ∃ F : Finset (ι × 𝒯.Z), {p : ι × 𝒯.Z | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A} ⊆ F ∧ (F.card : ℝ) ≤ Fintype.card ι * (2 * R + 3) ^ 2 := by
  classical
  obtain ⟨z, hz⟩ := hA
  set Q : Set (ι × 𝒯.Z) := {p | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A} with hQ
  have hex : ∀ p : ι × 𝒯.Z, ∃ x : Plane, p ∈ Q → x ∈ 𝒯.D p.2 ∧ (p.1, x) ∈ A := fun p => by
    by_cases hp : p ∈ Q
    · obtain ⟨x, h1, h2⟩ := hp
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose x hx using hex
  let f : ι × 𝒯.Z → ι × (ℤ × ℤ) := fun p => (p.1, (⌊(x p).1 - (z p.1).1⌋, ⌊(x p).2 - (z p.1).2⌋))
  let W : Finset ℤ := Finset.Icc ⌈-R - 1⌉ ⌊R⌋
  let G : Finset (ι × (ℤ × ℤ)) := Finset.univ ×ˢ (W ×ˢ W)
  have hW : ∀ t : ℝ, |t| ≤ R → ⌊t⌋ ∈ W := fun t ht => by
    have h1 := abs_le.1 ht
    refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.floor_le_floor h1.2⟩
    linarith [Int.sub_one_lt_floor t]
  have hm : ∀ p ∈ Q, f p ∈ G := fun p hp => by
    have h1 : dist (x p) (z p.1) ≤ R := hz (hx p hp).2
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h1
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨hW _ h1.1, hW _ h1.2⟩⟩
  have hi : Set.InjOn f Q := fun p hp p' hp' he => by
    have k1 : (f p).1 = (f p').1 := by rw [he]
    have k2 : (f p).2.1 = (f p').2.1 := by rw [he]
    have k3 : (f p).2.2 = (f p').2.2 := by rw [he]
    have e1 : p.1 = p'.1 := k1
    have e2 : ⌊(x p).1 - (z p.1).1⌋ = ⌊(x p').1 - (z p'.1).1⌋ := k2
    have e3 : ⌊(x p).2 - (z p.1).2⌋ = ⌊(x p').2 - (z p'.1).2⌋ := k3
    rw [← e1] at e2 e3
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor e2
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor e3
    rw [sub_sub_sub_cancel_right] at h2 h3
    refine Prod.ext e1 ?_
    by_contra hne
    have h4 := h𝒯.apart _ _ hne _ (hx p hp).1 _ (hx p' hp').1
    have h5 : dist (x p) (x p') < 1 := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨h2, h3⟩
    linarith
  have hf : Q.Finite := Set.Finite.of_injOn (t := (G : Set (ι × (ℤ × ℤ)))) (fun p hp => Finset.mem_coe.2 (hm p hp)) hi G.finite_toSet
  refine ⟨hf.toFinset, fun p hp => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hf).2 hp), ?_⟩
  have h1 : hf.toFinset.card ≤ G.card := Finset.card_le_card_of_injOn f (fun p hp => hm p ((Set.Finite.mem_toFinset hf).1 hp)) (by rw [Set.Finite.coe_toFinset]; exact hi)
  have h2 : (W.card : ℝ) ≤ 2 * R + 3 := (icc_card (-R - 1) R (by linarith)).trans (by linarith)
  have h3 : (G.card : ℝ) = Fintype.card ι * (W.card * W.card) := by
    have : G.card = Fintype.card ι * (W.card * W.card) := by rw [Finset.card_product, Finset.card_product, Finset.card_univ]
    exact_mod_cast this
  calc (hf.toFinset.card : ℝ) ≤ G.card := by exact_mod_cast h1
    _ = Fintype.card ι * (W.card * W.card) := h3
    _ ≤ Fintype.card ι * (2 * R + 3) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)

section geo
variable {P : CalcParam} {𝒟 : OpData P}

/-- What it means that a function `blk` does not vanish, for the cells of any cutting near a region. -/
theorem blk_near_cut {L : ℝ} (hL : 0 < L) {𝒯 : Cutting} (hs : ∀ c, 𝒯.D c ⊆ {x | dist x (𝒯.z c) ≤ 𝒟.ε₁ * L}) {I J : Idx} {B : Reg I} {Ψ : Sym I J} {w : I.W} {z : J.W} {n : ℕ} {o : Fin n → I.ι w} {c : Fin n → 𝒯.Z}
    {t : Fin n → J.ι z} {l : Fin n → Pt} (ho : ∀ i, ∃ x ∈ 𝒯.D (c i), (o i, x) ∈ nbhd (𝒟.ε₁ * L) (B w)) (hl : 𝒟.blk L (fun i => 𝒯.z (c i)) (Ψ w z n o t) l ≠ 0) :
    ∃ l' : Fin n → Pt, Room P.m P.Y (1 / 6) l' ∧ Ψ w z n o t l' ≠ 0 ∧ InReg (nbhd (𝒟.reach * L) (B w)) o l' ∧ ∀ i, dist (toPlane (l' i).2.2) (𝒯.z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * L := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  obtain ⟨h1, h2, h3⟩ := blk_ne hl
  have hd : ∀ i, dist (toPlane (ptAt (𝒯.z (c i)) L (l i)).2.2) (𝒯.z (c i)) ≤ 7 / 6 * (𝒟.κ / P.m) * L := fun i => dist_ptAt hL.le _ _ (h1.1 i).1 (h2 i)
  refine ⟨fun i => ptAt (𝒯.z (c i)) L (l i), ptAt_room (Room.mono' hm.le (P_Y_pos P).le (by norm_num) (by norm_num) h1) _ _, h3, fun i => ?_, hd⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := ho i
  refine ⟨y, hy, ?_⟩
  have h4 : dist x (𝒯.z (c i)) ≤ 𝒟.ε₁ * L := hs _ hx
  have h5 := dist_triangle4 (toPlane (ptAt (𝒯.z (c i)) L (l i)).2.2) (𝒯.z (c i)) x y
  rw [dist_comm (𝒯.z (c i)) x] at h5
  have h6 := hd i
  simp only at hxy
  have e : 𝒟.reach * L = 10 * (𝒟.ε₁ * L) + 10 * (𝒟.κ * L) + 10 * (𝒟.κ / P.m * L) := by unfold OpData.reach; ring
  have h7 : 0 ≤ 𝒟.κ / P.m * L := by positivity
  have h8 : 0 ≤ 𝒟.κ * L := by positivity
  have h9 : 0 ≤ 𝒟.ε₁ * L := by positivity
  change dist _ _ ≤ _
  rw [e]
  linarith

end geo

/-- **Short lists for every cutting**: the cells near regions in balls, and the new cells of a tame symbol. -/
theorem lists_at {P : CalcParam} (𝒟 : OpData P) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (B : Reg I) (𝒩 : Lists 𝒯 I), CutFine 𝒯 𝒟.ε₁ L L → (∀ w, InBalls (Rb L) (B w)) →
    (∀ w, ∀ p ∈ 𝒩 w, ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ nbhd (𝒟.ε₁ * L) (B w)) →
      (∀ w, Fintype.card (I.ι w) ≤ P.n₀ → ((𝒩 w).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ))) ∧
        ∀ (J : Idx) (Ψ : Sym I J), (∀ w z n o t l, Ψ w z n o t l ≠ 0 → Function.Surjective o ∧ Function.Surjective t) → Tame₂ P 𝒟.reach L L B Ψ →
          ∃ ℳ : Lists 𝒯 J, Reach 𝒟 𝒯 L 𝒩 ℳ Ψ ∧ ∀ z, ((ℳ z).card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) ∧ (¬Fintype.card (J.ι z) ≤ P.n₀ → ℳ z = ∅) := by
  have hm := P.m_pos
  have hκ := 𝒟.κ_pos
  have hε := 𝒟.ε₁_pos
  set C := 1 + 7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁ with hC
  have hκm : 0 < 7 / 6 * (𝒟.κ / P.m) := by positivity
  have hC0 : 0 < C := by positivity
  filter_upwards [num_at 0 𝒟.ε₁_pos P.n₀, ev_log 1 (show (0 : ℝ) < 1 / 8 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num), ev_const (Real.log C) (show (0 : ℝ) < 1 / 8 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num),
    ev_const (Real.log 2) (show (0 : ℝ) < 3 / 4 by norm_num) (show (0 : ℝ) < 1 / 100 by norm_num)] with L hnum h1 h2 h3 𝒯 I B 𝒩 h𝒯 hB h𝒩
  obtain ⟨hL1, -, -, -, -, -, -, n7⟩ := hnum
  have hL0 : 0 < L := by linarith
  set X := Real.exp (3 * L ^ (1 / 100 : ℝ)) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hbig : L * (X * C) ≤ Rb L := by
    have h13 : L ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp hL0).1 (by linarith)
    have h14 : C ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp hC0).1 h2
    calc L * (X * C) ≤ Real.exp (1 / 8 * L ^ (1 / 100 : ℝ)) * (X * Real.exp (1 / 8 * L ^ (1 / 100 : ℝ))) := by gcongr
      _ = Rb L := by unfold Rb; rw [hX, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hRb : 0 < Rb L := Real.exp_pos _
  have h2R : 2 * Rb L ≤ Real.exp (4 * L ^ (1 / 100 : ℝ)) := by
    have h4 : (2 : ℝ) ≤ Real.exp (3 / 4 * L ^ (1 / 100 : ℝ)) := (Real.log_le_iff_le_exp (by norm_num)).1 h3
    calc 2 * Rb L ≤ Real.exp (3 / 4 * L ^ (1 / 100 : ℝ)) * Rb L := by gcongr
      _ = _ := by unfold Rb; rw [← Real.exp_add]; congr 1; ring
  have hεL : 𝒟.ε₁ * L ≤ Rb L := by
    refine le_trans ?_ hbig
    have h5 : 𝒟.ε₁ ≤ C := by rw [hC]; linarith
    calc 𝒟.ε₁ * L ≤ C * L := by gcongr
      _ = L * (1 * C) := by ring
      _ ≤ _ := by gcongr
  have hthird : 1 ≤ L ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  -- the number of the cells that meet balls of radius `R`
  have count : ∀ (ι : Type) [Fintype ι] (R : ℝ) (A : Set (ι × Plane)), 0 ≤ R → R ≤ 2 * Rb L → InBalls R A → Fintype.card ι ≤ P.n₀ →
      ∃ F : Finset (ι × 𝒯.Z), {p : ι × 𝒯.Z | ∃ x ∈ 𝒯.D p.2, (p.1, x) ∈ A} ⊆ F ∧ (F.card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) := fun ι _ R A hR hR' hA hι => by
    obtain ⟨F, hF, hFc⟩ := pack h𝒯 hthird hR hA
    refine ⟨F, hF, hFc.trans (le_trans ?_ n7)⟩
    have h5 : (Fintype.card ι : ℝ) ≤ P.n₀ := by exact_mod_cast hι
    have h6 : 2 * R + 3 ≤ 2 * (Real.exp (4 * L ^ (1 / 100 : ℝ)) + 1) + 3 := by linarith
    exact mul_le_mul h5 (pow_le_pow_left₀ (by linarith) h6 2) (by positivity) (Nat.cast_nonneg _)
  refine ⟨fun w hw => ?_, fun J Ψ hocc hT => ?_⟩
  · obtain ⟨F, hF, hFc⟩ := count (I.ι w) (Rb L + 𝒟.ε₁ * L) _ (by positivity) (by linarith) (hB w).nbhd hw
    refine le_trans ?_ hFc
    exact_mod_cast Finset.card_le_card fun p hp => Finset.mem_coe.1 (hF (h𝒩 w p hp))
  · obtain ⟨ζ, hζ⟩ := hT
    have key : ∀ z, ∃ F : Finset (J.ι z × 𝒯.Z), reached 𝒟 𝒯 L 𝒩 Ψ z ⊆ F ∧ (F.card : ℝ) ≤ 1 / 2 * Real.exp (L ^ (1 / 40 : ℝ)) ∧ (¬Fintype.card (J.ι z) ≤ P.n₀ → F = ∅) := by
      intro z
      by_cases hz : Fintype.card (J.ι z) ≤ P.n₀
      · obtain ⟨F, hF, hFc⟩ := count (J.ι z) (Rb L) {x : J.ι z × Plane | dist x.2 (ζ z x.1) ≤ Rb L} hRb.le (by linarith) ⟨ζ z, subset_rfl⟩ hz
        refine ⟨F, fun p hp => hF ?_, hFc, fun h => absurd hz h⟩
        obtain ⟨w, n, o, c, t, l, ho, hl, i, rfl⟩ := hp
        obtain ⟨l', k1, k2, k3, k4⟩ := blk_near_cut hL0 h𝒯.small (B := B) (fun i => h𝒩 w _ (ho i)) hl
        obtain ⟨x, hx, -⟩ := h𝒩 w _ (ho i)
        refine ⟨x, hx, ?_⟩
        have k5 := hζ w z n o t l' k1 k2 k3 i
        have k6 : dist x (𝒯.z (c i)) ≤ 𝒟.ε₁ * L := h𝒯.small _ hx
        have k7 := k4 i
        rw [dist_comm] at k7
        have k8 := dist_triangle4 x (𝒯.z (c i)) (toPlane (l' i).2.2) (ζ z (t i))
        change dist x (ζ z (t i)) ≤ Rb L
        refine le_trans ?_ hbig
        have k9 : 0 ≤ (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L := by positivity
        calc dist x (ζ z (t i)) ≤ L * X + (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L * 1 := by linarith
          _ ≤ L * X + (7 / 6 * (𝒟.κ / P.m) + 𝒟.ε₁) * L * X := by gcongr
          _ = _ := by rw [hC]; ring
      · refine ⟨∅, ?_, by simp; positivity, fun _ => rfl⟩
        rintro p ⟨w, n, o, c, t, l, ho, hl, -⟩
        obtain ⟨l', k1, k2, -, -⟩ := blk_near_cut hL0 h𝒯.small (B := B) (fun i => h𝒩 w _ (ho i)) hl
        refine absurd ?_ hz
        have k3 := Fintype.card_le_of_surjective t (hocc w z n o t l' k2).2
        rw [Fintype.card_fin] at k3
        exact k3.trans (card_of_room k1)
    choose F hF hFc hF0 using key
    exact ⟨F, reach_iff.2 hF, fun z => ⟨hFc z, hF0 z⟩⟩

end IsingCompleteness.Nrm
