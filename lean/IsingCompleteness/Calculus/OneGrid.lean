-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridPick

/-!
# Every state is good for one cutting, up to a small power of the scale

`one_grid`: for a state `v` near cells there is ONE cutting (a grid of side `ε₁ L` whose collars are moved suitably) such that `v` is, up to `C q L^{-1/10}`, a state on the cells of this cutting with a margin. The cutting depends on `v`. This replaces a sum over the grids where a power of the scale is a sufficient error: positivity and norms.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-- **One cutting for one state.** -/
theorem one_grid (𝒟 : OpData P) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∀ c > 0, ∃ c' > 0, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ 81 / 80 * P.Y → IsState Em c L Y' q (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) v →
    ∃ (𝒯 : Cutting) (𝒩 : Lists 𝒯 I) (u : T.Fam I), CutFine 𝒯 𝒟.ε₁ L L ∧ Short L 𝒩 ∧ IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (cellReg 𝒯 𝒩 (L ^ (1 / 3 : ℝ))) u ∧
      IsState Em c' L ((1 + 1 / (8 * Real.log L)) * Y') (2 * q) (Reg.nbhd (2 * L ^ (1 / 4 : ℝ)) B) u ∧ ‖v - u‖ ≤ C * q * L ^ (-(1 / 10) : ℝ) := by
  intro c hc
  classical
  have hmp := P.m_pos
  have hYp := OG.P_Y_pos P
  obtain ⟨A₀, hA₀, hcut⟩ := OG.exists_cut P.m P.Y hmp P.Y_large
  obtain ⟨C₀, hC₀, hstr⟩ := OG.strips_at (P := P) Em hIn hω hm
  set q : ℕ := 2 * P.n₀ + 1 with hq
  set K₀ : ℝ := 4 * C₀ + 8 with hK₀
  set C₁ : ℝ := Real.sqrt (2 * q + 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₁2 : C₁ ^ 2 = 2 * q + 1 := Real.sq_sqrt (by positivity)
  have hκ := OG.cc_pos hc
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((((OG.ql_at (ω := ω) T hIn.lattice hω P.m P.Y hmp P.Y_large P.n₀).and hstr).and ((OG.num_len 𝒟.ε₁_pos P.n₀).and (OG.num_pow (2 * P.n₀ + 2) hκ))).and
    (((OG.exp_pow hc).and (OG.num_cut A₀ P.m)).and ((OG.exp_abs K₀ hc).and (eventually_ge_atTop 1))))
  refine ⟨OG.cc c, hκ, 2 * C₁ + 2, L₀, fun L hL I B v Y' q₀ hB hY hv => ?_⟩
  obtain ⟨⟨⟨hQ, hstrL⟩, ⟨l1, l2, l3, l4, l5, l6⟩, hpow⟩, ⟨hexp, hlog, hΛ⟩, habs, hL1⟩ := hL₀ L hL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 < Real.log L := by linarith
  obtain ⟨hv1, ⟨x, hx, hvx⟩, hv3, hv4⟩ := (OG.isState_iff Em).1 hv
  have hq₀ : 0 ≤ q₀ := hv3.1
  set E := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with hE
  set E₁ := Real.exp (-(OG.cc c * L ^ (1 / 20 : ℝ))) with hE₁
  set ε := Real.exp (-(L ^ (1 / 12 : ℝ))) with hε
  set s := L ^ (1 / 5 : ℝ) with hs
  set ϱ := L ^ (7 / 20 : ℝ) with hϱ
  set ℓ := 𝒟.ε₁ * L with hℓ
  set lam := L ^ (-(1 / 10) : ℝ) with hlam
  have hE0 : 0 < E := Real.exp_pos _
  have hE₁0 : 0 < E₁ := Real.exp_pos _
  have hε0 : 0 < ε := Real.exp_pos _
  have hs0 : 0 < s := by positivity
  have hϱ0 : 0 < ϱ := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hlam0 : 0 < lam := by positivity
  have h40 : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have h30 : 0 < L ^ (1 / 3 : ℝ) := by positivity
  have hfine : ∀ a : Plane, CutFine (gridCut ℓ ϱ a) 𝒟.ε₁ L L := fun a => by
    have hfit := OG.grid_fits ℓ ϱ a hϱ0.le hℓ0
    exact ⟨hfit.small, fun k k' hkk y hy y' hy' => le_trans (by linarith) (hfit.apart k k' hkk y hy y' hy')⟩
  by_cases hlow : Y' < P.m
  · -- energies below the gap
    obtain ⟨u, hu, hvu⟩ := OG.low_state Em (hm ▸ hlow) hv
    have he : 0 ≤ Y' → 0 ≤ (1 + 1 / (8 * Real.log L)) * Y' := fun h => by positivity
    refine ⟨gridCut ℓ ϱ (0, 0), fun _ => ∅, u, hfine _, fun w => by rw [Finset.card_empty, Nat.cast_zero]; positivity, hu _ _ _ _ (by linarith) he, hu _ _ _ _ (by linarith) he, hvu.trans ?_⟩
    have h1 : 0 ≤ q₀ * lam := mul_nonneg hq₀ hlam0.le
    have h2 : 0 ≤ C₁ * (q₀ * lam) := mul_nonneg hC₁0 h1
    calc q₀ * E ≤ q₀ * lam := mul_le_mul_of_nonneg_left hexp hq₀
      _ ≤ (2 * C₁ + 2) * q₀ * lam := by linarith
  push Not at hlow
  have hY0 : 0 < Y' := by linarith
  have he0 : 0 ≤ (1 + 1 / (8 * Real.log L)) * Y' := by positivity
  obtain ⟨he1, Λ, ψ, hΛ', hψ⟩ := OG.cut_choice P hA₀ hcut hlog hΛ hlow hY
  -- the regions
  choose z hz using hB
  set R := Real.exp (4 * L ^ (1 / 100 : ℝ)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  set B' : Reg I := Reg.nbhd (L ^ (1 / 4 : ℝ)) B with hB'
  have hBall : ∀ w, ∀ y ∈ B' w, dist y.2 (z w y.1) ≤ R - 3 * s := fun w y hy => by
    obtain ⟨y', hy', hyy⟩ := hy
    have h1 : dist y' (z w y.1) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := hz w hy'
    linarith [dist_triangle y.2 y' (z w y.1)]
  have hBall3 : ∀ w, ∀ y ∈ IsingCompleteness.nbhd (3 * s) (B' w), dist y.2 (z w y.1) ≤ R := fun w y hy => by
    obtain ⟨y', hy', hyy⟩ := hy
    have h1 := hBall w (y.1, y') hy'
    simp only at h1
    linarith [dist_triangle y.2 y' (z w y.1)]
  set M := OG.num L with hM
  have hM1 : 1 ≤ M := OG.num_pos hL1
  -- the errors
  have hKE : K₀ * (E + ε) ≤ E₁ := habs
  have hCE : 0 ≤ C₀ * (E + ε) := by positivity
  have hεE : ε ≤ E₁ := by rw [hK₀] at hKE; linarith
  have hE₁1 : E₁ ≤ 1 := by
    have : 0 ≤ OG.cc c * L ^ (1 / 20 : ℝ) := by positivity
    exact Real.exp_le_one_iff.2 (by linarith)
  have hg : OG.SqLe (fun w => (2 * C₀ + 2) * (OG.out (B' w) (Em.emb _ (v w)) + ‖v w - x w‖) + ε * ‖v w‖) (q₀ * E₁) := by
    refine (((hv4.add hvx).smul (show 0 ≤ 2 * C₀ + 2 by linarith)).add (hv3.smul hε0.le)).mono (fun w => ⟨?_, le_rfl⟩) ?_
    · have := OG.out_nonneg (B' w) (Em.emb _ (v w))
      positivity
    · have h1 : (2 * C₀ + 2) * (E + E) + ε ≤ E₁ := by
        have h2 : 0 ≤ C₀ * ε := by positivity
        rw [hK₀] at hKE; linarith
      calc (2 * C₀ + 2) * (q₀ * E + q₀ * E) + ε * q₀ = q₀ * ((2 * C₀ + 2) * (E + E) + ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hq₀
  -- one collar out of many
  have key : ∀ pr : Plane → ℝ, (∀ x y, |pr x - pr y| ≤ dist x y) → ∃ k < M, OG.SqLe (OG.cpart Em P v fun w => OG.gk pr ℓ (2 * ϱ) M (OG.zone (z w) R) k) (C₁ * q₀ * lam) := fun pr hpr => by
    refine OG.collar_choice (fun k => OG.cpart Em P v fun w => OG.gk pr ℓ (2 * ϱ) M (OG.zone (z w) R) k) (fun w => ‖v w‖) _ hM1 (Nat.cast_nonneg q) (by positivity) hε0.le hεE hE₁1 hv3 hg hpow (fun w => ?_) hL1 (OG.num_ge L) hC₁0 hC₁2
    unfold OG.cpart
    by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
    · simp only [ite_eq_left hw]
      exact hstrL (I.ι w) (z w) (B' w) pr ℓ (2 * ϱ) M _ _ _ Y' ψ (v w) (x w) hw (fun y hy => (hBall w y hy).trans (by linarith)) hpr hℓ0 hM1 l4 hΛ' hψ hlow le_rfl (hv1 w) (hx w)
    · simp only [ite_eq_right hw]
      have h2 : ∑ _k ∈ Finset.range M, (0 : ℝ) ^ 2 = 0 := by simp
      rw [h2]; positivity
  obtain ⟨k₁, -, hk₁⟩ := key Prod.fst OG.fst_lip
  obtain ⟨k₂, -, hk₂⟩ := key Prod.snd OG.snd_lip
  -- the state on the cells
  obtain ⟨u, hu, hstate⟩ := OG.good_fam (c := OG.cc c) (L := L) Em hQ hψ ⟨_, _, _, hΛ', hψ⟩ hIn hω hm he0 he1 hv3 hv4 hE0.le (by rw [hK₀] at hKE; linarith) (fun w => ⟨z w, fun y hy => (hBall w y hy).trans (by linarith)⟩)
    (fun w => OG.gk Prod.fst ℓ (2 * ϱ) M (OG.zone (z w) R) k₁) (fun w => OG.gk Prod.snd ℓ (2 * ϱ) M (OG.zone (z w) R) k₂)
  set a : Plane := (ℓ * k₁ / M, ℓ * k₂ / M) with ha
  have hcell : ∀ w, ∀ p ∈ nbhd s (OG.ov _ (OG.gk Prod.fst ℓ (2 * ϱ) M (OG.zone (z w) R) k₁) ∩ nbhd s (OG.ov _ (OG.gk Prod.snd ℓ (2 * ϱ) M (OG.zone (z w) R) k₂) ∩ nbhd s (B' w))),
      p ∈ nbhd (3 * s) (B' w) ∧ ∃ k : (gridCut ℓ ϱ a).Z, ∀ y, dist p.2 y ≤ L ^ (1 / 3 : ℝ) → y ∈ (gridCut ℓ ϱ a).D k := fun w p hp =>
    OG.in_cell (Z := OG.zone (z w) R) (A := B' w) hs0.le l3 (fun p' hp' => ⟨p'.1, hBall3 w p' (OG.nbhd_mono (by linarith) subset_rfl hp')⟩) hp
  have hfin : ∀ w, ∃ F : Finset (I.ι w × (gridCut ℓ ϱ a).Z), {p : I.ι w × (gridCut ℓ ϱ a).Z | ∃ y ∈ (gridCut ℓ ϱ a).D p.2, (p.1, y) ∈ nbhd (3 * s) (B' w)} ⊆ F ∧
      (F.card : ℝ) ≤ Fintype.card (I.ι w) * (2 * R / ℓ + 3) ^ 2 := fun w => OG.near_fin hℓ0 hϱ0.le hR0.le ⟨z w, fun p hp => hBall3 w p hp⟩
  refine ⟨gridCut ℓ ϱ a, fun w => OG.nr P.n₀ (gridCut ℓ ϱ a) (nbhd (3 * s) (B' w)), u, hfine a, fun w => ?_, hstate _ fun w hw p hp => ?_, hstate _ fun w _ p hp => ?_, ?_⟩
  · refine OG.nr_card (Real.exp_pos _).le fun hw => ?_
    obtain ⟨F, hF, hFc⟩ := hfin w
    refine ⟨F, hF, hFc.trans (le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) l6)⟩
    exact_mod_cast hw
  · obtain ⟨h1, k, hk⟩ := hcell w p hp
    obtain ⟨F, hF, -⟩ := hfin w
    exact ⟨k, (OG.mem_nr_iff hw ((Finset.finite_toSet F).subset hF)).2 ⟨p.2, hk p.2 (by rw [dist_self]; exact h30.le), h1⟩, hk⟩
  · exact OG.nbhd_mono (by linarith) subset_rfl (OG.nbhd_nbhd _ _ _ (hcell w p hp).1)
  · have h1 : q₀ * E ≤ q₀ * lam := mul_le_mul_of_nonneg_left hexp hq₀
    refine (OG.good_dist Em hψ hm hlow he0 he1 hv1 hx hvx hu hk₁ hk₂).trans ?_
    calc 2 * (q₀ * E) + (C₁ * q₀ * lam + C₁ * q₀ * lam) ≤ 2 * (q₀ * lam) + (C₁ * q₀ * lam + C₁ * q₀ * lam) := by linarith
      _ = _ := by ring

end

end IsingCompleteness
