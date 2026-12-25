-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneMot

/-!
# The parts of a vector after an evolution in time: the estimate for one name

`part_evol`: for a localized vector of bounded energy the part of the evolved vector is the evolved part, up to `e^{-c L^{1/20}}`. This is the dual statement of `StepsOne.read_motion` for one common time. The proof: the adjoint of the product map almost intertwines the operators
`e^{-tH}`, `t > 0`, and `StepsOne.complex_tool` goes from real to imaginary times.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsFlow
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB StepsOne
open Steps (KH1 NameFacts ReadFacts stp err err_pos inner pReg pReg_sub pReg_nbhd near_cells bounded_sub covered_cells exists_cut exists_low emb_funOf funOf_id part_core part_apply back_norm back_emb adjoint_norm_le KE_adj readH_apply evol_norm evol_occ occ_norm_le
  ev_scale ev_cover ev_dist gain gain_ge energiesIn_mono covered_mono funOf_isSelfAdjoint funOf_K_norm)

section evol
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- An evolution in time with `|τ| ≤ 1` in the form of `StepsOne.complex_tool`. -/
theorem evol_eq {τ : ℝ} (hτ : |τ| ≤ 1) : ∃ b σ : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ |σ| = 1 ∧ ∀ (κ : Type) [Fintype κ], (T.evol τ : T.HH κ →L[ℂ] T.HH κ) = evW T (fun _ => b) σ := by
  rcases le_total 0 τ with h | h
  · refine ⟨|τ|, 1, abs_nonneg _, hτ, abs_one, fun κ _ => ?_⟩
    unfold ScalingLimit.evol evW
    simp only [mul_one, abs_of_nonneg h]
  · refine ⟨|τ|, -1, abs_nonneg _, hτ, by simp, fun κ _ => ?_⟩
    unfold ScalingLimit.evol evW
    simp only [mul_neg, mul_one, abs_of_nonpos h, neg_neg]

theorem evol_empty {ι : Type} [Fintype ι] [IsEmpty ι] (τ : ℝ) (x : T.HH ι) : T.evol τ x = x := by
  have h : (T.evol τ : T.HH ι →L[ℂ] T.HH ι) = ContinuousLinearMap.id ℂ _ := by
    unfold ScalingLimit.evol
    rw [← HT.map_id]; exact congrArg HT.map (funext fun i => isEmptyElim i)
  rw [h]; rfl

end evol

section core
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ν κ : Type} [Fintype ν] [Fintype κ] {β : ν → κ} {B B' B'' : Set (ν × Plane)} {e : ℝ}

/-- The adjoint of a product map on the larger region, applied to a localized vector, lives on the inner points of the cells. -/
theorem adj_local (he : 0 ≤ e) (n' : ∀ f, ‖S.Kread ω β B' f‖ ≤ 2 * ‖f‖) (n'' : ∀ f, ‖S.Kread ω β B'' f‖ ≤ 2 * ‖f‖) {R : Set (κ × Plane)} {A Q : Set (ν × Plane)}
    (hreg : ∀ f, ‖S.KE ω R (S.Kread ω β B' f) - S.Kread ω β B'' (S.KE ω A (S.KE ω B' f))‖ ≤ e * ‖f‖) (hcut : ∀ f, ‖S.KE ω B' (S.KE ω A f) - S.KE ω Q (S.KE ω A f)‖ ≤ e * ‖f‖)
    {f : S.KK ω κ} {δ : ℝ} (hδ : ‖f - S.KE ω R f‖ ≤ δ) :
    ‖ContinuousLinearMap.adjoint (S.Kread ω β B') f - S.KE ω Q (ContinuousLinearMap.adjoint (S.Kread ω β B') f)‖ ≤ 2 * δ + 3 * e * ‖f‖ := by
  set g := ContinuousLinearMap.adjoint (S.Kread ω β B') f with hg
  set h := ContinuousLinearMap.adjoint (S.Kread ω β B'') f with hh
  have hhn : ‖h‖ ≤ 2 * ‖f‖ := adjoint_norm_le (by norm_num) n'' f
  have a2 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f) - S.KE ω B' (S.KE ω A h)‖ ≤ e * ‖f‖ := by
    have h1 := adjoint_norm_le (A := (S.KE ω R).comp (S.Kread ω β B') - (S.Kread ω β B'').comp ((S.KE ω A).comp (S.KE ω B'))) he hreg f
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, KE_adj, KE_adj] at h1
  set k := S.KE ω Q (S.KE ω A h) with hk
  have h1 : ‖g - k‖ ≤ 2 * δ + 3 * e * ‖f‖ := by
    have e1 : g - k = ContinuousLinearMap.adjoint (S.Kread ω β B') (f - S.KE ω R f) + (ContinuousLinearMap.adjoint (S.Kread ω β B') (S.KE ω R f) - S.KE ω B' (S.KE ω A h)) + (S.KE ω B' (S.KE ω A h) - k) := by
      rw [map_sub, ← hg]; abel
    rw [e1]
    have h2 := adjoint_norm_le (by norm_num) n' (f - S.KE ω R f)
    have h3 := (hcut h).trans (mul_le_mul_of_nonneg_left hhn he)
    calc _ ≤ 2 * ‖f - S.KE ω R f‖ + e * ‖f‖ + e * (2 * ‖f‖) := (norm_add₃_le).trans (add_le_add (add_le_add h2 a2) h3)
      _ ≤ _ := by linarith
  have h4 : g - S.KE ω Q g = (g - k) - S.KE ω Q (g - k) := by
    rw [map_sub, hk, KE_apply S subset_rfl]; abel
  rw [h4]; exact (norm_sub_KE_le S _ _).trans h1

/-- The adjoint of a product map almost intertwines the operators `e^{-tH}`, on localized vectors. -/
theorem adj_heat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (he : 0 ≤ e) (n' : ∀ f, ‖S.Kread ω β B' f‖ ≤ 2 * ‖f‖)
    (t : κ → ℝ) (hheat : ∀ f, ‖S.Kheat ω t (S.Kread ω β B f) - S.Kread ω β B' (S.Kheat ω (t ∘ β) (S.KE ω B f))‖ ≤ e * ‖f‖) {Q : Set (ν × Plane)}
    (hql : ∀ f, ‖S.Kheat ω (t ∘ β) (S.KE ω Q f) - S.KE ω B (S.Kheat ω (t ∘ β) (S.KE ω Q f))‖ ≤ e * ‖f‖) {f : S.KK ω κ} {η : ℝ}
    (hη : ‖ContinuousLinearMap.adjoint (S.Kread ω β B') f - S.KE ω Q (ContinuousLinearMap.adjoint (S.Kread ω β B') f)‖ ≤ η) :
    ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (S.Kheat ω t f) - S.Kheat ω (t ∘ β) (ContinuousLinearMap.adjoint (S.Kread ω β B') f)‖ ≤ 3 * e * ‖f‖ + η := by
  set g := ContinuousLinearMap.adjoint (S.Kread ω β B') f with hg
  have hgn : ‖g‖ ≤ 2 * ‖f‖ := adjoint_norm_le (by norm_num) n' f
  have a1 : ‖ContinuousLinearMap.adjoint (S.Kread ω β B) (S.Kheat ω t f) - S.KE ω B (S.Kheat ω (t ∘ β) g)‖ ≤ e * ‖f‖ := by
    have h1 := adjoint_norm_le (A := (S.Kheat ω t).comp (S.Kread ω β B) - (S.Kread ω β B').comp ((S.Kheat ω (t ∘ β)).comp (S.KE ω B))) he hheat f
    rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, KE_adj, Kheat_adj hIn hω, Kheat_adj hIn hω] at h1
  set H := S.Kheat ω (t ∘ β) with hH
  have e1 : ContinuousLinearMap.adjoint (S.Kread ω β B) (S.Kheat ω t f) - H g = (ContinuousLinearMap.adjoint (S.Kread ω β B) (S.Kheat ω t f) - S.KE ω B (H g)) - (H (S.KE ω Q g) - S.KE ω B (H (S.KE ω Q g))) -
      (H (g - S.KE ω Q g) - S.KE ω B (H (g - S.KE ω Q g))) := by simp only [map_sub]; abel
  rw [e1]
  have h2 := (hql g).trans (mul_le_mul_of_nonneg_left hgn he)
  have h3 := ((norm_sub_KE_le S B (H (g - S.KE ω Q g))).trans (norm_Kheat_apply_le S _ _)).trans hη
  calc _ ≤ e * ‖f‖ + e * (2 * ‖f‖) + η := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a1 h2)) h3)
    _ = _ := by ring

end core

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

set_option maxHeartbeats 1600000 in
/-- **The part of an evolved vector is the evolved part**, for one name. The second bound is crude and holds for all vectors. -/
theorem part_evol (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε₀ Y c : ℝ) (hY : T.m ≤ Y) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n),
    𝒯.Fits (ε₀ * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → ∀ (τ r : ℝ) (v : T.HH ι), |τ| ≤ 1 → L ^ (1 / 4 : ℝ) ≤ r → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y) v →
      ‖Em.part p.fac p.cell (T.evol τ v) - T.evol τ (Em.part p.fac p.cell v)‖ ≤ sml (c / 40) L * ‖v‖ + 4 * (sml c L)⁻¹ * tl Em (inner 𝒯 𝒩 r Set.univ) v := by
  have hm := T.m_pos
  have hY0 : 0 ≤ Y := hm.le.trans hY
  obtain ⟨C₂, d₂, hC₂, hd₂, hql⟩ := K_ql T hIn hω (T.m / 2) (half_pos hm) (half_lt_self hm)
  filter_upwards [exists_cut Em hIn hω N₀ ε₀ Y, num_step 100 (2 * Y) c (by norm_num) (by linarith) hc, ev_scale d₂, ev_cover N₀ ε₀, ev_dist C₂ (T.m / 2) (by positivity), ev_room] with L hcut n₁ g₀ g₁ g₃ g₄
  obtain ⟨hL, hlog, hcut⟩ := hcut
  obtain ⟨-, -, hs0, hs16, hsd, -⟩ := g₄
  intro 𝒯 ι _ 𝒩 n p hfit hcard hn τ r v hτ hr hv hE
  have hs := sml_pos c L
  have hs' := sml_pos (c / 40) L
  have ht := tl_nonneg Em (inner 𝒯 𝒩 r Set.univ) v
  have hv0 := norm_nonneg v
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hn0 : IsEmpty (Fin n) := ⟨fun i => isEmptyElim (p.fac i)⟩
    rw [evol_empty, evol_empty, sub_self, norm_zero]; positivity
  obtain ⟨F, Λ, b₀, hF, hb₀, hF01, hF1, hN⟩ := hcut Y hY le_rfl
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hm4 : 0 < T.m / 4 := by positivity
  have hL0 : 0 < L := by linarith
  set d := L ^ (1 / 3 : ℝ) with hd
  set s := stp L with hsdef
  set B := ownCells p.cell with hB
  have hd0 : 0 < d := by positivity
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  have hsub := N.read'.sub B hBB
  -- the crude bound
  have hpn : ∀ w : T.HH ι, ‖Em.part p.fac p.cell w‖ ≤ 2 * ‖w‖ := fun w => by
    rw [part_apply]
    refine (occ_norm_le T _ _).trans ((back_norm Em _).trans ?_)
    rw [← (Em.emb ι).norm_map w]
    exact adjoint_norm_le (by norm_num) N.read.norm _
  have triv : ‖Em.part p.fac p.cell (T.evol τ v) - T.evol τ (Em.part p.fac p.cell v)‖ ≤ 4 * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h3 := hpn (T.evol τ v)
    rw [evol_norm] at h3 ⊢
    linarith [hpn v]
  by_cases hδ : tl Em (inner 𝒯 𝒩 r Set.univ) v ≤ sml c L * ‖v‖
  swap
  · push Not at hδ
    have h3 : ‖v‖ ≤ (sml c L)⁻¹ * tl Em (inner 𝒯 𝒩 r Set.univ) v := by rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
    refine triv.trans ?_
    calc 4 * ‖v‖ ≤ 4 * ((sml c L)⁻¹ * tl Em (inner 𝒯 𝒩 r Set.univ) v) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (sml c L)⁻¹ * tl Em (inner 𝒯 𝒩 r Set.univ) v := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  -- the main case
  have he := err_pos L
  set e := err L with hee
  set S0 := sml c L with hS0
  set f := Em.emb ι v with hf
  have hfn : ‖f‖ = ‖v‖ := (Em.emb ι).norm_map v
  have hδ' : ‖f - S.KE ω (inner 𝒯 𝒩 r Set.univ) f‖ ≤ S0 * ‖v‖ := hδ
  have hr1 : 0 ≤ r := by linarith
  have hsd' : s < 2 * d / 3 := by linarith
  set Q := pReg p (r - s) (Metric.cthickening s Set.univ) with hQ
  set Q₁ := pReg p (r - s - s) (Metric.cthickening (s + s) Set.univ) with hQ₁
  have hQB : Q ⊆ B := pReg_sub p (by linarith) _
  have hQ₁B : Q₁ ⊆ B := pReg_sub p (by linarith) _
  have hnQ : nbhd s Q ⊆ B := (pReg_nbhd p hs0.le hs0.le Set.univ).trans hQ₁B
  have hregL := N.read'.reg (inner 𝒯 𝒩 r Set.univ)
  have hcutL := N.cut r Set.univ hr1 _ subset_rfl Q (hQB.trans hBB) (near_cells p hr1 hs0.le hsd' Set.univ hfit)
  set g := ContinuousLinearMap.adjoint (S.Kread ω p.fac (nbhd (d / 3) B)) f with hg
  have hgQ : ‖g - S.KE ω Q g‖ ≤ 2 * (S0 * ‖v‖) + 3 * e * ‖v‖ := by
    have h1 := adj_local he.le N.read'.norm N.norm'' hregL hcutL hδ'
    rwa [hfn] at h1
  -- the approximant of low energy
  have hff : funOf F (KH1 S ω ι) f = f := by rw [hf, ← emb_funOf Em hm4 hF, funOf_id hm4 hF hF1 hv hE]
  obtain ⟨g', hg', h1, -⟩ := part_core (β := p.fac) (B := B) (B' := nbhd (d / 3) B) (B'' := nbhd (d / 3 / 3) (nbhd (d / 3) B)) he.le (funOf_isSelfAdjoint F _) (funOf_isSelfAdjoint F _)
    (funOf_K_norm hIn.lattice hω hF01) N.read'.norm N.norm'' hsub (R := inner 𝒯 𝒩 r Set.univ) (Q := Q) (Q₁ := Q₁) hregL N.energy hcutL hQ₁B
    (fun f => (norm_sub_KE_mono S (pReg_nbhd p hs0.le hs0.le Set.univ) _).trans (N.loc Q hQB f)) hff hδ'
  rw [hfn] at hg' h1
  obtain ⟨y, hy, hyE⟩ := exists_low Em hIn hω hm4 hF (bounded_sub p hfit hQB) g'
  rw [← hy] at h1
  have hyn : ‖y‖ ≤ 2 * ‖v‖ := by
    rw [← (Em.emb _).norm_map y, hy]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans ((norm_KE_apply_le S _ _).trans hg')
  have hgy : ‖g - Em.emb _ y‖ ≤ 4 * (S0 * ‖v‖) + 9 * e * ‖v‖ := by
    have h2 : ContinuousLinearMap.adjoint (S.Kread ω p.fac B) f = S.KE ω B g := by
      have : S.Kread ω p.fac B = (S.Kread ω p.fac (nbhd (d / 3) B)).comp (S.KE ω B) := (ContinuousLinearMap.ext hsub).symm
      rw [this, ContinuousLinearMap.adjoint_comp, KE_adj]; rfl
    rw [h2] at h1
    have h3 := (norm_sub_KE_mono S hQB g).trans hgQ
    have e1 : g - Em.emb _ y = (g - S.KE ω B g) + (S.KE ω B g - Em.emb _ y) := by abel
    rw [e1]
    calc _ ≤ (2 * (S0 * ‖v‖) + 3 * e * ‖v‖) + (2 * (S0 * ‖v‖) + 6 * e * ‖v‖) := (norm_add_le _ _).trans (add_le_add h3 h1)
      _ = _ := by ring
  -- the number of balls
  obtain ⟨P, hP, hPn⟩ := covered_cells p hfit
  have hPe : (P : ℝ) ≤ Real.exp (3 * L ^ (1 / 40 : ℝ)) := by
    refine le_trans ?_ g₁
    have h4L : 1 ≤ 4 * L := by linarith
    have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
    have hE1 : 1 ≤ Real.exp (L ^ (1 / 40 : ℝ)) := Real.one_le_exp (by positivity)
    calc (P : ℝ) ≤ 25 * (1 + max (ε₀ * L) 1) ^ 2 * n := hPn
      _ ≤ 25 * (1 + max (ε₀ * L) 1) ^ 2 * N₀ := mul_le_mul_of_nonneg_left hnN (by positivity)
      _ = N₀ * (25 * (1 + max (ε₀ * L) 1) ^ 2) * 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ h4L
  have hqlQ : ∀ (t : Fin n → ℝ) (x : S.KK ω (Fin n)), ‖S.Kheat ω t (S.KE ω Q x) - S.KE ω B (S.Kheat ω t (S.KE ω Q x))‖ ≤ e * ‖x‖ := fun t x => by
    refine (norm_sub_KE_mono S hnQ _).trans ((hql (Fin n) P s Q g₀.2 (covered_mono hQB hP) t x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact g₃ P s (Nat.cast_nonneg _) hPe le_rfl
  -- from real to imaginary times
  obtain ⟨b, σ, hb0, hb1, hσ, hev⟩ := evol_eq (T := T) hτ
  let A₁ : T.HH ι →L[ℂ] T.HH (Fin n) := (Em.back (Fin n)).comp ((ContinuousLinearMap.adjoint (S.Kread ω p.fac B)).comp (Em.emb ι).toContinuousLinearMap)
  have hA₁ : ∀ x, A₁ x = Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι x)) := fun x => rfl
  have hA₁n : ∀ x, ‖A₁ x‖ ≤ 2 * ‖x‖ := fun x => by
    rw [hA₁, ← (Em.emb ι).norm_map x]
    exact (back_norm Em _).trans (adjoint_norm_le (by norm_num) N.read.norm _)
  have hpart : ∀ x, Em.part p.fac p.cell x = T.occ (A₁ x) := fun x => part_apply Em _ _ _
  set M := stN L with hM
  have hM1 : (1 : ℝ) ≤ M := (Real.one_le_rpow hL (by norm_num)).trans (Nat.le_ceil _)
  set ε := 100 * (e + S0) with hε
  have hε0 : 0 < ε := by positivity
  have hgain : gain L * Y ≤ 2 * Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY0
    unfold gain
    have : 1 / (16 * Real.log L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hβ : ∀ (κ : Type) (_ : κ), 0 ≤ b ∧ b ≤ (M : ℝ) := fun _ _ => ⟨hb0, hb1.trans hM1⟩
  have key := complex_tool T A₁ (-ContinuousLinearMap.id ℂ (T.HH (Fin n))) (show (1 : ℝ) ≤ 2 by norm_num) hA₁n (fun u => by rw [_root_.neg_apply, norm_neg, ContinuousLinearMap.id_apply]; linarith [norm_nonneg u])
    (β := fun _ => b) (β' := fun _ => b) (M := M) (hβ ι) (hβ (Fin n)) (Y := 2 * Y) (by linarith) (z := v) (x := y) (energiesIn_mono (Set.Iic_subset_Iic.2 (by linarith)) hE)
    (energiesIn_mono (Set.Iic_subset_Iic.2 (by rw [hb₀]; exact hgain)) hyE) (Q := 2 * ‖v‖) (ε := ε) (by linarith) hyn hε0 n₁.2.1 (fun t ht => ?_) hσ
  · rw [← hev ι, ← hev (Fin n), _root_.neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at key
    have h2 : ‖A₁ v - y‖ ≤ 2 * (S0 * ‖v‖) + 6 * e * ‖v‖ := by
      have h3 : A₁ v - y = Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) f - Em.emb _ y) := by rw [map_sub, back_emb, hA₁]
      rw [h3]; exact (back_norm Em _).trans h1
    have e1 : Em.part p.fac p.cell (T.evol τ v) - T.evol τ (Em.part p.fac p.cell v) = T.occ (A₁ (T.evol τ v) - T.evol τ y) - T.occ (T.evol τ (A₁ v - y)) := by
      rw [hpart, hpart, ← evol_occ]; simp only [map_sub]; abel
    rw [e1]
    have h4 : ‖T.occ (T.evol τ (A₁ v - y))‖ ≤ 2 * (S0 * ‖v‖) + 6 * e * ‖v‖ := (occ_norm_le T _ _).trans (by rw [evol_norm]; exact h2)
    refine (norm_sub_le _ _).trans ((add_le_add ((occ_norm_le T _ _).trans key) h4).trans ?_)
    have h5 : 0 ≤ Real.exp (2 * Y * M) * ε ^ (1 / 20 : ℝ) := by positivity
    calc _ = (8 * (Real.exp (2 * Y * M) * ε ^ (1 / 20 : ℝ)) + (2 * S0 + 6 * e)) * ‖v‖ := by ring
      _ ≤ (100 * Real.exp (2 * Y * M) * ε ^ (1 / 20 : ℝ) + ε) * ‖v‖ := mul_le_mul_of_nonneg_right (by rw [mul_assoc 100]; rw [hε] at h5 ⊢; linarith) hv0
      _ ≤ _ := mul_le_mul_of_nonneg_right n₁.2.2 hv0
  · -- the estimate for real times
    have ht0 : ∀ i : ι, 0 ≤ (fun _ : ι => b * t) i := fun _ => mul_nonneg hb0 ht.le
    have ht0' : ∀ i : Fin n, 0 ≤ (fun _ : Fin n => b * t) i := fun _ => mul_nonneg hb0 ht.le
    have h2 := adj_heat hIn.lattice hω he.le N.read'.norm (fun _ : ι => b * t) (N.read.heat _) (hqlQ _) hgQ
    rw [hfn] at h2
    have h3 : A₁ (T.heatH (fun _ : ι => b * t) v) - T.heatH (fun _ : Fin n => b * t) y = Em.back (Fin n) ((ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (S.Kheat ω (fun _ : ι => b * t) f) - S.Kheat ω (fun _ : Fin n => b * t) g) +
        S.Kheat ω (fun _ : Fin n => b * t) (g - Em.emb _ y)) := by
      rw [hA₁, Em.emb_heat ι _ v ht0, ← back_emb Em (T.heatH (fun _ : Fin n => b * t) y), Em.emb_heat (Fin n) _ y ht0']
      simp only [map_sub, map_add]; abel
    rw [_root_.neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg]
    refine (le_of_eq (congrArg norm h3)).trans ((back_norm Em _).trans ?_)
    calc _ ≤ (3 * e * ‖v‖ + (2 * (S0 * ‖v‖) + 3 * e * ‖v‖)) + (4 * (S0 * ‖v‖) + 9 * e * ‖v‖) := (norm_add_le _ _).trans (add_le_add h2 ((norm_Kheat_apply_le S _ _).trans hgy))
      _ = (15 * e + 6 * S0) * ‖v‖ := by ring
      _ ≤ (2 * ε) * ‖v‖ := mul_le_mul_of_nonneg_right (by rw [hε]; linarith) hv0
      _ = _ := by ring

end one

end StepsFlow
end IsingCompleteness
