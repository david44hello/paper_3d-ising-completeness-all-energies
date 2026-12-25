-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsTwoPart
public import IsingCompleteness.Calculus.StepsTwoGeo

/-!
# Two cuttings: the parts in the cells of a refinement

`tile_piece`: the part of `F(H) f` in the cells of a name of `𝒯` is close to an occupied vector of bounded energy on the finer cells. `tile_part`: its parts in the finer cells are the parts of the original vector. `tile_motion`: a motion of the cells acts on the pieces.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- The inequality for the numbers of balls. -/
def CovE (N₀ : ℕ) (ε L : ℝ) : Prop := 1 ≤ L ∧ ((N₀ : ℝ) + 1) ^ 2 * (25 * (1 + max (ε * L) 1) ^ 2) * (4 * L) ^ 4 ≤ Real.exp (L ^ (1 / 40 : ℝ))

theorem cov_cells {N₀ : ℕ} {ε L d : ℝ} (hE : CovE N₀ ε L) {𝒯 : Cutting} {ι : Type} {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (h : 𝒯.Fits (ε * L) d) (hn : n ≤ N₀) : Cov L (ownCells p.cell) := by
  obtain ⟨P, h1, h2⟩ := covered_cells p h
  obtain ⟨hL, hE⟩ := hE
  refine ⟨P, h1, le_trans ?_ (hE.trans (Real.exp_le_exp.2 ?_))⟩
  · refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
    nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  · have : 0 ≤ L ^ (1 / 40 : ℝ) := by positivity
    linarith

theorem cov_inn {N₀ : ℕ} {ε L d r : ℝ} (hE : CovE N₀ ε L) {𝒯 : Cutting} {ν ι : Type} [Fintype ν] (β : ν → ι) {𝒩 : Finset (ι × 𝒯.Z)} (hr : 0 ≤ r) (h : 𝒯.Fits (ε * L) d) (hn : Fintype.card ν ≤ N₀)
    (hc : (𝒩.card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ))) : Cov L (liftReg β (inn 𝒯 𝒩 r)) := by
  obtain ⟨P, h1, h2⟩ := covered_inn β hr h
  obtain ⟨hL, hE⟩ := hE
  have hn' : (Fintype.card ν : ℝ) ≤ N₀ + 1 := by
    have : (Fintype.card ν : ℝ) ≤ N₀ := by exact_mod_cast hn
    linarith
  have hN : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  refine ⟨P, h1, ?_⟩
  calc (P : ℝ) * (4 * L) ^ 4 ≤ 25 * (1 + max (ε * L) 1) ^ 2 * ((N₀ + 1) * ((N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)))) * (4 * L) ^ 4 := by
        refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hn' hc (Nat.cast_nonneg _) (by positivity)
    _ = ((N₀ : ℝ) + 1) ^ 2 * (25 * (1 + max (ε * L) 1) ^ 2) * (4 * L) ^ 4 * Real.exp (2 * L ^ (1 / 40 : ℝ)) := by ring
    _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The facts at the scale `L` that the lemmas of this file use. -/
structure TileE (N₀ : ℕ) (ε A₀ b L : ℝ) : Prop where
  cov : CovE N₀ ε L
  row : ∀ (ν κ : Type) [Fintype ν] [Fintype κ] (β : ν → κ) (B : Set (ν × Plane)), Cov L B → SeparatedBy β (L ^ (1 / 3 : ℝ)) B → RowF Em A₀ L b β B
  comp : ∀ (ν κ κ' : Type) [Fintype ν] [Fintype κ] [Fintype κ'] (β : ν → κ) (β' : κ → κ') (B : Set (ν × Plane)) (B' : Set (κ × Plane)),
    Cov L B → SeparatedBy β (L ^ (1 / 3 : ℝ)) B → Cov L B' → SeparatedBy β' (L ^ (1 / 3 : ℝ)) B' → B ⊆ liftReg β B' → ∀ f : S.KK ω ν, S.Kread ω β' B' (S.Kread ω β B f) = S.Kread ω (β' ∘ β) B f
  margin : 1600 * stp L ≤ L ^ (1 / 3 : ℝ)

theorem ev_tileE (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε A₀ b : ℝ) (hb : T.m / 4 < b) : ∀ᶠ L : ℝ in atTop, TileE Em N₀ ε A₀ b L := by
  filter_upwards [tw_ev_cover (((N₀ : ℝ) + 1) ^ 2) ε, row_all Em hIn hω b A₀ hb, K_read_comp (S := S) (T := T) hIn hω, ev_dom 100 (1 / 3) (1 / 4) (by norm_num) (by norm_num)] with L h1 h2 h3 h4
  refine ⟨h1, h2, h3, ?_⟩
  have h5 : 0 ≤ Real.log L := Real.log_nonneg h1.1
  have h6 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [h1.1]) _
  unfold stp
  nlinarith [h4.2]

variable {Em} {N₀ : ℕ} {ε A₀ b L : ℝ}

theorem TileE.pos (hT : TileE Em N₀ ε A₀ b L) : 0 < L := by linarith [hT.cov.1]

theorem TileE.names (hT : TileE Em N₀ ε A₀ b L) {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (h : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (hn : n ≤ N₀) :
    RowF Em A₀ L b p.fac (ownCells p.cell) := hT.row _ _ p.fac _ (cov_cells hT.cov p h hn) (separated_cells p h)

variable (Em) in
/-- What is known about the part in the cells `D` of the factors `β` of the vector `v = F(H) f₀`: the vector `y` is occupied, localized on `R` and has bounded energy. -/
structure IsPiece (L b' δ M : ℝ) {ι : Type} [Fintype ι] {n : ℕ} (β : Fin n → ι) (D : Fin n → Set Plane) (R : Set (Fin n × Plane)) (v : T.HH ι) (y : T.HH (Fin n)) : Prop where
  occ : T.Occupied y
  low : EnergiesIn (T.stepH (Fin n)) (Set.Iic b') y
  norm : ‖y‖ ≤ 2 * M
  near : ‖Em.part β D v - y‖ ≤ 2 * δ + 6 * err L * M
  tail : tw_tl Em R y ≤ 2 ^ N₀ * (4 * err L) * M

/-- **The part in the cells of a name of `𝒯`** of the vector `F(H) f₀`, where `f₀` is localized on the inner points of finer cells. -/
theorem tile_piece (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hT : TileE Em N₀ ε A₀ b L) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) (h : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (h₁ : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)))
    {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} (hc : (𝒩₁.card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ))) {n : ℕ} (hn : n ≤ N₀) (p : Names 𝒯 (ι := ι) 𝒩 n) {F : ℝ → ℝ} {b' : ℝ} (hF : Cl T.m A₀ L b' F) (hb : b' ≤ b)
    {r : ℝ} (hr : 3 * stp L ≤ r) {f₀ : S.KK ω ι} {v : T.HH ι} (hv : Em.emb ι v = funOf F (KH1 S ω ι) f₀) {δ : ℝ} (hδ : ‖f₀ - S.KE ω (inn 𝒯₁ 𝒩₁ r) f₀‖ ≤ δ) :
    ∃ (ζ : T.HH (Fin n)) (f₁ : S.KK ω (Fin n)), Em.emb _ ζ = funOf F (KH1 S ω (Fin n)) f₁ ∧ S.KE ω (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L)) f₁ = f₁ ∧ ‖f₁‖ ≤ 2 * ‖f₀‖ ∧ ‖ζ‖ ≤ 2 * ‖f₀‖ ∧
      ‖ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v) - Em.emb _ ζ‖ ≤ 2 * δ + 6 * err L * ‖f₀‖ ∧
      IsPiece Em (N₀ := N₀) L b' δ ‖f₀‖ p.fac p.cell (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 3 * stp L)) v (T.occ ζ) := by
  have hL := hT.pos
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have he := err_pos L
  have hm := hT.margin
  have hLp : 0 < L ^ (1 / 3 : ℝ) := by positivity
  have N := hT.names p h hn
  have hr0 : 0 ≤ r := by linarith
  have hsub : inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L) ⊆ ownCells p.cell := inn_subL hθ p (by linarith)
  obtain ⟨ζ, f₁, h2, h3, h4, h5, h6, h7⟩ := tw_part Em hIn hω hL N hF hb (R := inn 𝒯₁ 𝒩₁ r) (cov_inn hT.cov p.fac hr0 h₁ (by rw [Fintype.card_fin]; exact hn) hc) hsub
    (fun x hx y hy hxy u hu => geo_near hθ p hr0 (by linarith) h x hx y hy hxy u hu) hv hδ
  have hζn : ‖ζ‖ ≤ 2 * ‖f₀‖ := by
    rw [← (Em.emb _).norm_map ζ, h2]
    exact (funOf_K_norm hIn.lattice hω hF.2 _).trans h4
  refine ⟨ζ, f₁, h2, h3, h4, hζn, h6, occupied_occ T _ ζ, occ_energies h5, (occ_norm_le T _ ζ).trans hζn, ?_, ?_⟩
  · rw [part_apply, ← map_sub]
    refine (occ_norm_le T _ _).trans ?_
    have h8 : Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v)) - ζ =
        Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v) - Em.emb _ ζ) := by rw [map_sub, back_emb]
    rw [h8]; exact (back_norm Em _).trans h6
  · have h8 := N.occ _ hsub ζ
    have h9 : nbhd (stp L) (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L)) ⊆ inn 𝒯₁ (subL θ 𝒩₁ p) (r - 3 * stp L) := by
      have := inn_nbhd (𝒩₁ := subL θ 𝒩₁ p) (r := r - 2 * stp L) (s := stp L)
      rwa [show r - 2 * stp L - stp L = r - 3 * stp L by ring] at this
    refine (tw_tl_mono Em h9 _).trans (h8.trans ?_)
    rw [Fintype.card_fin]
    have h10 : (2 : ℝ) ^ n ≤ 2 ^ N₀ := pow_le_pow_right₀ (by norm_num) hn
    have h11 := tw_tl_nonneg Em (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L)) ζ
    calc (2 : ℝ) ^ n * (err L * ‖ζ‖ + tw_tl Em (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L)) ζ) ≤ 2 ^ N₀ * (err L * (2 * ‖f₀‖) + 2 * err L * ‖f₀‖) := by gcongr
      _ = _ := by ring

theorem part_norm (hT : TileE Em N₀ ε A₀ b L) {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) (h : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (hn : n ≤ N₀) (v : T.HH ι) :
    ‖Em.part p.fac p.cell v‖ ≤ 2 * ‖v‖ := by
  rw [part_apply]
  refine (occ_norm_le T _ _).trans ((back_norm Em _).trans ?_)
  rw [← (Em.emb ι).norm_map v]
  exact adjoint_norm_le (by norm_num) (hT.names p h hn).read.norm _

theorem readH_norm {ν κ : Type} [Fintype ν] [Fintype κ] {β : ν → κ} {D : ν → Set Plane} (N : RowF Em A₀ L b β (ownCells D)) (x : T.HH ν) : ‖Em.readH β D x‖ ≤ 2 * ‖x‖ := by
  rw [readH_apply]
  refine (back_norm Em _).trans ?_
  rw [← (Em.emb ν).norm_map x]
  exact N.read.norm _

/-- **The parts of the part.** The part of `y`, the approximation of the part in the cells of `p`, in finer cells `s` is the part of the original vector in the cells of `s`, if `s` uses all factors. -/
theorem tile_part (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hT : TileE Em N₀ ε A₀ b L) {𝒯 𝒯₁ : Cutting} {θ : 𝒯₁.Z → 𝒯.Z} (hθ : Refines 𝒯₁ 𝒯 θ) (h : 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ))) (h₁ : 𝒯₁.Fits (ε * L) (L ^ (1 / 3 : ℝ)))
    {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {𝒩₁ : Finset (ι × 𝒯₁.Z)} (hc : (𝒩₁.card : ℝ) ≤ Real.exp (2 * L ^ (1 / 40 : ℝ))) {n n' : ℕ} (hn : n ≤ N₀) (hn0 : 0 < n) (hn' : n' ≤ N₀) (p : Names 𝒯 (ι := ι) 𝒩 n) (s : Names 𝒯₁ (subL θ 𝒩₁ p) n')
    (hs : Function.Surjective s.fac) {F F₂ : ℝ → ℝ} {b' b₂ : ℝ} (hF : Cl T.m A₀ L b' F) (hb : b' ≤ b) (hF₂ : Cl T.m A₀ L b₂ F₂) (hb₂ : b₂ ≤ b) (hone : ∀ E, T.m / 2 ≤ E → E ≤ b' → F₂ E = 1)
    {r : ℝ} (hr : 6 * stp L ≤ r) {f₀ : S.KK ω ι} {v : T.HH ι} {δ : ℝ} (hδ : ‖f₀ - S.KE ω (inn 𝒯₁ 𝒩₁ r) f₀‖ ≤ δ)
    {ζ : T.HH (Fin n)} {f₁ : S.KK ω (Fin n)} (hζ : Em.emb _ ζ = funOf F (KH1 S ω (Fin n)) f₁) (hf₁ : S.KE ω (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 2 * stp L)) f₁ = f₁) (hf₁n : ‖f₁‖ ≤ 2 * ‖f₀‖) (hζn : ‖ζ‖ ≤ 2 * ‖f₀‖)
    (had : ‖ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v) - Em.emb _ ζ‖ ≤ 2 * δ + 6 * err L * ‖f₀‖)
    (hP : IsPiece Em (N₀ := N₀) L b' δ ‖f₀‖ p.fac p.cell (inn 𝒯₁ (subL θ 𝒩₁ p) (r - 3 * stp L)) v (T.occ ζ)) :
    ‖Em.part s.fac s.cell (T.occ ζ) - Em.part (p.fac ∘ s.fac) s.cell v‖ ≤ 4 * δ + 12 * err L * ‖f₀‖ + Real.sqrt (2 ^ N₀ * 2 * (8 + 2 * (2 ^ N₀ * 24 + 24)) * err L) * ‖f₀‖ := by
  have hL := hT.pos
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have he := err_pos L
  have hm := T.m_pos
  have hm4 : 0 < T.m / 4 := by positivity
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hM0 : 0 ≤ ‖f₀‖ := norm_nonneg _
  have hcs : ((subL θ 𝒩₁ p).card : ℝ) ≤ (N₀ + 1) * Real.exp (2 * L ^ (1 / 40 : ℝ)) := by
    have h1 : ((subL θ 𝒩₁ p).card : ℝ) ≤ n * 𝒩₁.card := by exact_mod_cast card_subL θ 𝒩₁ p
    have h2 : (n : ℝ) ≤ N₀ + 1 := by have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
                                     linarith
    exact h1.trans (mul_le_mul h2 hc (Nat.cast_nonneg _) (by positivity))
  have Ns := hT.names s h₁ hn'
  have Np := hT.names p h hn
  have hne : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  -- the composition of the product maps
  have hcomp : ContinuousLinearMap.adjoint (S.Kread ω (p.fac ∘ s.fac) (ownCells s.cell)) (Em.emb ι v) =
      ContinuousLinearMap.adjoint (S.Kread ω s.fac (ownCells s.cell)) (ContinuousLinearMap.adjoint (S.Kread ω p.fac (ownCells p.cell)) (Em.emb ι v)) := by
    have h1 : S.Kread ω (p.fac ∘ s.fac) (ownCells s.cell) = (S.Kread ω p.fac (ownCells p.cell)).comp (S.Kread ω s.fac (ownCells s.cell)) :=
      (ContinuousLinearMap.ext (hT.comp _ _ _ s.fac p.fac _ _ (cov_cells hT.cov s h₁ hn') (separated_cells s h₁) (cov_cells hT.cov p h hn) (separated_cells p h) (cells_lift hθ p s))).symm
    rw [h1, ContinuousLinearMap.adjoint_comp]; rfl
  have e1 : ‖Em.part (p.fac ∘ s.fac) s.cell v - Em.part s.fac s.cell ζ‖ ≤ 4 * δ + 12 * err L * ‖f₀‖ := by
    rw [part_apply, part_apply, hcomp, ← map_sub, ← map_sub, ← map_sub]
    refine (occ_norm_le T _ _).trans ((back_norm Em _).trans ((adjoint_norm_le (by norm_num) Ns.read.norm _).trans ?_))
    linarith [mul_le_mul_of_nonneg_left had (show (0 : ℝ) ≤ 2 by norm_num)]
  -- the vacuum parts
  set ρ := Em.part s.fac s.cell (ζ - T.occ ζ) with hρ
  have hρ' : ρ = T.occ (Em.back _ (ContinuousLinearMap.adjoint (S.Kread ω s.fac (ownCells s.cell)) (Em.emb _ (ζ - T.occ ζ)))) := part_apply Em _ _ _
  have hρ1 := tw_part_occ Em hIn hω Ns hs ζ hρ'
  have hρn : ‖ρ‖ ≤ 8 * ‖f₀‖ := by
    refine (part_norm hT s h₁ hn' _).trans ?_
    have h1 := norm_sub_le ζ (T.occ ζ)
    have h2 := occ_norm_le T _ ζ
    linarith
  -- the approximations of the parts of `ζ` and of the occupied part
  obtain ⟨ζ₁, -, -, -, -, -, -, P₁⟩ := tile_piece hIn hω hT (θ := id) (𝒯 := 𝒯₁) (𝒯₁ := 𝒯₁) (fun d => subset_rfl) h₁ h₁ hcs hn' s hF hb (r := r - 2 * stp L) (by linarith) hζ (δ := 0) (by rw [hf₁, sub_self, norm_zero])
  have hF₂1 := hF₂
  obtain ⟨⟨Λ, -, -, hG₂⟩, hF₂01⟩ := hF₂1
  have hocc : Em.emb _ (T.occ ζ) = funOf F₂ (KH1 S ω (Fin n)) (Em.emb _ (T.occ ζ)) := by
    rw [← emb_funOf Em hm4 hG₂, funOf_id hm4 hG₂ hone hP.occ hP.low]
  obtain ⟨ζ₂, -, -, -, -, -, -, P₂⟩ := tile_piece hIn hω hT (θ := id) (𝒯 := 𝒯₁) (𝒯₁ := 𝒯₁) (fun d => subset_rfl) h₁ h₁ hcs hn' s hF₂ hb₂ (r := r - 3 * stp L) (by linarith) hocc (δ := 2 ^ N₀ * (4 * err L) * ‖f₀‖) hP.tail
  set B := ownCells s.cell with hB
  have t1 : tw_tl Em B (T.occ ζ₁) ≤ 2 ^ N₀ * (4 * err L) * (2 * ‖f₀‖) :=
    (tw_tl_mono Em (inn_subL (fun d => subset_rfl) s (by linarith)) _).trans (P₁.tail.trans (mul_le_mul_of_nonneg_left hf₁n (by positivity)))
  have hoccn : ‖Em.emb (Fin n) (T.occ ζ)‖ ≤ 2 * ‖f₀‖ := by rw [(Em.emb _).norm_map]; exact hP.norm
  have t2 : tw_tl Em B (T.occ ζ₂) ≤ 2 ^ N₀ * (4 * err L) * (2 * ‖f₀‖) :=
    (tw_tl_mono Em (inn_subL (fun d => subset_rfl) s (by linarith)) _).trans (P₂.tail.trans (mul_le_mul_of_nonneg_left hoccn (by positivity)))
  have n1 : ‖Em.part s.fac s.cell ζ - T.occ ζ₁‖ ≤ 12 * err L * ‖f₀‖ := P₁.near.trans (by
    have := mul_le_mul_of_nonneg_left hf₁n (show 0 ≤ 6 * err L by positivity)
    linarith)
  have n2 : ‖Em.part s.fac s.cell (T.occ ζ) - T.occ ζ₂‖ ≤ 2 * (2 ^ N₀ * (4 * err L) * ‖f₀‖) + 12 * err L * ‖f₀‖ := P₂.near.trans (by
    have := mul_le_mul_of_nonneg_left hoccn (show 0 ≤ 6 * err L by positivity)
    linarith)
  have hρ2 : tw_tl Em B ρ ≤ (2 ^ N₀ * 24 + 24) * err L * ‖f₀‖ := by
    have e2 : ρ - (T.occ ζ₁ - T.occ ζ₂) = (Em.part s.fac s.cell ζ - T.occ ζ₁) - (Em.part s.fac s.cell (T.occ ζ) - T.occ ζ₂) := by rw [hρ, map_sub]; abel
    have h1 := tw_tl_le Em B ρ (T.occ ζ₁ - T.occ ζ₂)
    rw [e2] at h1
    have h2 : tw_tl Em B (T.occ ζ₁ - T.occ ζ₂) ≤ tw_tl Em B (T.occ ζ₁) + tw_tl Em B (T.occ ζ₂) := by
      unfold tw_tl
      have : Em.emb _ (T.occ ζ₁ - T.occ ζ₂) - S.KE ω B (Em.emb _ (T.occ ζ₁ - T.occ ζ₂)) =
          (Em.emb _ (T.occ ζ₁) - S.KE ω B (Em.emb _ (T.occ ζ₁))) - (Em.emb _ (T.occ ζ₂) - S.KE ω B (Em.emb _ (T.occ ζ₂))) := by simp only [map_sub]; abel
      rw [this]; exact norm_sub_le _ _
    have h3 := norm_sub_le (Em.part s.fac s.cell ζ - T.occ ζ₁) (Em.part s.fac s.cell (T.occ ζ) - T.occ ζ₂)
    calc _ ≤ _ := h1
      _ ≤ (2 ^ N₀ * (4 * err L) * (2 * ‖f₀‖) + 2 ^ N₀ * (4 * err L) * (2 * ‖f₀‖)) + (12 * err L * ‖f₀‖ + (2 * (2 ^ N₀ * (4 * err L) * ‖f₀‖) + 12 * err L * ‖f₀‖)) := by linarith
      _ = _ := by ring
  have hρ3 : ‖ρ‖ ≤ Real.sqrt (2 ^ N₀ * 2 * (8 + 2 * (2 ^ N₀ * 24 + 24)) * err L) * ‖f₀‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hρ1.trans ?_
    rw [Fintype.card_fin]
    have h10 : (2 : ℝ) ^ n ≤ 2 ^ N₀ := pow_le_pow_right₀ (by norm_num) hn
    have h11 := tw_tl_nonneg Em B ρ
    calc (2 : ℝ) ^ n * ((err L * ‖ρ‖ + 2 * tw_tl Em B ρ) * ‖ζ‖) ≤ 2 ^ N₀ * ((err L * (8 * ‖f₀‖) + 2 * ((2 ^ N₀ * 24 + 24) * err L * ‖f₀‖)) * (2 * ‖f₀‖)) := by gcongr
      _ = _ := by ring
  have e3 : Em.part s.fac s.cell (T.occ ζ) - Em.part (p.fac ∘ s.fac) s.cell v = -(Em.part (p.fac ∘ s.fac) s.cell v - Em.part s.fac s.cell ζ) - ρ := by rw [hρ, map_sub]; abel
  rw [e3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add e1 hρ3

end

end Steps
end IsingCompleteness
