-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostBlk
public import IsingCompleteness.Calculus.SpecialLoss
public import IsingCompleteness.Calculus.StepsFlowFam
public import IsingCompleteness.Calculus.StepsCompRead

/-!
# The synthesis and the motions of bounded parameter

`syn_V`: the synthesis of moved parts is the moved synthesis, up to exponentially small errors. For one name this follows from `part_expo` and `read_ends` (`name_V`); the errors of the names are squared and summed as for the evolution in time.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Steps LimB StepsComp
open scoped BigOperators InnerProductSpace Topology
open MeasureTheory Filter

section one
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

theorem delta_le (P : CalcParam) : P.δ ≤ 1 / 1000 := by
  have h1 := P.δ_small
  have h2 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
  have h3 : (1 : ℝ) ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by linarith)
  have h4 := P.δ_pos
  nlinarith

theorem energies_mono {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} {Y Y' : ℝ} (h : Y ≤ Y') {x : X} (hx : EnergiesIn A (Set.Iic Y) x) : EnergiesIn A (Set.Iic Y') x :=
  fun g hg h0 => hx g hg fun E hE => h0 E (le_trans hE h)

/-- The readings on a slightly larger region are the same for vectors that live on the cells. -/
theorem read_big (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n) (B' : Set (Fin n × Plane)), 𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → n ≤ N₀ →
    ownCells p.cell ⊆ B' → B' ⊆ IsingCompleteness.nbhd (L ^ (1 / 3 : ℝ) / 3) (ownCells p.cell) → ∀ x : T.HH (Fin n), ‖Em.back ι (S.Kread ω p.fac B' (Em.emb (Fin n) x)) - Em.readH p.fac p.cell x‖ ≤ 2 * Steps.tl Em (ownCells p.cell) x := by
  obtain ⟨C, c, d₀, hC, hc, -, h⟩ := Spc.K_prod (ω := ω) hIn.lattice hω
  filter_upwards [StepsComp.name_good C c hC.le hc N₀ ε, (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (3 * d₀)] with L h1 h2
  intro 𝒯 ι _ 𝒩 n p B' hfit hn hs hb x
  obtain ⟨P₀, P₁, -, g, -, g'⟩ := h1 𝒯 ι 𝒩 n p hfit hn
  have hd : d₀ ≤ L ^ (1 / 3 : ℝ) / 3 := by linarith
  obtain ⟨b1, -, -, -, -, -⟩ := h (Fin n) ι p.fac P₀ _ _ hd g
  have g'' : Spc.GoodReg C c p.fac P₁ (L ^ (1 / 3 : ℝ) / 3) B' := ⟨Steps.covered_mono hb g'.cov, fun x hx y hy => g'.sep x (hb hx) y (hb hy), g'.small⟩
  obtain ⟨b2, -, r2, n2, -, -⟩ := h (Fin n) ι p.fac P₁ _ _ hd g''
  have e := Spc.Kread_restrict hω hs b2 r2 b1 (Em.emb (Fin n) x)
  rw [Steps.readH_apply, ← e, ← map_sub, ← map_sub]
  exact (Steps.back_norm Em _).trans (ContinuousLinearMap.le_of_opNorm_le _ n2 _)

set_option maxHeartbeats 1600000 in
/-- **One name**: the motion after the reading is the reading after the motion. -/
theorem name_V (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) : ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] [DecidableEq ι] (𝒩 : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 (ι := ι) 𝒩 n)
    (r Y' : ℝ) (a : Vec3 × (ℝ × ℝ)) (x : T.HH (Fin n)), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → n ≤ P.n₀ → Function.Surjective p.fac → (∀ j, 𝒯.D (p.1 j).2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) → 2 * stp L + L ^ (1 / 4 : ℝ) ≤ r → ‖a‖ ≤ 1 →
      Y' ≤ 81 / 80 * P.Y → T.Occupied x → EnergiesIn (T.stepH (Fin n)) (Set.Iic Y') x →
        ‖𝒟.ends T ι (Em.readH p.fac p.cell (V₁c T n L a x)) - (HT.map fun _ : ι => T.expo 0 L a) (𝒟.ends T ι (Em.readH p.fac p.cell x))‖ ≤
          C₀ * (Real.exp (L ^ (1 / 25 : ℝ)) * Steps.tl Em (pReg p r Set.univ) x + Real.exp (-(c₀ * L ^ (1 / 20 : ℝ))) * ‖x‖) := by
  classical
  have hY0 := Steps.Y_pos P
  obtain ⟨Cr, hCr, hread⟩ := StepsComp.read_ends Em 𝒟 hIn hω hm
  obtain ⟨c₁, L₁, hc₁, hexp⟩ := part_expo Em hIn hω (41 / 40 * P.Y) P.n₀ P.n₀ P.δ P.δ_pos (delta_le P)
  obtain ⟨c₂, L₂, hc₂, hst⟩ := expo_state Em hIn hω (41 / 40 * P.Y) P.n₀ P.δ P.δ_pos (delta_le P)
  refine ⟨3 * Cr + 3, min 1 (min c₁ c₂), by positivity, by positivity, ?_⟩
  have hsm : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 2) : ℝ) ≤ 1 / 81 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_le_const (by norm_num)
  filter_upwards [hread, read_big Em hIn hω P.n₀ 𝒟.ε₁, eventually_ge_atTop (max 1 (max L₁ L₂)), rpow_small 3 (ε := 1) (r := 1 / 4) (s := 1 / 3) one_pos (by norm_num), hsm] with L hread hbig hL hw hsm
  intro 𝒯 ι _ _ 𝒩 n p r Y' a x hfit hn hsurj hcell hr ha hY' ho hE
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  have hq0 : 0 < L ^ (1 / 4 : ℝ) := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hδ := P.δ_pos
  have hpow : 1 ≤ L ^ (2 * P.δ) := Real.one_le_rpow hL1 (by positivity)
  have hY1 : Y' ≤ 41 / 40 * P.Y := by linarith
  have hY2 : (1 + L ^ (-(1 / 2) : ℝ)) * Y' ≤ 41 / 40 * P.Y := by
    have h0 : 0 < L ^ (-(1 / 2) : ℝ) := by positivity
    calc _ ≤ (1 + L ^ (-(1 / 2) : ℝ)) * (81 / 80 * P.Y) := mul_le_mul_of_nonneg_left hY' (by linarith)
      _ ≤ (1 + 1 / 81) * (81 / 80 * P.Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hcardn : Fintype.card (Fin n) ≤ P.n₀ := by rw [Fintype.card_fin]; exact hn
  have hcard : Fintype.card ι ≤ P.n₀ := (Fintype.card_le_of_surjective _ hsurj).trans hcardn
  set y := V₁c T n L a x with hy
  set t := Steps.tl Em (pReg p r Set.univ) x with ht
  set e := Real.exp (L ^ (1 / 25 : ℝ)) with he
  set E₀ := Real.exp (-(min 1 (min c₁ c₂) * L ^ (1 / 20 : ℝ))) with hE₀
  have hX0 : 0 ≤ L ^ (1 / 20 : ℝ) := by positivity
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have ht0 : 0 ≤ t := Steps.tl_nonneg Em _ _
  have hyn : ‖y‖ = ‖x‖ := V₁c_norm T n L a x
  have hE1 : Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ E₀ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hX0))
  have hE2 : Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) ≤ E₀ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hX0))
  have hE3 : err L ≤ E₀ := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc _ ≤ 1 * L ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hX0
      _ = L ^ (1 / 20 : ℝ) := one_mul _
      _ ≤ L ^ (1 / 11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hx0 := norm_nonneg x
  -- the moved vector is a state
  obtain ⟨hyo, hyE, hyr⟩ : T.Occupied y ∧ EnergiesIn (T.stepH (Fin n)) (Set.Iic ((1 + L ^ (-(1 / 2) : ℝ)) * Y')) y ∧
      OnReg Em (IsingCompleteness.nbhd (L ^ (1 / 4 : ℝ)) (pReg p r Set.univ)) (Real.exp (L ^ (1 / 25 : ℝ)) * t + Real.exp (-(c₂ * L ^ (1 / 20 : ℝ))) * ‖x‖) y :=
    hst L hLL₂ (Fin n) (pReg p r Set.univ) 0 (fun _ => a) x t Y' hcardn (fun _ => ha.trans hpow) (fun z hz => hcell z.1 (pReg_sub p hr0 _ hz)) ho hY1 hE le_rfl
  have hty : Steps.tl Em (pReg p (r - L ^ (1 / 4 : ℝ)) Set.univ) y ≤ e * t + E₀ * ‖x‖ := by
    refine (Steps.tl_mono Em (StepsOne.pReg_nb p) y).trans (le_trans hyr ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hE2 hx0)
  have htx : Steps.tl Em (ownCells p.cell) x ≤ t := Steps.tl_mono Em (pReg_sub p hr0 _) x
  have htyo : Steps.tl Em (ownCells p.cell) y ≤ e * t + E₀ * ‖x‖ := (Steps.tl_mono Em (pReg_sub p (by linarith) _) y).trans hty
  -- the last step does nothing
  have h1 := hread 𝒯 ι 𝒩 n p (r - L ^ (1 / 4 : ℝ)) Set.univ y hfit hn (by linarith) hsurj hyo
  rw [Steps.ends_id 𝒟 hm hY2 hyo hyE, hyn] at h1
  have h2 := hread 𝒯 ι 𝒩 n p r Set.univ x hfit hn (by linarith) hsurj ho
  rw [Steps.ends_id 𝒟 hm hY1 ho hE] at h2
  -- the motion
  have h3 := hexp L hLL₁ 𝒯 (𝒟.ε₁ * L) ι n 𝒩 p (fun _ => 0) (fun _ => a) x (Steps.tl Em (ownCells p.cell) x) hfit hn hcard (fun _ => ha.trans hpow) hcell ho (energies_mono hY1 hE) le_rfl hsurj
  set B' : Fin n → Set Plane := fun j => {x | ∃ y ∈ p.cell j, dist x y ≤ L ^ (1 / 4 : ℝ)} with hB'
  have h4 := hbig 𝒯 ι 𝒩 n p (ownCells B') hfit hn (fun z hz => ⟨z.2, hz, by rw [dist_self]; exact hq0.le⟩) (fun z hz => by
    obtain ⟨w, hw1, hw2⟩ := hz
    exact ⟨w, hw1, hw2.trans (by linarith)⟩) y
  set V : T.HH ι →L[ℂ] T.HH ι := HT.map fun _ : ι => T.expo 0 L a with hV
  have hVn : ∀ z, ‖V z‖ = ‖z‖ := fun z => HT.norm_map_of_isometry _ (fun _ ψ => T.expo_norm _ _ _ ψ) z
  have h3' : ‖V (Em.readH p.fac p.cell x) - Em.readH p.fac B' y‖ ≤ e * t + E₀ * ‖x‖ := by
    refine le_trans h3 (add_le_add (mul_le_mul_of_nonneg_left htx (by linarith)) (mul_le_mul_of_nonneg_right hE1 hx0))
  have h4' : ‖Em.readH p.fac B' y - Em.readH p.fac p.cell y‖ ≤ 2 * (e * t + E₀ * ‖x‖) := le_trans h4 (mul_le_mul_of_nonneg_left htyo (by norm_num))
  have h2' : ‖V (𝒟.ends T ι (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell x)‖ ≤ Cr * (E₀ * ‖x‖ + t) := by
    rw [hVn]
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hE3 hx0) le_rfl) hCr)
  have h1' : ‖𝒟.ends T ι (Em.readH p.fac p.cell y) - Em.readH p.fac p.cell y‖ ≤ Cr * (E₀ * ‖x‖ + (e * t + E₀ * ‖x‖)) :=
    h1.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hE3 hx0) hty) hCr)
  have e1 : 𝒟.ends T ι (Em.readH p.fac p.cell y) - V (𝒟.ends T ι (Em.readH p.fac p.cell x)) = (𝒟.ends T ι (Em.readH p.fac p.cell y) - Em.readH p.fac p.cell y) - V (𝒟.ends T ι (Em.readH p.fac p.cell x) - Em.readH p.fac p.cell x) -
      (V (Em.readH p.fac p.cell x) - Em.readH p.fac B' y) - (Em.readH p.fac B' y - Em.readH p.fac p.cell y) := by rw [map_sub]; abel
  rw [e1]
  have hE₀0 : 0 ≤ E₀ * ‖x‖ := by positivity
  have hte : t ≤ e * t := le_mul_of_one_le_left ht0 he1
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1' h2')) h3')) h4').trans ?_)
  have h5 : Cr * t ≤ Cr * (e * t) := mul_le_mul_of_nonneg_left hte hCr
  have h6 : 0 ≤ Cr * (e * t) := mul_nonneg hCr (ht0.trans hte)
  nlinarith

end one

/-! ### Families -/

section fam
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P)

/-- The numbers of the names against the exponentially small errors. -/
theorem ev_many (N₀ c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Real.exp (N₀ * L ^ (1 / 40 : ℝ)) * (Real.exp (L ^ (1 / 25 : ℝ)) ^ 2 * StepsOne.sml c L ^ 2) ≤ StepsOne.sml (c / 2) L ^ 2 := by
  filter_upwards [rpow_small N₀ (ε := c / 2) (r := 1 / 40) (s := 1 / 20) (by positivity) (by norm_num), rpow_small 2 (ε := c / 2) (r := 1 / 25) (s := 1 / 20) (by positivity) (by norm_num), eventually_ge_atTop 1] with L h1 h2 h3
  refine ⟨h3, ?_⟩
  unfold StepsOne.sml
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

set_option maxHeartbeats 1600000 in
/-- **The synthesis of moved parts is the moved synthesis.** -/
theorem syn_V (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∃ C c' : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (J : Idx) (𝒩 : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)) (hb : FrameB Em P.n₀ 𝒩) (n : ℕ) (hn : n ≤ P.n₀)
    (r q Y' τ : ℝ) (j : Fin 2) (y : PlB T (NIx 𝒯 𝒩 n) n), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ z, ((𝒩 z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ z, ∀ p ∈ 𝒩 z, 𝒯.D p.2 ⊆ {x | dist x 0 ≤ L ^ (1 + 2 * P.δ)}) → 2 * stp L + L ^ (1 / 4 : ℝ) ≤ r → |τ| ≤ 1 →
      Y' ≤ 81 / 80 * P.Y → IsState Em c L Y' q (I := Idx.pts (NIx 𝒯 𝒩 n) n) (fun x => pReg x.2 r Set.univ) y →
        ‖Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T (NIx 𝒯 𝒩 n) n L (Spc.bpar j τ) y)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n y))‖ ≤ C * q * Real.exp (-(c' * L ^ (1 / 20 : ℝ))) := by
  classical
  obtain ⟨C₀, c₀, hC₀, hc₀, hname⟩ := name_V Em 𝒟 hIn hω hm
  have hcm : 0 < min c c₀ := lt_min hc hc₀
  refine ⟨4 * C₀ + 2 * Real.sqrt 2, min c c₀ / 2, by positivity, by positivity, ?_⟩
  filter_upwards [hname, ev_many P.n₀ (min c c₀) hcm] with L hname hnum
  intro 𝒯 J 𝒩 hb n hn r q Y' τ j y hfit hcard hcell hr hτ hY' hy
  obtain ⟨hL1, hnum⟩ := hnum
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := Steps.state_nonneg Em hy
  obtain ⟨u, hu, hyu, hu2, hut⟩ := StepsFlow.low_pts Em (W := NIx 𝒯 𝒩 n) (B := fun x => pReg x.2 r Set.univ) hc.le hL0.le hy
  change ‖y - u‖ ≤ q * StepsOne.sml c L at hyu
  set a := Spc.bpar j τ with ha
  have han : ‖a‖ ≤ 1 := Spc.bpar_norm j hτ
  set e := Real.exp (L ^ (1 / 25 : ℝ)) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  set E₀ := StepsOne.sml c₀ L with hE₀
  set s' := StepsOne.sml (min c c₀ / 2) L with hs'
  have hs'0 : 0 < s' := StepsOne.sml_pos _ _
  have hs1 : StepsOne.sml c L ≤ s' := StepsOne.sml_mono (by linarith [min_le_left c c₀, hcm]) hL0.le
  have hsc : StepsOne.sml c L ≤ StepsOne.sml (min c c₀) L := StepsOne.sml_mono (min_le_left _ _) hL0.le
  have hsc₀ : E₀ ≤ StepsOne.sml (min c c₀) L := StepsOne.sml_mono (min_le_right _ _) hL0.le
  have hsc0 : 0 < StepsOne.sml c L := StepsOne.sml_pos _ _
  have hE₀0 : 0 < E₀ := StepsOne.sml_pos _ _
  set a₀ : ℂ := (n.factorial : ℂ)⁻¹ with ha₀
  have ha₀1 : ‖a₀‖ ≤ 1 := by
    rw [ha₀, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
  let g : NIx 𝒯 𝒩 n → ℝ := fun x => C₀ * (e * Steps.tl Em (pReg x.2 r Set.univ) (u x) + E₀ * ‖u x‖)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := Steps.tl_nonneg Em (pReg x.2 r Set.univ) (u x)
    positivity
  have hsyn := Steps.synP_norm Em 𝒟 hm hb hn
  have hbn := Spc.boostStep_norm (T := T) J j hL0 τ
  -- the approximant
  have h1 : ‖Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a u)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n u))‖ ≤ 4 * C₀ * q * s' := by
    refine Steps.fam_norm_le (by positivity) fun s => ?_
    have h2 : ∀ z ∈ s, ‖(Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a u)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n u))) z‖ ^ 2 ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * ∑ p : Names 𝒯 (𝒩 z) n, g ⟨z, p⟩ ^ 2 := fun z _ => by
      set V : T.HH (J.ι z) →L[ℂ] T.HH (J.ι z) := HT.map fun _ : J.ι z => T.expo 0 L a with hV
      have h3 : (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a u)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n u))) z =
          a₀ • ∑ p : Names 𝒯 (𝒩 z) n, (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (T.occ ((Steps.full 𝒩 n (VL T _ n L a u)) ⟨z, p⟩))) - V (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (T.occ ((Steps.full 𝒩 n u) ⟨z, p⟩))))) := by
        rw [lp.coeFn_sub, Pi.sub_apply, Spc.boostStep_apply J j hL0, Steps.synP_apply, Steps.synP_apply, map_smul, map_sum (𝒟.ends T (J.ι z)), map_sum (𝒟.ends T (J.ι z)), map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
      have h4 : ∀ p : Names 𝒯 (𝒩 z) n, ‖𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (T.occ ((Steps.full 𝒩 n (VL T _ n L a u)) ⟨z, p⟩))) - V (𝒟.ends T (J.ι z) (Em.readH p.fac p.cell (T.occ ((Steps.full 𝒩 n u) ⟨z, p⟩))))‖ ≤ g ⟨z, p⟩ := fun p => by
        rw [Steps.full_apply, Steps.full_apply]
        by_cases hp : Function.Surjective p.fac
        · have h5 := hname 𝒯 (J.ι z) (𝒩 z) n p r Y' a (u ⟨z, p⟩) hfit hn hp (fun i => hcell z _ (p.2.2 i)) hr han hY' (hu ⟨z, p⟩).1 (hu ⟨z, p⟩).2
          have h6 : T.Occupied (V₁c T n L a (u ⟨z, p⟩)) := by
            exact (Spc.occ_expoN (0 : Fin n → Plane) L (fun _ => a) (u ⟨z, p⟩)).trans (congrArg _ (hu ⟨z, p⟩).1)
          rw [ite_eq_left hp, ite_eq_left hp, VL_apply, show T.occ (u ⟨z, p⟩) = u ⟨z, p⟩ from (hu ⟨z, p⟩).1, show T.occ (V₁c T n L a (u ⟨z, p⟩)) = V₁c T n L a (u ⟨z, p⟩) from h6]
          exact h5
        · rw [ite_eq_right hp, ite_eq_right hp, map_zero, map_zero, map_zero, map_zero, sub_self, norm_zero]
          exact hg0 _
      rw [h3, norm_smul]
      have h5 := (mul_le_of_le_one_left (norm_nonneg _) ha₀1).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (Names 𝒯 (𝒩 z) n))) => h4 p))
      refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h5 2).trans (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      rw [Finset.card_univ]; exact Steps.card_names_le (hcard z) hL0.le hn
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_sigma' s (fun _ => Finset.univ) fun z p => g ⟨z, p⟩ ^ 2]
    set X := s.sigma fun z => (Finset.univ : Finset (Names 𝒯 (𝒩 z) n)) with hX
    have h6 : ∑ x ∈ X, g ⟨x.1, x.2⟩ ^ 2 ≤ 16 * C₀ ^ 2 * q ^ 2 * (e ^ 2 * StepsOne.sml (min c c₀) L ^ 2) := by
      have h7 : ∀ x ∈ X, g ⟨x.1, x.2⟩ ^ 2 ≤ 2 * C₀ ^ 2 * e ^ 2 * StepsOne.tl Em (pReg x.2 r Set.univ) (u x) ^ 2 + 2 * C₀ ^ 2 * E₀ ^ 2 * ‖u x‖ ^ 2 := fun x _ => by
        change (C₀ * (e * StepsOne.tl Em (pReg x.2 r Set.univ) (u x) + E₀ * ‖u x‖)) ^ 2 ≤ _
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left (Steps.sq_split _ _) (sq_nonneg _)).trans (le_of_eq (by ring))
      refine (Finset.sum_le_sum h7).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h8 := pow_le_pow_left₀ hsc0.le hsc 2
      have h9 := pow_le_pow_left₀ hE₀0.le hsc₀ 2
      have h10 : (1 : ℝ) ≤ e ^ 2 := one_le_pow₀ he1
      calc _ ≤ 2 * C₀ ^ 2 * e ^ 2 * (4 * (q * StepsOne.sml c L) ^ 2) + 2 * C₀ ^ 2 * E₀ ^ 2 * (4 * q ^ 2) := add_le_add (mul_le_mul_of_nonneg_left (hut X) (by positivity)) (mul_le_mul_of_nonneg_left (hu2 X) (by positivity))
        _ = 8 * C₀ ^ 2 * q ^ 2 * (e ^ 2 * StepsOne.sml c L ^ 2) + 8 * C₀ ^ 2 * q ^ 2 * (1 * E₀ ^ 2) := by ring
        _ ≤ 8 * C₀ ^ 2 * q ^ 2 * (e ^ 2 * StepsOne.sml (min c c₀) L ^ 2) + 8 * C₀ ^ 2 * q ^ 2 * (e ^ 2 * StepsOne.sml (min c c₀) L ^ 2) := by gcongr
        _ = _ := by ring
    calc _ ≤ Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * (16 * C₀ ^ 2 * q ^ 2 * (e ^ 2 * StepsOne.sml (min c c₀) L ^ 2)) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = 16 * C₀ ^ 2 * q ^ 2 * (Real.exp (P.n₀ * L ^ (1 / 40 : ℝ)) * (e ^ 2 * StepsOne.sml (min c c₀) L ^ 2)) := by ring
      _ ≤ 16 * C₀ ^ 2 * q ^ 2 * s' ^ 2 := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = _ := by ring
  -- the rest
  have h2 : ‖Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a (y - u))) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (y - u)))‖ ≤ 2 * Real.sqrt 2 * q * s' := by
    have h3 := (hsyn (Steps.full 𝒩 n (VL T _ n L a (y - u)))).trans (mul_le_mul_of_nonneg_left (Steps.full_norm 𝒩 n _) (Real.sqrt_nonneg 2))
    have h4 := (hsyn (Steps.full 𝒩 n (y - u))).trans (mul_le_mul_of_nonneg_left (Steps.full_norm 𝒩 n _) (Real.sqrt_nonneg 2))
    have h5 : ‖VL T (NIx 𝒯 𝒩 n) n L a (y - u)‖ = ‖y - u‖ := VL_norm T _ n L a _
    rw [h5] at h3
    refine (norm_sub_le _ _).trans ?_
    rw [hbn]
    calc _ ≤ Real.sqrt 2 * ‖y - u‖ + Real.sqrt 2 * ‖y - u‖ := add_le_add h3 h4
      _ = 2 * Real.sqrt 2 * ‖y - u‖ := by ring
      _ ≤ 2 * Real.sqrt 2 * (q * s') := mul_le_mul_of_nonneg_left (hyu.trans (mul_le_mul_of_nonneg_left hs1 hq)) (by positivity)
      _ = _ := by ring
  have e1 : Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a y)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n y)) = (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a u)) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n u))) +
      (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (VL T _ n L a (y - u))) - T.boostStep J j L τ (Steps.synP Em 𝒟 hm hb hn (Steps.full 𝒩 n (y - u)))) := by simp only [map_sub]; abel
  rw [e1]
  calc _ ≤ 4 * C₀ * q * s' + 2 * Real.sqrt 2 * q * s' := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (4 * C₀ + 2 * Real.sqrt 2) * q * s' := by ring

end fam

end IsingCompleteness.Bst
