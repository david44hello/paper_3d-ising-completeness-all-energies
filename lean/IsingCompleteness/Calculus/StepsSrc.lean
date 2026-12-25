-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsImage

/-!
# Old cells on which a state does not live

A part with a cell that is not in the list of the cells of the state is occupied in a copy on which it does not depend. The heat operator of this copy shows that it is small.
-/

@[expose] public section

namespace IsingCompleteness
namespace Steps
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

/-! ### Vectors that do not depend on a copy -/

section miss
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {ν : Type} [Fintype ν]

/-- Functions of the spins of a region do not change under the evolution of the other copies. -/
theorem shift_fix (k : ℕ) {A : Set (ν × Site)} {s : ν → ℕ} (hs : ∀ z ∈ A, s z.1 = 0) {f : S.L2 ν k} (hf : f ∈ lpMeas ℂ ℂ (copyAlg A) 2 (S.lawN ν k)) : S.compL2 k (shiftTime s) f = f := by
  have hmp := RowsAux.mp_time S k s
  refine RowsAux.pats_induction (S.lawN ν k) (p := fun f => S.compL2 k (shiftTime s) f = f) (isClosed_eq (S.compL2 k (shiftTime s)).continuous continuous_id) (map_zero _)
    (fun f g h1 h2 => by rw [map_add, h1, h2]) (fun c f h1 => by rw [map_smul, h1]) (fun F hF η => ?_) hf
  refine Lp.ext ((RowsAux.compL2_ae hmp _).trans ?_)
  have h1 := RowsAux.pv_ae (S.lawN ν k) F η
  refine (hmp.quasiMeasurePreserving.ae_eq_comp h1).trans (EventuallyEq.trans (Eventually.of_forall fun σ => ?_) h1.symm)
  have h2 : shiftTime s σ ∈ RowsAux.pat F η ↔ σ ∈ RowsAux.pat F η := by
    refine forall₂_congr fun z hz => ?_
    have h3 : shiftTime s σ z.1 z.2 = σ z.1 z.2 := by
      unfold shiftTime
      rw [hs z (hF hz), Nat.cast_zero, add_zero]
    rw [h3]
  simp only [Function.comp_apply]
  by_cases h : σ ∈ RowsAux.pat F η
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h2.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h2.1 h')]

theorem heat_fix (hω : (ω : Filter ℕ) ≤ atTop) {Q : Set (ν × Plane)} {t : ν → ℝ} (hQ : ∀ x ∈ Q, t x.1 = 0) (f : S.KK ω ν) : S.Kheat ω t (S.KE ω Q f) = S.KE ω Q f := by
  obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
  have bE := opBdd_EB S (ι := ν) Q
  have bH := opBdd_heat S (ι := ν) fun k i => ⌈t i * S.R k⌉₊
  unfold ScalingSequence.KE ScalingSequence.Kheat
  rw [Ultra.map_mk _ bE x hx, Ultra.map_mk _ bH _ (bE.apply hx)]
  congr 1
  funext k
  have h1 : S.EB k Set.univ (S.EB k Q (x k)) = S.EB k Q (x k) := congrArg (fun B : S.L2 ν k →L[ℂ] S.L2 ν k => B (x k)) (EB_comp_of_subset S k Q Set.univ (Set.subset_univ _)).2
  have h2 : S.EB k Q (x k) ∈ lpMeas ℂ ℂ (copyAlg (onRow (S.R k) Q)) 2 (S.lawN ν k) := RowsAux.cE_mem (copyAlg_le _) (x k)
  have h3 := shift_fix k (s := fun i => ⌈t i * S.R k⌉₊) (fun z hz => by
    have h4 : t z.1 = 0 := hQ _ hz.2
    simp only [h4, zero_mul, Nat.ceil_zero]) h2
  change S.EB k Set.univ (S.compL2 k (shiftTime fun i => ⌈t i * S.R k⌉₊) (S.EB k Set.univ (S.EB k Q (x k)))) = _
  rw [h1, h3, h1]

/-- **An occupied vector that does not depend on one copy is zero**; the estimate for vectors that are close to such a region. -/
theorem miss (hω : (ω : Filter ℕ) ≤ atTop) {Q : Set (ν × Plane)} {i₀ : ν} (hQ : ∀ x ∈ Q, x.1 ≠ i₀) {y : T.HH ν} (ho : T.Occupied y) : ‖y‖ ≤ 2 * tl Em Q y := by
  classical
  have hm := T.m_pos
  have h1 : ∀ n : ℕ, ‖y‖ ≤ 2 * tl Em Q y + Real.exp (-T.m) ^ n * ‖y‖ := fun n => by
    set t : ν → ℝ := fun i => if i = i₀ then (n : ℝ) else 0 with ht
    have ht0 : ∀ i, 0 ≤ t i := fun i => by rw [ht]; simp only; split_ifs <;> positivity
    have h2 : ‖T.heatH t y‖ ≤ Real.exp (-T.m) ^ n * ‖y‖ := by
      have h3 : T.heatH t y = ((T.heatH t).comp T.occ) y := by rw [ContinuousLinearMap.comp_apply, show T.occ y = y from ho]
      rw [h3, occ_eq, ScalingLimit.heatH, HT.map_comp]
      refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h4 : ‖(T.heat (t i₀)).comp (offVac T)‖ ≤ Real.exp (-T.m) ^ n := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => by
        have h5 : t i₀ = n := ite_eq_left rfl
        rw [ContinuousLinearMap.comp_apply, h5]
        exact (heat_nat_gap n (inner_vac_offVac T ψ)).trans (mul_le_mul_of_nonneg_left (offVac_norm_le T ψ) (by positivity))
      have h5 : ∏ i ∈ Finset.univ.erase i₀, ‖(T.heat (t i)).comp (offVac T)‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [one_mul]; exact (norm_heat_le T (ht0 i) _).trans (offVac_norm_le T ψ)
      calc _ ≤ Real.exp (-T.m) ^ n * 1 := mul_le_mul h4 h5 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have h3 : ‖y - T.heatH t y‖ ≤ 2 * tl Em Q y := by
      rw [← (Em.emb ν).norm_map, map_sub, Em.emb_heat ν t y ht0]
      set f := Em.emb ν y with hf
      have h4 : S.Kheat ω t (S.KE ω Q f) = S.KE ω Q f := heat_fix hω (fun x hx => ite_eq_right (hQ x hx)) f
      have h5 : f - S.Kheat ω t f = (f - S.KE ω Q f) - S.Kheat ω t (f - S.KE ω Q f) := by rw [map_sub, h4]; abel
      rw [h5]
      calc _ ≤ ‖f - S.KE ω Q f‖ + ‖f - S.KE ω Q f‖ := (norm_sub_le _ _).trans (add_le_add_right (norm_Kheat_apply_le S t _) _)
        _ = _ := by unfold tl; ring
    have h4 := norm_add_le (y - T.heatH t y) (T.heatH t y)
    rw [sub_add_cancel] at h4
    linarith
  have h2 : Tendsto (fun n : ℕ => 2 * tl Em Q y + Real.exp (-T.m) ^ n * ‖y‖) atTop (nhds (2 * tl Em Q y + 0 * ‖y‖)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_const _)
  rw [zero_mul, add_zero] at h2
  exact ge_of_tendsto' h2 h1

end miss

/-! ### Parts with a cell outside of the list -/

section part
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Points near the cell of a name that are near inner points of a list belong to a cell of the list. -/
theorem near_mem {𝒯 : Cutting} {ι : Type} {𝒩 𝒩₁ : Finset (ι × 𝒯.Z)} {n : ℕ} (p : Names 𝒯 (ι := ι) 𝒩 n) {s d r t : ℝ} (hr : 0 ≤ r) (htd : t < 2 * d / 3) (X : Set Plane) (h : 𝒯.Fits s d) (x : Fin n × Plane)
    (hx : x ∈ nbhd (d / 3) (ownCells p.cell)) (y : Plane) (hy : (x.1, y) ∈ liftReg p.fac (inner 𝒯 𝒩₁ r X)) (hxy : dist x.2 y < t) : p.1 x.1 ∈ 𝒩₁ := by
  obtain ⟨⟨c, hc, hyc⟩, -⟩ := hy
  obtain ⟨x', hx', hxx'⟩ := hx
  have hcc : c = (p.1 x.1).2 := by
    by_contra hne
    have h1 := h.apart c _ hne y (hyc y (by rw [dist_self]; exact hr)) x' hx'
    have h2 := dist_triangle y x.2 x'
    rw [dist_comm y x.2] at h2
    linarith
  have h3 : (p.fac x.1, c) = p.1 x.1 := Prod.ext rfl hcc
  rw [← h3]; exact hc

/-- **A part with a cell outside of the list** on which the vector lives is small. -/
theorem part_miss (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (N₀ : ℕ) (ε Y : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 𝒩₁ : Finset (ι × 𝒯.Z)) (n : ℕ) (p : Names 𝒯 𝒩 n) (i₀ : Fin n) (r Y' δ : ℝ) (X : Set Plane) (v : T.HH ι),
    𝒯.Fits (ε * L) (L ^ (1 / 3 : ℝ)) → (𝒩.card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ)) → n ≤ N₀ → 2 * stp L ≤ r → Y' ≤ Y → 𝒩₁ ⊆ 𝒩 → p.1 i₀ ∉ 𝒩₁ → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y') v →
      tl Em (inner 𝒯 𝒩₁ r X) v ≤ δ → ‖Em.part p.fac p.cell v‖ ≤ 2 * δ + (6 + 8 * 2 ^ N₀) * (err L * ‖v‖) := by
  have hm := T.m_pos
  filter_upwards [exists_cut Em hIn hω N₀ ε (max Y T.m)] with L ⟨hL1, hlog, hcut⟩
  intro 𝒯 ι _ 𝒩 𝒩₁ n p i₀ r Y' δ X v hfit hcard hn hr hY h𝒩 hi₀ hv hE hδ
  have hδ0 : 0 ≤ δ := (tl_nonneg Em _ _).trans hδ
  have he := err_pos L
  have hs0 : 0 ≤ stp L := by unfold stp; positivity
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, norm_zero]; positivity
  have hι : Nonempty ι := ⟨p.fac i₀⟩
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hYm : T.m ≤ Y' := by
    by_contra h
    push Not at h
    exact hv0 (eq_zero_of_energies hv hE (by nlinarith))
  obtain ⟨F, Λ, b, hF, hb, hF01, hF1, hN⟩ := hcut Y' hYm (hY.trans (le_max_left _ _))
  have N := hN 𝒯 ι 𝒩 n p hfit hcard hn
  have hm4 : 0 < T.m / 4 := by positivity
  set t := stp L with ht
  set d := L ^ (1 / 3 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have htd : t < 2 * d / 3 := by
    have h1 : L ^ (1 / 4 : ℝ) ≤ d := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : t = L ^ (1 / 4 : ℝ) / 16 := rfl
    rw [h2]; linarith
  have hr1 : 0 ≤ r := by linarith
  set B := ownCells p.cell with hB
  have hBB : B ⊆ nbhd (d / 3) B := fun x hx => ⟨x.2, hx, by rw [dist_self]; positivity⟩
  set Q : Set (Fin n × Plane) := pReg p (r - t) (Metric.cthickening t X) ∩ {x | x.1 ≠ i₀} with hQ
  set Q₁ : Set (Fin n × Plane) := pReg p (r - t - t) (Metric.cthickening (t + t) X) ∩ {x | x.1 ≠ i₀} with hQ₁
  have hQB : Q ⊆ B := fun x hx => pReg_sub p (by linarith) _ hx.1
  have hQ₁B : Q₁ ⊆ B := fun x hx => pReg_sub p (by linarith) _ hx.1
  have hQn : nbhd t Q ⊆ Q₁ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨pReg_nbhd p hs0 hs0 X ⟨y, hy.1, hxy⟩, hy.2⟩
  have hsub : inner 𝒯 𝒩₁ r X ⊆ inner 𝒯 𝒩 r X := fun x hx => ⟨⟨hx.1.choose, h𝒩 hx.1.choose_spec.1, hx.1.choose_spec.2⟩, hx.2⟩
  have hfar : ∀ x ∈ nbhd (d / 3) B, x ∉ Q → ∀ y, (x.1, y) ∈ liftReg p.fac (inner 𝒯 𝒩₁ r X) → t ≤ dist x.2 y := fun x hx hxQ y hy => by
    by_cases hi : x.1 = i₀
    · by_contra hlt
      push Not at hlt
      exact hi₀ (by rw [← hi]; exact near_mem p hr1 htd X hfit x hx y hy hlt)
    · exact near_cells p hr1 hs0 htd X hfit x hx (fun h => hxQ ⟨h, hi⟩) y (hsub hy)
  have hff : funOf F (KH1 S ω ι) (Em.emb ι v) = Em.emb ι v := by rw [← emb_funOf Em hm4 hF, funOf_id hm4 hF hF1 hv hE]
  obtain ⟨g, hg, h1, h2⟩ := part_core (β := p.fac) (B := B) (B' := nbhd (d / 3) B) (B'' := nbhd (d / 3 / 3) (nbhd (d / 3) B)) he.le (funOf_isSelfAdjoint F _) (funOf_isSelfAdjoint F _)
    (funOf_K_norm hIn.lattice hω hF01) N.read'.norm N.norm'' (N.read'.sub B hBB) (R := inner 𝒯 𝒩₁ r X) (Q := Q) (Q₁ := Q₁) (N.read'.reg _) N.energy
    (N.cut r X hr1 _ (fun x hx => hsub hx) Q (hQB.trans hBB) hfar) hQ₁B (fun f => (norm_sub_KE_mono S hQn _).trans (N.loc Q hQB f)) hff hδ
  rw [(Em.emb ι).norm_map] at hg h1 h2
  obtain ⟨y, hy, -⟩ := exists_low Em hIn hω hm4 hF (bounded_sub p hfit hQB) g
  rw [← hy] at h1 h2
  have hyn : ‖y‖ ≤ 2 * ‖v‖ := by
    rw [← (Em.emb _).norm_map y, hy]
    exact (funOf_K_norm hIn.lattice hω hF01 _).trans ((norm_KE_apply_le S _ _).trans hg)
  have h3 : ‖Em.part p.fac p.cell v - T.occ y‖ ≤ 2 * δ + 6 * err L * ‖v‖ := by
    rw [part_apply, ← map_sub]
    refine (occ_norm_le T _ _).trans ?_
    have h4 : Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v)) - y =
        Em.back (Fin n) (ContinuousLinearMap.adjoint (S.Kread ω p.fac B) (Em.emb ι v) - Em.emb _ y) := by rw [map_sub, back_emb]
    rw [h4]; exact (back_norm Em _).trans h1
  have h4 : ‖T.occ y‖ ≤ 8 * 2 ^ N₀ * (err L * ‖v‖) := by
    have h5 := miss Em hω (Q := nbhd t Q₁) (i₀ := i₀) (fun x hx => by obtain ⟨z, hz, -⟩ := hx; exact hz.2) (occupied_occ T _ y)
    have h6 : tl Em (nbhd t Q₁) (T.occ y) ≤ 2 ^ n * (err L * ‖y‖ + ‖Em.emb _ y - S.KE ω Q₁ (Em.emb _ y)‖) := N.occ Q₁ hQ₁B y
    have h7 : (2 : ℝ) ^ n ≤ 2 ^ N₀ := pow_le_pow_right₀ (by norm_num) hn
    have h8 : (2 : ℝ) ^ n * (err L * ‖y‖ + ‖Em.emb _ y - S.KE ω Q₁ (Em.emb _ y)‖) ≤ 2 ^ N₀ * (err L * (2 * ‖v‖) + 2 * err L * ‖v‖) := by gcongr
    calc _ ≤ 2 * (2 ^ N₀ * (err L * (2 * ‖v‖) + 2 * err L * ‖v‖)) := h5.trans (mul_le_mul_of_nonneg_left (h6.trans h8) (by norm_num))
      _ = _ := by ring
  have h5 := norm_add_le (Em.part p.fac p.cell v - T.occ y) (T.occ y)
  rw [sub_add_cancel] at h5
  calc _ ≤ (2 * δ + 6 * err L * ‖v‖) + 8 * 2 ^ N₀ * (err L * ‖v‖) := h5.trans (add_le_add h3 h4)
    _ = _ := by ring

end part

/-! ### Restriction to the names of a smaller list -/

section src
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} (𝒟 : OpData P) {𝒯 : Cutting} {I J : Idx} {n : ℕ}

/-- The inclusion of the names. -/
def incl {𝒩 𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (h : ∀ w, 𝒩 w ⊆ 𝒩₂ w) (x : NIx 𝒯 𝒩 n) : NIx 𝒯 𝒩₂ n := ⟨x.1, ⟨x.2.1, x.2.2.1, fun i => h _ (x.2.2.2 i)⟩⟩

theorem incl_inj {𝒩 𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (h : ∀ w, 𝒩 w ⊆ 𝒩₂ w) : Function.Injective (incl (n := n) h) := by
  rintro ⟨w, p⟩ ⟨w', p'⟩ hp
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hp
  change w = w' at h1
  subst h1
  have h3 := congrArg Subtype.val (eq_of_heq h2)
  exact congrArg (Sigma.mk w) (Subtype.ext h3)

/-- A name of the larger list whose cells are in the smaller list. -/
def Good (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) {𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (x : NIx 𝒯 𝒩₂ n) : Prop := ∀ i, x.2.1 i ∈ 𝒩 x.1

open Classical in
/-- The part of a family on the names with a cell outside of the smaller list. -/
noncomputable def badL (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) {𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (y : Pl T (NIx 𝒯 𝒩₂ n) n) (x : NIx 𝒯 𝒩₂ n) : T.HH (Fin n) := if Good 𝒩 x then 0 else y x

theorem badL_bound (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) {𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (y : Pl T (NIx 𝒯 𝒩₂ n) n) (s : Finset (NIx 𝒯 𝒩₂ n)) : ∑ x ∈ s, ‖badL 𝒩 y x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  refine (Finset.sum_le_sum fun x _ => ?_).trans (fam_sum_sq_le y s)
  unfold badL
  split_ifs
  · simp
  · exact le_rfl

noncomputable def bad (𝒩 : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) {𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} (y : Pl T (NIx 𝒯 𝒩₂ n) n) : Pl T (NIx 𝒯 𝒩₂ n) n := ⟨badL 𝒩 y, fam_mem (badL_bound 𝒩 y)⟩

/-- The blocks for the smaller list. -/
theorem blk_incl (hm : P.m = T.m) {K : ℕ → ℝ} {L A : ℝ} {Ψ : Sym I J} (hL : 1 ≤ L) (hΨ : IsSym P K L A Ψ) {𝒩 𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)} {𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z)} (h : ∀ w, 𝒩 w ⊆ 𝒩₂ w)
    (hb : FrameB Em P.n₀ 𝒩) (hb₂ : FrameB Em P.n₀ 𝒩₂) (hn : n ≤ P.n₀) (v : T.Fam I) :
    blkP 𝒟 L 𝒩₂ 𝒩' Ψ n (anaP Em 𝒟 hm hb₂ hn v) - blkP 𝒟 L 𝒩 𝒩' Ψ n (anaP Em 𝒟 hm hb hn v) = blkP 𝒟 L 𝒩₂ 𝒩' Ψ n (bad 𝒩 (anaP Em 𝒟 hm hb₂ hn v)) := by
  classical
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K n
  have hF := hK' L A 𝒯 I J 𝒩 𝒩' Ψ n hL le_rfl hΨ
  have hF₂ := hK' L A 𝒯 I J 𝒩₂ 𝒩' Ψ n hL le_rfl hΨ
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' n
  have h1 : ∀ (x : Pl T (NIx 𝒯 𝒩 n) n) (y : NIx 𝒯 𝒩' n), (blkP 𝒟 L 𝒩 𝒩' Ψ n x) y = ∑' w : NIx 𝒯 𝒩 n, T.quant (nbase w) L (blkF 𝒟 L Ψ w y) (x w) := fun x y => ((hC L hL _ _ n _ _ _ A le_rfl hF).2 x y).2.1
  have h2 : ∀ (x : Pl T (NIx 𝒯 𝒩₂ n) n) (y : NIx 𝒯 𝒩' n), (blkP 𝒟 L 𝒩₂ 𝒩' Ψ n x) y = ∑' w : NIx 𝒯 𝒩₂ n, T.quant (nbase w) L (blkF 𝒟 L Ψ w y) (x w) := fun x y => ((hC L hL _ _ n _ _ _ A le_rfl hF₂).2 x y).2.1
  set z := anaP Em 𝒟 hm hb₂ hn v with hz
  have h3 : blkP 𝒟 L 𝒩 𝒩' Ψ n (anaP Em 𝒟 hm hb hn v) = blkP 𝒟 L 𝒩₂ 𝒩' Ψ n (z - bad 𝒩 z) := by
    refine lp.ext (funext fun y => ?_)
    rw [h1, h2]
    have hbadz : ∀ w : NIx 𝒯 𝒩₂ n, (z - bad 𝒩 z) w = if Good 𝒩 w then z w else 0 := fun w => by
      have h4 : (z - bad 𝒩 z) w = z w - badL 𝒩 z w := rfl
      rw [h4]; unfold badL
      split_ifs
      · rw [sub_zero]
      · rw [sub_self]
    have h5 : Function.support (fun w : NIx 𝒯 𝒩₂ n => T.quant (nbase w) L (blkF 𝒟 L Ψ w y) ((z - bad 𝒩 z) w)) ⊆ Set.range (incl (n := n) h) := fun w hw => by
      have h6 : Good 𝒩 w := by
        by_contra hg
        refine hw ?_
        simp only [hbadz, ite_eq_right hg, map_zero]
      exact ⟨⟨w.1, ⟨w.2.1, w.2.2.1, h6⟩⟩, rfl⟩
    rw [← (incl_inj h).tsum_eq h5]
    refine tsum_congr fun w => ?_
    have h6 : Good 𝒩 (incl h w) := fun i => w.2.2.2 i
    rw [hbadz, ite_eq_left h6]
    rfl
  rw [h3, ← map_sub, sub_sub_cancel]

/-- The parts with a cell outside of the list of the state are exponentially small together. -/
theorem bad_small (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, ∀ (𝒯 : Cutting) (I : Idx) (𝒩 𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (hb₂ : FrameB Em P.n₀ 𝒩₂) (n : ℕ) (hn : n ≤ P.n₀)
    (r Y' q : ℝ) (X : Set Plane) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩₂ w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ w, 𝒩 w ⊆ 𝒩₂ w) → 2 * stp L ≤ r → Y' ≤ 41 / 40 * P.Y → IsState Em c L Y' q (fun w => inner 𝒯 (𝒩 w) r X) v →
      ‖bad 𝒩 (anaP Em 𝒟 hm hb₂ hn v)‖ ≤ q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := by
  classical
  set N₀ := P.n₀ with hN₀
  set f₀ : ℝ := 2 * N₀.factorial with hf₀
  have hf0 : 0 ≤ f₀ := by positivity
  set D : ℝ := 6 + 8 * 2 ^ N₀ with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := 2 * f₀ + 2 * (32 + 8 * D ^ 2) with hK
  filter_upwards [part_miss Em hIn hω N₀ 𝒟.ε₁ (41 / 40 * P.Y), ev_state K N₀ c hc] with L hpart hnum
  intro 𝒯 I 𝒩 𝒩₂ hb₂ n hn r Y' q X v hfit hcard h𝒩 hr hY hv
  obtain ⟨hL1, herr, hexp⟩ := hnum
  have hL0 : 0 ≤ L := by linarith
  have hq := state_nonneg Em hv
  obtain ⟨u, hu, hvu⟩ := state_low Em hv
  set e := Real.exp (-(c * L ^ (1 / 20 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hre := err_pos L
  set M := Real.exp (N₀ * L ^ (1 / 40 : ℝ)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hun : ‖u‖ ≤ 2 * q := by
    have h1 := norm_sub_le v (v - u)
    rw [sub_sub_cancel] at h1
    nlinarith [hv.norm]
  have hcn : ∀ w, (Fintype.card (Names 𝒯 (𝒩₂ w) n) : ℝ) ≤ M := fun w => card_names_le (hcard w) hL0 hn
  have hsum : ∀ (s : Finset (NIx 𝒯 𝒩₂ n)) (g : I.W → ℝ) (G : ℝ), (∀ w, 0 ≤ g w) → (∀ s' : Finset I.W, ∑ w ∈ s', g w ≤ G) → ∑ x ∈ s, g x.1 ≤ M * G := fun s g G hg hG => by
    obtain ⟨s', hs'⟩ := sum_sigma_le s (fun x => g x.1) fun x => hg _
    refine hs'.trans ?_
    calc ∑ w ∈ s', ∑ _p : Names 𝒯 (𝒩₂ w) n, g w ≤ ∑ w ∈ s', M * g w := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcn w) (hg w)
      _ ≤ M * G := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG s') (by linarith)
  have hu2 : ∀ s' : Finset I.W, ∑ w ∈ s', ‖u w‖ ^ 2 ≤ 4 * q ^ 2 := fun s' => (fam_sum_sq_le u s').trans (by nlinarith [norm_nonneg u, pow_le_pow_left₀ (norm_nonneg u) hun 2])
  have hut : ∀ s' : Finset I.W, ∑ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 4 * (q * e) ^ 2 := fun s' => by
    have h1 : ∀ w ∈ s', tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 ≤ 2 * tl Em (inner 𝒯 (𝒩 w) r X) (v w) ^ 2 + 2 * ‖(v - u) w‖ ^ 2 := fun w _ => by
      have h2 := tl_le Em (inner 𝒯 (𝒩 w) r X) (u w) (v w)
      rw [norm_sub_rev, show ‖v w - u w‖ = ‖(v - u) w‖ by rw [lp.coeFn_sub, Pi.sub_apply]] at h2
      exact (pow_le_pow_left₀ (tl_nonneg Em _ _) h2 2).trans (sq_split _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := state_tail Em hv s'
    have h5 := (fam_sum_sq_le (v - u) s').trans (pow_le_pow_left₀ (norm_nonneg _) hvu 2)
    linarith
  have hnf : (n.factorial : ℝ) ≤ N₀.factorial := by exact_mod_cast Nat.factorial_le hn
  have hana : ∀ v, ‖anaP Em 𝒟 hm hb₂ hn v‖ ≤ Real.sqrt f₀ * ‖v‖ := fun v =>
    (anaP_norm Em 𝒟 hm hb₂ hn v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hf₀]; linarith)) (norm_nonneg _))
  refine fam_norm_le (by positivity) fun s => ?_
  have h1 : ∀ x ∈ s, ‖(bad 𝒩 (anaP Em 𝒟 hm hb₂ hn v)) x‖ ^ 2 ≤ 2 * ‖(anaP Em 𝒟 hm hb₂ hn (v - u)) x‖ ^ 2 + 2 * (2 * tl Em (inner 𝒯 (𝒩 x.1) r X) (u x.1) + D * (err L * ‖u x.1‖)) ^ 2 := fun x _ => by
    change ‖badL 𝒩 (anaP Em 𝒟 hm hb₂ hn v) x‖ ^ 2 ≤ _
    unfold badL
    split_ifs with hg
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
    · obtain ⟨i₀, hi₀⟩ := not_forall.1 hg
      have h3 : (anaP Em 𝒟 hm hb₂ hn u) x = Em.part x.2.fac x.2.cell (u x.1) := by rw [anaP_apply, ends_id 𝒟 hm hY (hu x.1).1 (hu x.1).2]
      have h5 : anaP Em 𝒟 hm hb₂ hn (v - u) x = anaP Em 𝒟 hm hb₂ hn v x - anaP Em 𝒟 hm hb₂ hn u x := by rw [map_sub]; rfl
      have h6 : anaP Em 𝒟 hm hb₂ hn v x = anaP Em 𝒟 hm hb₂ hn (v - u) x + Em.part x.2.fac x.2.cell (u x.1) := by rw [h5, h3]; abel
      have h7 := hpart 𝒯 (I.ι x.1) (𝒩₂ x.1) (𝒩 x.1) n x.2 i₀ r Y' _ X (u x.1) hfit (hcard x.1) hn hr hY (h𝒩 x.1) hi₀ (hu x.1).1 (hu x.1).2 le_rfl
      rw [h6]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_right h7 _)) 2).trans (sq_split _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ x ∈ s, ‖(anaP Em 𝒟 hm hb₂ hn (v - u)) x‖ ^ 2 ≤ f₀ * (q * e) ^ 2 := by
    refine (fam_sum_sq_le _ s).trans ?_
    have h3 := (hana (v - u)).trans (mul_le_mul_of_nonneg_left hvu (Real.sqrt_nonneg _))
    calc _ ≤ (Real.sqrt f₀ * (q * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := sqrt_mul_sq hf0 _
  have h3 := hsum s (fun w => (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + D * (err L * ‖u w‖)) ^ 2) ((32 + 8 * D ^ 2) * (q * e) ^ 2) (fun w => sq_nonneg _) fun s' => by
    have h4 : ∀ w ∈ s', (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + D * (err L * ‖u w‖)) ^ 2 ≤ 8 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) ^ 2 + 2 * D ^ 2 * e ^ 2 * ‖u w‖ ^ 2 := fun w _ => by
      have h5 : err L * ‖u w‖ ≤ e * ‖u w‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
      have h6 := tl_nonneg Em (inner 𝒯 (𝒩 w) r X) (u w)
      calc _ ≤ (2 * tl Em (inner 𝒯 (𝒩 w) r X) (u w) + D * (e * ‖u w‖)) ^ 2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
        _ ≤ _ := (sq_split _ _).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 := mul_le_mul_of_nonneg_left (hu2 s') (show 0 ≤ 2 * D ^ 2 * e ^ 2 by positivity)
    calc _ ≤ 8 * (4 * (q * e) ^ 2) + 2 * D ^ 2 * e ^ 2 * (4 * q ^ 2) := add_le_add (mul_le_mul_of_nonneg_left (hut s') (by norm_num)) h8
      _ = _ := by ring
  have h4 : f₀ * (q * e) ^ 2 ≤ f₀ * (M * (q * e) ^ 2) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hM1) hf0
  calc _ ≤ 2 * (f₀ * (M * (q * e) ^ 2)) + 2 * (M * ((32 + 8 * D ^ 2) * (q * e) ^ 2)) := add_le_add (mul_le_mul_of_nonneg_left (h2.trans h4) (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))
    _ = q ^ 2 * (K * M * e ^ 2) := by rw [hK]; ring
    _ ≤ q ^ 2 * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    _ = _ := by rw [mul_pow]

/-- **Old cells on which the state does not live** may be left out. -/
theorem src_small (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (K : ℕ → ℝ) : ∀ c > 0, ∀ N : ℕ, ∃ C L₀ : ℝ, ∀ L ≥ L₀, ∀ (𝒯 : Cutting) (I J : Idx) (𝒩 𝒩₂ : ∀ w : I.W, Finset (I.ι w × 𝒯.Z)) (𝒩' : ∀ z : J.W, Finset (J.ι z × 𝒯.Z))
    (Ψ : Sym I J) (A q : ℝ) (v : T.Fam I), 𝒯.Fits (𝒟.ε₁ * L) (L ^ (1 / 3 : ℝ)) → (∀ w, ((𝒩 w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ w, ((𝒩₂ w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ z, ((𝒩' z).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) →
      (∀ w, 𝒩 w ⊆ 𝒩₂ w) → IsSym P K L A Ψ → IsState Em c L (41 / 40 * P.Y) q (fun w => inner 𝒯 (𝒩 w) (L ^ (1 / 3 : ℝ) / 8) Set.univ) v → ‖opCut Em 𝒟 𝒯 L 𝒩₂ 𝒩' Ψ v - opCut Em 𝒟 𝒯 L 𝒩 𝒩' Ψ v‖ ≤ C * A * q * L ^ (-(N : ℝ)) := by
  intro c hc N
  obtain ⟨K', hK'⟩ := exists_isBlk 𝒟 K P.n₀
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K' P.n₀
  obtain ⟨L₃, -, hfr⟩ := exists_frame_one Em hIn hω P.n₀ 𝒟.ε₁
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((bad_small Em 𝒟 hIn hω hm c hc).and (ev_margin.and ((ev_negl (c / 2) (half_pos hc) N).and (eventually_ge_atTop L₃))))
  refine ⟨(P.n₀ + 1) * (2 * |C|), L₀, fun L hL 𝒯 I J 𝒩 𝒩₂ 𝒩' Ψ A q v hfit h𝒩 h𝒩₂ h𝒩' hsub hΨ hv => ?_⟩
  obtain ⟨hbad, ⟨hL1, -, hs0, -, hs3⟩, ⟨-, hneg⟩, hLL₃⟩ := hL₀ L hL
  have hA := hΨ.amp
  have hq := state_nonneg Em hv
  obtain ⟨-, hfr⟩ := hfr L hLL₃
  have hb := hfr 𝒯 I 𝒩 hfit h𝒩
  have hb₂ := hfr 𝒯 I 𝒩₂ hfit h𝒩₂
  have hb' := hfr 𝒯 J 𝒩' hfit h𝒩'
  have hstep : ∀ n : Fin (P.n₀ + 1), ‖cutN Em 𝒟 hm hb₂ hb' (Nat.lt_succ_iff.1 n.2) L Ψ v - cutN Em 𝒟 hm hb hb' (Nat.lt_succ_iff.1 n.2) L Ψ v‖ ≤ 2 * |C| * A * q * L ^ (-(N : ℝ)) := fun n => by
    have hn := Nat.lt_succ_iff.1 n.2
    rw [cutN_apply, cutN_apply, ← map_sub, blk_incl Em 𝒟 hm hL1 hΨ hsub hb hb₂ hn v]
    set y := bad 𝒩 (anaP Em 𝒟 hm hb₂ hn v) with hy
    have h1 : ‖y‖ ≤ q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) := hbad 𝒯 I 𝒩 𝒩₂ hb₂ n hn _ _ q Set.univ v hfit h𝒩₂ hsub (by linarith) le_rfl hv
    have h2 : ‖blkP 𝒟 L 𝒩₂ 𝒩' Ψ n y‖ ≤ |C| * A * L ^ (1 / 50 : ℝ) * ‖y‖ := by
      have h3 := (hC L hL1 _ _ n _ _ _ A hn (hK' L A 𝒯 I J 𝒩₂ 𝒩' Ψ n hL1 hn hΨ)).1
      have h4 : C * A * L ^ (5 * P.n₀ * P.δ) ≤ |C| * A * L ^ (1 / 50 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hA) (Real.rpow_le_rpow_of_exponent_le hL1 (growth_le P)) (by positivity) (by positivity)
      exact (ContinuousLinearMap.le_of_opNorm_le _ h3 y).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    have h5 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    calc _ ≤ 2 * (|C| * A * L ^ (1 / 50 : ℝ) * (q * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))))) :=
          (synP_norm Em 𝒟 hm hb' hn _).trans (mul_le_mul h5 (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (norm_nonneg _) (by norm_num))
      _ = 2 * |C| * A * q * (L ^ (1 / 50 : ℝ) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hneg (by positivity)
  rw [opCut_eq_sum Em 𝒟 hm hb₂ hb' hL1 hΨ, opCut_eq_sum Em 𝒟 hm hb hb' hL1 hΨ, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _n : Fin (P.n₀ + 1), 2 * |C| * A * q * L ^ (-(N : ℝ)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hstep n)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end src

end Steps
end IsingCompleteness
